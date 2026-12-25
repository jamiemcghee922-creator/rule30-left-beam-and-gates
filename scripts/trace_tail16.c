#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>

static inline uint32_t rol16(uint32_t x, int k) {
    return ((x << k) | (x >> (16 - k))) & 0xFFFFu;
}

/* Exact tail map F(u, v) for 16-bit periodic words with v != 0.
 * Bit r (0..15) is value at t mod 16 == r.
 * Recurrence: w((r+1)&15) = u(r) ^ (v(r) | w(r))
 *           = g(r) ^ (p(r) & w(r)), where g = u ^ v, p = (~v) & 0xFFFF.
 * Kogge-Stone parallel prefix XOR with reset (4 steps covers all 16 bits since v != 0).
 */
static inline uint32_t F16(uint32_t u, uint32_t v) {
    uint32_t g = u ^ v;
    uint32_t p = (~v) & 0xFFFFu;
    g ^= p & rol16(g, 1); p &= rol16(p, 1);
    g ^= p & rol16(g, 2); p &= rol16(p, 2);
    g ^= p & rol16(g, 4); p &= rol16(p, 4);
    g ^= p & rol16(g, 8);
    return rol16(g, 1);
}

static void print_bits16(uint32_t x) {
    for (int r = 0; r < 16; r++) putchar(((x >> r) & 1u) ? '1' : '0');
}

int main(int argc, char **argv) {
    const char *ref_path = (argc > 1) ? argv[1] : "data/ref_400_45000.bin";
    FILE *rf = fopen(ref_path, "rb");
    if (!rf) { perror("open ref"); return 1; }
    uint16_t *ref = malloc(44601 * sizeof(uint16_t));
    size_t nread = fread(ref, sizeof(uint16_t), 44601, rf);
    fclose(rf);
    if (nread != 44601) { fprintf(stderr, "short read %zu\n", nread); return 1; }

    /* Step 1: Cross-check against bundled reference for d = 400..45000 */
    uint32_t u = ref[0]; /* d = 400 */
    uint32_t v = ref[1]; /* d = 401 */
    printf("Start d=400: u=0x%04x (", u); print_bits16(u); printf(")\n");
    printf("Start d=401: v=0x%04x (", v); print_bits16(v); printf(")\n");
    int mismatches = 0;
    for (int d = 402; d <= 45000; d++) {
        uint32_t w = F16(u, v);
        if (w != ref[d - 400]) {
            if (mismatches < 5) fprintf(stderr, "MISMATCH at d=%d: got 0x%04x expected 0x%04x\n", d, w, ref[d - 400]);
            mismatches++;
        }
        u = v; v = w;
    }
    printf("Cross-check d=402..45000: %d mismatches out of 44599 diagonals.\n", mismatches);
    if (mismatches != 0) return 2;

    /* Step 2: Trace from d=400 until w == 0 (next white gate) */
    u = ref[0];
    v = ref[1];
    uint64_t d = 401;
    uint64_t max_steps = 4294836226ULL; /* (2^16 - 1)^2 + 1 */
    uint64_t cnt_p8 = 0, cnt_p4 = 0, cnt_p2 = 0, cnt_p1 = 0, cnt_all1 = 0;
    uint64_t w_hist[17] = {0};
    int min_wt = 17;
    uint64_t first_wt_d[17] = {0};
    uint32_t first_wt_w[17] = {0};
    uint64_t cnt_wt1 = 0;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    while (d - 401 < max_steps) {
        uint32_t w = F16(u, v);
        d++;
        int wt = __builtin_popcount(w);
        w_hist[wt]++;
        if (wt < min_wt) {
            min_wt = wt;
            printf("New min weight %d at d=%llu: w=0x%04x (", wt, (unsigned long long)d, w);
            print_bits16(w); printf(")\n");
            fflush(stdout);
        }
        if (first_wt_d[wt] == 0) {
            first_wt_d[wt] = d;
            first_wt_w[wt] = w;
        }
        if (wt == 1) cnt_wt1++;
        if (w == 0xFFFFu) cnt_all1++;

        /* Check proper period divisor: period divides 8 iff low8 == high8 */
        if ((w & 0xFFu) == (w >> 8)) {
            if (w == 0 || w == 0xFFFFu) cnt_p1++;
            else if ((w & 0x3u) == ((w >> 2) & 0x3u) && (w & 0xFu) == ((w >> 4) & 0xFu)) cnt_p2++;
            else if ((w & 0xFu) == ((w >> 4) & 0xFu)) cnt_p4++;
            else cnt_p8++;
        }

        if (w == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            printf("\n=== 5TH ALL-WHITE GATE FOUND! ===\n");
            printf("Gate diagonal: d_4 = %llu\n", (unsigned long long)d);
            printf("Gap from d=399: %llu diagonals\n", (unsigned long long)(d - 399));
            printf("Matching parents u = v at d-2, d-1: 0x%04x (", v); print_bits16(v); printf(")\n");
            int par = __builtin_popcount(v) & 1;
            printf("Hamming weight of v: %d, parity = %d -> next channel d_4+1 has period %d!\n",
                   __builtin_popcount(v), par, par ? 32 : 16);
            printf("Elapsed: %.3f s (%.1f M diag/s)\n", sec, (d - 401) / (sec * 1e6));
            printf("Stats over d=402..%llu:\n", (unsigned long long)d);
            printf("  all-black (0xFFFF) hits: %llu\n", (unsigned long long)cnt_all1);
            printf("  period-8 dips: %llu, period-4 dips: %llu, period-2 dips: %llu, period-1 (white gate): %llu\n",
                   (unsigned long long)cnt_p8, (unsigned long long)cnt_p4, (unsigned long long)cnt_p2, (unsigned long long)cnt_p1);
            printf("  weight-1 hits: %llu\n", (unsigned long long)cnt_wt1);
            printf("  weight histogram:\n");
            for (int k = 0; k <= 16; k++) {
                printf("    wt=%2d: %12llu (first at d=%llu)\n", k, (unsigned long long)w_hist[k], (unsigned long long)first_wt_d[k]);
            }
            free(ref);
            return 0;
        }
        u = v;
        v = w;
        if ((d & 0xFFFFFFFu) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            fprintf(stderr, "progress: d=%llu (%.2f%% of S16 max, %.3f s, %.1f M/s)\n",
                    (unsigned long long)d, 100.0 * (double)(d - 401) / (double)max_steps, sec, (d - 401) / (sec * 1e6));
        }
    }
    printf("Reached max_steps without hitting w=0 (impossible!).\n");
    free(ref);
    return 3;
}
