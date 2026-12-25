#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>

static inline uint32_t rol16(uint32_t x, int k) {
    return ((x << k) | (x >> (16 - k))) & 0xFFFFu;
}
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

static void trace_from(const char *label, uint64_t d_start, uint32_t u0, uint32_t v0) {
    uint32_t u = u0, v = v0;
    uint64_t d = d_start + 1; /* v is at d_start + 1 */
    uint64_t max_steps = 4294836226ULL;
    uint64_t cnt_p8 = 0, cnt_p4 = 0, cnt_p2 = 0, cnt_wt1 = 0;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (uint64_t step = 1; step <= max_steps; step++) {
        uint32_t w = F16(u, v);
        d++;
        int wt = __builtin_popcount(w);
        if (wt == 1) cnt_wt1++;
        if ((w & 0xFFu) == (w >> 8) && w != 0 && w != 0xFFFFu) {
            if ((w & 0x3u) == ((w >> 2) & 0x3u) && (w & 0xFu) == ((w >> 4) & 0xFu)) cnt_p2++;
            else if ((w & 0xFu) == ((w >> 4) & 0xFu)) cnt_p4++;
            else cnt_p8++;
        }
        if (w == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            int par = __builtin_popcount(v) & 1;
            printf("[%s] NEXT GATE FOUND at d = %llu (gap = %llu from d_gate=%llu)!\n",
                   label, (unsigned long long)d, (unsigned long long)(d - (d_start - 1)), (unsigned long long)(d_start - 1));
            printf("  u = v = 0x%04x (", v); print_bits16(v);
            printf("), wt = %d, parity = %d -> next channel period = %d!\n",
                   __builtin_popcount(v), par, par ? 32 : 16);
            printf("  dips: p8=%llu p4=%llu p2=%llu, wt1=%llu, elapsed=%.4fs\n",
                   (unsigned long long)cnt_p8, (unsigned long long)cnt_p4, (unsigned long long)cnt_p2,
                   (unsigned long long)cnt_wt1, sec);
            fflush(stdout);
            return;
        }
        u = v; v = w;
    }
    printf("[%s] did not hit 0 within max_steps!\n", label);
}

int main(void) {
    /* Actual Rule 30 branch after gate d=53207: d=53208 is 0x3082, d=53209 is 0xFFFF */
    trace_from("ACTUAL_R30_53208", 53208, 0x3082u, 0xFFFFu);
    /* Alternative complement branch (what if transient had flipped d=53208): ~0x3082 = 0xcf7d */
    trace_from("ALT_COMP_53208", 53208, 0xcf7du, 0xFFFFu);
    return 0;
}
