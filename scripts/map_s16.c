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

/* Canonical representative under 16 cyclic shifts, plus orbit size (least period) */
static uint32_t canon16(uint32_t x, int *orb_sz) {
    uint32_t best = x;
    int per = 16;
    for (int k = 1; k < 16; k++) {
        uint32_t r = rol16(x, k);
        if (r == x && per == 16) per = k;
        if (r < best) best = r;
    }
    if (orb_sz) *orb_sz = per;
    return best;
}

int main(void) {
    uint8_t seen[65536] = {0};
    uint64_t total_states_on_paths = 0;
    uint64_t n_entries = 0;
    uint64_t n_odd_exit = 0, n_even_exit = 0;
    uint64_t n_entries_p16 = 0, n_odd_p16 = 0, n_even_p16 = 0;
    uint64_t min_len = ~0ULL, max_len = 0;
    uint32_t max_u = 0, max_v = 0;
    uint64_t hist_len[20] = {0}; /* powers of 2 buckets */

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (uint32_t u0 = 1; u0 <= 0xFFFFu; u0++) {
        int orb = 0;
        uint32_t c = canon16(u0, &orb);
        if (seen[c]) continue;
        seen[c] = 1;

        /* Trace from (u0, 0xFFFF) until w == 0.
         * Number of states in S_16 visited on this path = steps (including (u0, 0xFFFF) and (v_exit, v_exit)).
         * Specifically: step=0 is (u0, 0xFFFF); if u0 == 0xFFFF, F(0xFFFF, 0xFFFF) = 0 immediately -> 1 state in S_16, gap = 3?
         * Wait: d_gate has tail 0, d_gate+1 has u0, d_gate+2 has 0xFFFF.
         * If F(u0, 0xFFFF) == 0, then d_gate+3 is the next gate (gap = 3, 1 state in S_16).
         * In general, if k steps of F are needed until w == 0, gap = k + 2, and k states in S_16 are visited.
         */
        uint32_t u = u0, v = 0xFFFFu;
        uint64_t steps = 0;
        while (1) {
            uint32_t w = F16(u, v);
            steps++;
            if (w == 0) break;
            u = v; v = w;
        }
        uint64_t gap = steps + 2;
        int par = __builtin_popcount(v) & 1;

        total_states_on_paths += steps * (uint64_t)orb;
        n_entries += (uint64_t)orb;
        if (par) n_odd_exit += (uint64_t)orb; else n_even_exit += (uint64_t)orb;

        if (orb == 16) {
            n_entries_p16 += (uint64_t)orb;
            if (par) n_odd_p16 += (uint64_t)orb; else n_even_p16 += (uint64_t)orb;
        }
        if (gap < min_len) min_len = gap;
        if (gap > max_len) { max_len = gap; max_u = u0; max_v = v; }
        int b = 0;
        uint64_t tmp = gap;
        while (tmp > 1 && b < 19) { tmp >>= 1; b++; }
        hist_len[b] += (uint64_t)orb;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    uint64_t S16_size = 65535ULL * 65535ULL;

    printf("=== COMPLETE S_16 PATH DECOMPOSITION (ALL 65,535 ENTRY POINTS) ===\n");
    printf("Elapsed: %.3f s\n", sec);
    printf("Total entry points checked: %llu (expected 65535)\n", (unsigned long long)n_entries);
    printf("Total states in S_16:       %llu\n", (unsigned long long)S16_size);
    printf("States on gate-to-gate paths: %llu (%.4f%% of S_16)\n",
           (unsigned long long)total_states_on_paths, 100.0 * (double)total_states_on_paths / (double)S16_size);
    printf("States on closed cycles:      %llu (%.4f%% of S_16)\n",
           (unsigned long long)(S16_size - total_states_on_paths),
           100.0 * (double)(S16_size - total_states_on_paths) / (double)S16_size);
    printf("Mean path length (states): %.2f, mean gate gap: %.2f\n",
           (double)total_states_on_paths / (double)n_entries,
           (double)total_states_on_paths / (double)n_entries + 2.0);
    printf("Min gate gap: %llu, Max gate gap: %llu (u0=0x%04x -> v_exit=0x%04x)\n",
           (unsigned long long)min_len, (unsigned long long)max_len, max_u, max_v);
    printf("Exit gate parity (all 65,535): ODD (doubles to 32) = %llu (%.2f%%), EVEN (stays 16) = %llu (%.2f%%)\n",
           (unsigned long long)n_odd_exit, 100.0 * n_odd_exit / n_entries,
           (unsigned long long)n_even_exit, 100.0 * n_even_exit / n_entries);
    printf("Exit gate parity (least period 16 only, %llu): ODD = %llu (%.2f%%), EVEN = %llu (%.2f%%)\n",
           (unsigned long long)n_entries_p16,
           (unsigned long long)n_odd_p16, 100.0 * n_odd_p16 / n_entries_p16,
           (unsigned long long)n_even_p16, 100.0 * n_even_p16 / n_entries_p16);
    printf("Gap histogram (log2 buckets):\n");
    for (int b = 0; b < 20; b++) {
        if (hist_len[b]) printf("  [2^%2d, 2^%2d): %llu\n", b, b+1, (unsigned long long)hist_len[b]);
    }
    return 0;
}
