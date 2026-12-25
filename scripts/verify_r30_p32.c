#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Direct single-seed Rule 30 bit-packed evolution to TEND,
 * recording diagonals d in [D0, D1] and checking least period dividing 32.
 */
int main(int argc, char **argv) {
    int D0 = (argc > 1) ? atoi(argv[1]) : 87864;
    int D1 = (argc > 2) ? atoi(argv[2]) : 87872;
    int TEND = (argc > 3) ? atoi(argv[3]) : 123000;
    const char *out = (argc > 4) ? argv[4] : "data/r30_87866.txt";

    long OFFS = TEND + 3;
    long nbits_row = 2L * TEND + 8;
    long NW = nbits_row / 64 + 2;
    uint64_t *cur = calloc(NW, 8), *nxt = calloc(NW, 8);
    cur[OFFS / 64] |= 1ULL << (OFFS % 64);

    int ND = D1 - D0 + 1;
    long TW = (TEND + 1) / 64 + 2;
    uint64_t **db = malloc(ND * sizeof(uint64_t *));
    for (int i = 0; i < ND; i++) db[i] = calloc(TW, 8);

    for (int t = 0; t <= TEND; t++) {
        for (int i = 0; i < ND; i++) {
            int d = D0 + i;
            long pos = (long)d - t + OFFS;
            if ((cur[pos >> 6] >> (pos & 63)) & 1ULL) {
                db[i][t >> 6] |= 1ULL << (t & 63);
            }
        }
        if (t == TEND) break;
        uint64_t prev_hi = 0;
        for (long w = 0; w < NW; w++) {
            uint64_t c = cur[w];
            uint64_t hi = (w + 1 < NW) ? cur[w + 1] : 0;
            uint64_t L = (c << 1) | prev_hi;
            uint64_t R = (c >> 1) | (hi << 63);
            nxt[w] = L ^ (c | R);
            prev_hi = c >> 63;
        }
        uint64_t *tmp = cur; cur = nxt; nxt = tmp;
    }

    FILE *f = fopen(out, "w");
    if (!f) { perror("fopen"); return 1; }
    for (int i = 0; i < ND; i++) {
        int d = D0 + i;
        uint32_t tail32 = 0;
        for (int r = 0; r < 32; r++) {
            int t = TEND - ((TEND - r) % 32);
            int b = (db[i][t >> 6] >> (t & 63)) & 1;
            if (b) tail32 |= (1u << r);
        }
        int last_mis = -1;
        for (int t = 0; t <= TEND; t++) {
            int b = (db[i][t >> 6] >> (t & 63)) & 1;
            int exp = (tail32 >> (t & 31)) & 1;
            if (b != exp) last_mis = t;
        }
        int T_settle = last_mis + 1;
        /* Least period dividing 32 */
        int P = 32;
        int divs[5] = {1, 2, 4, 8, 16};
        for (int k = 0; k < 5; k++) {
            int p = divs[k];
            int ok = 1;
            for (int r = 0; r < 32; r++) {
                if (((tail32 >> r) & 1u) != ((tail32 >> (r % p)) & 1u)) { ok = 0; break; }
            }
            if (ok) { P = p; break; }
        }
        char bits[33];
        for (int r = 0; r < P; r++) bits[r] = ((tail32 >> r) & 1u) ? '1' : '0';
        bits[P] = 0;
        fprintf(f, "d=%d P=%d T=%d tail32=0x%08x (%s) stable_rows=%d\n", d, P, T_settle, tail32, bits, TEND - T_settle + 1);
        printf("d=%d P=%d T=%d tail32=0x%08x (%s) stable_rows=%d\n", d, P, T_settle, tail32, bits, TEND - T_settle + 1);
    }
    fclose(f);
    return 0;
}
