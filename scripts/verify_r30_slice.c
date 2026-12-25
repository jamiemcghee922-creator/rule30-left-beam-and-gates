#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Direct single-seed Rule 30 bit-packed evolution to TEND,
 * recording only diagonals d in [D0, D1] for all t = 0..TEND.
 */
int main(int argc, char **argv) {
    int D0 = (argc > 1) ? atoi(argv[1]) : 53200;
    int D1 = (argc > 2) ? atoi(argv[2]) : 53220;
    int TEND = (argc > 3) ? atoi(argv[3]) : 75000;
    const char *out = (argc > 4) ? argv[4] : "data/r30_53207.txt";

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
        /* Single pass with carried boundary bits */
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
        /* Read tail from t = TEND - 1600..TEND, check period 16 and find last mismatch T(d) */
        uint32_t tail16 = 0;
        for (int r = 0; r < 16; r++) {
            int t = TEND - ((TEND - r) % 16);
            int b = (db[i][t >> 6] >> (t & 63)) & 1;
            if (b) tail16 |= (1u << r);
        }
        int last_mis = -1;
        for (int t = 0; t <= TEND; t++) {
            int b = (db[i][t >> 6] >> (t & 63)) & 1;
            int exp = (tail16 >> (t & 15)) & 1;
            if (b != exp) last_mis = t;
        }
        int T_settle = last_mis + 1;
        char bits[17];
        for (int r = 0; r < 16; r++) bits[r] = ((tail16 >> r) & 1) ? '1' : '0';
        bits[16] = 0;
        fprintf(f, "d=%d T=%d tail16=0x%04x (%s) stable_rows=%d\n", d, T_settle, tail16, bits, TEND - T_settle + 1);
        printf("d=%d T=%d tail16=0x%04x (%s) stable_rows=%d\n", d, T_settle, tail16, bits, TEND - T_settle + 1);
    }
    fclose(f);
    return 0;
}
