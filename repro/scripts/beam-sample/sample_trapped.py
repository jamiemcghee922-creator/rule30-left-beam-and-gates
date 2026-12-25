"""Bounded SAMPLE of flip sites: classify the left front and, for trapped fronts, measure the
phase shift carried by the left beams to the right of the trapped front.

Sample (stated, not exhaustive): rows t0 = 20, 30, ..., 300; in each row 12 evenly spaced
positions in each of the left, middle and right thirds (same sample as the previous
beams-and-triangles report, 1,044 sites). Evolved to row T (default 4000).

Shift convention: s means flipped(t, j) = original(t + s, j - s) (a shift along the left
diagonals). s is reported modulo 16, in 0..15, measured on row T-100 over columns from
L+3 to j = -0.32*(T-100) (inside the periodic beam region).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
from multiprocessing import Pool
from collections import Counter, defaultdict

T = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
rows, c = evolve(T)
CHAN = (3, 8, 29, 400)

def sites():
    out = []
    for t0 in range(20, 301, 10):
        for lo, hi in [(-1.0, -1/3), (-1/3, 1/3), (1/3, 1.0)]:
            for k in range(12):
                f = lo + (hi - lo) * (k + 0.5) / 12
                out.append((t0, int(round(f * t0))))
    return sorted(set(out))

def run(site):
    t0, j0 = site
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    D = []; Ls = []
    for t in range(t0, T + 1):
        dm = rows[t] ^ fl[t]
        nz = np.nonzero(dm)[0]
        Ls.append(int(nz[0] - c)); D.append(int(nz[0] - c) + t)
        if t < T:
            r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    DT = D[-1]
    res = dict(site=site, D0=t0 + j0, DT=DT, trapped=DT in CHAN)
    if DT in CHAN:
        tt = t0 + next(i for i, v in enumerate(D) if v == DT)
        res['ttrap'] = tt
        t = T - 100
        Lt = Ls[t - t0]
        js = np.arange(Lt + 3, int(-0.32 * t))
        good = [s for s in range(-40, 41) if np.array_equal(fl[t, c + js], rows[t + s, c + js - s])]
        res['shifts'] = good
        res['shift_mod16'] = sorted(set(g % 16 for g in good))
        res['width'] = int(len(js))
        # left of the front must be unchanged: check columns < L at row T
        res['left_unchanged'] = bool(np.array_equal(fl[T, :c + Ls[-1]], rows[T, :c + Ls[-1]]))
        # the trapped front diagonal is damaged at every row after trapping
        k = DT
        ts = np.arange(tt, T + 1)
        res['front_diag_always_damaged'] = bool(np.all((rows[ts, c + k - ts] ^ fl[ts, c + k - ts]) == 1))
    else:
        # untrapped: every left diagonal that is periodic and left of the front at row T should be undamaged late
        res['left_unchanged'] = bool(np.array_equal(fl[T, :c + Ls[-1]], rows[T, :c + Ls[-1]]))
        res['LT_over_T'] = Ls[-1] / T
    # right edge always damaged
    Rt = [int(np.nonzero(rows[t] ^ fl[t])[0][-1] - c) for t in (T,)]
    res['right_edge_ok'] = (Rt[0] == j0 + (T - t0))
    return res

if __name__ == '__main__':
    S = sites()
    with Pool(6) as p:
        R = p.map(run, S, chunksize=8)
    print('sample sites:', len(R), '(stated sample, not exhaustive)')
    tr = [r for r in R if r['trapped']]
    un = [r for r in R if not r['trapped']]
    print('trapped:', len(tr), ' untrapped:', len(un), ' trapped by channel:', dict(Counter(r['DT'] for r in tr)))
    print('left of left front unchanged at row T, all sites:', all(r['left_unchanged'] for r in R))
    print('right edge formula holds at row T, all sites:', all(r['right_edge_ok'] for r in R))
    print('trapped front diagonal damaged at every row from trapping to T:', all(r['front_diag_always_damaged'] for r in tr))
    print('trapped sites with a spatial-diagonal shift match across the beam region:', sum(1 for r in tr if r['shifts']), 'of', len(tr))
    for k in CHAN:
        sub = [r for r in tr if r['DT'] == k]
        if not sub: continue
        print(f'channel {k}: n={len(sub)} shift mod 16 counts:', dict(Counter(tuple(r['shift_mod16']) for r in sub)))
        tab = defaultdict(Counter)
        for r in sub:
            tab[r['ttrap'] % 16][tuple(r['shift_mod16'])] += 1
        print('   by ttrap mod 16:', {m: dict(v) for m, v in sorted(tab.items())})
        tab = defaultdict(Counter)
        for r in sub:
            tab[r['ttrap'] % 32][tuple(r['shift_mod16'])] += 1
        print('   by ttrap mod 32:', {m: dict(v) for m, v in sorted(tab.items())})
        tab = defaultdict(Counter)
        for r in sub:
            tab[(r['ttrap'] - r['site'][0])][tuple(r['shift_mod16'])] += 1
        print('   by delay ttrap - t0:', {m: dict(v) for m, v in sorted(tab.items())})
    json.dump(R, open(os.path.join(os.path.dirname(__file__), '..', 'data', f'sample_trapped_T{T}.json'), 'w'))
