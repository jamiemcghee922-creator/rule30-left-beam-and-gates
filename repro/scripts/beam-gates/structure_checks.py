import os
"""Structural facts about the single-seed Rule 30 pattern used by the shift argument,
checked on finite windows (rows up to T-100), plus checks on the previous 1,044-site sample
(read from the beam-memory data file, not modified) and a settling measurement.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
from multiprocessing import Pool
from collections import Counter

T = 4000
HERE = os.path.dirname(__file__); DATA = os.path.join(HERE, '..', 'data')
rows, c = evolve(T)
CHAN = (3, 8, 29, 400)
HALF = {3: 1, 8: 2, 29: 4, 400: 8}
WHITE = (2, 7, 28, 399)

def seq(arr, d, t1, t2):
    ts = np.arange(t1, t2)
    return arr[ts, c + d - ts]

def period(s, mp=64):
    for p in range(1, mp + 1):
        if np.array_equal(s[p:], s[:-p]):
            return p
    return None

out = []
P = out.append
A, B = 2400, T - 100
P(f'Structure of the single-seed pattern, window rows {A}..{B}.')
# periodic run of left diagonals
per = {}
run = -1
for d in range(0, 3000):
    p = period(seq(rows, d, A, B), 256)
    per[d] = p
    if p is None:
        break
    run = d
P(f'left diagonals periodic (period <= 256) on the window: d = 0..{run}')
whites = [d for d in range(0, run + 1) if seq(rows, d, A, B).sum() == 0]
P(f'all-white left diagonals inside that run: {whites}')
eq = [w for w in range(2, run + 1) if np.array_equal(seq(rows, w - 2, A, B), seq(rows, w - 1, A, B))]
P(f'diagonals w in 2..{run} with diagonal w-2 equal to diagonal w-1 on the window: {eq}')
for w in WHITE:
    e = seq(rows, w - 2, 0, B) == seq(rows, w - 1, 0, B)
    bad = np.nonzero(~e)[0]
    wb = np.nonzero(seq(rows, w, 0, B) == 1)[0]
    P(f'  white diagonal {w}: last row where diag {w-2} != diag {w-1}: {int(bad[-1]) if len(bad) else None}; last black cell on diag {w}: {int(wb[-1]) if len(wb) else None}')
for k in CHAN:
    s = seq(rows, k, A, B)
    p = per[k]
    P(f'channel {k}: period {p}; complement equals shift by {HALF[k]}: {bool(np.array_equal(1 - s, seq(rows, k, A + HALF[k], B + HALF[k])))}; diagonal {k+1} all black: {bool(seq(rows, k+1, A, B).min() == 1)}; diag {k+2} complement = shift {HALF[k]}: {bool(np.array_equal(1 - seq(rows, k+2, A, B), seq(rows, k+2, A + HALF[k], B + HALF[k])))}')
# every non-white diagonal in the run has black cells (needed for rightward determination)
noblack = [d for d in range(0, run + 1) if seq(rows, d, A, B).max() == 0]
P(f'diagonals in the run with no black cell: {noblack}')
# shifted copies: for each shift s, the shifted pattern is periodic with the same periods; record which diagonals
# are unchanged by shift s (s multiple of their period) -- informational.

# ---------- previous 1,044-site sample ----------
prev_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'beam-sample', 'sample_trapped_T4000.json')
prev = json.load(open(prev_path))
tr = [r for r in prev if r['trapped']]
P('')
P(f'Previous beam-memory sample (read only): {len(prev)} sites, trapped {len(tr)}, by channel {dict(sorted(Counter(r["DT"] for r in tr).items()))}')
for k in CHAN:
    P(f'  channel {k}: shifts {dict(sorted(Counter(r["shift_mod16"][0] for r in tr if r["DT"] == k).items()))}')

def rerun(rec):
    t0, j0 = rec['site']; k = rec['DT']; tt = rec['ttrap']
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    for t in range(t0, T):
        r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    t = T - 100
    L = int(np.nonzero(rows[t] ^ fl[t])[0][0] - c)
    js = np.arange(L + 3, int(-0.32 * t))
    good = sorted(set(s % 16 for s in range(-40, 41) if np.array_equal(fl[t, c + js], rows[t + s, c + js - s])))
    res = dict(site=(t0, j0), k=k, tt=tt, s=good, prev=rec['shift_mod16'])
    # settling: for each diagonal d from k to 1500, last row where flipped != shifted original (s)
    s = good[0] if good else None
    settle = []
    if s is not None:
        for d in range(k, 1501):
            a = max(tt - 5, 0)
            f = seq(fl, d, a, T - 20)
            ts = np.arange(a, T - 20)
            z = rows[ts + s, c + d - ts - s]
            diff = np.nonzero(f != z)[0]
            settle.append(int(a + diff[-1]) if len(diff) else None)
    res['settle'] = settle
    # gates as in scan_cells
    gates = []
    ts_all = np.arange(tt, T + 1)
    for w, q in [(7, 8), (28, 29), (399, 400)]:
        if q <= k:
            continue
        wd = fl[ts_all, c + w - ts_all]; wo = rows[ts_all, c + w - ts_all]
        idx = np.nonzero(wd | wo)[0]
        last = int(ts_all[idx[-1]]) if len(idx) else tt - 1
        gates.append(dict(w=w, q=q, lock_delay=last - tt))
    res['gates'] = gates
    # damage on later white diagonals: finite?
    return res

if __name__ == '__main__':
    with Pool(8) as p:
        RR = p.map(rerun, tr, chunksize=4)
    P(f'recomputed shifts for the {len(RR)} trapped sample sites agree with the previous file: {sum(r["s"] == r["prev"] for r in RR)} of {len(RR)}')
    # settling front: is the last disagreement moving rightward with diagonal index?
    mono = 0
    speeds = []
    for r in RR:
        st = r['settle']
        ds = [(i, v) for i, v in enumerate(st) if v is not None]
        # settling row at d=k+20 and d=1400
        k = r['k']
        if len(st) > 1400 - k:
            t_a = st[20]; t_b = st[1400 - k]
            if t_a is not None and t_b is not None and t_b > t_a:
                speeds.append((1400 - k - 20) / (t_b - t_a))
    P(f'settling: diagonals that matched the shifted copy on every tested row (e.g. all-black diagonals): counted as settled; ')
    P(f'settling speed in diagonal index per row between d = k+20 and d = 1400: min {min(speeds):.3f}, max {max(speeds):.3f}, median {sorted(speeds)[len(speeds)//2]:.3f} over {len(speeds)} sites')
    # check that after a diagonal has settled, it stays settled: by definition of "last disagreement" yes.
    txt = '\n'.join(out)
    print(txt)
    open(os.path.join(DATA, 'structure_checks.txt'), 'w').write(txt + '\n')
    json.dump([{kk: v for kk, v in r.items() if kk != 'settle'} | {'settle_sample': {str(r['k'] + i): v for i, v in enumerate(r['settle']) if (r['k'] + i) % 50 == 0}} for r in RR],
              open(os.path.join(DATA, 'sample_recheck.json'), 'w'))
