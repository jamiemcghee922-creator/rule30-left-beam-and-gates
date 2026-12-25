"""Untrapped flips: do the left beams keep any late difference?
For the untrapped sites of the stated 1,044-site sample (see sample_trapped.py), look at the
damage along left diagonals in the last 200 rows, and find the largest left diagonal that is
damaged at least once in rows T-200..T. Compare with D(T), the left front's diagonal index.
Also record the last row at which each periodic left diagonal d <= 1500 was damaged.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
from multiprocessing import Pool

T = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
here = os.path.dirname(__file__)
S = json.load(open(os.path.join(here, '..', 'data', f'sample_trapped_T{T}.json')))
rows, c = evolve(T)

def run(rec):
    t0, j0 = rec['site']
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    last = {}
    Dm = None
    dens_late = []
    for t in range(t0, T + 1):
        dm = rows[t] ^ fl[t]
        nz = np.nonzero(dm)[0] - c
        L = int(nz[0]); R = int(nz[-1])
        if t >= T - 200:
            # diagonals damaged in late window
            for j in nz:
                dd = int(j) + t
                last[dd] = t
        if t < T:
            r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    DT = L + T
    late_ds = sorted(last)
    # smallest diagonal damaged in the late window
    dmin_late = late_ds[0] if late_ds else None
    # damage density along left diagonals: for diagonals between dmin_late and dmin_late+200, fraction damaged in late window
    return dict(site=(t0, j0), DT=DT, dmin_late=dmin_late, gap=DT - dmin_late if dmin_late is not None else None)

if __name__ == '__main__':
    un = [r for r in S if not r['trapped']]
    with Pool(6) as p:
        R = p.map(run, un, chunksize=8)
    gaps = [r['gap'] for r in R]
    print('untrapped sites in sample:', len(R))
    print('D(T) - smallest left diagonal damaged in rows T-200..T: min', min(gaps), 'max', max(gaps))
    print('sites where a left diagonal more than 0 left of... (gap<0):', sum(g < 0 for g in gaps))
    print('sites with gap == 0 (front diagonal damaged in late window):', sum(g == 0 for g in gaps))
    print('D(T) range:', min(r['DT'] for r in R), max(r['DT'] for r in R))
    def minper(seq, maxp=256):
        for p in range(1, maxp+1):
            if np.array_equal(seq[p:], seq[:-p]): return p
        return None
    run = -1; last = -1
    for dd in range(0, 3800):
        ts = np.arange(T-600, T+1)
        p = minper(rows[ts, c + dd - ts])
        if p is not None:
            last = dd
            if run == dd - 1: run = dd
    print('original pattern: periodic run (period<=256, rows T-600..T) from d=0 up to d =', run, '; largest periodic d =', last)
    print('untrapped sites with D(T) > largest periodic d:', sum(1 for r in R if r['DT'] > last), 'of', len(R))
    json.dump(R, open(os.path.join(here, '..', 'data', f'untrapped_check_T{T}.json'), 'w'))
