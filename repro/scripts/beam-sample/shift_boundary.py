"""Right-hand end of the phase-shifted region for trapped flips, in diagonal coordinates.
d_shift(t) = largest left diagonal d such that flipped = original shifted by s along every left
diagonal from the trapped channel up to d, tested on rows [t-150, t] where the diagonal lies
inside the damage wedge. Compared with the periodic left diagonals of the flipped pattern.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
T = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
rows, c = evolve(T)
def flipped(t0, j0):
    fl = rows.copy(); fl[t0, c+j0] ^= 1
    for t in range(t0, T):
        r = fl[t]; fl[t+1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    return fl
def minper(seq, maxp=64):
    for p in range(1, maxp+1):
        if np.array_equal(seq[p:], seq[:-p]): return p
    return None
out = {}
for (t0, j0) in [(200, -120), (250, -230), (150, -130), (80, -72), (90, -82), (30, -27), (100, -97)]:
    fl = flipped(t0, j0); d = rows ^ fl
    res = []
    for t in range(2000, T+1, 1000):
        tt = min(t, T-20)
        nz = np.nonzero(d[tt])[0]; L = int(nz[0]-c); R = int(nz[-1]-c); k = int(np.nonzero(d[T])[0][0]-c) + T
        # determine s on the beam region
        js = np.arange(L+3, int(-0.32*tt))
        ss = [s for s in range(-16, 16) if np.array_equal(fl[tt, c+js], rows[tt+s, c+js-s])]
        if not ss:
            res.append(dict(t=tt, s=None)); continue
        s = min(ss, key=abs)
        # for each diagonal, check rows in [tt-150, tt]
        ts = np.arange(tt-150, tt+1)
        dmax = None
        dd = k
        while True:
            jj = dd - ts
            if np.all(jj > R): break
            ok = np.array_equal(fl[ts, c + jj], rows[ts + s, c + jj - s])
            if not ok: break
            dmax = dd
            dd += 1
            if dd > k + 3*T: break
        # flipped periodic run
        run = -1
        for q in range(0, int(0.95*T)):
            tq = np.arange(tt-600, tt+1)
            if minper(fl[tq, c + q - tq]) is None: break
            run = q
        runo = -1
        for q in range(0, int(0.95*T)):
            tq = np.arange(tt-600, tt+1)
            if minper(rows[tq, c + q - tq]) is None: break
            runo = q
        run150 = -1
        for q in range(0, int(0.95*T)):
            tq = np.arange(tt-150, tt+1)
            if minper(fl[tq, c + q - tq]) is None: break
            run150 = q
        dmax600 = None
        ts600 = np.arange(tt-600, tt+1)
        dd = k
        while dd < int(0.95*T):
            jj = dd - ts600
            if not np.array_equal(fl[ts600, c + jj], rows[ts600 + s, c + jj - s]):
                break
            dmax600 = dd
            dd += 1
        res.append(dict(t=tt, s=s, shifts=ss, d_shift_600=dmax600, d_shift=dmax, d_shift_over_t=round(dmax/tt, 4), j_over_t=round((dmax-tt)/tt, 4),
                        flipped_periodic_run=run, flipped_periodic_run_150=run150, original_periodic_run=runo))
    out[str((t0, j0))] = res
    print('flip', (t0, j0), res)
json.dump(out, open(os.path.join(os.path.dirname(__file__), '..', 'data', f'shift_boundary_T{T}.json'), 'w'), indent=1)
