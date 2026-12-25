"""Bounded scan of flip cells: every cell with 10 <= t0 <= 120 and -t0 <= j0 <= t0
(14,541 cells), each evolved to row T (default 1500). Classifies the left front and, for
trapped fronts, measures the shift s (flipped(t, j) = original(t + s, j - s)) on row T-100,
columns L+3 .. -0.32*(T-100), as in the previous beam-memory report. Then, for every trapped
cell whose front is trapped left of channel 400, finds each later "gate" (all-white diagonal
w in {7, 28, 399} with channel q = w+1 to its right) and the phase bit chosen there.

Gate definitions
- lock row t1 = 1 + max(last black cell of flipped diagonal w at rows >= ttrap,
                       last black cell of original diagonal w at rows >= ttrap).
  From row t1-1 on, diagonal w is white in both patterns (within the computed rows).
- incoming class: shifts mod 16 that match the flipped diagonals q-3 and q-2 on rows t1..t1+200.
- predicted outgoing class: those incoming shifts sg for which original channel q at row t1+sg
  equals the flipped channel q at row t1.
- bit = 0 if the final class of channel q (rows 1200..T-50) lies inside the incoming class
  (phase continued), 1 otherwise (phase flipped, which adds half the period of channel q).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
from multiprocessing import Pool
from collections import Counter, defaultdict

T = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
HERE = os.path.dirname(__file__)
DATA = os.path.join(HERE, '..', 'data')
rows, c = evolve(T)
CHAN = (3, 8, 29, 400)
HALF = {3: 1, 8: 2, 29: 4, 400: 8}
GATES = [(7, 8), (28, 29), (399, 400)]

def seq(arr, d, t1, t2):
    ts = np.arange(t1, t2)
    return arr[ts, c + d - ts]

def shifts_of(f, d, t1, t2):
    ts = np.arange(t1, t2)
    return sorted(set(sg % 16 for sg in range(-32, 33) if np.array_equal(f, rows[ts + sg, c + d - ts - sg])))

def run(site):
    t0, j0 = site
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    D = []
    for t in range(t0, T + 1):
        nz = np.nonzero(rows[t] ^ fl[t])[0]
        D.append(int(nz[0] - c) + t)
        if t < T:
            r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    DT = D[-1]
    if DT not in CHAN:
        return None
    tt = t0 + next(i for i, v in enumerate(D) if v == DT)
    t = T - 100
    L = int(np.nonzero(rows[t] ^ fl[t])[0][0] - c)
    js = np.arange(L + 3, int(-0.32 * t))
    good = [s for s in range(-40, 41) if np.array_equal(fl[t, c + js], rows[t + s, c + js - s])]
    rec = dict(site=site, k=DT, tt=tt, shifts=sorted(set(g % 16 for g in good)), gates=[])
    k = DT
    ts = np.arange(tt, T + 1)
    rec['left_white_ok'] = bool(np.all(fl[ts, c + k - 1 - ts] == 0))
    rec['left_unchanged_ok'] = bool(all(np.array_equal(seq(fl, d, tt, T + 1), seq(rows, d, tt, T + 1)) for d in range(0, k)))
    rec['channel_complement'] = bool(np.array_equal(seq(fl, k, tt, T + 1), 1 - seq(rows, k, tt, T + 1)))
    rec['channel_damaged_every_row'] = bool(np.all(seq(fl, k, tt, T + 1) != seq(rows, k, tt, T + 1)))
    # Theorem E checks: flipped k+1 black from some row soon after trapping; flipped k+2 = complement
    k1 = seq(fl, k + 1, tt, T + 1)
    nz = np.nonzero(k1 == 0)[0]
    rec['k1_black_from_rel'] = int(nz[-1] + 1) if len(nz) else 0
    t2 = tt + rec['k1_black_from_rel']
    k2bad = np.nonzero(seq(fl, k + 2, tt, T + 1) != 1 - seq(rows, k + 2, tt, T + 1))[0]
    rec['k2_complement_last_fail_rel'] = int(k2bad[-1]) if len(k2bad) else -1
    for w, q in GATES:
        if q <= k:
            continue
        wd = fl[ts, c + w - ts]; wo = rows[ts, c + w - ts]
        idx = np.nonzero(wd | wo)[0]
        last = int(ts[idx[-1]]) if len(idx) else tt - 1
        t1 = last + 1
        inc = set(range(16))
        for d in (q - 3, q - 2):
            inc &= set(shifts_of(seq(fl, d, t1, t1 + 200), d, t1, t1 + 200))
        inc = sorted(inc)
        fq = int(fl[t1, c + q - t1])
        pred = sorted(sg for sg in inc if int(rows[t1 + sg, c + q - t1 - sg]) == fq)
        final = shifts_of(seq(fl, q, 1200, T - 50), q, 1200, T - 50)
        # left pair equal after lock? (used by the white-return argument)
        pair_equal = bool(np.array_equal(seq(fl, w - 2, t1, T + 1), seq(fl, w - 1, t1, T + 1)))
        white_after = bool(np.all(fl[np.arange(t1, T + 1), c + w - np.arange(t1, T + 1)] == 0))
        h = HALF[q]
        inc_res = set(v % h for v in inc); out_res = set(v % (2 * h) for v in final)
        bit = 0 if (len(out_res) == 1 and len(inc_res) == 1 and out_res == inc_res) else 1
        rec['gates'].append(dict(w=w, q=q, t1=t1, lock_delay=last - tt, inc=inc, fq=fq, pred=pred, final=final,
                                 pred_ok=(pred == final), bit=bit, pair_equal_after_lock=pair_equal,
                                 white_after_lock=white_after, flipped_blacks_on_w=int(wd.sum())))
    if rec['shifts']:
        s = rec['shifts'][0]
        rec['s'] = s
        rec['s_from_bits'] = (HALF[k] + sum(g['bit'] * HALF[g['q']] for g in rec['gates'])) % 16
    return rec

if __name__ == '__main__':
    sites = [(t0, j0) for t0 in range(10, 121) for j0 in range(-t0, t0 + 1)]
    with Pool(8) as p:
        R = [r for r in p.map(run, sites, chunksize=32) if r]
    out = []
    P = out.append
    P(f'Bounded scan: every cell with 10 <= t0 <= 120, -t0 <= j0 <= t0: {len(sites)} cells, evolved to row {T}.')
    P(f'trapped cells: {len(R)}  by channel: {dict(sorted(Counter(r["k"] for r in R).items()))}')
    P(f'trapped cells with a shift match across the beam region: {sum(1 for r in R if r["shifts"])} of {len(R)}')
    for k in CHAN:
        sub = [r for r in R if r['k'] == k]
        P(f'  channel {k}: n={len(sub)} shift mod 16 counts: {dict(sorted(Counter(r["s"] for r in sub if "s" in r).items()))}')
    P(f'white diagonal left of trapped channel white in flipped pattern from trapping to T: {sum(r["left_white_ok"] for r in R)} of {len(R)}')
    P(f'all diagonals left of trapped channel unchanged from trapping to T: {sum(r["left_unchanged_ok"] for r in R)} of {len(R)}')
    P(f'trapped channel equals complement of original from trapping to T: {sum(r["channel_complement"] for r in R)} of {len(R)}')
    P(f'trapped channel damaged on every row from trapping to T: {sum(r["channel_damaged_every_row"] for r in R)} of {len(R)}')
    P(f'flipped diagonal k+1 black from trapping + n rows, max n: {max(r["k1_black_from_rel"] for r in R)}')
    P(f'flipped diagonal k+2 equals complement of original from trapping + n rows onward, max n: {max(r["k2_complement_last_fail_rel"] for r in R) + 1}')
    G = [g for r in R for g in r['gates']]
    P(f'gates (later all-white diagonals right of the trapped channel): {len(G)}')
    P(f'  predicted outgoing class from channel value at lock row = final class: {sum(g["pred_ok"] for g in G)} of {len(G)}')
    P(f'  flipped diagonals w-2 and w-1 equal from lock row to T: {sum(g["pair_equal_after_lock"] for g in G)} of {len(G)}')
    P(f'  diagonal w white in flipped pattern from lock row to T: {sum(g["white_after_lock"] for g in G)} of {len(G)}')
    for w, q in GATES:
        gg = [g for g in G if g['q'] == q]
        if gg:
            P(f'  gate w={w} -> channel {q}: n={len(gg)}, lock delay (last black row - ttrap) min {min(g["lock_delay"] for g in gg)} max {max(g["lock_delay"] for g in gg)}, bit counts {dict(sorted(Counter(g["bit"] for g in gg).items()))}')
    sub = [r for r in R if 's' in r]
    P(f'shift equals half-period of trapped channel plus half-periods of later channels whose bit = 1: {sum(r["s"] == r["s_from_bits"] for r in sub)} of {len(sub)}')
    for k in (3, 8, 29):
        cnt = Counter()
        for r in R:
            if r['k'] == k and 's' in r:
                cnt[(tuple(g['bit'] for g in r['gates']), r['s'])] += 1
        P(f'  channel {k}: (bits at later gates, shift mod 16): count')
        for kk, v in sorted(cnt.items()):
            P(f'     {kk}: {v}')
    # previous report's 1,044-site sample as a subset of this scan
    def sample():
        S = []
        for t0 in range(20, 301, 10):
            for lo, hi in [(-1.0, -1/3), (-1/3, 1/3), (1/3, 1.0)]:
                for kk in range(12):
                    f = lo + (hi - lo) * (kk + 0.5) / 12
                    S.append((t0, int(round(f * t0))))
        return sorted(set(S))
    S = set(sample())
    inS = [r for r in R if tuple(r['site']) in S]
    P(f'previous 1,044-site sample: {len(S)} sites; those inside this scan (t0 <= 120): {sum(1 for s in S if s[0] <= 120)}; trapped among them: {len(inS)}')
    for k in CHAN:
        ss = [r for r in inS if r['k'] == k]
        P(f'  channel {k}: n={len(ss)} shifts {dict(sorted(Counter(r["s"] for r in ss if "s" in r).items()))}')
    txt = '\n'.join(out)
    print(txt)
    open(os.path.join(DATA, f'scan_cells_T{T}.txt'), 'w').write(txt + '\n')
    json.dump(R, open(os.path.join(DATA, f'scan_cells_T{T}.json'), 'w'))
