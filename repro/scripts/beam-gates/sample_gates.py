import os
"""Gate analysis for the 326 trapped sites of the previous beam-memory 1,044-site sample
(read from the bundled beam-sample data, not modified), evolved to row 4000.
Same gate definitions as scan_cells.py.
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
HALF = {3: 1, 8: 2, 29: 4, 400: 8}

def seq(arr, d, t1, t2):
    ts = np.arange(t1, t2)
    return arr[ts, c + d - ts]

def shifts_of(f, d, t1, t2):
    ts = np.arange(t1, t2)
    return sorted(set(sg % 16 for sg in range(-32, 33) if np.array_equal(f, rows[ts + sg, c + d - ts - sg])))

def run(rec):
    t0, j0 = rec['site']; k = rec['DT']; tt = rec['ttrap']; s = rec['shift_mod16'][0]
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    for t in range(t0, T):
        r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    ts = np.arange(tt, T + 1)
    out = dict(site=(t0, j0), k=k, tt=tt, s=s, gates=[],
               channel_complement=bool(np.array_equal(seq(fl, k, tt, T + 1), 1 - seq(rows, k, tt, T + 1))))
    for w, q in [(7, 8), (28, 29), (399, 400)]:
        if q <= k:
            continue
        wd = fl[ts, c + w - ts]; wo = rows[ts, c + w - ts]
        idx = np.nonzero(wd | wo)[0]
        last = int(ts[idx[-1]]) if len(idx) else tt - 1
        t1 = last + 1
        inc = set(range(16))
        for d in (q - 3, q - 2):
            inc &= set(shifts_of(seq(fl, d, t1, t1 + 300), d, t1, t1 + 300))
        inc = sorted(inc)
        fq = int(fl[t1, c + q - t1])
        pred = sorted(sg for sg in inc if int(rows[t1 + sg, c + q - t1 - sg]) == fq)
        final = shifts_of(seq(fl, q, 3000, T - 50), q, 3000, T - 50)
        h = HALF[q]
        inc_res = set(v % h for v in inc); out_res = set(v % (2 * h) for v in final)
        bit = 0 if (len(out_res) == 1 and len(inc_res) == 1 and out_res == inc_res) else 1
        rng = np.arange(t1, T + 1)
        out['gates'].append(dict(w=w, q=q, t1=t1, inc=inc, pred=pred, final=final, pred_ok=(pred == final), bit=bit,
                                 white_after=bool(np.all(fl[rng, c + w - rng] == 0)),
                                 pair_equal=bool(np.array_equal(seq(fl, w - 2, t1, T + 1), seq(fl, w - 1, t1, T + 1)))))
    out['s_from_bits'] = (HALF[k] + sum(g['bit'] * HALF[g['q']] for g in out['gates'])) % 16
    return out

if __name__ == '__main__':
    prev = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'beam-sample', 'sample_trapped_T4000.json')))
    tr = [r for r in prev if r['trapped']]
    with Pool(8) as p:
        R = p.map(run, tr, chunksize=4)
    G = [g for r in R for g in r['gates']]
    out = []
    P = out.append
    P(f'Previous 1,044-site sample, trapped sites: {len(R)}, evolved to row {T}.')
    P(f'trapped channel = complement of original from trapping to T: {sum(r["channel_complement"] for r in R)} of {len(R)}')
    P(f'gates: {len(G)}; predicted class at lock row = final class: {sum(g["pred_ok"] for g in G)} of {len(G)}')
    P(f'later white diagonal white in flipped pattern from lock row to T: {sum(g["white_after"] for g in G)} of {len(G)}')
    P(f'flipped diagonals w-2 and w-1 equal from lock row to T: {sum(g["pair_equal"] for g in G)} of {len(G)}')
    P(f'shift = half period of trapped channel + bits x half periods of later channels: {sum(r["s"] == r["s_from_bits"] for r in R)} of {len(R)}')
    for k in (3, 8, 29, 400):
        cnt = Counter((tuple(g['bit'] for g in r['gates']), r['s']) for r in R if r['k'] == k)
        P(f'  channel {k}: ' + ', '.join(f'bits {a} -> s {b}: {v}' for (a, b), v in sorted(cnt.items(), key=str)))
    txt = '\n'.join(out)
    print(txt)
    open(os.path.join(DATA, 'sample_gates_T4000.txt'), 'w').write(txt + '\n')
    json.dump(R, open(os.path.join(DATA, 'sample_gates_T4000.json'), 'w'))
