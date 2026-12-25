"""Local account of the gate bit at later white diagonals ().

Inputs (read only):
  ../../rule30-beam-shift/data/scan_cells_T1500.json     broader scan, 4,992 trapped cells, 2,719 gates
  ../../rule30-beam-shift/data/sample_gates_T4000.json   previous sample, 326 trapped sites, 145 gates
For every gate the flipped pattern is recomputed here from the flip cell, independently of the
stored gate records except for the recorded bit, incoming class and lock row, which are re-checked.

Definitions for a gate w (channel q = w+1) and a trapped flip:
  tb   = last row on which the flipped diagonal w is black
  sg   = smallest shift in the recorded incoming class (the 'keep' representative; all members of an
         incoming class give the same sequences on the diagonals left of q, checked below)
  O_d(t) = original a_d(t + sg)            (incoming-shifted original)
  tau  = last row on which O_w is black (-1 if never)
  u    = flipped a_{w-2}(tb) XOR flipped a_{w-1}(tb)   (1 = the two diagonals left of the gate differ at tb)
  t1   = lock row (recorded)
  late  : tb > tau      early : tb <= tau
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve
import numpy as np
from multiprocessing import Pool
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
PREV = os.path.join(HERE, '..', '..', 'data', 'beam-gates')
T = 4100
rows, c = evolve(T)
END = T - 20

def seq(a, d, t1, t2):
    ts = np.arange(t1, t2)
    return a[ts, c + d - ts]

def work(rec):
    t0, j0 = rec['site']
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    for t in range(t0, T):
        r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    out = []
    prevbits = []
    for g in rec['gates']:
        w, q, t1, bit = g['w'], g['q'], g['t1'], g['bit']
        inc = g['inc']; sg = min(inc) % 16
        O = lambda d, t: int(rows[t + sg, c + d - t - sg])
        F = lambda d, t: int(fl[t, c + d - t])
        fw = seq(fl, w, 0, END); blk = np.nonzero(fw)[0]
        e = dict(site=rec['site'], k=rec['k'], w=w, q=q, t1=t1, bit=bit, inc=inc, sg=sg,
                 t0=t0, j0=j0, d0=t0 + j0, cellval=int(rows[t0, c + j0]), prevbits=list(prevbits))
        prevbits.append(bit)
        e['has_black'] = bool(len(blk))
        tb = int(blk[-1]); e['tb'] = tb
        ow_shift = np.array([O(w, t) for t in range(END)])
        ob = np.nonzero(ow_shift)[0]; tau = int(ob[-1]) if len(ob) else -1
        e['tau'] = tau
        ow = seq(rows, w, 0, END); ob2 = np.nonzero(ow)[0]
        e['olast'] = int(ob2[-1]) if len(ob2) else -1
        # recompute lock row from the definition
        fb = [int(t) for t in blk if t >= rec['tt']]
        lastf = max(fb) if fb else rec['tt'] - 1
        obu = [int(t) for t in ob2 if t >= rec['tt']]
        lastu = max(obu) if obu else rec['tt'] - 1
        e['t1_recomputed'] = 1 + max(lastf, lastu)
        e['tt'] = rec['tt']
        # incoming class members agree on w-1 and w-2 ?
        e['inc_agree_left'] = all(np.array_equal(np.array([O(d, t) for t in range(t1, END)]),
                                                np.array([int(rows[t + (s % 16), c + d - t - (s % 16)]) for t in range(t1, END)]))
                                 for s in inc for d in (w - 2, w - 1))
        # bit from lock-row value against keep representative
        e['bit_lockrow'] = F(q, t1) ^ O(q, t1)
        # local quantities
        e['L2_tb'] = F(w - 2, tb)
        e['u'] = F(w - 2, tb) ^ F(w - 1, tb)
        e['reset_ok'] = F(q, tb + 1) == 1 ^ F(w - 1, tb)
        par = 0
        for t in range(tb, t1): par ^= F(w - 1, t)
        e['parity_ok'] = F(q, t1) == 1 ^ par
        e['early'] = tb <= tau
        e['Ow_tb'] = O(w, tb)
        if not e['early']:
            e['case'] = 'late'
            e['pred'] = e['u'] ^ O(q, tb + 1)
            # driver-difference parity between tb+1 and t1-1 (only relevant if t1 > tb+1)
            P = 0
            for t in range(tb + 1, t1): P ^= F(w - 1, t) ^ O(w - 1, t)
            e['driver_parity_tb1_t1'] = P
            e['delayed_lock'] = t1 > tb + 1
            # shifted gate white on tb..?
            e['Ow_white_from_tb'] = bool(np.all(ow_shift[tb:] == 0))
        else:
            m = tau + 1; e['m'] = m
            e['reset_O'] = O(q, m) == 1 ^ O(w - 1, tau)
            if tb == tau:
                e['case'] = 'early_same'
                e['d1_tau'] = F(w - 1, tau) ^ O(w - 1, tau)
                e['pred'] = e['d1_tau']
            else:
                e['case'] = 'early_before'
                e['d1_tau'] = F(w - 1, tau) ^ O(w - 1, tau)
                e['Fq_tau'] = F(q, tau)
                e['fw_tau'] = F(w, tau)
                e['pred'] = F(q, tau) ^ e['d1_tau'] ^ 1
            P = 0
            for t in range(m, t1): P ^= F(w - 1, t) ^ O(w - 1, t)
            e['driver_parity_m_t1'] = P
            e['dm'] = F(q, m) ^ O(q, m)
        # settling rows of w-1, w-2 (first row from which equal to incoming-shifted original)
        for d, nm in ((w - 1, 'settle_w1'), (w - 2, 'settle_w2')):
            dd = seq(fl, d, 0, END) ^ np.array([O(d, t) for t in range(END)])
            b = np.nonzero(dd)[0]
            e[nm] = int(b[-1]) + 1 if len(b) else 0
        D = []
        for t in range(t0, e['tt'] + 1):
            nz = np.nonzero(rows[t] ^ fl[t])[0]
            D.append(int(nz[0] - c) + t if len(nz) else -1)
        e['Dhist'] = D
        out.append(e)
    return out

def summarise(name, E, P):
    n = len(E)
    P(f'=== {name}: gates {n}')
    cnt = lambda f: sum(1 for e in E if f(e))
    P(f'  flipped gate has a black cell: {cnt(lambda e: e["has_black"])} of {n}')
    P(f'  lock row recomputed from its definition = recorded lock row: {cnt(lambda e: e["t1_recomputed"] == e["t1"])} of {n}')
    P(f'  members of the incoming class agree on diagonals w-2 and w-1 from the lock row on: {cnt(lambda e: e["inc_agree_left"])} of {n}')
    P(f'  bit = flipped channel XOR keep-shifted original channel at lock row: {cnt(lambda e: e["bit_lockrow"] == e["bit"])} of {n}')
    P(f'  flipped diagonal w-2 is black at tb: {cnt(lambda e: e["L2_tb"] == 1)} of {n}')
    P(f'  reset: flipped channel at tb+1 = 1 - flipped (w-1) at tb: {cnt(lambda e: e["reset_ok"])} of {n}')
    P(f'  parity formula: flipped channel at lock row = 1 XOR parity of flipped (w-1) on rows tb..t1-1: {cnt(lambda e: e["parity_ok"])} of {n}')
    P(f'  local prediction = recorded bit: {cnt(lambda e: e["pred"] == e["bit"])} of {n}')
    for w in (7, 28, 399):
        sub = [e for e in E if e['w'] == w]
        if not sub: continue
        P(f'  -- gate {w}: {len(sub)} gates, bit counts {dict(sorted(Counter(e["bit"] for e in sub).items()))}, tau by incoming class: '
          + str(dict(sorted(Counter((tuple(e["inc"]), e["tau"]) for e in sub).items(), key=str))))
        for case in ('late', 'early_same', 'early_before'):
            ss = [e for e in sub if e['case'] == case]
            if not ss: continue
            P(f'     {case}: {len(ss)}, prediction correct {sum(e["pred"] == e["bit"] for e in ss)}, '
              f'u counts {dict(sorted(Counter(e["u"] for e in ss).items()))}, bit counts {dict(sorted(Counter(e["bit"] for e in ss).items()))}')
            if case == 'late':
                P(f'        lock row = tb+1: {sum(not e["delayed_lock"] for e in ss)}; delayed lock: {sum(e["delayed_lock"] for e in ss)}'
                  f' (driver parity zero in {sum(e["driver_parity_tb1_t1"] == 0 for e in ss if e["delayed_lock"])} of them)')
                P(f'        shifted gate white from tb on: {sum(e["Ow_white_from_tb"] for e in ss)} of {len(ss)}')
            if case == 'early_same':
                P(f'        d1(tau) counts {dict(sorted(Counter(e["d1_tau"] for e in ss).items()))}; bit counts {dict(sorted(Counter(e["bit"] for e in ss).items()))}')
            if case == 'early_before':
                P(f'        d1(tau) counts {dict(sorted(Counter(e["d1_tau"] for e in ss).items()))}; flipped gate white at tau: {sum(e["fw_tau"] == 0 for e in ss)} of {len(ss)}')
            if case != 'late':
                P(f'        driver parity from tau+1 to t1-1 is zero: {sum(e["driver_parity_m_t1"] == 0 for e in ss)} of {len(ss)}; '
                  f'w-1 settled (incoming) by tau+1: {sum(e["settle_w1"] <= e["m"] for e in ss)} of {len(ss)}; '
                  f'w-1 settled by tau: {sum(e["settle_w1"] <= e["tau"] for e in ss)} of {len(ss)}')
                P(f'        tb range {min(e["tb"] for e in ss)}..{max(e["tb"] for e in ss)}')

if __name__ == '__main__':
    R = json.load(open(os.path.join(PREV, 'scan_cells_T1500.json')))
    S = json.load(open(os.path.join(PREV, 'sample_gates_T4000.json')))
    with Pool(8) as p:
        A = [e for L in p.map(work, R, chunksize=16) for e in L]
        B = [e for L in p.map(work, S, chunksize=4) for e in L]
    json.dump(A, open(os.path.join(DATA, 'gate_local_scan.json'), 'w'))
    json.dump(B, open(os.path.join(DATA, 'gate_local_sample.json'), 'w'))
    out = []
    P = out.append
    P('Local account of the gate bit. .')
    P('Local prediction: late (tb > tau): bit = u XOR O_q(tb+1);')
    P('  early, tb = tau: bit = d1(tau) = flipped (w-1) XOR O_(w-1) at tau;')
    P('  early, tb < tau: bit = flipped channel at tau XOR d1(tau) XOR 1.')
    summarise('broader scan (evolved to row 1500 in the source data)', A, P)
    summarise('previous sample (evolved to row 4000 in the source data)', B, P)
    txt = '\n'.join(out)
    open(os.path.join(DATA, 'gate_local.txt'), 'w').write(txt + '\n')
    print(txt)
