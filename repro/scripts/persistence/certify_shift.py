import os
"""Certificates that, for trapped flips, the shifted-copy agreement on each fixed left
diagonal persists for ALL later rows, given the certified original diagonals.

Method. Original diagonals are certified (certify.py): each follows a periodic description
from a certified row onward, for all later rows.
For the flipped pattern y:
 (L) Diagonals d < k: y equals the original from trapping onward, for all later rows
     (previous Theorem A; checked on computed rows and used as a proved input).
 (W) The white diagonal k-1 is certified white in the original, hence in y.
 (C) Channel k: from trapping on, y on k follows a_k(t+1) = a_{k-2}(t) XOR a_k(t) with the
     original driver. The complement of the certified original channel satisfies the same
     recurrence. If y on k equals that complement at the trapping row, then y on k equals the
     complement for all later rows (induction). If the certified complement equals the
     original shifted by h, y on k is the shifted original for all later rows.
 (R) Other diagonals d > k: candidate b_d(t) = original a_d(t + s). If y agrees with the
     shifted originals on d-2 and d-1 (certified, for all rows from some row on), then the
     candidate satisfies the rule with y's left inputs. If y on d equals the candidate at one
     row after that, it does so for all later rows.
 White diagonals and constant diagonals are handled by the same check; a diagonal that is
 all black or all white matches every shift.
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
import numpy as np
from multiprocessing import Pool
from r30common import evolve
import certify as C

T = int(os.environ.get('CERT_T', 20000))
DMAX = int(os.environ.get('CERT_DMAX', 7600))
rows, c = evolve(T)
P = C.Diag(rows, c)
import pickle
_pk = os.path.join(os.path.dirname(__file__), '..', 'data', 'original_cert_7600.pkl')
if os.path.exists(_pk) and DMAX + 20 <= 7600:
    CERT = pickle.load(open(_pk, 'rb')); ERR = None
else:
    CERT, ERR = C.certify_original(P, DMAX + 20, T)
assert ERR is None, ERR

def cert_val(d, t):
    return C.val(CERT, d, t)

def cert_start(d):
    return CERT[d][0]

def flipped_pattern(t0, j0):
    fl = rows.copy(); fl[t0, c + j0] ^= 1
    for t in range(t0, T):
        r = fl[t]; fl[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    return fl

def run(args):
    (t0, j0), k, tt, s = args
    fl = flipped_pattern(t0, j0)
    F = C.Diag(fl, c)
    res = dict(site=(t0, j0), k=k, tt=tt, s=s, ok=True, fail=None)
    # (L) left of channel unchanged from trapping on computed rows; Theorem A makes it permanent
    for d in range(0, k):
        if any(F.get(t, d) != P.get(t, d) for t in range(tt, T - 2)):
            res.update(ok=False, fail=f'left diagonal {d} changed'); return res
    # (W) white diagonal left of channel certified white from cert_start
    u, p, w = CERT[k - 1]
    if not (p == 1 and w == [0]):
        res.update(ok=False, fail='k-1 not certified white'); return res
    # (C) channel complement
    h = s  # final shift; channel itself is shift by half period: check complement = shift h_k
    # find h_k: half period
    pk = CERT[k][1]; hk = pk // 2
    comp_is_shift = all(1 - cert_val(k, t) == cert_val(k, t + hk) for t in range(0, pk))
    res['channel_complement_is_half_shift'] = comp_is_shift
    t_start = max(tt, cert_start(k), cert_start(k - 2), u)
    if F.get(t_start, k) != 1 - cert_val(k, t_start):
        # maybe complement begins later; search
        found = None
        for t in range(t_start, t_start + 50):
            if F.get(t, k) == 1 - cert_val(k, t):
                found = t; break
        if found is None:
            res.update(ok=False, fail='channel not complement'); return res
        t_start = found
    # verify complement on computed rows
    if any(F.get(t, k) != 1 - cert_val(k, t) for t in range(t_start, T - 2)):
        res.update(ok=False, fail='channel complement fails on computed rows'); return res
    # channel shift: complement equals shift by hk, and s must be congruent to hk mod pk
    res['channel_cert_row'] = t_start
    if (s - hk) % pk != 0:
        res.update(ok=False, fail='s not congruent to half period on channel'); return res
    # certified-from row for each diagonal: y_d(t) = a_d(t+s) for all t >= from
    cert_from = {k: t_start}
    # left diagonals: for the induction, d-2 or d-1 may be < k. Those equal the original, which
    # equals its shift only if the shift is a multiple of the period. Handle by checking directly.
    fails = []
    certified = 0
    last_fail_rows = {}
    for d in range(k + 1, DMAX + 1):
        # needed: diagonals d-1 and d-2 agree with shifted original (or are certified) from some row
        need = []
        good = True
        for e in (d - 1, d - 2):
            if e < k:
                # original, equals shift s iff shift is period multiple; check certified description
                pe = CERT[e][1]
                if any(cert_val(e, t) != cert_val(e, t + s) for t in range(pe)):
                    good = False
                need.append(max(cert_start(e), tt))
            elif e == k:
                need.append(cert_from[k])
            else:
                if e not in cert_from:
                    good = False
                else:
                    need.append(cert_from[e])
        if not good:
            fails.append(d); continue
        u0 = max(need + [cert_start(d), cert_start(d) - s, tt])
        # find first row t1 >= u0 from which computed y equals shifted original through T
        # candidate at row t: original at t+s
        t1 = None
        # scan from the end: last row where unequal
        ts = np.arange(u0, T - 2 - max(s, 0))
        fy = fl[ts, c + d - ts]
        zz = rows[ts + s, c + d - ts - s]
        diff = np.nonzero(fy != zz)[0]
        t1 = int(ts[diff[-1]] + 1) if len(diff) else int(u0)
        # certificate: from t1 on, y_d = shifted. Base row t1 equality holds by construction on computed rows,
        # and the rule preserves it. Need t1 within computed range and left diagonals certified from <= t1.
        if t1 >= T - 2 - max(s, 0) - 1:
            fails.append(d); continue
        cert_from[d] = t1
        certified += 1
    res['certified_diagonals'] = certified
    res['not_certified'] = fails[:20]
    res['n_not_certified'] = len(fails)
    res['cert_from_max'] = max(cert_from.values())
    res['cert_from_at'] = {str(d): cert_from.get(d) for d in [k, k + 1, k + 2, 100, 400, 401, 1000, 2000, 3000] if d >= k}
    if fails:
        res['ok'] = False
    return res

if __name__ == '__main__':
    prev = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'beam-sample', 'sample_trapped_T4000.json')))
    tr = [r for r in prev if r['trapped']]
    args = [(tuple(r['site']), r['DT'], r['ttrap'], r['shift_mod16'][0]) for r in tr]
    with Pool(8) as p:
        R = p.map(run, args, chunksize=2)
    from collections import Counter
    out = []
    Pp = out.append
    Pp(f'Original diagonals 0..{DMAX+20} certified eventually periodic for all later rows (finite certificate).')
    Pp(f'Trapped sites from previous 1,044-site sample: {len(R)}')
    Pp(f'fully certified (every diagonal k..{DMAX} certified to agree with shift s for all later rows): {sum(r["ok"] for r in R)}')
    Pp(f'failures: {[(r["site"], r["fail"], r.get("n_not_certified"), r.get("not_certified")) for r in R if not r["ok"]][:20]}')
    for k in (3, 8, 29, 400):
        sub = [r for r in R if r['k'] == k]
        Pp(f'  channel {k}: n={len(sub)} certified {sum(r["ok"] for r in sub)}; max over sites of latest certified-from row: {max(r["cert_from_max"] for r in sub)}')
    txt = '\n'.join(out)
    print(txt)
    json.dump(R, open(os.path.join(os.path.dirname(__file__), '..', 'data', 'certify_shift_sample_D' + str(DMAX) + '.json'), 'w'))
    open(os.path.join(os.path.dirname(__file__), '..', 'data', 'certify_shift_sample_D' + str(DMAX) + '.txt'), 'w').write(txt + '\n')
