"""Build and independently re-verify the finite certificate that original left diagonals
0..DMAX are eventually periodic for ALL later rows. Writes data/original_cert_<DMAX>.pkl and
data/original_certificate.txt.
"""
import sys, os, pickle
sys.path.insert(0, os.path.dirname(__file__))
import numpy as np
from r30common import evolve
import certify as C

DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7600
T = int(sys.argv[2]) if len(sys.argv) > 2 else 30000
DATA = os.path.join(os.path.dirname(__file__), '..', 'data')
rows, c = evolve(T)
P = C.Diag(rows, c)
cert, err = C.certify_original(P, DMAX, T, maxp=1024)
assert err is None, err
pickle.dump(cert, open(os.path.join(DATA, f'original_cert_{DMAX}.pkl'), 'wb'))

out = []
A = out.append
A(f'Original single-seed pattern computed to row {T}. Certificate for left diagonals 0..{DMAX}.')
# Base cases: diagonal 0 (left edge) and diagonal 1.
# Left edge j = -t: x(t+1,-t-1) = x(t,-t-2) XOR (x(t,-t-1) OR x(t,-t)) = 0 XOR (0 OR x(t,-t)), so the left edge
# copies itself and stays 1 from t = 0. Diagonal 1: x(t+1,-t) = x(t,-t-1) XOR (x(t,-t) OR x(t,-t+1)) = 0 XOR (1 OR ...) = 1.
base_ok = all(P.get(t, 0) == 1 for t in range(0, T - 1)) and all(P.get(t, 1) == 1 for t in range(1, T - 1))
A(f'base diagonals 0 and 1 all black on computed rows (proved for all rows by the edge argument): {base_ok}')
A(f'certificate base values: d=0 {cert[0]}, d=1 {cert[1]}')
# Independent re-verification of every induction step
bad = []
for d in range(2, DMAX + 1):
    u, p, w = cert[d]
    if u < cert[d - 1][0] or u < cert[d - 2][0]:
        bad.append((d, 'start before left starts')); continue
    L = int(np.lcm(np.lcm(cert[d - 1][1], cert[d - 2][1]), p))
    if any(C.rule(C.val(cert, d - 2, t), C.val(cert, d - 1, t), w[t % p]) != w[(t + 1) % p] for t in range(u, u + L)):
        bad.append((d, 'rule')); continue
    if P.get(u, d) != w[u % p]:
        bad.append((d, 'base row')); continue
    ts = np.arange(u, T - 2)
    if not np.all(rows[ts, c + d - ts] == np.array(w)[ts % p]):
        bad.append((d, 'computed tail'))
A(f'independent re-verification of all induction steps d = 2..{DMAX}: failures = {len(bad)} {bad[:5]}')
from collections import Counter
A(f'periods of certified diagonals: {dict(sorted(Counter(v[1] for v in cert.values()).items()))}')
white = [d for d in cert if set(cert[d][2]) == {0}]
black = [d for d in cert if set(cert[d][2]) == {1}]
A(f'certified all-white diagonals: {white}')
A(f'certified all-black diagonals: {black}')
A(f'latest certified start row: {max(v[0] for v in cert.values())}')
for w_ in white:
    if w_ >= 2:
        eq = all(C.val(cert, w_ - 2, t) == C.val(cert, w_ - 1, t) for t in range(0, 16))
        A(f'  white diagonal {w_}: certified diagonals {w_-2} and {w_-1} equal (as periodic descriptions): {eq}')
eqs = [w_ for w_ in range(2, DMAX + 1) if all(C.val(cert, w_ - 2, t) == C.val(cert, w_ - 1, t) for t in range(0, 16))]
A(f'diagonals w in 2..{DMAX} whose certified descriptions of w-2 and w-1 are equal: {eqs}')
for k, h in [(3, 1), (8, 2), (29, 4), (400, 8)]:
    A(f'channel {k}: complement equals shift by {h} (certified description): {all(1 - C.val(cert, k, t) == C.val(cert, k, t + h) for t in range(16))}; '
      f'diagonal {k+2}: complement equals shift by {h}: {all(1 - C.val(cert, k + 2, t) == C.val(cert, k + 2, t + h) for t in range(16))}')
txt = '\n'.join(out)
print(txt)
open(os.path.join(DATA, 'original_certificate.txt'), 'w').write(txt + '\n')
