"""Engine check: numpy evolution vs big-integer reference ()."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve, evolve_bits
import numpy as np
T = 300
rows, c = evolve(T)
ref = evolve_bits(T)
ok = True
for t in range(T + 1):
    bits = [(ref[t] >> k) & 1 for k in range(2 * T + 3)]
    if list(rows[t]) != bits:
        ok = False; print('mismatch at row', t)
# diagonal rule check
bad = 0
for t in range(0, T - 1):
    for d in range(2, t + 2):
        a = lambda dd, tt: rows[tt, c + dd - tt]
        if a(d, t + 1) != (a(d - 2, t) ^ (a(d - 1, t) | a(d, t))):
            bad += 1
print('ENGINE OK' if ok and bad == 0 else 'ENGINE FAIL', '| diagonal-rule mismatches:', bad)
