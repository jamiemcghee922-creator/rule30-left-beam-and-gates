"""Verify the numpy evolution against the big-integer implementation and known rows."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from r30common import evolve, evolve_bits
T = 600
rows, c = evolve(T)
bits = evolve_bits(T)
ok = True
for t in range(T + 1):
    a = 0
    for k, v in enumerate(rows[t]):
        if v: a |= 1 << k
    if a != bits[t]: ok = False; print('mismatch at', t)
# known centre column sequence (OEIS A051023): 1,1,0,1,1,1,0,0,1,1,0,0,0,1,0,...
centre = ''.join(str(int(rows[t, c])) for t in range(15))
print('centre column first 15:', centre, 'expected 110111001100010', centre == '110111001100010')
# left edge column j=-t and right edge j=t are 1; outside light cone 0
edges = all(rows[t, c - t] == 1 and rows[t, c + t] == 1 for t in range(T + 1))
outside = all(rows[t, c + j] == 0 for t in range(T + 1) for j in (t + 1, -t - 1))
print('edges all black:', edges, ' outside cone white:', outside)
print('ENGINE OK' if ok and edges and outside and centre == '110111001100010' else 'ENGINE FAIL')
