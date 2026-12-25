"""Common helpers for the Rule 30 beams-and-triangles investigation.
Convention: x(t+1, j) = x(t, j-1) XOR (x(t, j) OR x(t, j+1)); east = increasing j;
single seed x(0,0)=1. Black = 1, white = 0. Time increases downward in pictures."""
import numpy as np

def evolve(T, seed=None):
    """Return array rows[t, c+j] for t=0..T, columns j in [-T-1, T+1], c=T+1."""
    W = 2 * T + 3
    c = T + 1
    rows = np.zeros((T + 1, W), dtype=np.uint8)
    if seed is None:
        rows[0, c] = 1
    else:
        for j, v in seed.items():
            rows[0, c + j] = v
    for t in range(T):
        r = rows[t]
        rows[t + 1, 1:-1] = r[:-2] ^ (r[1:-1] | r[2:])
    return rows, c

def evolve_bits(T):
    """Independent reference implementation using Python big integers."""
    x = 1 << (T + 1)
    out = [x]
    mask = (1 << (2 * T + 3)) - 1
    for _ in range(T):
        x = ((x << 1) ^ (x | (x >> 1))) & mask
        out.append(x)
    return out
