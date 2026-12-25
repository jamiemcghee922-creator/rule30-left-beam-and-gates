#!/usr/bin/env python3
"""Independent reproducibility audit for the left-beam shifts and white-diagonal gates package.

Checks:
1. Live single-seed Rule 30 engine check (diagonals 0..400: all-white diagonals 2, 7, 28, 399;
   channel periods 2, 4, 8, 16; complement = half-period shift on channels 3, 8, 29, 400).
2. Live single-cell flip spot checks across all four trapping channels (k = 3, 8, 29, 400)
   verifying trapped-channel complement and shift formula from scratch.
3. Exact count verification across all bundled finite-computation datasets (beam sample, beam gates, persistence, and gate bits).
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")

def evolve_rule30(rows, flip=None):
    """Exact bit-packed single-seed Rule 30 evolution.
    At row t, bit (t + j) of state[t] is x(t, j) for -t <= j <= t.
    """
    x = 1  # row 0: single black cell at j = 0 (bit 0)
    out = [x]
    for t in range(rows):
        if flip is not None and t == flip[0]:
            t0, j0 = flip
            if -t0 <= j0 <= t0:
                x ^= (1 << (t0 + j0))
        # Shift left by 1 so bit (t+1+j) aligns with x(t, j):
        # left neighbour x(t, j-1) is at bit (t+j-1) -> in row t+1 coordinates that's x << 0?
        # Check: in row t, bit i = t + j => j = i - t.
        # In row t+1, bit i' = (t + 1) + j.
        # So for cell (t+1, j) at bit i' = t + 1 + j:
        #   x(t, j-1) is at bit t + j - 1 = i' - 2  -> (x << 2)
        #   x(t, j)   is at bit t + j     = i' - 1  -> (x << 1)
        #   x(t, j+1) is at bit t + j + 1 = i'      -> x
        x = (x << 2) ^ ((x << 1) | x)
        out.append(x)
    return out

def diag_bit(states, d, t):
    # Left diagonal d = j + t => j = d - t => bit index in row t is t + j = d!
    return (states[t] >> d) & 1

def check_live_engine():
    T = 1200
    orig = evolve_rule30(T)
    # Check all-white diagonals in 0..400 on window [600, 1200)
    whites = []
    for d in range(401):
        if all(diag_bit(orig, d, t) == 0 for t in range(600, T)):
            whites.append(d)
    assert whites == [2, 7, 28, 399], f"Unexpected white diagonals: {whites}"

    # Check channel periods & complement = half-period shift
    for k, P in [(3, 2), (8, 4), (29, 8), (400, 16)]:
        h = P // 2
        for t in range(600, T - P):
            assert diag_bit(orig, k, t + P) == diag_bit(orig, k, t), f"Period failed at k={k}, t={t}"
            assert (1 - diag_bit(orig, k, t)) == diag_bit(orig, k, t + h), f"Half-shift failed at k={k}, t={t}"
    print("[OK] Live engine: white diagonals 0..400 = [2, 7, 28, 399]; channel periods (2,4,8,16) & complement=half-shift verified.")

    # Spot-check 4 trapped flips (one per channel from bundled beam-gate scan data)
    scan = json.load(open(os.path.join(DATA, "beam-gates/scan_cells_T1500.json")))
    by_k = {}
    for row in scan:
        k = row["k"]
        if k not in by_k and row["site"][0] <= 40:
            by_k[k] = row
    assert set(by_k.keys()) == {3, 8, 29, 400}
    for k in [3, 8, 29, 400]:
        row = by_k[k]
        t0, j0 = row["site"]
        s = row["s"]
        fl = evolve_rule30(T, flip=(t0, j0))
        # Check trapped channel k is complement of original on [800, 1100)
        for t in range(800, 1100):
            assert diag_bit(fl, k, t) == 1 - diag_bit(orig, k, t), f"Channel complement failed for site {(t0, j0)} k={k}"
        # Check channel 400 matches shift s on [900, 1100)
        for t in range(900, 1100):
            assert diag_bit(fl, 400, t) == diag_bit(orig, 400, t + s), f"Shift s={s} failed on d=400 for site {(t0, j0)}"
    print("[OK] Live flip spot checks: 4 representative flips across channels 3, 8, 29, 400 verified from scratch.")

def check_datasets():
    # beam-sample data
    s25 = json.load(open(os.path.join(DATA, "beam-sample/sample_trapped_T4000.json")))
    u25 = json.load(open(os.path.join(DATA, "beam-sample/untrapped_check_T4000.json")))
    trapped25 = [r for r in s25 if r["trapped"]]
    assert len(s25) == 1044
    assert len(trapped25) == 326
    assert len(u25) == 718
    assert all(r["left_unchanged"] and r["front_diag_always_damaged"] and r["right_edge_ok"] for r in trapped25)
    assert all(r["gap"] > 0 for r in u25)
    print("[OK] Beam-sample data: 1,044 sample sites = 326 trapped + 718 untrapped; all untrapped past repeating region at row 4000.")

    # beam-gate data
    g26 = json.load(open(os.path.join(DATA, "beam-gates/sample_gates_T4000.json")))
    sc26 = json.load(open(os.path.join(DATA, "beam-gates/scan_cells_T1500.json")))
    assert len(g26) == 326
    assert all(r["channel_complement"] and r["s"] == r["s_from_bits"] for r in g26)
    n_sample_gates = sum(len(r["gates"]) for r in g26)
    assert n_sample_gates == 145
    assert len(sc26) == 4992
    assert all(r["channel_complement"] and r["s"] == r["s_from_bits"] for r in sc26)
    n_scan_gates = sum(len(r["gates"]) for r in sc26)
    assert n_scan_gates == 2719
    ch3_shifts = sorted({r["s"] for r in sc26 if r["k"] == 3})
    assert ch3_shifts == [1, 3, 5, 7, 9, 11, 13, 15]
    print("[OK] Beam-gate data: 326/326 sample & 4,992/4,992 scan trapped flips match complement & shift formula; 145 sample gates, 2,719 scan gates; all 8 odd shifts seen on channel 3.")

    # persistence certificates
    c29 = json.load(open(os.path.join(DATA, "persistence/certify_shift_sample_D7600.json")))
    assert len(c29) == 326
    assert all(r["ok"] and r["n_not_certified"] == 0 for r in c29)
    print("[OK] Persistence data: 326/326 trapped sample sites certified up to diagonal 7600 (0 uncertified diagonals).")

    # gate-bit data
    gl_s = json.load(open(os.path.join(DATA, "gate-bits/gate_local_sample.json")))
    gl_c = json.load(open(os.path.join(DATA, "gate-bits/gate_local_scan.json")))
    assert len(gl_s) == 145 and all(r["pred"] == r["bit"] and r["parity_ok"] for r in gl_s)
    assert len(gl_c) == 2719 and all(r["pred"] == r["bit"] and r["parity_ok"] for r in gl_c)
    distinct = {(tuple(r["site"]), r["w"]) for r in gl_s} | {(tuple(r["site"]), r["w"]) for r in gl_c}
    assert len(distinct) == 2755
    print("[OK] Gate-bit data: local prediction matches 145/145 sample gates & 2,719/2,719 scan gates (2,755 distinct gates).")

if __name__ == "__main__":
    check_live_engine()
    check_datasets()
    print("ALL REPRODUCIBILITY AUDITS PASSED.")
