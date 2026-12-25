import json, struct, math, os

def F_naive(u_bits, v_bits):
    """Independent bit-by-bit solver for w[(r+1)%P] = u[r] ^ (v[r] | w[r]), v != 0^P."""
    P = len(u_bits)
    r0 = v_bits.index(1)  # guaranteed to exist since v != 0^P
    w = [0] * P
    w[(r0 + 1) % P] = u_bits[r0] ^ 1
    for step in range(1, P):
        r = (r0 + step) % P
        w[(r + 1) % P] = u_bits[r] ^ (v_bits[r] | w[r])
    # Verify recurrence at every r
    for r in range(P):
        assert w[(r + 1) % P] == (u_bits[r] ^ (v_bits[r] | w[r]))
    # Verify inverse formula u[r] = w[(r+1)%P] ^ (v[r] | w[r])
    for r in range(P):
        assert u_bits[r] == (w[(r + 1) % P] ^ (v_bits[r] | w[r]))
    return tuple(w)

def int_to_bits(x, P):
    return tuple((x >> r) & 1 for r in range(P))

def bits_to_int(b):
    return sum((bit << r) for r, bit in enumerate(b))

def bits_to_str(b):
    return ''.join(str(x) for x in b)

def analyse_SP(P):
    """Exhaustive decomposition of S_P for small P (1, 2, 4, 8)."""
    N = (1 << P) - 1
    all_ones = tuple([1] * P)
    total_path_states = 0
    odd_exits = 0
    even_exits = 0
    gaps = []
    # Also check F(u,v)=0 iff u=v and F(u,v)=1 iff u=0 on all pairs for P <= 4
    if P <= 4:
        for u_i in range(1 << P):
            ub = int_to_bits(u_i, P)
            for v_i in range(1, 1 << P):
                vb = int_to_bits(v_i, P)
                wb = F_naive(ub, vb)
                assert (sum(wb) == 0) == (ub == vb)
                assert (sum(wb) == P) == (u_i == 0)
    for u_i in range(1, 1 << P):
        u = int_to_bits(u_i, P)
        v = all_ones
        steps = 0
        while True:
            w = F_naive(u, v)
            steps += 1
            if sum(w) == 0:
                assert u == v
                break
            u, v = v, w
        total_path_states += steps
        gaps.append(steps + 2)
        if sum(v) % 2 == 1:
            odd_exits += 1
        else:
            even_exits += 1
    S_size = N * N
    return {
        "P": P,
        "entries": N,
        "S_size": S_size,
        "path_states": total_path_states,
        "cycle_states": S_size - total_path_states,
        "path_frac": total_path_states / S_size,
        "mean_gap": sum(gaps) / len(gaps),
        "min_gap": min(gaps),
        "max_gap": max(gaps),
        "odd_exits": odd_exits,
        "even_exits": even_exits,
    }

print("=== Exhaustive S_P checks (P = 1, 2, 4, 8) ===")
sp_table = []
for P in (1, 2, 4, 8):
    info = analyse_SP(P)
    sp_table.append(info)
    print(f"P={P}: |S_P|={info['S_size']}, path={info['path_states']} ({100*info['path_frac']:.3f}%), "
          f"cycles={info['cycle_states']}, mean_gap={info['mean_gap']:.2f}, max_gap={info['max_gap']}, "
          f"odd={info['odd_exits']}, even={info['even_exits']}")

print("\n=== Independent trace of Rule 30 gates d=399 -> 53207 -> 58286 -> 87866 (naive Python) ===")
def trace_segment(d_gate, u0_int, P):
    u = int_to_bits(u0_int, P)
    v = tuple([1] * P)
    d = d_gate + 2
    p8 = p4 = p2 = wt1 = 0
    while True:
        w = F_naive(u, v)
        d += 1
        s = sum(w)
        if s == 1: wt1 += 1
        if P == 16 and s not in (0, 16) and w[:8] == w[8:]:
            if w[:2] == w[2:4] == w[4:6] == w[6:8]: p2 += 1
            elif w[:4] == w[4:8]: p4 += 1
            else: p8 += 1
        if s == 0:
            assert u == v
            wt = sum(v)
            return {
                "from_gate": d_gate,
                "to_gate": d,
                "gap": d - d_gate,
                "u0_hex": f"0x{u0_int:04x}",
                "v_exit_hex": f"0x{bits_to_int(v):04x}",
                "v_exit_bits": bits_to_str(v),
                "v_weight": wt,
                "parity": wt & 1,
                "next_period": 2 * P if (wt & 1) else P,
                "dips_p8": p8, "dips_p4": p4, "dips_p2": p2, "wt1": wt1,
            }
        u, v = v, w

seg1 = trace_segment(399, 0x9f60, 16)
seg2 = trace_segment(53207, 0x3082, 16)
seg3 = trace_segment(58286, 0xb5a7, 16)
for seg in (seg1, seg2, seg3):
    print(seg)

assert seg1["to_gate"] == 53207 and seg1["v_exit_hex"] == "0x28c3"
assert seg2["to_gate"] == 58286 and seg2["v_exit_hex"] == "0x6f74"
assert seg3["to_gate"] == 87866 and seg3["v_exit_hex"] == "0x28a8"

# Check P=32 step right after d=87866 against direct Rule 30 output
u32 = int_to_bits(0xcf3030cf, 32)
v32 = tuple([1] * 32)
expected_p32 = [
    (87869, 0x619f9e60),
    (87870, 0x14404115),
    (87871, 0xbeeaebbf),
    (87872, 0xd77f7dd5),
]
for d_chk, exp_hex in expected_p32:
    w32 = F_naive(u32, v32)
    got = bits_to_int(w32)
    assert got == exp_hex, f"Mismatch at d={d_chk}: got 0x{got:08x}, expected 0x{exp_hex:08x}"
    u32, v32 = v32, w32
print("P=32 direct Rule 30 cross-check d=87869..87872: 4/4 EXACT MATCH!")

# Direct single-seed check of the four earlier gates (no external data file).
def evolve_rule30(rows):
    x = 1
    out = [x]
    for _ in range(rows):
        x = (x << 2) ^ ((x << 1) | x)
        out.append(x)
    return out

def diag_bit(states, d, t):
    return (states[t] >> d) & 1

states = evolve_rule30(1600)
known_gates = []
expected_early = {
    2: ("1", 1, 1, 2),
    7: ("01", 1, 2, 4),
    28: ("0111", 3, 4, 8),
    399: ("00001011", 3, 8, 16),
}
whites = [d for d in range(401) if all(diag_bit(states, d, t) == 0 for t in range(800, 1600))]
assert whites == [2, 7, 28, 399], whites
for dg in (2, 7, 28, 399):
    # parent tails: compare a window of the eventual diagonal word
    def word(d, P, start=900):
        return ''.join(str(diag_bit(states, d, start + r)) for r in range(P))
    exp_word, exp_wt, p_before, p_after = expected_early[dg]
    P = p_before
    w_m2 = word(dg - 2, P)
    w_m1 = word(dg - 1, P)
    assert w_m2 == w_m1, (dg, w_m2, w_m1)
    assert all(diag_bit(states, dg, t) == 0 for t in range(800, 1600))
    assert all(diag_bit(states, dg + 2, t) == 1 for t in range(800, 1600))
    # cyclic alignment may rotate the recorded word; compare as rotations
    def rotations(w):
        return {w[i:] + w[:i] for i in range(len(w))}
    assert w_m1 in rotations(exp_word) or exp_word in rotations(w_m1), (dg, w_m1, exp_word)
    known_gates.append({
        "gate": dg, "P_before": p_before, "P_after": p_after,
        "u_eq_v": w_m1, "wt": w_m1.count("1"), "parity": w_m1.count("1") & 1,
    })
    assert known_gates[-1]["wt"] == exp_wt

out = {
    "sp_table": sp_table,
    "early_gates": known_gates,
    "new_segments": [seg1, seg2, seg3],
}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'indep_verify.json'), 'w') as f:
    json.dump(out, f, indent=2)
print("Saved data/indep_verify.json — ALL CHECKS PASSED (0 mismatches)!")
