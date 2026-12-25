import os
import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 10,
    'axes.titlesize': 11.5,
    'axes.labelsize': 10,
    'axes.spines.top': False,
    'axes.spines.right': False,
    'figure.dpi': 200,
})

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'figures')

# ---------------- FIGURE 1: Gate staircase & gaps ----------------
fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.2, 6.2), gridspec_kw={'height_ratios': [1.35, 1.0]})

gates = [
    (2,     1,  2, 1, 'd=2'),
    (7,     2,  4, 1, 'd=7'),
    (28,    4,  8, 1, 'd=28'),
    (399,   8, 16, 1, 'd=399'),
    (53207, 16, 16, 0, 'd=53,207\n(even)'),
    (58286, 16, 16, 0, 'd=58,286\n(even)'),
    (87866, 16, 32, 1, 'd=87,866\n(odd -> P=32)'),
]

# Step curve of period envelope P(d)
xs = [1, 2, 3, 7, 8, 28, 29, 399, 400, 87866, 87867, 100000]
ys = [1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32]
ax1.step(xs, ys, where='post', color='#1d4e89', lw=2.2, label='Base period P(d) (ignoring 1-step dips)')
ax1.set_xscale('log')
ax1.set_yscale('log', base=2)
ax1.set_yticks([1, 2, 4, 8, 16, 32])
ax1.set_yticklabels(['1', '2', '4', '8', '16', '32'])
ax1.set_xlim(1, 150000)
ax1.set_ylim(0.75, 52)
ax1.set_ylabel('Diagonal period P')
ax1.set_title('All 7 Verified All-White Gates in Rule 30 (d = 0 to 87,872)')
ax1.grid(True, which='major', alpha=0.25)

for dg, pb, pa, par, lbl in gates:
    col = '#0b7285' if par == 1 else '#d9480f'
    mk = 'o' if par == 1 else 's'
    ax1.scatter([dg], [pa], color=col, s=55, zorder=5, marker=mk, edgecolor='white', linewidth=0.8)
    ax1.axvline(dg, color=col, ls='--', lw=0.9, alpha=0.45)

# Careful non-overlapping annotations
ax1.annotate('d=2 (odd)', xy=(2, 2), xytext=(2.4, 3.0), fontsize=8.5, color='#0b7285')
ax1.annotate('d=7 (odd)', xy=(7, 4), xytext=(8.5, 5.5), fontsize=8.5, color='#0b7285')
ax1.annotate('d=28 (odd)', xy=(28, 8), xytext=(36, 10.5), fontsize=8.5, color='#0b7285')
ax1.annotate('d=399 (odd)', xy=(399, 16), xytext=(520, 21), fontsize=8.5, color='#0b7285')
ax1.annotate('53,207 (even)', xy=(53207, 16), xytext=(3200, 10.2), fontsize=8.3, color='#d9480f',
             arrowprops=dict(arrowstyle='->', color='#d9480f', lw=0.9))
ax1.annotate('58,286 (even)', xy=(58286, 16), xytext=(3200, 6.2), fontsize=8.3, color='#d9480f',
             arrowprops=dict(arrowstyle='->', color='#d9480f', lw=0.9))
ax1.annotate('87,866 (odd -> P=32)', xy=(87866, 32), xytext=(5000, 34), fontsize=8.6, fontweight='bold', color='#0b7285',
             arrowprops=dict(arrowstyle='->', color='#0b7285', lw=1.0))

legend_handles = [
    plt.Line2D([0], [0], color='#1d4e89', lw=2.2, label='Base period P(d)'),
    plt.Line2D([0], [0], marker='o', color='w', markerfacecolor='#0b7285', markersize=7.5, label='Odd-parity gate (doubles P)'),
    plt.Line2D([0], [0], marker='s', color='w', markerfacecolor='#d9480f', markersize=7.5, label='Even-parity gate (keeps P)'),
]
ax1.legend(handles=legend_handles, loc='lower right', fontsize=8.5, frameon=True, framealpha=0.9)

# Bottom panel: actual gate gaps vs 2^P
gap_labels = ['2 -> 7\n(P=2)', '7 -> 28\n(P=4)', '28 -> 399\n(P=8)', '399 -> 53,207\n(P=16)', '53,207 -> 58,286\n(P=16)', '58,286 -> 87,866\n(P=16)']
actual_gaps = [5, 21, 371, 52808, 5079, 29580]
mean_sp_gaps = [4.33, 16.07, 235.39, 65517.57, 65517.57, 65517.57]
x_pos = np.arange(len(gap_labels))
w_bar = 0.36
ax2.bar(x_pos - w_bar/2, actual_gaps, width=w_bar, color='#1d4e89', label='Actual Rule 30 gate gap')
ax2.bar(x_pos + w_bar/2, mean_sp_gaps, width=w_bar, color='#adb5bd', label='Mean gap across all S_P paths (~2^P)')
ax2.set_yscale('log')
ax2.set_xticks(x_pos)
ax2.set_xticklabels(gap_labels, fontsize=8.5)
ax2.set_ylabel('Gap (diagonals)')
ax2.set_title('Observed Gate Gaps vs Exact S_P Mean Gap')
ax2.grid(True, axis='y', alpha=0.25)
ax2.legend(loc='upper left', fontsize=8.5, frameon=True)
for i, v in enumerate(actual_gaps):
    ax2.text(i - w_bar/2, v * 1.18, f'{v:,}', ha='center', va='bottom', fontsize=7.8, color='#1d4e89', fontweight='bold')

plt.tight_layout()
plt.savefig(f'{OUT}/fig1_gate_staircase.png', dpi=200)
plt.close()

# ---------------- FIGURE 2: S_16 path landscape & S_P scaling ----------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.8, 3.9), gridspec_kw={'width_ratios': [1.35, 1.0]})

buckets = list(range(1, 20))
counts = [1, 6, 96, 24, 72, 120, 184, 304, 536, 1136, 1792, 3584, 6704, 10848, 15536, 16192, 7168, 1184, 48]
ax1.bar(buckets, counts, width=0.82, color='#4c6ef5', alpha=0.82, edgecolor='#364fc7', lw=0.6)
ax1.set_xlabel('Gate gap bucket [2^k, 2^(k+1))  (k on axis)')
ax1.set_ylabel('Number of entry points u_0 (out of 65,535)')
ax1.set_title('Exact Gap Distribution Across All 65,535 Paths in S_16')
ax1.set_xticks(range(2, 20, 2))
ax1.set_ylim(0, 18500)
ax1.grid(True, axis='y', alpha=0.25)

# Mark mean and Rule 30's 3 period-16 gaps
marks = [
    (np.log2(5079), '#d9480f', 'R30: 5,079', 14800),
    (np.log2(29580), '#0b7285', 'R30: 29,580', 13000),
    (np.log2(52808), '#d9480f', 'R30: 52,808', 11200),
    (np.log2(65517.57), '#212529', 'Mean: 65,518', 16800),
]
for xm, col, txt, yt in marks:
    ax1.axvline(xm, color=col, ls='--' if col != '#212529' else ':', lw=1.3)
ax1.annotate('R30: 5,079', xy=(np.log2(5079), 3600), xytext=(4.2, 7200), fontsize=8, color='#d9480f',
             arrowprops=dict(arrowstyle='->', color='#d9480f', lw=0.8))
ax1.annotate('R30: 29,580', xy=(np.log2(29580), 10800), xytext=(4.2, 11800), fontsize=8, color='#0b7285',
             arrowprops=dict(arrowstyle='->', color='#0b7285', lw=0.8))
ax1.annotate('R30: 52,808', xy=(np.log2(52808), 15500), xytext=(4.2, 15200), fontsize=8, color='#d9480f',
             arrowprops=dict(arrowstyle='->', color='#d9480f', lw=0.8))
ax1.text(16.3, 18000, 'Mean\n65,518', fontsize=7.8, color='#212529', ha='left', va='top')

# Right panel: S_P path vs cycle fraction across P = 1, 2, 4, 8, 16
Ps = ['P=1\n(1)', 'P=2\n(9)', 'P=4\n(225)', 'P=8\n(65k)', 'P=16\n(4.29B)']
path_pct = [100.0, 77.778, 93.778, 91.526, 99.9703]
cyc_pct = [100.0 - p for p in path_pct]
x2 = np.arange(len(Ps))
ax2.bar(x2, path_pct, color='#0b7285', label='On gate-to-gate paths')
ax2.bar(x2, cyc_pct, bottom=path_pct, color='#e03131', label='On unreachable cycles')
ax2.set_xticks(x2)
ax2.set_xticklabels(Ps, fontsize=8.3)
ax2.set_ylabel('% of states in S_P')
ax2.set_ylim(0, 112)
ax2.set_title('Path vs Cycle Share of S_P')
ax2.legend(loc='lower right', fontsize=8, frameon=True)
for i, p in enumerate(path_pct):
    lbl = f'{p:.2f}%' if i == 4 else f'{p:.1f}%'
    ax2.text(i, p - 7 if p > 20 else p + 2, lbl, ha='center', va='top', fontsize=8, color='white', fontweight='bold')

plt.tight_layout()
plt.savefig(f'{OUT}/fig3_s16_path_landscape.png', dpi=200)
plt.close()

# ---------------- FIGURE 3: Visual strip of the 3 newly found gates ----------------
fig, axes = plt.subplots(3, 1, figsize=(8.4, 5.8))

strips = [
    ("Gate #5: d = 53,207 (EVEN parity, wt=6 -> period stays 16)", 16, [
        ("d=53,205 (u)",   "1100001100010100"),
        ("d=53,206 (v=u)", "1100001100010100"),
        ("d=53,207 GATE",  "0000000000000000"),
        ("d=53,208 (P=16)","0100000100001100"),
        ("d=53,209 (1^16)","1111111111111111"),
    ]),
    ("Gate #6: d = 58,286 (EVEN parity, wt=10 -> period stays 16)", 16, [
        ("d=58,284 (u)",   "0010111011110110"),
        ("d=58,285 (v=u)", "0010111011110110"),
        ("d=58,286 GATE",  "0000000000000000"),
        ("d=58,287 (P=16)","1110010110101101"),
        ("d=58,288 (1^16)","1111111111111111"),
    ]),
    ("Gate #7: d = 87,866 (ODD parity, wt=5 -> period-32 channel)", 32, [
        ("d=87,864 (u, P=16)",    "0001010100010100" * 2),
        ("d=87,865 (v=u, P=16)",  "0001010100010100" * 2),
        ("d=87,866 GATE (0)",     "0" * 32),
        ("d=87,867 (P=32!)",      "11110011000011000000110011110011"),
        ("d=87,868 (all-black)",  "1" * 32),
    ]),
]

for ax, (title, ncols, rows) in zip(axes, strips):
    mat = np.array([[int(c) for c in bits] for _, bits in rows])
    ax.imshow(mat, cmap='binary', aspect='auto', interpolation='nearest', vmin=0, vmax=1)
    ax.set_yticks(range(len(rows)))
    ax.set_yticklabels([r[0] for r in rows], fontsize=8.3)
    ax.set_xticks(range(0, ncols, 2 if ncols == 32 else 1))
    ax.set_title(title, fontsize=10, fontweight='bold', loc='left', pad=(18 if ncols == 32 else 6),
                 color='#0b7285' if ncols == 32 else '#d9480f')
    # Grid lines between cells
    ax.set_xticks(np.arange(-0.5, ncols, 1), minor=True)
    ax.set_yticks(np.arange(-0.5, len(rows), 1), minor=True)
    ax.grid(which='minor', color='#ced4da', linestyle='-', linewidth=0.5)
    ax.tick_params(which='minor', bottom=False, left=False)
    if ncols == 32:
        ax.axvline(15.5, color='#e03131', lw=1.6, ls='--')
        ax.text(7.5, -0.62, 'First 16 steps (r=0..15)', ha='center', va='bottom', fontsize=7.8, color='#495057')
        ax.text(23.5, -0.62, 'Next 16 steps (r=16..31: inverted on d=87,867)', ha='center', va='bottom', fontsize=7.8, color='#e03131')
axes[-1].set_xlabel('Phase r = t mod P (black = 1, white = 0)')

plt.tight_layout()
plt.savefig(f'{OUT}/fig2_gate_closeup.png', dpi=200)
plt.close()
print("Generated all 3 figures successfully.")
