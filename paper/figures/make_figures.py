#!/usr/bin/env python3
"""Generate publication-quality PNG figures for lehmer-mahler-measure."""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent
PAPER_DIR = FIG_DIR.parent


def load_values() -> dict:
    data = json.loads((PAPER_DIR / 'numbers.json').read_text(encoding='utf-8'))
    return {k: v['raw'] for k, v in data['values'].items()}


def eval_q_l10(u: np.ndarray) -> np.ndarray:
    """Q_{L_10}(u) = u^5 + u^4 - 5u^3 - 5u^2 + 4u + 3."""
    return (((((u + 1.0) * u - 5.0) * u - 5.0) * u + 4.0) * u + 3.0)


def make_hero(vals: dict) -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 8.5,
        'axes.edgecolor': '#2C3E50',
        'axes.linewidth': 0.8,
    })

    fig, axes = plt.subplots(1, 3, figsize=(14.2, 3.85), dpi=220)
    fig.patch.set_facecolor('white')
    plt.subplots_adjust(wspace=0.28, top=0.80, bottom=0.16, left=0.055, right=0.975)

    fig.suptitle(
        "Three Structural Obstructions in Lehmer's Mahler-Measure Problem",
        fontsize=12.0, fontweight='bold', color='#12263A', y=0.95,
    )

    navy = '#1B3B6F'
    teal = '#0F766E'
    amber = '#B45309'
    crimson = '#991B1B'
    slate = '#64748B'

    # ------------------------------------------------------------------
    # Panel A: Sparsity threshold gap k <= 4 vs k = 5 drop to Omega_0
    # ------------------------------------------------------------------
    ax = axes[0]
    ax.set_title('A. Sparsity Barrier ($k\\leq 4$) & Sharp $k=5$ Drop', fontsize=9.5, fontweight='bold', color='#12263A', pad=8)
    theta0 = float(vals['theta_lo_dec'])
    omega0 = float(vals['omega_lo_dec'])
    six_fifths = 1.2

    ax.axhspan(1.0, theta0, color='#FEF3C7', alpha=0.55, zorder=0)
    ax.axhline(2.0, color='#64748B', linestyle=':', linewidth=0.9, alpha=0.65, label=r'Non-cyc. $k\leq 2$ floor $M\geq 2$ ($2x, x+2$)')
    ax.axhline(theta0, color=navy, linestyle='--', linewidth=1.3, label=r'$\theta_0 \approx 1.3247$')
    ax.axhline(six_fifths, color=slate, linestyle=':', linewidth=1.1, label=r'$6/5 = 1.2000$')
    ax.axhline(omega0, color=crimson, linestyle='-.', linewidth=1.3, label=r'$\Omega_0 \approx 1.1763$')
    ax.axhline(1.0, color='#475569', linestyle='-', linewidth=0.9, alpha=0.6)

    ax.scatter([1, 2], [2.0, 2.0], color=navy, s=62, zorder=5)
    ax.scatter([3, 4], [theta0, theta0], color=navy, s=62, zorder=5, label=r'Non-cyc. $M\geq \theta_0$ ($H=1$; non-self-inv. eq.-inner)')
    ax.scatter([5], [omega0], color=crimson, s=75, marker='D', zorder=6, label=r'4 $H=1$ pentanomials hit $\Omega_0$')
    ax.scatter([5, 5, 5], [float(vals['penta_run20_lo']), float(vals['penta_run14_lo']), float(vals['penta_new18_lo'])],
               color=amber, s=36, alpha=0.85, zorder=5, label='Verified examples')

    ax.annotate(r'$2x,\ x+2$ ($M=2$)', xy=(1.95, 2.0), xytext=(0.95, 1.78),
                arrowprops=dict(arrowstyle='->', color='#475569', lw=0.9), fontsize=7.2, color='#334155', fontweight='bold')
    ax.annotate(r'$x^3-x-1$ ($\theta_0$)', xy=(3.0, theta0), xytext=(1.25, 1.46),
                arrowprops=dict(arrowstyle='->', color=navy, lw=0.9), fontsize=7.6, color=navy, fontweight='bold')
    h2_tot = f"{int(vals['quad_h2_d30_total']):,}"
    ax.annotate(f'0 violations\n({h2_tot} $H=2$)', xy=(4.0, theta0), xytext=(3.60, 1.50),
                arrowprops=dict(arrowstyle='->', color=navy, lw=0.9), fontsize=7.4, color=navy)
    ax.annotate('Newman $d=14$\n& 3 recip. $d=12,14$', xy=(4.93, omega0), xytext=(2.75, 1.03),
                arrowprops=dict(arrowstyle='->', color=crimson, lw=1.0), fontsize=7.4, color=crimson, fontweight='bold')

    ax.set_xticks([1, 2, 3, 4, 5])
    ax.set_xticklabels(['$k=1$', '$k=2$', '$k=3$', '$k=4$', '$k=5$'])
    ax.set_xlim(0.65, 5.45)
    ax.set_ylim(0.95, 2.15)
    ax.set_ylabel('Floor ($k\\leq 4$) / attained $\\Omega_0$ ($k=5$)', fontsize=8.2, color='#1E293B')
    ax.grid(True, linestyle='--', alpha=0.25)
    ax.legend(loc='upper right', fontsize=6.2, frameon=True, facecolor='white', framealpha=0.94)

    # ------------------------------------------------------------------
    # Panel B: Mod-8 Trace-Endpoint Congruences (Q(2), Q(-2))
    # ------------------------------------------------------------------
    ax = axes[1]
    ax.set_title('B. Coupled Mod-8 Salem & Two-Block Map', fontsize=9.5, fontweight='bold', color='#12263A', pad=8)

    # Grid of allowed sign domain: Q(2) <= -1, Q(-2) >= 1, Q(-2)-Q(2) = 0 mod 4
    pts_b1_x, pts_b1_y = [], []
    pts_b2_x, pts_b2_y = [], []
    pts_ok_x, pts_ok_y = [], []
    for q2 in range(-9, 0):
        for qm2 in range(1, 10):
            if (qm2 - q2) % 4 != 0:
                continue
            if abs(q2) == 2 and abs(qm2) == 2:
                pts_b2_x.append(q2)
                pts_b2_y.append(qm2)
            elif abs(q2 * qm2) == 3:
                pts_b1_x.append(q2)
                pts_b1_y.append(qm2)
            else:
                pts_ok_x.append(q2)
                pts_ok_y.append(qm2)

    ax.scatter(pts_ok_x, pts_ok_y, color='#94A3B8', s=28, alpha=0.65, label=r'$Q(-2)-Q(2)\equiv 0\ (\mathrm{mod}\ 4)$')
    ax.scatter(pts_b1_x, pts_b1_y, color=crimson, s=75, marker='s', zorder=5,
               label=r'Branch 1 min: $|Q(2)Q(-2)|=3$')
    ax.scatter(pts_b2_x, pts_b2_y, color=teal, s=85, marker='^', zorder=6,
               label=r'Branch 2 ($|Q(\pm 2)|=2,\ Q(0)\neq 0$): $4\mid Q(0)$')
    ax.scatter([-1], [1], color='#DC2626', linewidth=1.6, s=75, marker='x', zorder=6,
               label=r'Forbidden $(-1,1)$ ($\Delta\equiv 2\ (\mathrm{mod}\ 4)$)')

    ax.annotate('(-1, 3) & (-3, 1)\nsaturated at $d=8,12,16$', xy=(-1.12, 3.0), xytext=(-8.85, 2.55),
                arrowprops=dict(arrowstyle='->', color=crimson, lw=0.9), fontsize=7.1, color=crimson, fontweight='bold')
    ax.annotate('(-2, 2)\n$Q(0)\\neq 0 \\Rightarrow |Q(0)|\\geq 4$', xy=(-2.0, 2.15), xytext=(-4.80, 3.15),
                arrowprops=dict(arrowstyle='->', color=teal, lw=0.9), fontsize=6.7, color=teal, fontweight='bold')
    ax.annotate('Two-block (non-cyc.; $c=2,2m=4$ gives $M=1$):\n$|c|\\geq 4\\Rightarrow M\\geq 2$; $|c|\\in\\{2,3\\}\\ (2m\\leq 50): M\\geq 1.4012$',
                xy=(-5, 7), xytext=(-9.22, 5.45), fontsize=6.0, color='#1E293B',
                bbox=dict(boxstyle='round,pad=0.25', facecolor='#F8FAFC', edgecolor='#CBD5E1'))

    ax.set_xlabel('$Q(2) = P(1) \\leq -1$', fontsize=8.5, color='#1E293B')
    ax.set_ylabel('$Q(-2) = (-1)^m P(-1) \\geq 1$', fontsize=8.5, color='#1E293B')
    ax.set_xlim(-9.4, -0.2)
    ax.set_ylim(0.2, 10.6)
    ax.grid(True, linestyle='--', alpha=0.25)
    ax.legend(loc='upper left', fontsize=6.4, frameon=True, facecolor='white', framealpha=0.94)

    # ------------------------------------------------------------------
    # Panel C: Continuous-LP collapse at d=12 vs N=1 rounding across B
    # ------------------------------------------------------------------
    ax = axes[2]
    ax.set_title('C. Sufficient Degree ($d=12$) vs. $N=1$ Bounds', fontsize=9.2, fontweight='bold', color='#12263A', pad=8)

    b_vals = [1, 2, 4, 6, 8]
    n1_degs = [int(vals[f'n1_b{b}_deg']) for b in b_vals]
    lp_degs = [12, 12, 12, 12, 12]

    x_pos = np.arange(len(b_vals))
    ax.plot(x_pos, n1_degs, marker='o', linewidth=2.0, markersize=6, color=teal,
            label=r'Integer single-copy ($N=1$) upper bound')
    ax.plot(x_pos, lp_degs, marker='D', linestyle='--', linewidth=2.0, markersize=6, color=amber,
            label=r'Continuous LP ($N=12$) sufficient degree ($d=12$)')
    ax.axhline(10, color=crimson, linestyle='-', linewidth=1.2, label=r"Lehmer's degree $d=10$")
    ax.axhline(8, color=navy, linestyle=':', linewidth=1.1, label=r'Mod-4 product + SOS beats $B=1$ at $d=8$')

    for i, deg in enumerate(n1_degs):
        if deg == 8:
            ax.text(x_pos[i], deg - 3.6, f'd={deg}', ha='center', fontsize=7.6, fontweight='bold', color=teal)
        elif deg == 50:
            ax.text(x_pos[i] - 0.1, deg + 2.0, f'd={deg}', ha='center', fontsize=7.6, fontweight='bold', color=teal)
        else:
            ax.text(x_pos[i] - 0.22, deg + 2.4, f'd={deg}', ha='center', fontsize=7.6, fontweight='bold', color=teal)

    ax.annotate('Sufficient $d=12$ exceeds $d=10$\nfor $B\\leq 8$ ($B=1, N=1$ hits $d=8$)',
                xy=(3.0, 12.2), xytext=(2.18, 14.8),
                arrowprops=dict(arrowstyle='->', color=amber, lw=1.0), fontsize=6.1, color=amber, fontweight='bold',
                bbox=dict(boxstyle='round,pad=0.22', facecolor='#FFFBEB', edgecolor='#F59E0B'))

    ax.set_xticks(x_pos)
    ax.set_xticklabels([f'$B={b}$' for b in b_vals])
    ax.set_ylabel('Polynomial degree $d = 2m$', fontsize=8.5, color='#1E293B')
    ax.set_ylim(2, 56)
    ax.grid(True, linestyle='--', alpha=0.25)
    ax.legend(loc='upper left', fontsize=6.6, frameon=True, facecolor='white', framealpha=0.92)

    out_path = FIG_DIR / 'hero_graphic.png'
    fig.savefig(out_path, dpi=220)
    plt.close(fig)


def make_lp_mod8(vals: dict) -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 10.2,
        'axes.edgecolor': '#2C3E50',
        'axes.linewidth': 0.9,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 2.85), dpi=220)
    fig.patch.set_facecolor('white')
    plt.subplots_adjust(wspace=0.29, top=0.77, bottom=0.21, left=0.068, right=0.975)
    fig.suptitle(
        r'Universal $d=12$ Dual Measure Support and Degree-$8$ SOS / Mod-4 Barrier',
        fontsize=12.0, fontweight='bold', color='#12263A', y=0.955,
    )

    # Left panel: Q_{L_10}(u) and 16 rational support nodes with weights p_k / 12
    u_grid = np.linspace(-2.0, 2.0, 800)
    q_grid = eval_q_l10(u_grid)

    d12_nodes = [
        (-79 / 40, 1), (-59 / 30, 1), (-1887 / 1000, 12), (-1469 / 1000, 12),
        (-17 / 15, 1), (-117 / 200, 12), (-3 / 20, 1), (-1 / 120, 1),
        (1 / 120, 1), (1 / 30, 1), (7 / 40, 1), (457 / 500, 12),
        (167 / 120, 1), (69 / 40, 1), (109 / 60, 1), (229 / 120, 1),
    ]

    ax1.set_title(r'$Q_{L_{10}}(u)$ Roots & 16 Dual LP Nodes ($p_k/12$)', fontsize=11.0, fontweight='bold', color='#12263A', pad=8)
    ax1.axhline(0, color='#475569', linewidth=0.8)
    ax1.plot(u_grid, q_grid, color='#1B3B6F', linewidth=1.9, label=r'$Q_{L_{10}}(u)$ on $[-2,2]$')

    # Bar overlay on twin axis for node weights
    ax1b = ax1.twinx()
    anchor_x = [u for u, w in d12_nodes if w == 12]
    anchor_w = [w / 12.0 for _, w in d12_nodes if w == 12]
    exc_x = [u for u, w in d12_nodes if w == 1]
    exc_w = [w / 12.0 for _, w in d12_nodes if w == 1]

    ax1b.vlines(anchor_x, 0, anchor_w, colors='#991B1B', linewidth=2.6, label='Root anchors ($12/12=1$)')
    ax1b.scatter(anchor_x, anchor_w, color='#991B1B', s=38, zorder=5)
    ax1b.vlines(exc_x, 0, exc_w, colors='#0F766E', linewidth=1.8, alpha=0.85, label='Excision nodes ($1/12$)')
    ax1b.scatter(exc_x, exc_w, color='#0F766E', s=22, zorder=5)

    ax1.set_xlabel('$u = 2\\cos\\theta \\in [-2, 2]$', fontsize=10.5)
    ax1.set_ylabel('$Q_{L_{10}}(u)$', fontsize=10.5, color='#1B3B6F')
    ax1b.set_ylabel('Dual weight $p_k / 12$', fontsize=10.5, color='#991B1B')
    ax1.set_ylim(-8.5, 9.2)
    ax1b.set_ylim(0.0, 1.78)
    ax1.set_xlim(-2.08, 2.08)
    ax1.grid(True, linestyle='--', alpha=0.25)

    lines1, labels1 = ax1.get_legend_handles_labels()
    lines2, labels2 = ax1b.get_legend_handles_labels()
    ax1.legend(lines1 + lines2, labels1 + labels2, loc='upper right', fontsize=8.0, frameon=True, facecolor='white', framealpha=0.94)

    # Right panel: Degree-8 SOS envelope g(u)=(2-u)^3(2+u) and mod-4 product crossing
    ax2.set_title(r'Degree-8 SOS $27 - (2-u)^3(2+u) \geq 0$ & Mod-4 Floor', fontsize=11.0, fontweight='bold', color='#12263A', pad=8)
    g_val = ((2.0 - u_grid) ** 3) * (2.0 + u_grid)
    u0_node = -41 / 30
    g_u0 = ((2.0 - u0_node) ** 3) * (2.0 + u0_node)
    ax2.plot(u_grid, g_val, color='#1B3B6F', linewidth=2.1, label=r'$g(u) = (2-u)^3(2+u)$')
    ax2.axhline(27.0, color='#991B1B', linestyle='--', linewidth=1.5, label=r'Exact maximum 27 at $u=-1$')
    ax2.scatter([-1.0], [27.0], color='#991B1B', s=60, zorder=5)
    ax2.scatter([u0_node], [g_u0], color='#0F766E', s=54, marker='D', zorder=6,
                label=r'$N=1$ dual node $u_0 = -41/30$')

    ax2.annotate('$(2-u)^3(2+u) \\leq 27$\nSOS: $(u+1)^2((u-3)^2+2)\\geq 0$',
                 xy=(-1.0, 27.0), xytext=(-1.55, 8.5),
                 arrowprops=dict(arrowstyle='->', color='#991B1B', lw=1.1), fontsize=8.3, color='#991B1B', fontweight='bold',
                 bbox=dict(boxstyle='round,pad=0.22', facecolor='#FEF2F2', edgecolor='#FCA5A5'))
    ax2.annotate(f"Mod-4 + SOS beats $B=1$:\n$|Q(2)Q(-2)|\\geq 3,\\ g\\leq 27 \\Rightarrow M > 6/5$\n({vals['salem_d8_count']} $H=1, d=8$, $\\tau_1 > {vals['salem_d8_min_dec']}$)",
                 xy=(u0_node, g_u0), xytext=(0.45, 11.2),
                 arrowprops=dict(arrowstyle='->', color='#0F766E', lw=1.1), fontsize=7.9, color='#0F766E',
                 bbox=dict(boxstyle='round,pad=0.22', facecolor='#F0FDFA', edgecolor='#99F6E4'))

    ax2.set_xlabel('$u \\in [-2, 2]$', fontsize=10.2)
    ax2.set_ylabel('$g(u)$', fontsize=10.2)
    ax2.set_xlim(-2.08, 2.08)
    ax2.set_ylim(-2.2, 38.0)
    ax2.grid(True, linestyle='--', alpha=0.25)
    ax2.legend(loc='upper right', fontsize=7.9, frameon=True, facecolor='white', framealpha=0.94)

    out_path = FIG_DIR / 'lp_and_mod8.png'
    fig.savefig(out_path, dpi=220)
    plt.close(fig)


if __name__ == '__main__':
    vals = load_values()
    make_hero(vals)
    make_lp_mod8(vals)
    print('Generated hero_graphic.png and lp_and_mod8.png cleanly.')
