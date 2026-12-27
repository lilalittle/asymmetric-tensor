import os
import re
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

INPUT_FILE = os.path.join('produced', 'refined_actual_data_1701.csv')
PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')
OUTPUT_PLOT = os.path.join('plots', 'velocity_potential_fit.png')
C_LIGHT = 299792.458


def load_k_exp(default_k=4200.3659):
    if os.path.exists(PARAM_FILE):
        with open(PARAM_FILE, 'r', encoding='utf-8') as f:
            content = f.read()
        m = re.search(r"1\. Exponential Fit.*?K = ([\d\.]+)", content, re.S)
        if m:
            return float(m.group(1))
    return default_k


def main():
    df = pd.read_csv(INPUT_FILE)
    r_true = df['r_true_Mpc'].to_numpy(dtype=float)
    v0 = df['v0_derived_km_s'].to_numpy(dtype=float)

    K_exp = load_k_exp()
    H0_slope = C_LIGHT / K_exp

    fig, ax = plt.subplots(figsize=(10, 6.8))
    ax.scatter(r_true, v0, s=10, color='dimgray', alpha=0.25, label='Rectified Pantheon+ SNe Ia ($N = 1701$)')

    r_plot = np.linspace(0.0, r_true.max() * 1.12, 1000)
    v_exp = C_LIGHT * (1.0 - np.exp(-r_plot / K_exp))
    ax.plot(r_plot, v_exp, color='#1f5aa6', lw=2.8, label=f'Exponential Fit: $K = {K_exp:.1f}$ Mpc ($R^2 = 0.9929$)')

    v_tan = H0_slope * r_plot
    mask_tan = v_tan <= C_LIGHT * 1.18
    ax.plot(
        r_plot[mask_tan],
        v_tan[mask_tan],
        color='#2b8a3e',
        linestyle='--',
        lw=2.0,
        label=f'Origin Linear Tangent: $v_0 = (c/K)r$ ($c/K = {H0_slope:.2f}$ km/s/Mpc)',
    )

    ax.axhline(C_LIGHT, color='#b02a37', linestyle=':', lw=1.8, label=r'Causal Horizon Limit ($v_0 \rightarrow c$)')

    ax.set_xlabel('Rectified Radial Coordinate $r_{\mathrm{true}}$ (Mpc)', fontsize=12.5)
    ax.set_ylabel('Radial Free-Fall Velocity Scale $v_0$ (km/s)', fontsize=12.5)
    ax.set_title('Empirical Saturation of the Light-Cone Velocity Profile', fontsize=14, fontweight='bold')
    ax.set_xlim(0.0, r_true.max() * 1.12)
    ax.set_ylim(0.0, 345000.0)
    ax.legend(loc='lower right', frameon=True, fontsize=10.5)
    ax.grid(True, alpha=0.28)

    os.makedirs('plots', exist_ok=True)
    fig.tight_layout()
    fig.savefig(OUTPUT_PLOT, dpi=300)
    plt.close(fig)
    print(f"Saved {OUTPUT_PLOT}")


if __name__ == '__main__':
    main()
