import os
import re
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import interp1d

RAW_FILE = os.path.join('data', 'Pantheon+SH0ES.dat')
PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')
OUTPUT_PLOT = os.path.join('plots', 'hubble_residuals_bridge.png')
C_LIGHT = 299792.458


def load_k_exp(default_k=4200.3659):
    if os.path.exists(PARAM_FILE):
        with open(PARAM_FILE, 'r', encoding='utf-8') as f:
            txt = f.read()
        m = re.search(r"1\. Exponential Fit.*?K = ([\d\.]+)", txt, re.S)
        if m:
            return float(m.group(1))
    return default_k


def mu_cle(z_vals, K):
    r_opt = K * (0.5 * z_vals + 0.25 * np.log(2.0 * z_vals + 1.0))
    return 5.0 * np.log10((1.0 + z_vals) * r_opt) + 25.0


def mu_n1_log(z_vals, K):
    return 5.0 * np.log10((1.0 + z_vals) * K * np.log(1.0 + z_vals)) + 25.0


def mu_linear(z_vals, K):
    return 5.0 * np.log10(K * z_vals) + 25.0


def mu_lcdm_1p(z_vals, H0=73.363, Om=0.315):
    z_grid = np.linspace(0.0, float(np.max(z_vals)) * 1.05, 4000)
    e_inv = 1.0 / np.sqrt(Om * (1.0 + z_grid) ** 3 + (1.0 - Om))
    dc = (C_LIGHT / H0) * cumulative_trapezoid(e_inv, z_grid, initial=0.0)
    dL = interp1d(z_grid, dc, kind='cubic')(z_vals) * (1.0 + z_vals)
    return 5.0 * np.log10(np.maximum(dL, 1e-12)) + 25.0


def main():
    df = pd.read_csv(RAW_FILE, sep=r'\s+', comment='#')
    df = df[df['zHD'] > 0.001].copy()
    z_data = df['zHD'].to_numpy(dtype=float)
    mu_data = df['MU_SH0ES'].to_numpy(dtype=float)

    K_exp = load_k_exp()
    z_smooth = np.logspace(np.log10(0.0012), np.log10(z_data.max() * 1.03), 300)

    signal_obs = mu_data - mu_linear(z_data, K_exp)
    curve_cle_vs_lin = mu_cle(z_smooth, K_exp) - mu_linear(z_smooth, K_exp)
    curve_n1_vs_lin = mu_n1_log(z_smooth, K_exp) - mu_linear(z_smooth, K_exp)

    residuals_cle = mu_data - mu_cle(z_data, K_exp)
    curve_lcdm_vs_cle = mu_lcdm_1p(z_smooth) - mu_cle(z_smooth, K_exp)

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(10.2, 10.2), sharex=True)
    plt.subplots_adjust(hspace=0.08)

    ax1.scatter(z_data, signal_obs, s=14, color='dimgray', alpha=0.26, label='Pantheon+ Departures ($\mu_{\mathrm{obs}} - \mu_{\mathrm{linear}}$)')
    ax1.plot(z_smooth, curve_cle_vs_lin, color='#1f5aa6', lw=2.8, label=f'Refractive Exponential ($n > 1$, $K = {K_exp:.0f}$ Mpc)')
    ax1.plot(z_smooth, curve_n1_vs_lin, color='#e67700', linestyle='--', lw=2.2, label='Un-lensed Logarithmic Baseline ($n = 1$; gap $= \Delta\mu_{\mathrm{lens}}$)')
    ax1.axhline(0.0, color='black', lw=1.0, linestyle=':')
    ax1.set_ylabel('$\mu - \mu_{\mathrm{linear}}$ (mag)', fontsize=12.5)
    ax1.set_title('Longitudinal Optical-Path Dimming and Pantheon+ Hubble Residuals', fontsize=13.5, fontweight='bold')
    ax1.legend(loc='upper left', fontsize=10.2, frameon=True)
    ax1.grid(True, alpha=0.28)

    ax2.scatter(z_data, residuals_cle, s=14, color='#2b6cb0', alpha=0.28, label='De-lensed Residuals ($\mu_{\mathrm{obs}} - \mu_{\mathrm{CLE}}$)')
    ax2.plot(z_smooth, curve_lcdm_vs_cle, color='#c92a2a', linestyle='--', lw=2.0, label='1-Param Planck $\Lambda$CDM Offset ($\mu_{\Lambda\mathrm{CDM}} - \mu_{\mathrm{CLE}}$)')
    ax2.axhline(0.0, color='black', lw=1.5, linestyle='-')
    ax2.set_xscale('log')
    ax2.set_xlabel('Hubble-Diagram Redshift $z_{\mathrm{HD}}$', fontsize=12.5)
    ax2.set_ylabel('$\mu - \mu_{\mathrm{CLE}}$ (mag)', fontsize=12.5)
    ax2.set_ylim(-0.6, 0.6)
    ax2.legend(loc='lower left', fontsize=10.2, frameon=True)
    ax2.grid(True, alpha=0.28)

    os.makedirs('plots', exist_ok=True)
    fig.savefig(OUTPUT_PLOT, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f"Saved {OUTPUT_PLOT}")


if __name__ == '__main__':
    main()
