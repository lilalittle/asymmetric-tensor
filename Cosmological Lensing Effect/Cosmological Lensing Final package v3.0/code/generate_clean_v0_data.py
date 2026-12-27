import csv
import os
import numpy as np
import pandas as pd
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import interp1d
from scipy.optimize import brentq, curve_fit

INPUT_FILE = os.path.join('data', 'Pantheon+SH0ES.dat')
OUTPUT_FILE_PRED = os.path.join('produced', 'model_predictions_1701.csv')
OUTPUT_FILE_REFINED = os.path.join('produced', 'refined_actual_data_1701.csv')
PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')

C_LIGHT = 299792.458


def exponential_velocity(r, K):
    return C_LIGHT * (1.0 - np.exp(-r / K))


def sigmoidal_velocity(r, K, eta):
    ratio = (r / K) ** eta
    return C_LIGHT * (ratio / (1.0 + ratio))


def r_opt_exact_from_r(r, K):
    ez = np.exp(r / K)
    return K * (0.5 * (ez - 1.0) + 0.25 * np.log(2.0 * ez - 1.0))


def invert_ropt_brentq(r_opt_arr, K):
    r_true = np.empty_like(r_opt_arr)
    for idx, target in enumerate(r_opt_arr):
        r_true[idx] = brentq(
            lambda r: r_opt_exact_from_r(r, K) - target,
            0.0,
            target + 1.0,
            xtol=1e-10,
        )
    return r_true


def main():
    os.makedirs('produced', exist_ok=True)
    os.makedirs('plots', exist_ok=True)

    df = pd.read_csv(INPUT_FILE, sep=r'\s+', comment='#')
    df = df[df['zHD'] > 0.001].copy()

    z_obs = df['zHD'].to_numpy(dtype=float)
    mu_obs = df['MU_SH0ES'].to_numpy(dtype=float)
    N = len(z_obs)
    print(f"Loaded {N} Type Ia supernovae (zHD > 0.001) from {INPUT_FILE}.")

    # Step 1: Exact GR free-fall redshift inversion 1 + z = 1 / (1 - v0/c)
    z_clean = z_obs.copy()
    v0_derived_km_s = C_LIGHT * (z_clean / (1.0 + z_clean))

    # Step 2: Apparent Fermat optical coordinate r_opt = d_L / (1 + z)
    dL_Mpc = 10.0 ** ((mu_obs - 25.0) / 5.0)
    r_opt_Mpc = dL_Mpc / (1.0 + z_clean)

    # Step 3: Iterative Fermat optical rectification (exact brentq + 5000-pt quadrature cross-check)
    print("\n--- ITERATIVE OPTICAL RECTIFICATION (n = (1 - v0^2/c^2)^-1) ---")
    K_current = 4400.0
    tolerance = 0.5
    max_iter = 10
    iter_history = [K_current]

    for i in range(max_iter):
        r_true_rectified = invert_ropt_brentq(r_opt_Mpc, K_current)
        popt, _ = curve_fit(exponential_velocity, r_true_rectified, v0_derived_km_s, p0=[K_current])
        K_new = float(popt[0])
        iter_history.append(K_new)
        diff = abs(K_new - K_current)
        print(f"Iteration {i+1}: K_in = {K_current:.4f} -> K_out = {K_new:.4f} Mpc (|dK| = {diff:.4f})")
        K_current = K_new
        if diff < tolerance:
            r_true_Mpc = invert_ropt_brentq(r_opt_Mpc, K_current)
            print(f"Converged! Physical Scale Length K = {K_current:.4f} Mpc")
            break
    else:
        r_true_Mpc = r_true_rectified

    # Cross-check against 5,000-point trapezoidal grid
    r_grid = np.linspace(0.0, 25000.0, 5000)
    v_grid = exponential_velocity(r_grid, K_current)
    n_grid = 1.0 / (1.0 - np.minimum((v_grid / C_LIGHT) ** 2, 1.0 - 1e-12))
    d_opt_grid = cumulative_trapezoid(n_grid, r_grid, initial=0.0)
    r_true_trapz = interp1d(d_opt_grid, r_grid, kind='linear', fill_value='extrapolate')(r_opt_Mpc)
    max_grid_diff = float(np.max(np.abs(r_true_Mpc - r_true_trapz)))
    print(f"Quadrature cross-check: max |r_true(brentq) - r_true(5000-pt trapz)| = {max_grid_diff:.6f} Mpc")

    # Export Dataset 1 and Dataset 2
    pd.DataFrame({
        'z_obs': z_obs,
        'mu_obs': mu_obs,
        'dL_Mpc': dL_Mpc,
        'r_opt_Mpc': r_opt_Mpc,
    }).to_csv(OUTPUT_FILE_PRED, index=False)

    pd.DataFrame({
        'z_obs': z_obs,
        'mu_obs': mu_obs,
        'z_clean': z_clean,
        'v0_derived_km_s': v0_derived_km_s,
        'r_opt_Mpc': r_opt_Mpc,
        'r_true_Mpc': r_true_Mpc,
    }).to_csv(OUTPUT_FILE_REFINED, index=False)

    # Fit candidate profiles & compute R^2
    popt_sig, _ = curve_fit(sigmoidal_velocity, r_true_Mpc, v0_derived_km_s, p0=[3000.0, 1.1])
    K_sig, eta_sig = float(popt_sig[0]), float(popt_sig[1])

    ss_tot = float(np.sum((v0_derived_km_s - np.mean(v0_derived_km_s)) ** 2))
    r2_exp = 1.0 - float(np.sum((v0_derived_km_s - exponential_velocity(r_true_Mpc, K_current)) ** 2)) / ss_tot
    r2_sig = 1.0 - float(np.sum((v0_derived_km_s - sigmoidal_velocity(r_true_Mpc, K_sig, eta_sig)) ** 2)) / ss_tot

    report = f"""--- APPENDIX A & B: RECTIFIED VELOCITY PROFILE PARAMETERS (v3.0, N = {N}) ---
Sample Ranges:
  z_obs      : {z_obs.min():.5f} to {z_obs.max():.5f} (mean = {z_obs.mean():.4f}, median = {np.median(z_obs):.4f})
  v0         : {v0_derived_km_s.min():.1f} to {v0_derived_km_s.max():.1f} km/s (mean = {v0_derived_km_s.mean():.1f} km/s)
  r_opt      : {r_opt_Mpc.min():.2f} to {r_opt_Mpc.max():.2f} Mpc (mean = {r_opt_Mpc.mean():.2f} Mpc)
  r_true     : {r_true_Mpc.min():.2f} to {r_true_Mpc.max():.2f} Mpc (mean = {r_true_Mpc.mean():.2f} Mpc)
  Iterations : {' -> '.join(f'{x:.2f}' for x in iter_history)} Mpc

1. Exponential Fit (k = 1): v0(r) = c * (1 - exp(-r / K))
   K = {K_current:.4f} Mpc
   Origin Slope c/K = {C_LIGHT / K_current:.2f} km/s/Mpc
   R^2 = {r2_exp:.4f}

2. Sigmoidal Fit (k = 2): v0(r) = c * (r / K)^eta / (1 + (r / K)^eta)
   K = {K_sig:.4f} Mpc
   eta = {eta_sig:.4f}
   Scale Ratio c/K = {C_LIGHT / K_sig:.2f} km/s/Mpc
   R^2 = {r2_sig:.4f}
"""
    with open(PARAM_FILE, 'w', encoding='utf-8') as f:
        f.write(report)
    print(report)


if __name__ == '__main__':
    main()
