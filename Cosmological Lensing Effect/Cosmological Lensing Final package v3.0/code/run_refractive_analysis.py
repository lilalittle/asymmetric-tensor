import os
import re
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import interp1d
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import minimize

C_KM_S = 299792.458
RAW_FILE = os.path.join('data', 'Pantheon+SH0ES.dat')
COV_FILE = os.path.join('data', 'Pantheon+SH0ES_STAT+SYS.cov')
REFINED_FILE = os.path.join('produced', 'refined_actual_data_1701.csv')
PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')
OUT_REPORT = os.path.join('produced', 'appendix_C_chi2_comparison.txt')
OUT_PLOT = os.path.join('plots', 'robustness_comparison_final.png')


def load_inverse_params():
    k_exp, k_sig, eta_sig = 4200.3659, 3028.6285, 1.1775
    if os.path.exists(PARAM_FILE):
        with open(PARAM_FILE, 'r', encoding='utf-8') as f:
            txt = f.read()
        m1 = re.search(r"1\. Exponential Fit.*?K = ([\d\.]+)", txt, re.S)
        if m1:
            k_exp = float(m1.group(1))
        m2 = re.search(r"2\. Sigmoidal Fit.*?K = ([\d\.]+).*?eta = ([\d\.]+)", txt, re.S)
        if m2:
            k_sig, eta_sig = float(m2.group(1)), float(m2.group(2))
    return k_exp, k_sig, eta_sig


def load_full_covariance(n_total):
    if not os.path.exists(COV_FILE):
        return None
    vals = np.fromfile(COV_FILE, sep=' ')
    if len(vals) == n_total * n_total + 1 and int(round(vals[0])) == n_total:
        mat = vals[1:].reshape((n_total, n_total))
    elif len(vals) == n_total * n_total:
        mat = vals.reshape((n_total, n_total))
    else:
        raise ValueError(f"Unexpected covariance entry count {len(vals)} in {COV_FILE}")
    # Symmetrize 8-decimal ASCII rounding differences (max |C - C.T| = 3e-8)
    return 0.5 * (mat + mat.T)


def mu_lcdm(z_vals, H0, Om):
    z_grid = np.linspace(0.0, float(np.max(z_vals)) * 1.05, 5000)
    e_inv = 1.0 / np.sqrt(Om * (1.0 + z_grid) ** 3 + (1.0 - Om))
    dc = (C_KM_S / H0) * cumulative_trapezoid(e_inv, z_grid, initial=0.0)
    dL = interp1d(z_grid, dc, kind='cubic')(z_vals) * (1.0 + z_vals)
    return 5.0 * np.log10(np.maximum(dL, 1e-12)) + 25.0


def mu_sigmoidal_cle(z_vals, K, eta):
    r_grid = np.linspace(0.0, 25000.0, 3000)
    ratio = (r_grid / K) ** eta
    v_grid = C_KM_S * (ratio / (1.0 + ratio))
    beta2 = np.minimum((v_grid / C_KM_S) ** 2, 1.0 - 1e-12)
    d_opt = cumulative_trapezoid(1.0 / (1.0 - beta2), r_grid, initial=0.0)
    z_grid = (v_grid / C_KM_S) / np.maximum(1.0 - v_grid / C_KM_S, 1e-12)
    r_opt_vals = interp1d(z_grid, d_opt, kind='linear', fill_value='extrapolate')(z_vals)
    return 5.0 * np.log10(np.maximum((1.0 + z_vals) * r_opt_vals, 1e-12)) + 25.0


def evaluate_cut(df_sub, label, k_exp_inv, cov_sub=None):
    z = df_sub['zHD'].to_numpy(dtype=float)
    mu = df_sub['MU_SH0ES'].to_numpy(dtype=float)
    err = df_sub['MU_SH0ES_ERR_DIAG'].to_numpy(dtype=float)
    N = len(z)
    lnN = float(np.log(N))

    if cov_sub is not None:
        cho = cho_factor(cov_sub, lower=True)
        ones = np.ones(N)
        cinv_ones = cho_solve(cho, ones)
        denom_ones = float(ones @ cinv_ones)

        def chi2_fn(pred):
            diff = mu - pred
            return float(diff @ cho_solve(cho, diff))

        def fit_scale(f_z):
            base = 5.0 * np.log10(np.maximum(f_z, 1e-12)) + 25.0
            res0 = mu - base
            shift = float(ones @ cho_solve(cho, res0)) / denom_ones
            K_opt = 10.0 ** (shift / 5.0)
            c2 = chi2_fn(base + shift)
            return K_opt, C_KM_S / K_opt, c2
    else:
        w = 1.0 / (err ** 2)
        w_sum = float(np.sum(w))

        def chi2_fn(pred):
            return float(np.sum(w * (mu - pred) ** 2))

        def fit_scale(f_z):
            base = 5.0 * np.log10(np.maximum(f_z, 1e-12)) + 25.0
            shift = float(np.sum(w * (mu - base))) / w_sum
            K_opt = 10.0 ** (shift / 5.0)
            c2 = chi2_fn(base + shift)
            return K_opt, C_KM_S / K_opt, c2

    f_cle = (1.0 + z) * (0.5 * z + 0.25 * np.log(2.0 * z + 1.0))
    f_milne = z * (1.0 + 0.5 * z)
    f_n1 = (1.0 + z) * np.log(1.0 + z)
    f_lin = z
    f_areal = ((1.0 + z) ** 2) * np.log(1.0 + z)

    K_cle, H0_cle, c2_cle = fit_scale(f_cle)
    c2_cle_inv = chi2_fn(5.0 * np.log10(k_exp_inv * f_cle) + 25.0)
    K_milne, H0_milne, c2_milne = fit_scale(f_milne)
    K_n1, H0_n1, c2_n1 = fit_scale(f_n1)
    K_lin, H0_lin, c2_lin = fit_scale(f_lin)
    K_areal, H0_areal, c2_areal = fit_scale(f_areal)

    res_1p = minimize(lambda p: chi2_fn(mu_lcdm(z, p[0], 0.315)), [73.3], method='Nelder-Mead', options={'xatol': 1e-8, 'fatol': 1e-8})
    H0_1p, c2_1p = float(res_1p.x[0]), float(res_1p.fun)

    res_2p = minimize(
        lambda p: chi2_fn(mu_lcdm(z, p[0], p[1])) if (0.01 < p[1] < 0.99 and 45.0 < p[0] < 95.0) else 1e12,
        [73.0, 0.35],
        method='Nelder-Mead',
        options={'xatol': 1e-8, 'fatol': 1e-8},
    )
    H0_2p, Om_2p, c2_2p = float(res_2p.x[0]), float(res_2p.x[1]), float(res_2p.fun)

    res_sig = minimize(
        lambda p: chi2_fn(mu_sigmoidal_cle(z, p[0], p[1])) if (p[0] > 1000.0 and 0.1 < p[1] < 3.0) else 1e12,
        [3379.0, 1.06],
        method='Nelder-Mead',
        options={'xatol': 1e-5, 'fatol': 1e-5},
    )
    K_sig_f, eta_sig_f, c2_sig_f = float(res_sig.x[0]), float(res_sig.x[1]), float(res_sig.fun)

    err_mode = "FULL STAT+SYS COVARIANCE" if cov_sub is not None else "DIAGONAL MU_SH0ES_ERR_DIAG"
    lines = [
        f"=== {label} (N = {N}, {err_mode}) ===",
        f"  1. Refractive Exponential (Forward, k=1) : K={K_cle:7.2f} Mpc (c/K={H0_cle:5.2f}) | chi2={c2_cle:8.2f} (dof={c2_cle/(N-1):.4f}) | BIC={c2_cle+lnN:8.2f}",
        f"  2. Refractive Exponential (Inverse, k=1) : K={k_exp_inv:7.2f} Mpc (c/K={C_KM_S/k_exp_inv:5.2f}) | chi2={c2_cle_inv:8.2f} (dof={c2_cle_inv/(N-1):.4f}) | BIC={c2_cle_inv+lnN:8.2f}",
        f"  3. Refractive Sigmoidal   (Forward, k=2) : K={K_sig_f:7.2f} Mpc, eta={eta_sig_f:.4f} | chi2={c2_sig_f:8.2f} (dof={c2_sig_f/(N-2):.4f}) | BIC={c2_sig_f+2*lnN:8.2f}",
        f"  4. Milne Baseline dL=Kz(1+z/2)     (k=1) : K={K_milne:7.2f} Mpc (c/K={H0_milne:5.2f}) | chi2={c2_milne:8.2f} (dof={c2_milne/(N-1):.4f}) | BIC={c2_milne+lnN:8.2f}",
        f"  5. Un-lensed Logarithmic (n=1)     (k=1) : K={K_n1:7.2f} Mpc (c/K={H0_n1:5.2f}) | chi2={c2_n1:8.2f} (dof={c2_n1/(N-1):.4f}) | BIC={c2_n1+lnN:8.2f}",
        f"  6. Un-lensed Linear Hubble Law     (k=1) : K={K_lin:7.2f} Mpc (H0 ={H0_lin:5.2f}) | chi2={c2_lin:8.2f} (dof={c2_lin/(N-1):.4f}) | BIC={c2_lin+lnN:8.2f}",
        f"  7. Areal-Metric Geodesic (1+z)^2 r (k=1) : K={K_areal:7.2f} Mpc (c/K={H0_areal:5.2f}) | chi2={c2_areal:8.2f} (dof={c2_areal/(N-1):.4f}) | BIC={c2_areal+lnN:8.2f}",
        f"  8. Flat LambdaCDM (Om=0.315 fixed, k=1)  : H0={H0_1p:6.2f} km/s/Mpc         | chi2={c2_1p:8.2f} (dof={c2_1p/(N-1):.4f}) | BIC={c2_1p+lnN:8.2f}",
        f"  9. Flat LambdaCDM (2-Param Free,   k=2)  : H0={H0_2p:6.2f}, Om={Om_2p:.4f}       | chi2={c2_2p:8.2f} (dof={c2_2p/(N-2):.4f}) | BIC={c2_2p+2*lnN:8.2f}",
    ]
    return "\n".join(lines), (K_cle, K_sig_f, eta_sig_f, H0_1p)


def evaluate_joint_shoes_likelihood(df_all, cov_full, k_exp_inv):
    """Official Pantheon+SH0ES joint likelihood (Brout et al. 2022, Riess et al. 2022):
    77 Cepheid calibrator rows (IS_CALIBRATOR == 1) anchored to CEPH_DIST + M_B,
    and 1580 Hubble-flow rows (IS_CALIBRATOR == 0, zHD > 0.01) evaluated against mu_model(zHD) + M_B.
    """
    mask = ((df_all['IS_CALIBRATOR'] == 1) | (df_all['zHD'] > 0.01)).to_numpy()
    sub = df_all[mask]
    cov_sub = cov_full[np.ix_(mask, mask)]
    cho = cho_factor(cov_sub, lower=True)

    mb = sub['m_b_corr'].to_numpy(dtype=float)
    z = sub['zHD'].to_numpy(dtype=float)
    is_cal = (sub['IS_CALIBRATOR'] == 1).to_numpy()
    ceph = sub['CEPH_DIST'].to_numpy(dtype=float)
    N = len(sub)
    lnN = float(np.log(N))

    ones = np.ones(N)
    not_cal = (~is_cal).astype(float)
    X = np.column_stack([ones, not_cal])
    cov_lin = np.linalg.inv(X.T @ cho_solve(cho, X))
    denom_1 = float(ones @ cho_solve(cho, ones))

    def fit_joint_scale(f_z):
        base = np.where(is_cal, ceph, 5.0 * np.log10(np.maximum(f_z, 1e-12)) + 25.0)
        y = mb - base
        theta = cov_lin @ (X.T @ cho_solve(cho, y))
        MB_hat, shift_hat = float(theta[0]), float(theta[1])
        res = y - X @ theta
        c2 = float(res @ cho_solve(cho, res))
        K_hat = 10.0 ** (shift_hat / 5.0)
        sig_MB = float(np.sqrt(cov_lin[0, 0]))
        sig_shift = float(np.sqrt(cov_lin[1, 1]))
        sig_K = K_hat * (np.log(10.0) / 5.0) * sig_shift
        H0_hat = C_KM_S / K_hat
        sig_H0 = H0_hat * (np.log(10.0) / 5.0) * sig_shift
        return K_hat, sig_K, H0_hat, sig_H0, MB_hat, sig_MB, c2

    def eval_fixed_dist(mu_noncal):
        target = np.where(is_cal, ceph, mu_noncal)
        y = mb - target
        MB_hat = float(ones @ cho_solve(cho, y)) / denom_1
        res = y - MB_hat
        return MB_hat, float(res @ cho_solve(cho, res))

    f_cle = (1.0 + z) * (0.5 * z + 0.25 * np.log(2.0 * z + 1.0))
    f_milne = z * (1.0 + 0.5 * z)
    f_n1 = (1.0 + z) * np.log(1.0 + z)
    f_lin = z
    f_areal = ((1.0 + z) ** 2) * np.log(1.0 + z)

    K_cle, sK_cle, H0_cle, sH_cle, MB_cle, sMB_cle, c2_cle = fit_joint_scale(f_cle)
    MB_inv, c2_inv = eval_fixed_dist(5.0 * np.log10(k_exp_inv * f_cle) + 25.0)
    K_mil, sK_mil, H0_mil, sH_mil, MB_mil, _, c2_mil = fit_joint_scale(f_milne)
    K_n1, sK_n1, H0_n1, sH_n1, MB_n1, _, c2_n1 = fit_joint_scale(f_n1)
    K_lin, sK_lin, H0_lin, sH_lin, MB_lin, _, c2_lin = fit_joint_scale(f_lin)
    K_ar, sK_ar, H0_ar, sH_ar, MB_ar, _, c2_ar = fit_joint_scale(f_areal)

    res_sig = minimize(
        lambda p: eval_fixed_dist(mu_sigmoidal_cle(z, p[0], p[1]))[1] if (p[0] > 1000.0 and 0.1 < p[1] < 3.0) else 1e12,
        [3300.0, 1.07],
        method='Nelder-Mead',
        options={'xatol': 1e-5, 'fatol': 1e-5},
    )
    K_sig, eta_sig = float(res_sig.x[0]), float(res_sig.x[1])
    MB_sig, c2_sig = eval_fixed_dist(mu_sigmoidal_cle(z, K_sig, eta_sig))

    res_1p = minimize(lambda p: eval_fixed_dist(mu_lcdm(z, p[0], 0.315))[1], [73.6], method='Nelder-Mead', options={'xatol': 1e-8, 'fatol': 1e-8})
    H0_1p = float(res_1p.x[0])
    MB_1p, c2_1p = eval_fixed_dist(mu_lcdm(z, H0_1p, 0.315))
    eps = 1e-4
    J1 = np.column_stack([ones, np.where(is_cal, 0.0, (mu_lcdm(z, H0_1p + eps, 0.315) - mu_lcdm(z, H0_1p - eps, 0.315)) / (2.0 * eps))])
    sH_1p = float(np.sqrt(np.linalg.inv(J1.T @ cho_solve(cho, J1))[1, 1]))

    res_2p = minimize(
        lambda p: eval_fixed_dist(mu_lcdm(z, p[0], p[1]))[1] if (0.01 < p[1] < 0.99 and 45.0 < p[0] < 95.0) else 1e12,
        [73.5, 0.33],
        method='Nelder-Mead',
        options={'xatol': 1e-8, 'fatol': 1e-8},
    )
    H0_2p, Om_2p = float(res_2p.x[0]), float(res_2p.x[1])
    MB_2p, c2_2p = eval_fixed_dist(mu_lcdm(z, H0_2p, Om_2p))
    J2 = np.column_stack([
        ones,
        np.where(is_cal, 0.0, (mu_lcdm(z, H0_2p + eps, Om_2p) - mu_lcdm(z, H0_2p - eps, Om_2p)) / (2.0 * eps)),
        np.where(is_cal, 0.0, (mu_lcdm(z, H0_2p, Om_2p + eps) - mu_lcdm(z, H0_2p, Om_2p - eps)) / (2.0 * eps)),
    ])
    cov2 = np.linalg.inv(J2.T @ cho_solve(cho, J2))
    sH_2p, sOm_2p = float(np.sqrt(cov2[1, 1])), float(np.sqrt(cov2[2, 2]))

    lines = [
        f"=== Joint SH0ES Cepheid + Hubble Flow (77 CEPH_DIST + 1580 zHD>0.01, N = {N}, FULL STAT+SYS, M_B profiled) ===",
        f"  1. Refractive Exponential (Forward, k=2) : K={K_cle:7.2f}+/-{sK_cle:5.2f} Mpc (c/K={H0_cle:5.2f}+/-{sH_cle:4.2f}), M_B={MB_cle:.4f}+/-{sMB_cle:.4f} | chi2={c2_cle:8.2f} (dof={c2_cle/(N-2):.4f}) | BIC={c2_cle+2*lnN:8.2f}",
        f"  2. Refractive Exponential (K_inv,   k=1) : K={k_exp_inv:7.2f} fixed (c/K={C_KM_S/k_exp_inv:5.2f}),       M_B={MB_inv:.4f}          | chi2={c2_inv:8.2f} (dof={c2_inv/(N-1):.4f}) | BIC={c2_inv+1*lnN:8.2f}",
        f"  3. Refractive Sigmoidal   (Forward, k=3) : K={K_sig:7.2f} Mpc, eta={eta_sig:.4f},             M_B={MB_sig:.4f}          | chi2={c2_sig:8.2f} (dof={c2_sig/(N-3):.4f}) | BIC={c2_sig+3*lnN:8.2f}",
        f"  4. Milne Baseline dL=Kz(1+z/2)     (k=2) : K={K_mil:7.2f}+/-{sK_mil:5.2f} Mpc (c/K={H0_mil:5.2f}+/-{sH_mil:4.2f}), M_B={MB_mil:.4f}          | chi2={c2_mil:8.2f} (dof={c2_mil/(N-2):.4f}) | BIC={c2_mil+2*lnN:8.2f}",
        f"  5. Un-lensed Logarithmic (n=1)     (k=2) : K={K_n1:7.2f}+/-{sK_n1:5.2f} Mpc (c/K={H0_n1:5.2f}+/-{sH_n1:4.2f}), M_B={MB_n1:.4f}          | chi2={c2_n1:8.2f} (dof={c2_n1/(N-2):.4f}) | BIC={c2_n1+2*lnN:8.2f}",
        f"  6. Un-lensed Linear Hubble Law     (k=2) : K={K_lin:7.2f}+/-{sK_lin:5.2f} Mpc (H0 ={H0_lin:5.2f}+/-{sH_lin:4.2f}), M_B={MB_lin:.4f}          | chi2={c2_lin:8.2f} (dof={c2_lin/(N-2):.4f}) | BIC={c2_lin+2*lnN:8.2f}",
        f"  7. Areal-Metric Geodesic (1+z)^2 r (k=2) : K={K_ar:7.2f}+/-{sK_ar:5.2f} Mpc (c/K={H0_ar:5.2f}+/-{sH_ar:4.2f}), M_B={MB_ar:.4f}          | chi2={c2_ar:8.2f} (dof={c2_ar/(N-2):.4f}) | BIC={c2_ar+2*lnN:8.2f}",
        f"  8. Flat LambdaCDM (Om=0.315 fixed, k=2)  : H0={H0_1p:5.2f}+/-{sH_1p:4.2f} km/s/Mpc,                  M_B={MB_1p:.4f}          | chi2={c2_1p:8.2f} (dof={c2_1p/(N-2):.4f}) | BIC={c2_1p+2*lnN:8.2f}",
        f"  9. Flat LambdaCDM (2-Param Free,   k=3)  : H0={H0_2p:5.2f}+/-{sH_2p:4.2f}, Om={Om_2p:.4f}+/-{sOm_2p:.4f},    M_B={MB_2p:.4f}          | chi2={c2_2p:8.2f} (dof={c2_2p/(N-3):.4f}) | BIC={c2_2p+3*lnN:8.2f}",
    ]
    return "\n".join(lines), K_cle


def main():
    df_all = pd.read_csv(RAW_FILE, sep=r'\s+', comment='#')
    k_exp_inv, k_sig_inv, eta_sig_inv = load_inverse_params()
    cov_full = load_full_covariance(len(df_all))

    blocks = ["--- APPENDIX C: ROBUSTNESS & MODEL BENCHMARK SUITE (v3.0) ---"]
    m_full = (df_all['zHD'] > 0.001).to_numpy()
    m_hf = (df_all['zHD'] > 0.01).to_numpy()
    m_hf_nocal = ((df_all['zHD'] > 0.01) & (df_all['IS_CALIBRATOR'] == 0)).to_numpy()

    txt_d1, fwd_params = evaluate_cut(df_all[m_full], "Full Sample (zHD > 0.001)", k_exp_inv, None)
    txt_d2, _ = evaluate_cut(df_all[m_hf], "Hubble-Flow Cut (zHD > 0.01)", k_exp_inv, None)
    txt_d3, _ = evaluate_cut(df_all[m_hf_nocal], "Non-Calibrator Hubble Flow (zHD > 0.01, IS_CALIBRATOR == 0)", k_exp_inv, None)
    blocks.extend([txt_d1, txt_d2, txt_d3])

    K_cle_cov_hf = None
    if cov_full is not None:
        txt_c_nocal, cov_hf_params = evaluate_cut(
            df_all[m_hf_nocal],
            "Non-Calibrator Hubble Flow (zHD > 0.01, IS_CALIBRATOR == 0)",
            k_exp_inv,
            cov_full[np.ix_(m_hf_nocal, m_hf_nocal)],
        )
        K_cle_cov_hf = cov_hf_params[0]
        txt_c_hf, _ = evaluate_cut(
            df_all[m_hf],
            "Hubble-Flow Cut (zHD > 0.01)",
            k_exp_inv,
            cov_full[np.ix_(m_hf, m_hf)],
        )
        txt_c_joint, _ = evaluate_joint_shoes_likelihood(df_all, cov_full, k_exp_inv)
        txt_c_full, _ = evaluate_cut(
            df_all[m_full],
            "Direct MU_SH0ES Full Sample (zHD > 0.001, unanchored z<0.01 calibrators)",
            k_exp_inv,
            cov_full[np.ix_(m_full, m_full)],
        )
        blocks.extend([txt_c_nocal, txt_c_hf, txt_c_joint, txt_c_full])
    else:
        blocks.append("Note: data/Pantheon+SH0ES_STAT+SYS.cov not present in data/; ran diagonal MU_SH0ES_ERR_DIAG benchmarks.")

    # SH0ES zero-point M_B calibration check (Section 3.4)
    df_f = df_all[m_full]
    z_f = df_f['zHD'].to_numpy(dtype=float)
    w_f = 1.0 / (df_f['MU_SH0ES_ERR_DIAG'].to_numpy(dtype=float) ** 2)
    K_cle_fwd, K_sig_fwd, eta_sig_fwd, H0_lcdm_1p = fwd_params
    mu_mock = mu_lcdm(z_f, H0_lcdm_1p, 0.315)
    base_cle = 5.0 * np.log10((1.0 + z_f) * (0.5 * z_f + 0.25 * np.log(2.0 * z_f + 1.0))) + 25.0
    shift_mock = float(np.sum(w_f * (mu_mock - base_cle)) / np.sum(w_f))
    K_mock = 10.0 ** (shift_mock / 5.0)
    blocks.append(
        f"=== Section 3.4 SH0ES Zero-Point Calibration Check ===\n"
        f"  m_b_corr - MU_SH0ES constant offset = {(df_f['m_b_corr'] - df_f['MU_SH0ES']).mean():.4f} mag (std = {(df_f['m_b_corr'] - df_f['MU_SH0ES']).std():.6f})\n"
        f"  Noiseless Flat-LambdaCDM Mock (H0={H0_lcdm_1p:.2f}, Om=0.315) fitted with CLE recovers: K_mock = {K_mock:.2f} Mpc (c/K = {C_KM_S/K_mock:.2f} km/s/Mpc)"
    )

    report_str = "\n\n".join(blocks) + "\n"
    os.makedirs('produced', exist_ok=True)
    with open(OUT_REPORT, 'w', encoding='utf-8') as f:
        f.write(report_str)
    print(report_str)

    # Generate Figure 2 (Robustness Comparison)
    df_ref = pd.read_csv(REFINED_FILE)
    r_cloud = df_ref['r_true_Mpc'].to_numpy(dtype=float)
    v_cloud = df_ref['v0_derived_km_s'].to_numpy(dtype=float)
    r_line = np.linspace(0.0, r_cloud.max() * 1.1, 1000)

    v_exp_inv = C_KM_S * (1.0 - np.exp(-r_line / k_exp_inv))
    v_exp_fwd = C_KM_S * (1.0 - np.exp(-r_line / K_cle_fwd))
    v_sig_inv = C_KM_S * ((r_line / k_sig_inv) ** eta_sig_inv / (1.0 + (r_line / k_sig_inv) ** eta_sig_inv))
    v_sig_fwd = C_KM_S * ((r_line / K_sig_fwd) ** eta_sig_fwd / (1.0 + (r_line / K_sig_fwd) ** eta_sig_fwd))

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(10, 11.2))
    pct_diff = abs(k_exp_inv - K_cle_fwd) / k_exp_inv * 100.0

    ax1.scatter(r_cloud, v_cloud, s=10, color='dimgray', alpha=0.18, label='Rectified Pantheon+ Data ($N = 1701$)')
    ax1.plot(r_line, v_exp_inv, color='#1f5aa6', lw=2.8, label=f'Inverse Coordinate Fit ($K = {k_exp_inv:.1f}$ Mpc)')
    ax1.plot(r_line, v_exp_fwd, color='#00b4d8', linestyle='--', lw=2.6, label=f'Forward Diagonal $\min\,\chi^2$ ($K = {K_cle_fwd:.1f}$ Mpc, {pct_diff:.2f}% diff)')
    if K_cle_cov_hf is not None:
        pct_cov = abs(k_exp_inv - K_cle_cov_hf) / k_exp_inv * 100.0
        v_exp_cov = C_KM_S * (1.0 - np.exp(-r_line / K_cle_cov_hf))
        ax1.plot(r_line, v_exp_cov, color='#2b8a3e', linestyle=':', lw=2.6, label=f'Full STAT+SYS Cholesky $\min\,\chi^2$ ($K = {K_cle_cov_hf:.1f}$ Mpc, {pct_cov:.2f}% diff)')
    ax1.set_title('Panel A: Exponential Saturation Profile Robustness ($k = 1$)', fontsize=13, fontweight='bold')
    ax1.set_ylabel('Radial Free-Fall Velocity $v_0$ (km/s)', fontsize=11.5)
    ax1.legend(loc='lower right', fontsize=10.2)
    ax1.grid(True, alpha=0.28)

    ax2.scatter(r_cloud, v_cloud, s=10, color='dimgray', alpha=0.18, label='Rectified Pantheon+ Data ($N = 1701$)')
    ax2.plot(r_line, v_sig_inv, color='#c92a2a', lw=2.8, label=f'Inverse Coordinate Fit ($K = {k_sig_inv:.1f}$ Mpc, $\eta = {eta_sig_inv:.2f}$)')
    ax2.plot(r_line, v_sig_fwd, color='#f08c00', linestyle='--', lw=2.6, label=f'Forward $\min\,\chi^2$ Fit ($K = {K_sig_fwd:.1f}$ Mpc, $\eta = {eta_sig_fwd:.2f}$)')
    ax2.set_title('Panel B: Sigmoidal Saturation Profile Comparison ($k = 2$)', fontsize=13, fontweight='bold')
    ax2.set_xlabel('Rectified Radial Coordinate $r_{\mathrm{true}}$ (Mpc)', fontsize=11.5)
    ax2.set_ylabel('Radial Free-Fall Velocity $v_0$ (km/s)', fontsize=11.5)
    ax2.legend(loc='lower right', fontsize=10.2)
    ax2.grid(True, alpha=0.28)

    os.makedirs('plots', exist_ok=True)
    fig.tight_layout()
    fig.savefig(OUT_PLOT, dpi=300)
    plt.close(fig)
    print(f"Saved {OUT_PLOT}")


if __name__ == '__main__':
    main()
