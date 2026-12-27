import os
import re
import numpy as np
from scipy.integrate import quad

C_LIGHT = 299792.458
MPC_TO_KM = 3.0856775814913673e19
SEC_TO_GYR = 1.0 / (365.25 * 24.0 * 3600.0 * 1e9)
SEC_TO_MYR = 1.0 / (365.25 * 24.0 * 3600.0 * 1e6)

PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')
OUT_FILE = os.path.join('produced', 'appendix_D_time_dilation.txt')


def load_fitted_params():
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


def age_planck_lcdm_myr(z_val, H0=67.4, Om=0.315):
    val, _ = quad(lambda zp: 1.0 / ((1.0 + zp) * np.sqrt(Om * (1.0 + zp) ** 3 + (1.0 - Om))), z_val, np.inf)
    return val * (MPC_TO_KM / H0) * SEC_TO_MYR


def main():
    K_EXP, K_SIG, ETA_SIG = load_fitted_params()

    # Exact closed-form & quadrature check for Exponential profile
    tau0_gyr = (K_EXP * MPC_TO_KM / C_LIGHT) * SEC_TO_GYR
    tau14_myr = (tau0_gyr * 1000.0) / 15.0
    tau20_myr = (tau0_gyr * 1000.0) / 21.0
    win_exp_myr = tau14_myr - tau20_myr
    lookback14_gyr = tau0_gyr * (14.0 / 15.0)
    r14_exp = K_EXP * np.log(15.0)
    r20_exp = K_EXP * np.log(21.0)
    ropt14_exp = K_EXP * (0.5 * 14.0 + 0.25 * np.log(29.0))

    # Planck 2018 Flat LambdaCDM (H0 = 67.4 km/s/Mpc, Om = 0.315)
    t14_lcdm = age_planck_lcdm_myr(14.0)
    t20_lcdm = age_planck_lcdm_myr(20.0)
    win_lcdm = t14_lcdm - t20_lcdm

    # Sigmoidal tail integral check
    r14_sig = K_SIG * (14.0 ** (1.0 / ETA_SIG))
    r20_sig = K_SIG * (20.0 ** (1.0 / ETA_SIG))
    sig_age14_raw, _ = quad(
        lambda u: (4.0 * r14_sig / (u ** 5)) / (C_LIGHT * (1.0 + ((r14_sig / (u ** 4)) / K_SIG) ** ETA_SIG)),
        0.0,
        1.0,
    )
    sig_age14_gyr = sig_age14_raw * MPC_TO_KM * SEC_TO_GYR
    sig_lb14_raw, _ = quad(lambda r: 1.0 / (C_LIGHT * (1.0 + (r / K_SIG) ** ETA_SIG)), 0.0, r14_sig)
    sig_tau0_gyr = sig_age14_gyr + sig_lb14_raw * MPC_TO_KM * SEC_TO_GYR

    report = f"""--- APPENDIX D: HIGH-REDSHIFT LIGHT-CONE CHRONOMETER (v3.0) ---
Parameters Loaded: K_EXP = {K_EXP:.4f} Mpc, K_SIG = {K_SIG:.4f} Mpc, ETA_SIG = {ETA_SIG:.4f}

[1. Empirical Exponential Profile: tau(z) = (K/c) / (1 + z)]
  r_true(z=20) = {r20_exp:.1f} Mpc | r_true(z=14) = {r14_exp:.1f} Mpc | r_opt(z=14) = {ropt14_exp:.1f} Mpc
  Present Baseline Scale tau_0 = K/c      : {tau0_gyr:.2f} Gyr
  Effective Look-Back Time to z=14        : {lookback14_gyr:.2f} Gyr
  Effective Proper Age at z=20            : {tau20_myr:.1f} Myr
  Effective Proper Age at z=14            : {tau14_myr:.1f} Myr
  Evolutionary Window (z=20 -> z=14)      : {win_exp_myr:.1f} Myr

[2. Planck 2018 Flat LambdaCDM Baseline (H0 = 67.4 km/s/Mpc, Om = 0.315)]
  Cosmic Age at z=20                      : {t20_lcdm:.1f} Myr
  Cosmic Age at z=14                      : {t14_lcdm:.1f} Myr
  Evolutionary Window (z=20 -> z=14)      : {win_lcdm:.1f} Myr
  Window Expansion Factor (Exp / LCDM)    : {win_exp_myr / win_lcdm:.2f}x
  Cumulative Age Factor at z=14           : {tau14_myr / t14_lcdm:.2f}x

[3. Sigmoidal Tail Divergence Check (eta = {ETA_SIG:.4f})]
  r_true(z=20) = {r20_sig:.1f} Mpc | r_true(z=14) = {r14_sig:.1f} Mpc
  Tail Integral Age at z=14               : {sig_age14_gyr:.2f} Gyr (Sum-rule tau_0 = {sig_tau0_gyr:.2f} Gyr -> disfavored)
"""
    os.makedirs('produced', exist_ok=True)
    with open(OUT_FILE, 'w', encoding='utf-8') as f:
        f.write(report)
    print(report)


if __name__ == '__main__':
    main()
