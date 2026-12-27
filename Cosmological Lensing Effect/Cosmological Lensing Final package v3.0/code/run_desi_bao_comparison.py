import os
import re
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
from scipy.integrate import quad
from scipy.optimize import minimize

C_KM_S = 299792.458
RD_PLANCK = 147.09
DESI_CSV = os.path.join('data', 'desi_dr1_bao.csv')
PARAM_FILE = os.path.join('produced', 'appendix_B_fit_parameters.txt')
OUT_REPORT = os.path.join('produced', 'section_3_6_desi_bao_report.txt')
OUT_PLOT = os.path.join('plots', 'desi_dr1_bao_comparison.png')


def load_k_exp(default_k=4200.3659):
    if os.path.exists(PARAM_FILE):
        with open(PARAM_FILE, 'r', encoding='utf-8') as f:
            txt = f.read()
        m = re.search(r"1\. Exponential Fit.*?K = ([\d\.]+)", txt, re.S)
        if m:
            return float(m.group(1))
    return default_k


def f_opt(z):
    return 0.5 * z + 0.25 * np.log(2.0 * z + 1.0)


def lcdm_dimless(z, Om=0.315):
    dc, _ = quad(lambda zp: 1.0 / np.sqrt(Om * (1.0 + zp) ** 3 + (1.0 - Om)), 0.0, float(z))
    dh = 1.0 / np.sqrt(Om * (1.0 + z) ** 3 + (1.0 - Om))
    return dc, dh


def score_desi(df, scale_param, mode='cle_true', max_z=99.0):
    chi2_tot = 0.0
    chi2_dm = 0.0
    n_pts = 0
    n_dm = 0
    for _, row in df.iterrows():
        z = float(row['z_eff'])
        if z > max_z:
            continue
        if row['observable_type'] == '2D':
            dm_obs, s_dm = float(row['DM_over_rd']), float(row['DM_err'])
            dh_obs, s_dh = float(row['DH_over_rd']), float(row['DH_err'])
            rho = float(row['rho_DM_DH'])
            if mode == 'cle_true':
                dm_th = scale_param * f_opt(z)
                dh_th = scale_param / (1.0 + z)
            elif mode == 'cle_opt':
                dm_th = scale_param * f_opt(z)
                dh_th = scale_param * (1.0 + z) / (2.0 * z + 1.0)
            else:
                dc_l, dh_l = lcdm_dimless(z)
                dm_th = scale_param * dc_l
                dh_th = scale_param * dh_l
            chi2_dm += ((dm_obs - dm_th) / s_dm) ** 2
            n_dm += 1
            cov = np.array([[s_dm ** 2, rho * s_dm * s_dh], [rho * s_dm * s_dh, s_dh ** 2]])
            diff = np.array([dm_obs - dm_th, dh_obs - dh_th])
            chi2_tot += float(diff @ np.linalg.inv(cov) @ diff)
            n_pts += 2
        else:
            dv_obs, s_dv = float(row['DV_over_rd']), float(row['DV_err'])
            if mode == 'cle_true':
                dm_th = scale_param * f_opt(z)
                dh_th = scale_param / (1.0 + z)
            elif mode == 'cle_opt':
                dm_th = scale_param * f_opt(z)
                dh_th = scale_param * (1.0 + z) / (2.0 * z + 1.0)
            else:
                dc_l, dh_l = lcdm_dimless(z)
                dm_th = scale_param * dc_l
                dh_th = scale_param * dh_l
            dv_th = (z * (dm_th ** 2) * dh_th) ** (1.0 / 3.0)
            chi2_tot += ((dv_obs - dv_th) / s_dv) ** 2
            n_pts += 1
    return chi2_tot, chi2_dm, n_pts, n_dm


def main():
    df = pd.read_csv(DESI_CSV)
    K_exp = load_k_exp()

    k_rd_pantheon = K_exp / RD_PLANCK
    c_h0rd_shoes = C_KM_S / (73.363 * RD_PLANCK)
    scale_planck = C_KM_S / (67.4 * RD_PLANCK)

    lines = ["--- SECTION 3.6: OFFICIAL DESI DR1 BAO BENCHMARK (v3.0, 12 DATA POINTS) ---"]
    lines.append("1. Calibration-Free Alcock-Paczynski Ratio F_AP = D_M / D_H:")
    df_2d = df[df['observable_type'] == '2D'].copy()
    for _, row in df_2d.iterrows():
        z = float(row['z_eff'])
        dm, s_dm = float(row['DM_over_rd']), float(row['DM_err'])
        dh, s_dh = float(row['DH_over_rd']), float(row['DH_err'])
        rho = float(row['rho_DM_DH'])
        fap_obs = dm / dh
        s_fap = fap_obs * np.sqrt((s_dm / dm) ** 2 + (s_dh / dh) ** 2 - 2.0 * rho * (s_dm / dm) * (s_dh / dh))
        fap_cle = (1.0 + z) * f_opt(z)
        dc_l, dh_l = lcdm_dimless(z)
        fap_lc = dc_l / dh_l
        lines.append(
            f"   {row['tracer']:9s} (z={z:.3f}): obs = {fap_obs:.3f} +/- {s_fap:.3f} | "
            f"CLE = {fap_cle:.3f} ({(fap_cle - fap_obs)/s_fap:+.2f} sigma) | "
            f"Flat LCDM = {fap_lc:.3f} ({(fap_lc - fap_obs)/s_fap:+.2f} sigma)"
        )

    lines.append("\n2. Matched Acoustic Scale Calibrations (Correlated 2x2 Covariances):")
    for cal_name, s_cle, s_lc in [
        ("Pantheon+/SH0ES + rd=147.09 Mpc", k_rd_pantheon, c_h0rd_shoes),
        ("Planck Acoustic Scale (30.24)", scale_planck, scale_planck),
    ]:
        c12_cle, cdm5_cle, _, _ = score_desi(df, s_cle, 'cle_true', 99.0)
        c10_cle, cdm4_cle, _, _ = score_desi(df, s_cle, 'cle_true', 1.5)
        c12_opt, _, _, _ = score_desi(df, s_cle, 'cle_opt', 99.0)
        c12_lc, cdm5_lc, _, _ = score_desi(df, s_lc, 'lcdm', 99.0)
        c10_lc, cdm4_lc, _, _ = score_desi(df, s_lc, 'lcdm', 1.5)
        lines.append(f"   [{cal_name}]")
        lines.append(f"     CLE (K/rd={s_cle:.2f}, DH_true) : z<=1.5 DM(4) chi2={cdm4_cle:5.2f}, tot(10)={c10_cle:6.2f} | All(12) chi2={c12_cle:6.2f}, DM(5)={cdm5_cle:6.2f}")
        lines.append(f"     CLE (K/rd={s_cle:.2f}, DH_opt ) : All(12) chi2={c12_opt:7.2f}")
        lines.append(f"     Flat LCDM (c/H0rd={s_lc:.2f})  : z<=1.5 DM(4) chi2={cdm4_lc:5.2f}, tot(10)={c10_lc:6.2f} | All(12) chi2={c12_lc:6.2f}, DM(5)={cdm5_lc:6.2f}")

    res_cle_p = minimize(lambda p: score_desi(df, p[0], 'cle_true', 99.0)[0], [30.0])
    res_opt_p = minimize(lambda p: score_desi(df, p[0], 'cle_opt', 99.0)[0], [25.0])
    res_lc_p = minimize(lambda p: score_desi(df, p[0], 'lcdm', 99.0)[0], [30.0])
    lines.append("\n3. Profiled Free Acoustic Scale (Shape-Only Test Across All 12 Points):")
    lines.append(f"   CLE (DH_true)         : best K/rd     = {res_cle_p.x[0]:.2f} -> chi2(12) = {res_cle_p.fun:.2f}")
    lines.append(f"   CLE (DH_opt)          : best K/rd     = {res_opt_p.x[0]:.2f} -> chi2(12) = {res_opt_p.fun:.2f}")
    lines.append(f"   Flat LCDM (Om=0.315)  : best c/(H0rd) = {res_lc_p.x[0]:.2f} -> chi2(12) = {res_lc_p.fun:.2f}")

    report_txt = "\n".join(lines) + "\n"
    os.makedirs('produced', exist_ok=True)
    with open(OUT_REPORT, 'w', encoding='utf-8') as f:
        f.write(report_txt)
    print(report_txt)

    # Diagnostic 2-panel plot (Transverse DM/rd and Line-of-Sight DH/rd)
    z_grid = np.linspace(0.05, 2.5, 300)
    dc_grid = np.array([lcdm_dimless(zv)[0] for zv in z_grid])
    dh_grid = np.array([lcdm_dimless(zv)[1] for zv in z_grid])

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(9.8, 9.6), sharex=True)
    ax1.errorbar(df_2d['z_eff'], df_2d['DM_over_rd'], yerr=df_2d['DM_err'], fmt='ko', capsize=4, label='DESI Year 1 $D_M / r_d$ (Table 1)')
    ax1.plot(z_grid, k_rd_pantheon * f_opt(z_grid), color='#1f5aa6', lw=2.5, label=f'CLE $r_{{\mathrm{{opt}}}}/r_d$ (Pantheon+ $K/r_d = {k_rd_pantheon:.2f}$)')
    ax1.plot(z_grid, scale_planck * f_opt(z_grid), color='#00b4d8', linestyle='--', lw=2.2, label=f'CLE $r_{{\mathrm{{opt}}}}/r_d$ (Planck scale $30.24$)')
    ax1.plot(z_grid, scale_planck * dc_grid, color='#c92a2a', linestyle=':', lw=2.2, label='Planck Flat $\Lambda$CDM ($30.24$, $\Omega_m = 0.315$)')
    ax1.set_ylabel('Transverse $D_M(z) / r_d$', fontsize=12)
    ax1.set_title('DESI Year 1 BAO Cross-Check: Transverse Optical Path vs. Line-of-Sight Depth', fontsize=13, fontweight='bold')
    ax1.legend(loc='upper left', fontsize=9.8)
    ax1.grid(True, alpha=0.28)

    ax2.errorbar(df_2d['z_eff'], df_2d['DH_over_rd'], yerr=df_2d['DH_err'], fmt='ko', capsize=4, label='DESI Year 1 $D_H / r_d$ (Table 1)')
    ax2.plot(z_grid, k_rd_pantheon / (1.0 + z_grid), color='#1f5aa6', lw=2.5, label=f'CLE Un-lensed $D_{{H,\mathrm{{true}}}}/r_d$ ($K/r_d = {k_rd_pantheon:.2f}$)')
    ax2.plot(z_grid, scale_planck / (1.0 + z_grid), color='#00b4d8', linestyle='--', lw=2.2, label='CLE Un-lensed $D_{H,\mathrm{true}}/r_d$ (Planck scale $30.24$)')
    ax2.plot(z_grid, scale_planck * dh_grid, color='#c92a2a', linestyle=':', lw=2.2, label='Planck Flat $\Lambda$CDM ($30.24$, $\Omega_m = 0.315$)')
    ax2.set_xlabel('Effective Redshift $z_{\mathrm{eff}}$', fontsize=12)
    ax2.set_ylabel('Line-of-Sight $D_H(z) / r_d$', fontsize=12)
    ax2.legend(loc='upper right', fontsize=9.8)
    ax2.grid(True, alpha=0.28)

    os.makedirs('plots', exist_ok=True)
    fig.tight_layout()
    fig.savefig(OUT_PLOT, dpi=300)
    plt.close(fig)
    print(f"Saved {OUT_PLOT}")


if __name__ == '__main__':
    main()
