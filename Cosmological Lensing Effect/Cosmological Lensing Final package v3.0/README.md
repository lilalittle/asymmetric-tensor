# Cosmological Lensing Reproduction Package (v3.0)

Complete data, full `STAT+SYS` covariance matrix, analytic inversion, multi-model Cholesky benchmark suite, and figure generation code for:
**Bair-Mosheh, B. T. (2026), *The Cosmological Lensing Effect: Geometric Curvature as an Alternative to Accelerated Expansion*.**

## Quick Start (Single-Command Replay)
```bash
pip install -r requirements.txt
python run_pipeline.py
```

## Directory Layout
- `December_2026_Final_v3.tex` / `December_2026_Final_v3.pdf`: General Relativistic manuscript (`v3.0`) incorporating both diagonal and full `STAT+SYS` Cholesky covariance benchmarks.
- `run_pipeline.py`: End-to-end deterministic orchestrator with SHA-256 input verification.
- `data/Pantheon+SH0ES.dat`: Pantheon+ Type Ia supernova dataset ($N = 1701$, `zHD > 0.001`).
- `data/Pantheon+SH0ES_STAT+SYS.cov`: Official $1701 \times 1701$ Pantheon+SH0ES full statistical + systematic covariance matrix (`Brout et al. 2022`, `Riess et al. 2022`).
- `data/desi_dr1_bao.csv`: Official 12-point DESI Year 1 BAO Table 1 measurements & $2\times 2$ $(D_M, D_H)$ correlations (`Adame et al. 2024`, `arXiv:2404.03002`).
- `code/generate_clean_v0_data.py`: Exact GR free-fall redshift inversion + Brent exact Fermat optical-path rectification (cross-checked against 5,000-pt quadrature).
- `code/plot_results.py`: Generates Figure 1 (`plots/velocity_potential_fit.png`).
- `code/run_refractive_analysis.py`: Scores all 9 models (CLE Inverse & Forward, Sigmoidal, Milne, Un-lensed $n=1$ Logarithmic, Linear Hubble, Areal-Metric Geodesic, 1-param & 2-param Flat $\Lambda$CDM) under both diagonal `MU_SH0ES_ERR_DIAG` uncertainties and exact Cholesky `Pantheon+SH0ES_STAT+SYS.cov` likelihoods (including the $N = 1580$ non-calibrator Hubble flow and the $N = 1657$ joint SH0ES Cepheid `CEPH_DIST` + Hubble-flow likelihood with $M_B$ profiled), plus SH0ES $M_B$ mock calibration verification (`plots/robustness_comparison_final.png`).
- `code/calc_time_dilation.py`: Computes high-redshift light-cone chronometer vs. Planck 2018 flat $\Lambda$CDM ($z = 20 \to 14$).
- `code/hubble_residuals.py`: Generates Figure 3 (`plots/hubble_residuals_bridge.png`) showing both $\Delta\mu_{\mathrm{lens}}$ and de-lensed residuals.
- `code/run_desi_bao_comparison.py`: Evaluates calibration-free Alcock-Paczynski ratios $F_{\mathrm{AP}} = D_M/D_H$ and matched acoustic-scale calibrations against all 12 DESI Year 1 BAO measurements (`plots/desi_dr1_bao_comparison.png`).
