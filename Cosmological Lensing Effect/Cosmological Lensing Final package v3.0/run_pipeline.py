import hashlib
import os
import subprocess
import sys

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
os.chdir(BASE_DIR)

os.makedirs(os.path.join(BASE_DIR, 'produced'), exist_ok=True)
os.makedirs(os.path.join(BASE_DIR, 'plots'), exist_ok=True)


def sha256_of(rel_path):
    if not os.path.exists(rel_path):
        return 'MISSING'
    h = hashlib.sha256()
    with open(rel_path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()


def run_step(script_name, description):
    print('\n' + '=' * 68)
    print(f'STEP   : {description}')
    print(f'SCRIPT : {script_name}')
    print('=' * 68)

    candidates = [os.path.join('code', script_name), script_name]
    script_path = next((p for p in candidates if os.path.exists(p)), None)
    if script_path is None:
        print(f'ERROR: Could not find {script_name} in code/ or root directory.')
        sys.exit(1)

    subprocess.run([sys.executable, script_path], check=True, cwd=BASE_DIR)
    print(f'SUCCESS: {script_name} completed.')


if __name__ == '__main__':
    print('--- COSMOLOGICAL LENSING REPRODUCTION PIPELINE (v3.0) ---')
    for data_file in [
        os.path.join('data', 'Pantheon+SH0ES.dat'),
        os.path.join('data', 'Pantheon+SH0ES_STAT+SYS.cov'),
        os.path.join('data', 'desi_dr1_bao.csv'),
    ]:
        print(f'SHA-256 [{data_file}]: {sha256_of(data_file)}')

    run_step('generate_clean_v0_data.py', '1. Analytic Redshift Inversion & Exact Fermat Rectification')
    run_step('plot_results.py', '2. Velocity Profile Saturation Figure (Appendix B)')
    run_step('run_refractive_analysis.py', '3. Diagonal & Full STAT+SYS Cholesky Benchmark Suite (Appendix C)')
    run_step('calc_time_dilation.py', '4. High-Redshift Light-Cone Chronometer (Appendix D)')
    run_step('hubble_residuals.py', '5. Longitudinal Lensing Dimming & Residual Figure (Appendix E)')
    run_step('run_desi_bao_comparison.py', '6. Matched-Calibration DESI Year 1 BAO Cross-Check (Section 3.6)')

    print('\n' + '=' * 68)
    print('--- PIPELINE COMPLETE: ALL TABLES AND FIGURES GENERATED ---')
    print('=' * 68)
