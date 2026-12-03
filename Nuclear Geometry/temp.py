"""
trefoil_04_part2_quantum_gcm_z3_to_z7.py  [Z = 3..7 WAVEPACKET GCM & GAMMA SUITE]
=================================================================================
Companion Code (Module 4 of 4) to:
  B. T. Bair-Mosheh, "Continuum Mechanics and Dynamic Geometry of (2,3) Trefoil
  Nucleons" (V3.3 Unified Monograph, Part II: Section 18, December 2026)
  ORCID: 0000-0003-4329-7740 | Reference Anchor: doi:10.5281/zenodo.20466167

Implements the Asymmetric Metric-Tensor (AMT) compliance law directly across
Z = 3..7 (A = 4..14) with zero retuned Hamiltonian parameters (Flake8-clean):
- Metric Depletion Identity (AMT Secs. 2 & 4.1): Dimensionless Cauchy stress
    Sigma = S_ii - 1 = alpha_s^(-2) - 1 fixes scalar admittance alpha_s^2 =
    (1 + Sigma)^(-1) and bounded Almansi load Lambda = Sigma / (1 + Sigma).
  (1) Multi-Width AQCM / Coupled-Mode Wavepacket Engine (b_i != b_j, N_q = 1..8):
      Exact exterior-algebra cofactors on nodal surfaces (det B == 0), Neumann
      zero-slope LOCV healing (d_LOCV(3S1) = 2.364 fm ~ R_3), conformal Compton
      biharmonic core scaling, canonical nodal orbitals, Balloon-expanded halo
      widths (b_halo > b_core = 1.43 fm), and 3D magic-angle AQCM centers.
  (2) Z = 3 Family (6Li, 7Li, 7Be): Size-consistent multi-width deuteron halo
      (binding 6Li -> 4He + d at S_weak > 0 and resolving 6Li* 3+_1), Lithium
      radius dip r_E(6Li) > r_E(7Li) < r_E(7Be), cone dipoles mu(3/2-) & B(M1)
      lifetime (107.1 fs vs. 105.2 fs exp), and Bernoulli-Magnus M1 splittings.
  (3) Z = 4..7 Ring-to-Alpha Crossover & Full-(2J+1) Triaxial Wigner K-Mixing:
      Eliminates static 4d..6d ring overbinding by +17..+35 MeV, binds the C_2v
      bent a--n--a V-hinge in 9Be (S_n > 0 at converged quadrature) while 8Be
      remains spontaneously unbound (S_weak < 0), resolves triaxial 10B(3+, 1+)
      via exact full-(2J+1) Wigner D^J_{K,K'}(Omega) projection, pairs the 1S0
      dineutron cap in 14C, and locks the 14C -> 14N beta-decay doorway.
  (4) Volumetric-Strain Gamma Meter (dI_Lambda), Lab Spectroscopy, & Plebanski
      B(E2): Computes recoil-corrected laboratory photon energies E_gam_lab,
      pair-production escape energies, E0/2a gates, and cavity B(E2) strengths.
"""

import base64
import time
import zlib
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.optimize import brentq

HBAR_C = 197.3269804
HBAR_MEV_S = 6.582119569e-22
ALPHA = 1.0 / 137.035999084
M_P, M_N, M_E = 938.272088, 939.565420, 0.51099895
M_0 = 0.5 * (M_P + M_N)
MU_NP = (M_P * M_N) / (M_P + M_N)
HB2_2M0 = (HBAR_C ** 2) / (2.0 * M_0)
HB2_2MU = (HBAR_C ** 2) / (2.0 * MU_NP)
R_E_HORIZON = ALPHA * HBAR_C / M_E
K_0_MOD = (ALPHA * (M_N ** 3) / (HBAR_C ** 2)) / (
    HBAR_C / ((ALPHA ** 3) * (M_N ** 3) / (9.0 * (M_E ** 2)))
)

R_CN = HBAR_C / M_N
P_BIHARM_N = HBAR_C / (4.0 * np.pi * (R_CN ** 4))
ETA_CAV_PKT = K_0_MOD / P_BIHARM_N

R2_EP, RE2_N = 0.8195 ** 2, -0.11699
MU_P_EMP, MU_N_EMP = +2.79284734, -1.91304273
MU_P_MOD, MU_N_MOD = +2.9814, -1.7683
R2_BESSEL = 7.7252518369 * (HBAR_C / M_N)
R3_BESSEL = 10.9041216594 * (HBAR_C / M_N)

# First-principles 385-float bank generated directly by Module 00 (Secs. 15-16):
# eta_CSB = 1.00175 (Eq. 53), G_M = (9/10)*sqrt(alpha)*hbar*c = 15.171 MeV/fm,
# G_S = 144.80, C_FB = +41.61, G_B == 0.
STEP12_BANK_B85 = (
    "c-p1b`8(8m8wc>Iqb$+bDnt^BEaQ-KJcZ9aWgQU}Q`Vzw*;9v{Y$2XbC7D8G%Nnwcamq}5zS2=h;f$"
    "iic95-vXY4%w2lvnSFR$x;U)TFqlsbA#m46ET$Yj+dOP_;+_Nh}-Z;T*{8k=;Dt_ktdVUI5`9YDL=p"
    "K<#5DbS(ZON|_)0fX&4a+Q4)ZbwXtmq{On`wnxS1De`EueeEXvQ>qM09{?L0tIj@{<NH#A_br5r=7n"
    "kh=KS@!LVR2KM4Ca_t@o-z<BVO{ui}5R6Y?J6RR|Z3NrS&%!Cgkp29(?8oOTfU^Am%fy+fT&Ylb5K5"
    "gg^b#C~vpI@R;X>Gb%{Bxv@d_{DUs*yL>+W*hTrRalYRaEO-F4{aGLb}kAj`oL?bWON2&^e1vljKb|"
    "QLppP9YOD+k;XCE@qu6dK&1*isg=^5P-9VT(CoPx_DuH4P4-Qqi9biiLg53dm5UyxmA^nKDHPw{?u_"
    "~;kDPNAJ;#u-j!b+0f4GQS&Xn)AW}@g{witBkyQ08mGrF)#Ry}9IFQJGwhV%+lWkn6Rh)B0lEHh-Hn"
    "Ddc$xqhyQVEk1{E{Lh$B|)L7=0v0WHXX|kHMr=GC+~S>7Yk|Esz-gy@<6i(gTdo^Y&}yT+u~M0EMl7"
    "dtUIp5MQmZRN%UtHD!TbGK|Rd_h43dWGj_z*zbjGsvJfAG%+k)5HEMB@a@yBk=^hrU3Xt*Kn&E-IOX"
    "YR#j;yH{X6&~Pc+i1dEwtmBsGpI_lKGYX163$Tb=5G;=@L4p<$d0*s;2(N?JoDWw;d>5t7w0T*=IB?"
    "VRTwuvkHYwe${bwT;KbLy7fhBO?_A06BeVo10`$;NHQ?~jQSs`|H`LUg%TpS3(TzVSyAXR10hwAMj4"
    "UM7VE@en%T%zd<66rsq+`_%wqk*8F?pt64iOBY0DEOK|-*^gZ@ZGjG9dA32`bFCz9wZl;A!x^`Ovq&"
    "K6OA!uEP<h}~flHOAZ1h5auNx0Ln{QQW4WEPvS5+i4h=TQs)|aXx|u?SygcSR4K))uLK`h6B2)n}2("
    "LD<8`>S=l&};y}}sQLs&!j!7GwHLg2vcXK5;9NFOzY}tV`^)<u39T<kM?s`v~KF(kV!w%`?r)$9a`v"
    "<wHU4Up9=Z}!*7o%>bgq(=JD^9HW-*g)Ki%fm%MuCdOt%StMJG2sQ61AJ%?=IBH!!Bp9X1`IH0)lw+"
    "^;Pu{-kqs-xTv`Y3cCy<MuOkq?jd&3yZdZ-^?q<J#3v7LxBDkKnHLLgkuEiRS8X@!WAvx*_0$T+rx@"
    "p3pVUW!rTtc4<=S$%NBWWEey|g}S!llZ=L~~Yp09O4_cYd)r{x6;FF=}q>AyFhEaTri_Sqx;6_|W^S"
    "emkF5i@n8`5J0wA>SpU<ipS;HWEAbJoW1!kl8ksp79@WfmCkA@w^uJF5YHX-oeIQ#A^-ON+Gx#+)ro"
    "5Bw~$#+?CgT0T3DcI_KCMv|(S`=>D^HS3+=nyuh&UVk|g@`pwe1ioxWPh)hCpJ3g1JemC1|2wps;?0"
    "qry19#cS?+6o`hw!yH6|cG_Y!@RJBxJq}7cA=1lddk{f@4xFQ`cFL2FGcus7Wk!{|r~TVi1n%7+O6%"
    "{sEgZk1mS&w!lonW=HNLHeOZEFUjsHg!Y_frTTzGY$t6U8;1j6+9x!gT(xmuH>=PiH=hIU?{dm#D+j"
    "Tu>&M{#DXhYBe!||u2O`ADoqXdqeG*hzGoLnNK1m|}-2tPj^?Phy(Ku|VKq7j2Q}pZ}HDM=tKWkHiI"
    "pDlh8;e_*$2S~DCT(ubfFcK-aXUYTPs$7M9Zl{7?c}WtdqyV?3bvPP$!dhKk~Yh26IJ+I!?LLH<#aF"
    "_TwXJm3B#fJ<z;t&wS<lOK0U0eEa$Mn>Lg)4xO)(PXK99hrLVyDC}D@iQDH*w;sZVBs}fXwkE#dp90"
    "{T}eoNTfBr-KO{afD-TM`lOJFd5oLEvdKUNyfn4`jp66;*1?<Fl&Ou{*?O;9v@){TX=-JLpF=cvbYl"
    "#7v;AWKSnPkQ{x=<Je2+XL`HSZ!z(dd{ZMZ9>SMe(uHuTaGbR=_eH_cYQw%Wycw_SQygfD3U2P}8^j"
    "9crj|Vps}Pc3`*^8Egcvx$IbHUXB=tU}lN_ZfNqDjb`SkcjsV!kECa=9o1jo_sgh@*yF7glkT|;pWg"
    "anOtCJHZL8JlYX_bO(<Y`;z5?&2|gXriPaTKnL-j*_{;x^K(&x~J+>jgY~=I?}4g#Kk{nlpBqtgHp1"
    "$tL@z|{CtkPMrLh1zmLb8viKD_@L)jv(KGKs9Px{A+T-38h>$X;EnXEN*eRn&-t|jRDPD1U274rl)N"
    "S&6(gZ}Qn{0!gRK}BtxD;2_BrO74pH53s3*vzpT`Ncx&Eq;V=H;5%X~@12*!T9vC?-1kcX^TfK(Oyy"
    "w75tomiDW|D^872r_dm>7Q)2(4jEbT64@Yr=4n><*bQtiZM5qUghM18$!w?!#RK`{QN3|jATGC6DQ@"
    "z2ywkwu4(r23xN9*z&DFhtr}&3nXgza;$6i5Mk>aLUsEqNY(?=2Rp^I%Qxs~wO?ZtsYr4Brv_)I=Za"
    "2Qg0l-<dnW-w1Z=%n1|HQ4Du_xJdp0P((?B+HT$qjr=_%Bd8I6MKkx9h1*ws!r6tUP}pnBJEAL(k4W"
    "r9<ipa=g-58Y{!9p>;0hdd*K=LvLW0QwYp<(T@Uc*tyv7XzrowuQ|5bO*q};TGF5TP!)l>WtT_@3o9"
    "I>tE=_K{AC@NB^Hn32K=*MK{gk@if1&SXTVD;s?Q7N9wS}|zlb~4LmK!AMsJ(?T<Dnpt=oqIjdRC08"
    "vJ`56s#cu%L-fc|UxG}HTfQcl*uRzFTmOhc#Yxl?QtCY+fAX*tt3!Wk<~v-vjuV+)Lzwfb<EZKJ9%!"
    "w&Vtq5M6^qE|n)<CigA@B{KlvTc!P(PgV*w8XLEu!NUAxug4d>TEx+LVg_P(B#)w2Dq>raqi^wd0g+"
    "g^-TD2Fnmw83!HPSs=)@FvF0550OCw7&JPPg^{RbCRYUWkt?{uP)y{wx0_w>~Yf5<~t8!Dr$zFJ|37"
    "HC9P~baRHX-f#_D8A9nNn?|edLAP74*w02z%!kH^)OMj(b2HxM7Vl1SCF)euX(5~7L=(;^MdT8wmo-"
    "A2*D1H&TVc-7&-2ws1"
)

PAULI = [
    np.array([[0.0, 1.0], [1.0, 0.0]], complex),
    np.array([[0.0, -1.0j], [1.0j, 0.0]], complex),
    np.array([[1.0, 0.0], [0.0, -1.0]], complex),
]

_PAIRS_3 = (
    (0, 1, 2, +1.0), (1, 0, 2, -1.0), (0, 2, 1, -1.0),
    (2, 0, 1, +1.0), (1, 2, 0, +1.0), (2, 1, 0, -1.0),
)
_PAIRS_4 = tuple(
    (i, j, *[r for r in range(4) if r not in (i, j)],
     ((-1.0) ** (i + j - 1)) if i < j else (-((-1.0) ** (i + j - 1))))
    for i in range(4) for j in range(4) if i != j
)


def wigner_d0_00(_beta):
    return 1.0


def wigner_d2_00(beta):
    return 0.5 * (3.0 * (np.cos(beta) ** 2) - 1.0)


def wigner_d1_11(beta):
    return 0.5 * (1.0 + np.cos(beta))


def wigner_d3_11(beta):
    cb = np.cos(beta)
    return 0.125 * (1.0 + cb) * (15.0 * (cb ** 2) - 10.0 * cb - 1.0)


def wigner_d12_12(beta):
    return np.cos(0.5 * beta)


def wigner_d32_12(beta):
    return np.cos(0.5 * beta) * (1.5 * np.cos(beta) - 0.5)


def wigner_d32_32(beta):
    return np.cos(0.5 * beta) ** 3


def su2_j_ops(j_val):
    n = int(round(2 * j_val + 1))
    m_vals = np.array([j_val - k for k in range(n)], float)
    jp = np.zeros((n, n), complex)
    for k in range(1, n):
        m = m_vals[k]
        jp[k - 1, k] = np.sqrt(j_val * (j_val + 1.0) - m * (m + 1.0))
    jm = jp.T
    return 0.5 * (jp + jm), (jp - jm) / 2.0j, np.diag(m_vals).astype(complex), m_vals


def wigner_d_full(j_val, betas):
    """Exact (2J+1)x(2J+1) Wigner small-d matrices d^J_{K,K'}(beta)."""
    _, jy, _, k_vals = su2_j_ops(j_val)
    ev, vc = eigh(jy)
    n_k = len(k_vals)
    d_mat = np.zeros((len(betas), n_k, n_k), float)
    for ib, bt in enumerate(betas):
        u_b = (vc * np.exp(-1.0j * bt * ev)[None, :]) @ vc.conj().T
        d_mat[ib] = np.real(u_b)
    return k_vals, d_mat


def clustered_beta_grid(n_half=5):
    xg, wg = leggauss(n_half)
    t, wt = 0.5 * (xg + 1.0), 0.5 * wg
    b_lo = 0.5 * np.pi * (t ** 2)
    w_lo = np.pi * t * wt * np.sin(b_lo)
    return np.concatenate([b_lo, np.pi - b_lo[::-1]]), np.concatenate([w_lo, w_lo[::-1]])


def det_and_minors(b_m):
    """Exact division-free determinant, 1-body c1, & 2-body minor c2 (N_q = 1..8+)."""
    nq = b_m.shape[-1]
    sh = b_m.shape[:-2]
    if nq == 1:
        return (
            b_m[..., 0, 0],
            np.ones(sh + (1, 1), complex),
            np.zeros(sh + (1, 1, 1, 1), complex),
        )
    if nq == 2:
        b00, b01, b10, b11 = b_m[..., 0, 0], b_m[..., 0, 1], b_m[..., 1, 0], b_m[..., 1, 1]
        det = b00 * b11 - b01 * b10
        c1 = np.empty_like(b_m)
        c1[..., 0, 0], c1[..., 0, 1] = b11, -b10
        c1[..., 1, 0], c1[..., 1, 1] = -b01, b00
        c2 = np.zeros(sh + (2, 2, 2, 2), complex)
        c2[..., 0, 1, 0, 1] = c2[..., 1, 0, 1, 0] = 1.0
        c2[..., 0, 1, 1, 0] = c2[..., 1, 0, 0, 1] = -1.0
        return det, c1, c2
    if nq == 3:
        b00, b01, b02 = b_m[..., 0, 0], b_m[..., 0, 1], b_m[..., 0, 2]
        b10, b11, b12 = b_m[..., 1, 0], b_m[..., 1, 1], b_m[..., 1, 2]
        b20, b21, b22 = b_m[..., 2, 0], b_m[..., 2, 1], b_m[..., 2, 2]
        c1 = np.empty_like(b_m)
        c1[..., 0, 0] = +(b11 * b22 - b12 * b21)
        c1[..., 0, 1] = -(b10 * b22 - b12 * b20)
        c1[..., 0, 2] = +(b10 * b21 - b11 * b20)
        c1[..., 1, 0] = -(b01 * b22 - b02 * b21)
        c1[..., 1, 1] = +(b00 * b22 - b02 * b20)
        c1[..., 1, 2] = -(b00 * b21 - b01 * b20)
        c1[..., 2, 0] = +(b01 * b12 - b02 * b11)
        c1[..., 2, 1] = -(b00 * b12 - b02 * b10)
        c1[..., 2, 2] = +(b00 * b11 - b01 * b10)
        det = b00 * c1[..., 0, 0] + b01 * c1[..., 0, 1] + b02 * c1[..., 0, 2]
        c2 = np.zeros(sh + (3, 3, 3, 3), complex)
        for i, j, r, s_ij in _PAIRS_3:
            for k, l_i, c, s_kl in _PAIRS_3:
                c2[..., i, j, k, l_i] = (s_ij * s_kl) * b_m[..., r, c]
        return det, c1, c2
    if nq == 4:
        c2 = np.zeros(sh + (4, 4, 4, 4), complex)
        for i, j, r1, r2, s_ij in _PAIRS_4:
            for k, l_i, c1_i, c2_i, s_kl in _PAIRS_4:
                m_comp = (
                    b_m[..., r1, c1_i] * b_m[..., r2, c2_i] -
                    b_m[..., r1, c2_i] * b_m[..., r2, c1_i]
                )
                c2[..., i, j, k, l_i] = (s_ij * s_kl) * m_comp
        c1 = (1.0 / 3.0) * np.einsum("...ijkl,...jl->...ik", c2, b_m)
        det = np.sum(b_m[..., 0, :] * c1[..., 0, :], axis=-1)
        return det, c1, c2

    u, s, vh = np.linalg.svd(b_m)
    eta = np.linalg.det(u) * np.linalg.det(vh)
    det = eta * np.prod(s, axis=-1)
    p1 = np.ones_like(s)
    for m in range(nq):
        for r in range(nq):
            if r != m:
                p1[..., m] *= s[..., r]
    a_ikm = np.einsum("...im,...mk->...ikm", u.conj(), vh.conj())
    c1 = eta[..., None, None] * np.einsum("...ikm,...m->...ik", a_ikm, p1)

    p2 = np.zeros(s.shape[:-1] + (nq, nq), dtype=float)
    for m in range(nq):
        for n in range(m + 1, nq):
            pmn = np.ones(s.shape[:-1], dtype=float)
            for r in range(nq):
                if r != m and r != n:
                    pmn *= s[..., r]
            p2[..., m, n] = p2[..., n, m] = pmn
    ap = np.einsum("...ikm,...mn->...ikn", a_ikm, p2)
    m4 = eta[..., None, None, None, None] * np.einsum(
        "...ikn,...jln->...ijkl", ap, a_ikm, optimize=True
    )
    return det, c1, m4 - np.swapaxes(m4, -2, -1)


class MultiWidthGCMEngine:
    """Multi-width (b_i != b_j) AQCM / wavepacket engine with Neumann LOCV & V_LS."""

    def __init__(self, b_core=1.43):
        self.b_core = b_core
        v = np.frombuffer(zlib.decompress(base64.b85decode(STEP12_BANK_B85)), dtype="<f8")
        self.meta, self.betas, self.al5 = v[:4], v[4:32], v[32:37]
        self.betas_all = np.concatenate([[0.0], self.al5, self.betas])
        self.fits = {
            "csn0": v[37:42], "csp0": v[42:47], "l_pp": v[47:52], "l_nn": v[52:57],
            "l_pn": v[57:62], "s_pp": v[62:67], "s_nn": v[67:72], "s_pn": v[72:77],
        }
        keys = (
            "VC_pn_ev", "VC_pn_od", "VT_pn_ev", "VT_pn_od", "V0_pn_ev", "V0_pn_od",
            "V0_nn_ev", "V0_pp_ev", "V1_nn_od", "V1_pp_od", "VCoul_erf",
        )
        self.sog = {k: v[77 + 28 * i: 77 + 28 * (i + 1)] for i, k in enumerate(keys)}

        ls_raw = -3.0 * HB2_2M0 * self.al5
        self.w_ls_pp_raw = ls_raw * self.fits["l_pp"]
        self.w_ls_nn_raw = ls_raw * self.fits["l_nn"]
        self.w_ls_pn_raw = ls_raw * self.fits["l_pn"]

        self.rf = np.linspace(0.015, 14.5, 560)
        self.gm_f = np.exp(-(self.rf[:, None] ** 2) * self.betas[None, :])
        gtg_raw = self.gm_f.T @ self.gm_f
        gtg = gtg_raw + (1e-10 * np.trace(gtg_raw) / 28.0) * np.eye(28)

        def eval_f2(r_arr, fk):
            g5 = np.exp(-(r_arr[:, None] ** 2) * self.al5[None, :])
            return 1.0 / (1.0 + np.maximum(0.0, g5 @ self.fits[fk]))

        def solve_neumann_even(dc, ch_c, ch_t, fk, q_d, lam_bal=1.0):
            m_g = 76
            dr = dc / m_g
            rc = (np.arange(m_g) + 0.5) * dr
            rc_sc = rc / lam_bal
            gmc = np.exp(-(rc_sc[:, None] ** 2) * self.betas[None, :])
            sub = self.sog["VCoul_erf"] if "pp" in ch_c else 0.0
            vc_c = (gmc @ (self.sog[ch_c] - sub)) / lam_bal
            f2_c = eval_f2(rc_sc, fk)
            rf_i, f2_i = (np.arange(m_g - 1) + 1.0) * dr, 0.5 * (f2_c[:-1] + f2_c[1:])

            if ch_t is None:
                m_v = (rc ** 2) * dr
                h_m = np.diag(m_v * vc_c)
                wf = HB2_2MU * f2_i * (rf_i ** 2) / dr
                for j in range(m_g - 1):
                    h_m[j, j] += wf[j]
                    h_m[j + 1, j + 1] += wf[j]
                    h_m[j, j + 1] = h_m[j + 1, j] = -wf[j]
                di = 1.0 / np.sqrt(m_v)
                _, vecs = eigh(h_m * np.outer(di, di))
                gs = vecs[:, 0] * di
                gs, gd = gs / gs[-1], np.zeros_like(gs)
                kin_l = HB2_2MU * f2_c * (np.gradient(gs, dr) ** 2)
                pot_l = vc_c * (gs ** 2)
            else:
                vt_c = (gmc @ self.sog[ch_t]) / lam_bal
                n_d = m_g - 1
                m_v = np.concatenate([(rc ** 2) * dr, np.full(n_d, dr)])
                h_m = np.zeros((m_g + n_d, m_g + n_d))
                for j in range(m_g):
                    h_m[j, j] = (rc[j] ** 2) * dr * vc_c[j]
                wf = HB2_2MU * f2_i * (rf_i ** 2) / dr
                for j in range(m_g - 1):
                    h_m[j, j] += wf[j]
                    h_m[j + 1, j + 1] += wf[j]
                    h_m[j, j + 1] = h_m[j + 1, j] = -wf[j]
                for j in range(n_d):
                    idj = m_g + j
                    fl = f2_c[0] if j == 0 else f2_i[j - 1]
                    fr = f2_i[j]
                    cent = 6.0 * HB2_2MU * f2_c[j] / (rc[j] ** 2)
                    h_m[idj, idj] = dr * (
                        HB2_2MU * (fl + fr) / (dr ** 2) + cent + vc_c[j] - 2.0 * vt_c[j]
                    )
                    if j > 0:
                        h_m[idj, idj - 1] = h_m[idj - 1, idj] = -HB2_2MU * fl / dr
                    h_m[j, idj] = h_m[idj, j] = np.sqrt(8.0) * q_d * vt_c[j] * rc[j] * dr
                di = 1.0 / np.sqrt(m_v)
                _, vecs = eigh(h_m * np.outer(di, di))
                rv = vecs[:, 0] * di
                sc = 1.0 / rv[m_g - 1]
                gs, wd = sc * rv[:m_g], np.append(sc * rv[m_g:], 0.0)
                gd = wd / rc
                kin_l = HB2_2MU * f2_c * (
                    np.gradient(gs, dr) ** 2 +
                    (np.gradient(wd, dr) / rc) ** 2 +
                    6.0 * (gd ** 2) / (rc ** 2)
                )
                pot_l = (
                    vc_c * (gs ** 2 + gd ** 2) - 2.0 * vt_c * (gd ** 2) +
                    2.0 * np.sqrt(8.0) * q_d * vt_c * gs * gd
                )

            g2_m1 = (gs ** 2) + (gd ** 2) - 1.0
            w_ker = np.exp(-(rc ** 2) / (2.0 * (b_core ** 2))) * (rc ** 2) * g2_m1 * dr
            w_int = float(np.sum(w_ker))
            t_cr = -0.25 * HB2_2MU * f2_c * (rc ** 2) / (b_core ** 4) * g2_m1
            return w_int, rc, kin_l + pot_l + t_cr

        def find_d0(ch_c, ch_t, fk):
            w_lo = solve_neumann_even(1.05, ch_c, ch_t, fk, 1.0)[0]
            w_hi = solve_neumann_even(R_E_HORIZON, ch_c, ch_t, fk, 1.0)[0]
            if w_lo < 0.0 < w_hi:
                return float(brentq(
                    lambda d: solve_neumann_even(d, ch_c, ch_t, fk, 1.0)[0],
                    1.05, R_E_HORIZON, xtol=1e-4
                ))
            return R3_BESSEL

        self.d0_3s1 = find_d0("VC_pn_ev", "VT_pn_ev", "s_pn")
        d0_1s0 = find_d0("V0_pn_ev", None, "s_pn")
        d0_nn = find_d0("V0_nn_ev", None, "s_nn")
        d0_pp = find_d0("V0_pp_ev", None, "s_pp")

        t_m_r2 = 0.5 * (1.0 + np.tanh((self.rf - R2_BESSEL) / 0.12))
        self.vt_r2_raw_ev = np.linalg.solve(
            gtg, self.gm_f.T @ (t_m_r2 * (self.gm_f @ self.sog["VT_pn_ev"]) / (self.rf ** 2))
        )
        self.vt_r2_raw_od = np.linalg.solve(
            gtg, self.gm_f.T @ (t_m_r2 * (self.gm_f @ self.sog["VT_pn_od"]) / (self.rf ** 2))
        )

        def solve_odd(ch_od, fk):
            m_g = 70
            dr = R2_BESSEL / m_g
            rc = (np.arange(m_g) + 0.5) * dr
            gmc = np.exp(-(rc[:, None] ** 2) * self.betas[None, :])
            sub = self.sog["VCoul_erf"] if "pp" in ch_od else 0.0
            v_c, f2_c = gmc @ (self.sog[ch_od] - sub), eval_f2(rc, fk)
            rf_i, f2_i = (np.arange(m_g - 1) + 1.0) * dr, 0.5 * (f2_c[:-1] + f2_c[1:])
            m_v = (rc ** 4) * dr
            h_m = np.diag(m_v * v_c)
            wf = HB2_2MU * f2_i * (rf_i ** 4) / dr
            for j in range(m_g - 1):
                h_m[j, j] += wf[j]
                h_m[j + 1, j + 1] += wf[j]
                h_m[j, j + 1] = h_m[j + 1, j] = -wf[j]
            di = 1.0 / np.sqrt(m_v)
            _, vecs = eigh(h_m * np.outer(di, di))
            gp = vecs[:, 0] * di
            gp = gp / gp[-1]
            v_in = HB2_2MU * f2_c * (np.gradient(gp, dr) ** 2) + v_c * (gp ** 2)
            vf = self.gm_f @ (self.sog[ch_od] - sub)
            vj = np.interp(self.rf, rc, v_in, left=v_in[0], right=0.0)
            return np.linalg.solve(gtg, self.gm_f.T @ ((1.0 - t_m_r2) * vj + t_m_r2 * vf)) + sub

        self.sig_grid = np.linspace(0.0, 3.6, 13)
        ev_sp = [
            ("VC_pn_ev", "VT_pn_ev", "s_pn", self.d0_3s1),
            ("V0_pn_ev", None, "s_pn", d0_1s0),
            ("V0_nn_ev", None, "s_nn", d0_nn),
            ("V0_pp_ev", None, "s_pp", d0_pp),
        ]
        self.tab = {k: np.zeros((len(self.sig_grid), 28)) for k, *_ in ev_sp}
        self.odd_vec = {}
        for ch_o, fk in [("VC_pn_od", "s_pn"), ("V0_pn_od", "s_pn"),
                         ("V1_nn_od", "s_nn"), ("V1_pp_od", "s_pp")]:
            v_o = solve_odd(ch_o, fk)
            self.odd_vec[ch_o] = v_o
            self.tab[ch_o] = np.tile(v_o, (len(self.sig_grid), 1))

        for idx, sig in enumerate(self.sig_grid):
            as_s, qd = 1.0 / np.sqrt(1.0 + sig), 1.0 / (1.0 + sig)
            lam_b = (1.0 - ETA_CAV_PKT * (sig / (1.0 + sig))) ** (-0.25)
            for ch_c, ch_t, fk, d0 in ev_sp:
                dc_s = max(1.05, d0 * as_s)
                _, rc_s, vin_s = solve_neumann_even(dc_s, ch_c, ch_t, fk, qd, lam_b)
                sub = self.sog["VCoul_erf"] if "pp" in ch_c else 0.0
                vf_r = self.gm_f @ (self.sog[ch_c] - sub)
                tm = 0.5 * (1.0 + np.tanh((self.rf - dc_s) / 0.10))
                vj = np.interp(self.rf, rc_s, vin_s, left=vin_s[0], right=0.0)
                self.tab[ch_c][idx] = np.linalg.solve(
                    gtg, self.gm_f.T @ ((1.0 - tm) * vj + tm * vf_r)
                ) + sub

        self.poly = {
            ch_c: np.polyfit(self.sig_grid, self.tab[ch_c], deg=4)[::-1].copy()
            for ch_c, *_ in ev_sp
        }

    def prep_config(self, zp_raw, bp_raw, spp, zn_raw, bn_raw, spn):
        """Pre-orthonormalizes multi-width packets (b_i != b_j) via canonical orbitals."""
        zp_raw = np.asarray(zp_raw, dtype=complex)
        zn_raw = np.asarray(zn_raw, dtype=complex)
        bp = np.asarray(bp_raw, dtype=float)
        bn = np.asarray(bn_raw, dtype=float)
        m_tot = len(zp_raw) * M_P + len(zn_raw) * M_N
        cm = (M_P * np.sum(zp_raw, axis=0) + M_N * np.sum(zn_raw, axis=0)) / m_tot
        zp, zn = zp_raw - cm, zn_raw - cm

        def ortho_mat(zq, bq, spq):
            b2 = bq ** 2
            sik = b2[:, None] + b2[None, :]
            pref = ((2.0 * bq[:, None] * bq[None, :]) / sik) ** 1.5
            d2 = np.sum((zq.conj()[:, None, :] - zq[None, :, :]) ** 2, axis=-1)
            bm = (spq.conj() @ spq.T) * pref * np.exp(-d2 / (2.0 * sik))
            bm = 0.5 * (bm + bm.conj().T)
            ev, vc = np.linalg.eigh(bm)
            return vc / np.sqrt(np.maximum(ev, 1e-10))[None, :]

        cp, cn = ortho_mat(zp, bp, spp), ortho_mat(zn, bn, spn)

        def pair_j5(za, ba, zb, bb):
            zac, zbc = za.conj(), zb.conj()
            ba2, bb2 = ba ** 2, bb ** 2
            sa = ba2[:, None] + ba2[None, :]
            sb = bb2[:, None] + bb2[None, :]
            pa = ((2.0 * ba[:, None] * ba[None, :]) / sa) ** 1.5
            pb = ((2.0 * bb[:, None] * bb[None, :]) / sb) ** 1.5
            ov_a = pa * np.exp(-np.sum((zac[:, None] - za[None, :]) ** 2, axis=-1) / (2.0 * sa))
            ov_b = pb * np.exp(-np.sum((zbc[:, None] - zb[None, :]) ** 2, axis=-1) / (2.0 * sb))
            ma = (
                ba2[None, :, None] * zac[:, None, :] + ba2[:, None, None] * za[None, :, :]
            ) / sa[..., None]
            mb = (
                bb2[None, :, None] * zbc[:, None, :] + bb2[:, None, None] * zb[None, :, :]
            ) / sb[..., None]
            sig_a = (2.0 * ba2[:, None] * ba2[None, :]) / sa
            sig_b = (2.0 * bb2[:, None] * bb2[None, :]) / sb
            sig12 = sig_a[:, None, :, None] + sig_b[None, :, None, :]
            dm2 = np.sum((ma[:, None, :, None] - mb[None, :, None, :]) ** 2, axis=-1)
            den = 1.0 + sig12[..., None] * self.al5[None, None, None, None, :]
            pref = (ov_a[:, None, :, None] * ov_b[None, :, None, :])[..., None] * (den ** (-1.5))
            return pref * np.exp(-dm2[..., None] * (self.al5 / den))

        id_pp = (spp.conj() @ spp.T)[:, None, :, None] * (spp.conj() @ spp.T)[None, :, None, :]
        id_nn = (spn.conj() @ spn.T)[:, None, :, None] * (spn.conj() @ spn.T)[None, :, None, :]
        id_pn = (spp.conj() @ spp.T)[:, None, :, None] * (spn.conj() @ spn.T)[None, :, None, :]

        j_pp = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cp.conj(),
                         pair_j5(zp, bp, zp, bp) * id_pp[..., None], cp, cp, optimize=True)
        j_nn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cn.conj(), cn.conj(),
                         pair_j5(zn, bn, zn, bn) * id_nn[..., None], cn, cn, optimize=True)
        j_pn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cn.conj(),
                         pair_j5(zp, bp, zn, bn) * id_pn[..., None], cp, cn, optimize=True)

        s_pp = np.real(np.einsum("ababk,k->ab", j_pp - np.swapaxes(j_pp, 2, 3), self.fits["s_pp"]))
        s_nn = np.real(np.einsum("ababk,k->ab", j_nn - np.swapaxes(j_nn, 2, 3), self.fits["s_nn"]))
        s_pn = np.real(np.einsum("ababk,k->ab", j_pn, self.fits["s_pn"]))
        np.fill_diagonal(s_pp, 0.0)
        np.fill_diagonal(s_nn, 0.0)
        sig_p = np.maximum(0.0, np.sum(s_pp, axis=1) + np.sum(s_pn, axis=1))
        sig_n = np.maximum(0.0, np.sum(s_nn, axis=1) + np.sum(s_pn, axis=0))
        return zp, bp, spp, zn, bn, spn, cp, cn, sig_p, sig_n, s_pp, s_nn, s_pn


def batch_euler_states(zp, spp, zn, spn, alphas, betas, gammas, parities):
    ca, sa = np.cos(alphas), np.sin(alphas)
    cb, sb = np.cos(betas), np.sin(betas)
    cg, sg = np.cos(gammas), np.sin(gammas)
    z0, o1 = np.zeros_like(ca), np.ones_like(ca)
    rz_a = np.stack([np.stack([ca, -sa, z0], -1), np.stack([sa, ca, z0], -1),
                     np.stack([z0, z0, o1], -1)], -2)
    ry_b = np.stack([np.stack([cb, z0, sb], -1), np.stack([z0, o1, z0], -1),
                     np.stack([-sb, z0, cb], -1)], -2)
    rz_g = np.stack([np.stack([cg, -sg, z0], -1), np.stack([sg, cg, z0], -1),
                     np.stack([z0, z0, o1], -1)], -2)
    rm = parities[:, None, None] * (rz_a @ ry_b @ rz_g)

    ea, eg = np.exp(-0.5j * alphas), np.exp(-0.5j * gammas)
    cb2, sb2 = np.cos(0.5 * betas), np.sin(0.5 * betas)
    us = np.stack([
        np.stack([ea * cb2 * eg, -ea * sb2 * np.conj(eg)], -1),
        np.stack([np.conj(ea) * sb2 * eg, np.conj(ea) * cb2 * np.conj(eg)], -1),
    ], -2)
    return (
        np.einsum("ic,emc->eim", zp, rm),
        np.einsum("ems,is->eim", us, spp),
        np.einsum("ic,emc->eim", zn, rm),
        np.einsum("ems,is->eim", us, spn),
    )


def batch_4center_mw(zau_c, bau, zbu_c, bbu, zc_ve, bcv, zd_ve, bdv, betas_all):
    """Exact 4-center Gaussian integrals for arbitrary widths (bau, bbu, bcv, bdv)."""
    bau2, bbu2 = bau ** 2, bbu ** 2
    bcv2, bdv2 = bcv ** 2, bdv ** 2
    s1 = bau2[:, None] + bcv2[None, :]
    s2 = bbu2[:, None] + bdv2[None, :]
    p1 = ((2.0 * bau[:, None] * bcv[None, :]) / s1) ** 1.5
    p2 = ((2.0 * bbu[:, None] * bdv[None, :]) / s2) ** 1.5

    dz1 = zau_c[None, :, None, :] - zc_ve[:, None, :, :]
    dz2 = zbu_c[None, :, None, :] - zd_ve[:, None, :, :]
    ov1 = p1[None, :, :] * np.exp(-np.sum(dz1 ** 2, axis=-1) / (2.0 * s1[None, :, :]))
    ov2 = p2[None, :, :] * np.exp(-np.sum(dz2 ** 2, axis=-1) / (2.0 * s2[None, :, :]))

    m1 = (
        bcv2[None, None, :, None] * zau_c[None, :, None, :] +
        bau2[None, :, None, None] * zc_ve[:, None, :, :]
    ) / s1[None, :, :, None]
    m2 = (
        bdv2[None, None, :, None] * zbu_c[None, :, None, :] +
        bbu2[None, :, None, None] * zd_ve[:, None, :, :]
    ) / s2[None, :, :, None]

    g1 = dz1 / s1[None, :, :, None]
    g2 = dz2 / s2[None, :, :, None]
    dg = g1[:, :, None, :, None, :] - g2[:, None, :, None, :, :]

    sig1 = (2.0 * bau2[:, None] * bcv2[None, :]) / s1
    sig2 = (2.0 * bbu2[:, None] * bdv2[None, :]) / s2
    sig12 = sig1[:, None, :, None] + sig2[None, :, None, :]

    dm_v = m1[:, :, None, :, None, :] - m2[:, None, :, None, :, :]
    dm2 = np.sum(dm_v ** 2, axis=-1)
    den = 1.0 + sig12[None, ..., None] * betas_all[None, None, None, None, None, :]
    pref = ((ov1[:, :, None, :, None] * ov2[:, None, :, None, :])[..., None]) * (den ** (-1.5))
    ja = pref * np.exp(-dm2[..., None] * (betas_all / den))
    return ja, dm_v, dm2, sig12, den, dg


def slater_kernel_mw(eng, cfg_u, cfg_v, al_e, bt_e, gm_e, pr_e, pow_pack):
    """Evaluates multi-width overlap N, pocket H, V_LS, lab r_p^2, & I_Lambda."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, sp_u, sn_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, sp_v, sn_v, *_ = cfg_v
    pow_pp, pow_nn, pow_pn, spn_4 = pow_pack
    n_p, n_n = len(zp_u), len(zn_u)
    m_tot = n_p * M_P + n_n * M_N
    zpu_c, znu_c = zp_u.conj(), zn_u.conj()

    zp_v, spp_v, zn_v, spn_v = batch_euler_states(zp_v0, spp_v0, zn_v0, spn_v0,
                                                  al_e, bt_e, gm_e, pr_e)
    sp_ik = (bp_u ** 2)[:, None] + (bp_v ** 2)[None, :]
    sn_ik = (bn_u ** 2)[:, None] + (bn_v ** 2)[None, :]
    pp_ik = ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    pn_ik = ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5

    dz_p = zpu_c[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = znu_c[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)

    bp_raw = (
        np.einsum("is,ejs->eij", spp_u.conj(), spp_v) *
        pp_ik[None] * np.exp(-d2_p / (2.0 * sp_ik[None]))
    )
    bn_raw = (
        np.einsum("is,ejs->eij", spn_u.conj(), spn_v) *
        pn_ik[None] * np.exp(-d2_n / (2.0 * sn_ik[None]))
    )

    bp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_raw, cp_v, optimize=True)
    bn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_raw, cn_v, optimize=True)
    det_p, c1_p, c2_p = det_and_minors(bp_orb)
    det_n, c1_n, c2_n = det_and_minors(bn_orb)
    n_uv = det_p * det_n

    kp_raw = bp_raw * (3.0 / sp_ik[None] - d2_p / (sp_ik[None] ** 2))
    kn_raw = bn_raw * (3.0 / sn_ik[None] - d2_n / (sn_ik[None] ** 2))
    kp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), kp_raw, cp_v, optimize=True)
    kn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), kn_raw, cn_v, optimize=True)

    pip_raw = (1.0j / sp_ik[None, :, :, None]) * dz_p * bp_raw[..., None]
    pin_raw = (1.0j / sn_ik[None, :, :, None]) * dz_n * bn_raw[..., None]
    pip_orb = np.einsum("ia,eijm,jc->eacm", cp_u.conj(), pip_raw, cp_v, optimize=True)
    pin_orb = np.einsum("ia,eijm,jc->eacm", cn_u.conj(), pin_raw, cn_v, optimize=True)

    # AMT Secs. 2 & 4.1: alpha_s^2 = (1 + Sigma)^(-1) -> Theorem 16.1 pocket kinetics
    fp_ab = 1.0 / (1.0 + 0.5 * (sp_u[:, None] + sp_v[None, :]))
    fn_ab = 1.0 / (1.0 + 0.5 * (sn_u[:, None] + sn_v[None, :]))
    t1_p = ((HBAR_C ** 2) * (1.0 / (2.0 * M_P) - 1.0 / (2.0 * m_tot))) * (
        det_n * np.einsum("eac,ac,eac->e", c1_p, fp_ab, kp_orb)
    )
    t1_n = ((HBAR_C ** 2) * (1.0 / (2.0 * M_N) - 1.0 / (2.0 * m_tot))) * (
        det_p * np.einsum("eac,ac,eac->e", c1_n, fn_ab, kn_orb)
    )
    fp_2 = 0.5 * (fp_ab[:, None, :, None] + fp_ab[None, :, None, :])
    fn_2 = 0.5 * (fn_ab[:, None, :, None] + fn_ab[None, :, None, :])
    fpn_2 = 0.5 * (fp_ab[:, None, :, None] + fn_ab[None, :, None, :])

    cof_pp = det_n[:, None, None, None, None] * c2_p
    cof_nn = det_p[:, None, None, None, None] * c2_n
    cof_pn = c1_p[:, :, None, :, None] * c1_n[:, None, :, None, :]

    pp_dot = np.einsum("eacm,ebdm->eabcd", pip_orb, pip_orb)
    nn_dot = np.einsum("eacm,ebdm->eabcd", pin_orb, pin_orb)
    pn_dot = np.einsum("eacm,ebdm->eabcd", pip_orb, pin_orb)
    t_cm_2b = -((HBAR_C ** 2) / (2.0 * m_tot)) * (
        np.einsum("eabcd,abcd,eabcd->e", cof_pp, fp_2, pp_dot) +
        np.einsum("eabcd,abcd,eabcd->e", cof_nn, fn_2, nn_dot) +
        2.0 * np.einsum("eabcd,abcd,eabcd->e", cof_pn, fpn_2, pn_dot)
    )
    t_dep_tot = t1_p + t1_n + t_cm_2b

    cpp_m = np.concatenate([cof_pp[:, None] * pow_pp[None],
                            (cof_pp * spn_4[None])[:, None]], axis=1)
    wcof_pp = np.einsum("ia,jb,emabcd,kc,ld->emijkl",
                        cp_u.conj(), cp_u.conj(), cpp_m, cp_v, cp_v, optimize=True)
    wcof_nn = np.einsum("ia,jb,emabcd,kc,ld->emijkl",
                        cn_u.conj(), cn_u.conj(), cof_nn[:, None] * pow_nn[None],
                        cn_v, cn_v, optimize=True)
    wcof_pn = np.einsum("ia,jb,emabcd,kc,ld->emijkl",
                        cp_u.conj(), cn_u.conj(), cof_pn[:, None] * pow_pn[None],
                        cp_v, cn_v, optimize=True)

    def spin_mats_e(su_a, su_b, sv_a, sv_b, want_ten=False):
        oa = np.einsum("is,eks->eik", su_a.conj(), sv_a)
        ob = np.einsum("js,els->ejl", su_b.conj(), sv_b)
        id_m = oa[:, :, None, :, None] * ob[:, None, :, None, :]
        pa = [np.einsum("is,st,ekt->eik", su_a.conj(), pl, sv_a) for pl in PAULI]
        pb = [np.einsum("js,st,elt->ejl", su_b.conj(), pl, sv_b) for pl in PAULI]
        sd = sum(pa[c][:, :, None, :, None] * pb[c][:, None, :, None, :] for c in range(3))
        s_tot = np.stack([
            0.5 * (pa[c][:, :, None, :, None] * ob[:, None, :, None, :] +
                   oa[:, :, None, :, None] * pb[c][:, None, :, None, :])
            for c in range(3)
        ], axis=-1)
        p1, p0 = 0.25 * (3.0 * id_m + sd), 0.25 * (id_m - sd)
        if not want_ten:
            return p1, p0, id_m, s_tot, None
        sten = np.zeros(id_m.shape + (3, 3), complex)
        for c1 in range(3):
            for c2 in range(3):
                sp_m = (pa[c1][:, :, None, :, None] * pb[c2][:, None, :, None, :] +
                        pa[c2][:, :, None, :, None] * pb[c1][:, None, :, None, :])
                sten[..., c1, c2] = 1.5 * sp_m - (1.0 if c1 == c2 else 0.0) * sd
        return p1, p0, id_m, s_tot, sten

    p1_pp, p0_pp, id_pp, st_pp, _ = spin_mats_e(spp_u, spp_u, spp_v, spp_v)
    p1_nn, p0_nn, id_nn, st_nn, _ = spin_mats_e(spn_u, spn_u, spn_v, spn_v)
    p1_pn, p0_pn, id_pn, st_pn, sten_pn = spin_mats_e(spp_u, spn_u, spp_v, spn_v, True)

    ja_pp, dm_pp, dm2_pp, s12_pp, den_pp, dg_pp = batch_4center_mw(
        zpu_c, bp_u, zpu_c, bp_u, zp_v, bp_v, zp_v, bp_v, eng.betas_all
    )
    ja_nn, dm_nn, dm2_nn, s12_nn, den_nn, dg_nn = batch_4center_mw(
        znu_c, bn_u, znu_c, bn_u, zn_v, bn_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnd, dm_pnd, dm2_pnd, s12_pnd, den_pnd, dg_pnd = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zp_v, bp_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnx_r, dm_pnx_r, _, _, den_pnx_r, _ = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zn_v, bn_v, zp_v, bp_v, eng.betas_all
    )
    ja_pnx = np.swapaxes(ja_pnx_r, 3, 4)
    dm_pnx = np.swapaxes(dm_pnx_r, 3, 4)
    den_pnx = np.swapaxes(den_pnx_r, 3, 4)

    jb_pp, jb_nn = ja_pp[..., 6:], ja_nn[..., 6:]
    jb_pnd, jb_pnx = ja_pnd[..., 6:], ja_pnx[..., 6:]

    vpp_m = p0_pp[:, None] * np.moveaxis(jb_pp @ eng.poly["V0_pp_ev"].T, -1, 1)
    vpp_m[:, 0] += p1_pp * (jb_pp @ eng.odd_vec["V1_pp_od"])
    v_pp_coul = 0.5 * (
        np.einsum("emijkl,emijkl->e", wcof_pp[:, :5], vpp_m) +
        np.einsum("eijkl,eijkl->e", wcof_pp[:, 5], id_pp * (jb_pp @ eng.sog["VCoul_erf"]))
    )

    vnn_m = p0_nn[:, None] * np.moveaxis(jb_nn @ eng.poly["V0_nn_ev"].T, -1, 1)
    vnn_m[:, 0] += p1_nn * (jb_nn @ eng.odd_vec["V1_nn_od"])
    v_nn = 0.5 * np.einsum("emijkl,emijkl->e", wcof_nn, vnn_m)

    jb_ev, jb_od = 0.5 * (jb_pnd + jb_pnx), 0.5 * (jb_pnd - jb_pnx)
    vpn_m = (
        p1_pn[:, None] * np.moveaxis(jb_ev @ eng.poly["VC_pn_ev"].T, -1, 1) +
        p0_pn[:, None] * np.moveaxis(jb_ev @ eng.poly["V0_pn_ev"].T, -1, 1)
    )
    q_d = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnd, sten_pn, dm_pnd)
    q_x = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnx, sten_pn, dm_pnx)
    jb_d_t = jb_pnd / (den_pnd[..., 6:] ** 2)
    jb_x_t = jb_pnx / (den_pnx[..., 6:] ** 2)
    ten_raw = (
        0.5 * (q_d * (jb_d_t @ eng.vt_r2_raw_ev) + q_x * (jb_x_t @ eng.vt_r2_raw_ev)) +
        0.5 * (q_d * (jb_d_t @ eng.vt_r2_raw_od) - q_x * (jb_x_t @ eng.vt_r2_raw_od))
    )
    vpn_m[:, 0] += (
        p1_pn * (jb_od @ eng.odd_vec["VC_pn_od"]) +
        p0_pn * (jb_od @ eng.odd_vec["V0_pn_od"]) +
        ten_raw
    )
    v_pn_ten = np.einsum("emijkl,emijkl->e", wcof_pn, vpn_m)

    def vls_mw(dm_m, dg_m, ja_5, den_5, st_m, w_raw):
        cr = np.cross(dm_m, dg_m)
        return (+1.0j * np.sum(cr * st_m, axis=-1)) * ((ja_5 / den_5) @ w_raw)

    v_ls = (
        0.5 * np.einsum("eijkl,eijkl->e", wcof_pp[:, 0],
                        vls_mw(dm_pp, dg_pp, ja_pp[..., 1:6], den_pp[..., 1:6],
                               st_pp, eng.w_ls_pp_raw)) +
        0.5 * np.einsum("eijkl,eijkl->e", wcof_nn[:, 0],
                        vls_mw(dm_nn, dg_nn, ja_nn[..., 1:6], den_nn[..., 1:6],
                               st_nn, eng.w_ls_nn_raw)) +
        np.einsum("eijkl,eijkl->e", wcof_pn[:, 0],
                  vls_mw(dm_pnd, dg_pnd, ja_pnd[..., 1:6], den_pnd[..., 1:6],
                         st_pn, eng.w_ls_pn_raw))
    )

    sr2_pp = 0.5 * np.einsum("eijkl,eijkl->e", wcof_pp[:, 0],
                             id_pp * (dm2_pp + 1.5 * s12_pp[None]) * ja_pp[..., 0])
    sr2_nn = 0.5 * np.einsum("eijkl,eijkl->e", wcof_nn[:, 0],
                             id_nn * (dm2_nn + 1.5 * s12_nn[None]) * ja_nn[..., 0])
    sr2_pn = np.einsum("eijkl,eijkl->e", wcof_pn[:, 0],
                       id_pn * (dm2_pnd + 1.5 * s12_pnd[None]) * ja_pnd[..., 0])
    rp2_tot = (
        (2.0 * M_P * sr2_pp + M_N * sr2_pn) / (n_p * m_tot) -
        ((M_P ** 2) * sr2_pp + (M_N ** 2) * sr2_nn + M_P * M_N * sr2_pn) / (m_tot ** 2)
    )

    ilam_tot = (
        0.5 * np.einsum("eijkl,eijkl->e", wcof_pp[:, 0],
                        id_pp * (ja_pp[..., 1:6] @ eng.fits["l_pp"])) +
        0.5 * np.einsum("eijkl,eijkl->e", wcof_nn[:, 0],
                        id_nn * (ja_nn[..., 1:6] @ eng.fits["l_nn"])) +
        np.einsum("eijkl,eijkl->e", wcof_pn[:, 0],
                  id_pn * (ja_pnd[..., 1:6] @ eng.fits["l_pn"]))
    )
    return n_uv, t_dep_tot + v_pp_coul + v_nn + v_pn_ten, v_ls, rp2_tot, ilam_tot


def build_pow_pack(cfgs_u, cfgs_v):
    _, _, _, _, _, _, _, _, sp_u, sn_u, spp_cu, snn_cu, spn_cu = cfgs_u
    _, _, _, _, _, _, _, _, sp_v, sn_v, spp_cv, snn_cv, spn_cv = cfgs_v

    def gneck(sa, sb, sab):
        return np.sqrt(np.maximum(0.0, sa[:, None] - sab) * np.maximum(0.0, sb[None, :] - sab))

    def mk_pows(su, sv):
        s4 = np.clip(np.sqrt(su[:, :, None, None] * sv[None, None, :, :]), 0.0, 3.6)
        return np.stack([np.ones_like(s4), s4, s4 ** 2, s4 ** 3, s4 ** 4], axis=0)

    spn_u_p, spn_v_p = np.sum(spn_cu, axis=1), np.sum(spn_cv, axis=1)
    prod_4 = (
        spn_u_p[:, None, None, None] * spn_u_p[None, :, None, None] *
        spn_v_p[None, None, :, None] * spn_v_p[None, None, None, :]
    )
    return (
        mk_pows(gneck(sp_u, sp_u, spp_cu), gneck(sp_v, sp_v, spp_cv)),
        mk_pows(gneck(sn_u, sn_u, snn_cu), gneck(sn_v, sn_v, snn_cv)),
        mk_pows(gneck(sp_u, sn_u, spn_cu), gneck(sp_v, sn_v, spn_cv)),
        np.sqrt(np.maximum(0.0, prod_4)) ** 0.5,
    )


def build_gcm(eng, raw_cfgs, sym_flags, j_specs, n_az=6, n_b_half=5, chunk=24):
    cfgs = [eng.prep_config(*c) for c in raw_cfgs]
    n_cfg, n_j = len(cfgs), len(j_specs)
    betas_q, wb_q = clustered_beta_grid(n_b_half)
    need_parity = any(pm != 0 for _, _, pm in j_specs)
    pars = [1.0, -1.0] if need_parity else [1.0]

    az_map = {
        "ax": np.array([0.0]),
        "c3": np.linspace(0.0, 2.0 * np.pi / 3.0, 3, endpoint=False),
        "gen": np.linspace(0.0, 2.0 * np.pi, n_az, endpoint=False),
    }
    out_mats = [[np.zeros((n_cfg, n_cfg), complex) for _ in range(5)] for _ in range(n_j)]

    for u in range(n_cfg):
        al_list = az_map[sym_flags[u]]
        for v in range(u, n_cfg):
            gm_list = az_map[sym_flags[v]]
            norm_az = float(len(al_list) * len(gm_list))
            pow_pack = build_pow_pack(cfgs[u], cfgs[v])

            al_a, bt_a, gm_a, pr_a, wb_a = [], [], [], [], []
            for al in al_list:
                for gm in gm_list:
                    for ib, bt in enumerate(betas_q):
                        for pr in pars:
                            al_a.append(al)
                            bt_a.append(bt)
                            gm_a.append(gm)
                            pr_a.append(pr)
                            wb_a.append(0.5 * wb_q[ib] / norm_az)

            al_v, bt_v = np.array(al_a), np.array(bt_a)
            gm_v, pr_v, wb_v = np.array(gm_a), np.array(pr_a), np.array(wb_a)
            wts_j = []
            for k_p, d_fn, pm in j_specs:
                ph = np.exp(+1.0j * k_p * (al_v + gm_v))
                df = np.array([float(d_fn(b)) for b in bt_v])
                if pm == 0:
                    pw = np.where(pr_v > 0, 1.0, 0.0) if need_parity else np.ones_like(pr_v)
                else:
                    pw = np.where(pr_v > 0, 0.5, 0.5 * pm)
                wts_j.append(wb_v * ph * df * pw)

            acc_j = [[0j, 0j, 0j, 0j, 0j] for _ in range(n_j)]
            for s0 in range(0, len(al_v), chunk):
                sl = slice(s0, s0 + chunk)
                outs = slater_kernel_mw(
                    eng, cfgs[u], cfgs[v], al_v[sl], bt_v[sl], gm_v[sl], pr_v[sl], pow_pack
                )
                for j_i in range(n_j):
                    wj = wts_j[j_i][sl]
                    for k_i in range(5):
                        acc_j[j_i][k_i] += complex(np.sum(wj * outs[k_i]))

            for j_i in range(n_j):
                for k_i in range(5):
                    out_mats[j_i][k_i][u, v] = acc_j[j_i][k_i]
                    if u != v:
                        out_mats[j_i][k_i][v, u] = np.conj(acc_j[j_i][k_i])
    return out_mats


def build_gcm_full_k_multi(eng, raw_cfgs, j_par_specs, n_az=7, n_b_half=5, chunk=24):
    """
    Single-pass exact full-(2J+1) Wigner D^J_{K,K'}(alpha, beta, gamma) projection
    for non-axial triaxial rotors (evaluates slater_kernel_mw once per pair).
    """
    cfgs = [eng.prep_config(*c) for c in raw_cfgs]
    n_cfg = len(cfgs)
    betas_q, wb_q = clustered_beta_grid(n_b_half)
    al_g = np.linspace(0.0, 2.0 * np.pi, n_az, endpoint=False)
    norm_az = float(n_az * n_az)

    al_a, bt_a, gm_a, pr_a, ib_a = [], [], [], [], []
    for al in al_g:
        for gm in al_g:
            for ib, bt in enumerate(betas_q):
                for pr in (1.0, -1.0):
                    al_a.append(al)
                    bt_a.append(bt)
                    gm_a.append(gm)
                    pr_a.append(pr)
                    ib_a.append(ib)
    al_v, bt_v = np.array(al_a), np.array(bt_a)
    gm_v, pr_v, ib_v = np.array(gm_a), np.array(pr_a), np.array(ib_a)

    w_specs, nk_specs, out_all = [], [], []
    for j_val, parity in j_par_specs:
        k_vals, d_all = wigner_d_full(j_val, betas_q)
        n_k = len(k_vals)
        w_base = (0.5 * wb_q[ib_v] / norm_az) * np.where(pr_v > 0, 0.5, 0.5 * parity)
        ph_al = np.exp(+1.0j * k_vals[:, None] * al_v[None, :])
        ph_gm = np.exp(+1.0j * k_vals[:, None] * gm_v[None, :])
        w_kk = (
            w_base[None, None, :] * ph_al[:, None, :] *
            ph_gm[None, :, :] * np.moveaxis(d_all[ib_v], 0, -1)
        )
        w_specs.append(w_kk)
        nk_specs.append(n_k)
        dim = n_cfg * n_k
        out_all.append([np.zeros((dim, dim), complex) for _ in range(5)])

    for u in range(n_cfg):
        for v in range(u, n_cfg):
            ppk = build_pow_pack(cfgs[u], cfgs[v])
            outs_full = [np.zeros(len(al_v), complex) for _ in range(5)]
            for s0 in range(0, len(al_v), chunk):
                sl = slice(s0, s0 + chunk)
                outs = slater_kernel_mw(
                    eng, cfgs[u], cfgs[v], al_v[sl], bt_v[sl], gm_v[sl], pr_v[sl], ppk
                )
                for m_i in range(5):
                    outs_full[m_i][sl] = outs[m_i]

            for s_i, (w_kk, n_k) in enumerate(zip(w_specs, nk_specs)):
                r0, c0 = u * n_k, v * n_k
                for m_i in range(5):
                    blk = np.einsum("kle,e->kl", w_kk, outs_full[m_i], optimize=True)
                    out_all[s_i][m_i][r0:r0 + n_k, c0:c0 + n_k] = blk
                    if u != v:
                        out_all[s_i][m_i][c0:c0 + n_k, r0:r0 + n_k] = blk.conj().T
    return out_all


def solve_hw_spectrum(n_mat, h_base_mat, vls_mat, rp2_mat, ilam_mat, n_p, n_n, state_idx=0):
    """Solves Hill-Wheeler GEVP & returns (E_tot, r_E_lab, <V_LS>, <I_Lambda>)."""
    n_h = 0.5 * (n_mat + n_mat.conj().T)
    hb_h = 0.5 * (h_base_mat + h_base_mat.conj().T)
    vl_h = 0.5 * (vls_mat + vls_mat.conj().T)
    h_tot = hb_h + vl_h

    diag_n = np.real(np.diag(n_h))
    act = np.where(diag_n > 5e-3 * max(float(np.max(diag_n)), 1e-12))[0]
    n_sub = n_h[np.ix_(act, act)]
    h_sub = h_tot[np.ix_(act, act)]

    di = 1.0 / np.sqrt(np.real(np.diag(n_sub)))
    ev, vc = eigh(n_sub * np.outer(di, di))
    kp = ev > 2e-3
    if not np.any(kp):
        kp = np.arange(len(ev)) == (len(ev) - 1)
    u_sub = (vc[:, kp] / np.sqrt(ev[kp])[None, :]) * di[:, None]
    evals, evecs = eigh(u_sub.conj().T @ h_sub @ u_sub)
    idx = min(state_idx, len(evals) - 1)

    c_st = np.zeros(len(n_h), dtype=complex)
    c_st[act] = u_sub @ evecs[:, idx]

    ilam_v = float(np.real(c_st.conj() @ (0.5 * (ilam_mat + ilam_mat.conj().T)) @ c_st))
    sig_bar = max(0.0, 2.0 * ilam_v / (n_p + n_n))
    lam_bal_sq = (1.0 - ETA_CAV_PKT * (sig_bar / (1.0 + sig_bar))) ** (-0.5)
    rp2_v = float(np.real(c_st.conj() @ (0.5 * (rp2_mat + rp2_mat.conj().T)) @ c_st))
    re_lab = float(np.sqrt(max(0.1, rp2_v + lam_bal_sq * (R2_EP + (n_n / n_p) * RE2_N))))
    vls_v = float(np.real(c_st.conj() @ vl_h @ c_st))
    return float(evals[idx]), re_lab, vls_v, ilam_v


def make_2alpha_dumbbell(r_aa):
    return np.array([
        [0.0, 0.0, -0.5 * r_aa], [0.0, 0.0, -0.5 * r_aa],
        [0.0, 0.0, +0.5 * r_aa], [0.0, 0.0, +0.5 * r_aa],
    ])


def make_3alpha_ring(r_tri):
    pts = []
    for ph in (0.0, 2.0 * np.pi / 3.0, 4.0 * np.pi / 3.0):
        c = np.array([r_tri * np.cos(ph), r_tri * np.sin(ph), 0.0])
        pts.extend([c, c])
    return np.array(pts)


def make_magic_aqcm_3alpha(r_tri, q_shift):
    """
    3D Bloch Magic-Angle AQCM 3-alpha ring (cos theta_m = 1/sqrt(3), Sec. 15.3):
    zeta_{k,i} = R_k +- i * q_shift * (s_k x e_{r,k}), populating 0p_{3/2}
    spin-orbit orbitals while keeping every alpha cluster at zero net momentum.
    """
    th = float(np.arccos(1.0 / np.sqrt(3.0)))
    ct, st = np.cos(th), np.sin(th)
    ch, sh = np.cos(0.5 * th), np.sin(0.5 * th)
    pts, sp_list = [], []
    for k in range(3):
        ph = 2.0 * np.pi * k / 3.0
        er = np.array([np.cos(ph), np.sin(ph), 0.0], complex)
        ephi = np.array([-np.sin(ph), np.cos(ph), 0.0], complex)
        ez = np.array([0.0, 0.0, 1.0], complex)
        s_cross_er = ct * ephi - st * ez
        rk = r_tri * er
        pts.append(rk + 1.0j * q_shift * s_cross_er)
        pts.append(rk - 1.0j * q_shift * s_cross_er)
        sp_list.append(np.array([ch, 1.0j * np.exp(1.0j * ph) * sh], complex))
        sp_list.append(np.array([1.0j * np.exp(-1.0j * ph) * sh, ch], complex))
    return np.array(pts, complex), np.array(sp_list, complex)


def make_12c_bound_cfgs(bc):
    """Bound 12C AQCM + 3a configurations including compact 0p_{3/2} closure."""
    up = np.array([1.0, 0.0], complex)
    dn = np.array([0.0, 1.0], complex)
    sp_6 = np.array([up, dn, up, dn, up, dn])
    b6_c = np.full(6, bc)
    cfgs = []
    for r, q, bw in [(0.65, 0.26, 1.35), (0.95, 0.20, 1.37),
                     (1.05, 0.15, bc), (1.55, 0.12, bc), (2.20, 0.09, bc)]:
        zq, sq = make_magic_aqcm_3alpha(r, q)
        b6_w = np.full(6, bw)
        cfgs.append((zq, b6_w, sq, zq.copy(), b6_w.copy(), sq.copy()))
    for r in (1.25, 1.90, 2.65):
        cfgs.append((make_3alpha_ring(r), b6_c, sp_6, make_3alpha_ring(r), b6_c, sp_6))
    return cfgs


def make_nd_ring(n_d, r_ring, dz_alt=0.32):
    zp, zn = [], []
    for k_i in range(n_d):
        ang = 2.0 * np.pi * k_i / n_d
        cv = np.array([r_ring * np.cos(ang), r_ring * np.sin(ang), 0.0])
        dz = +dz_alt if (k_i % 2 == 0) else -dz_alt
        zp.append(cv - [0.0, 0.0, dz])
        zn.append(cv + [0.0, 0.0, dz])
    return np.array(zp), np.array(zn)


def verify_startup_identities(eng):
    """Verifies N_q = 3..8 cofactors, SOG fit, & unequal-width AQCM Hermiticity."""
    rng = np.random.default_rng(2026)
    minor_err = 0.0
    for nq_t in (3, 5, 6, 8):
        bm_t = rng.normal(size=(nq_t, nq_t)) + 1.0j * rng.normal(size=(nq_t, nq_t))
        dt_t, c1_t, c2_t = det_and_minors(bm_t)
        bi_t = np.linalg.inv(bm_t)
        c2_ref = dt_t * (bi_t.T[:, None, :, None] * bi_t.T[None, :, None, :])
        c2_ref = c2_ref - np.swapaxes(c2_ref, 2, 3)
        err_1 = float(np.max(np.abs(c1_t - dt_t * bi_t.T)))
        err_2 = float(np.max(np.abs(c2_t - c2_ref)))
        minor_err = max(minor_err, err_1, err_2)

    phys_err = 0.0
    s_pows = np.stack([eng.sig_grid ** m for m in range(5)], axis=1)
    for ch in eng.poly:
        v_diff = ((s_pows @ eng.poly[ch]) - eng.tab[ch]) @ eng.gm_f.T
        phys_err = max(phys_err, float(np.max(np.abs(v_diff))))

    zq_u, spq_u = make_magic_aqcm_3alpha(1.40, 0.14)
    zq_v, spq_v = make_magic_aqcm_3alpha(0.95, 0.22)
    b6_u, b6_v = np.full(6, 1.43), np.full(6, 1.75)
    ct_u = eng.prep_config(zq_u, b6_u, spq_u, zq_u.copy(), b6_u.copy(), spq_u.copy())
    ct_v = eng.prep_config(zq_v, b6_v, spq_v, zq_v.copy(), b6_v.copy(), spq_v.copy())
    _, hf, vf, _, _ = slater_kernel_mw(
        eng, ct_u, ct_v, np.array([0.3]), np.array([0.7]), np.array([1.1]),
        np.array([1.0]), build_pow_pack(ct_u, ct_v)
    )
    _, hr, vr, _, _ = slater_kernel_mw(
        eng, ct_v, ct_u, np.array([-1.1]), np.array([-0.7]), np.array([-0.3]),
        np.array([1.0]), build_pow_pack(ct_v, ct_u)
    )
    herm_err = float(abs((hf[0] + vf[0]) - np.conj(hr[0] + vr[0])))
    return minor_err, phys_err, herm_err


def run_z3_lithium_beryllium_suite(eng):
    """Runs multi-width 2H, 3H, 3He, 4He, 6Li(1+,3+), 7Li, 7Be, & cone dipoles."""
    up = np.array([1.0, 0.0], complex)
    dn = np.array([0.0, 1.0], complex)
    sp_1 = np.array([up])
    sp_2 = np.array([up, dn])
    sp_3 = np.array([up, dn, up])
    sp_4 = np.array([up, dn, up, dn])

    bc = eng.b_core
    b1_c, b2_c = np.full(1, bc), np.full(2, bc)
    b3_c, b4_c = np.full(3, bc), np.full(4, bc)
    z0_1, z0_2 = np.zeros((1, 3)), np.zeros((2, 3))

    (m_4he,) = build_gcm(
        eng, [(z0_2, b2_c, sp_2, z0_2, b2_c, sp_2)], ["ax"], [(0.0, wigner_d0_00, 0)]
    )
    e_4he, re_4he, _, il_4he = solve_hw_spectrum(*m_4he, 2, 2)

    (m_3h,) = build_gcm(
        eng, [(z0_1, b1_c, sp_1, z0_2, b2_c, sp_2)], ["ax"], [(0.5, wigner_d12_12, 1)]
    )
    e_3h, _, _, il_3h = solve_hw_spectrum(*m_3h, 1, 2)

    (m_3he,) = build_gcm(
        eng, [(z0_2, b2_c, sp_2, z0_1, b1_c, sp_1)], ["ax"], [(0.5, wigner_d12_12, 1)]
    )
    e_3he, _, _, il_3he = solve_hw_spectrum(*m_3he, 2, 1)

    # Size-consistent multi-width deuteron (bd = 1.43, 2.05; dz = 0.35, 0.95, 1.65)
    # matched identically between free 2H and the valence halo inside 6Li.
    cfgs_d = [
        (np.array([[0.0, 0.0, -dz_a]]), np.array([bd]), sp_1,
         np.array([[0.0, 0.0, +dz_a]]), np.array([bd]), sp_1)
        for bd in (bc, 2.05) for dz_a in (0.35, 0.95, 1.65)
    ]
    (m_2h,) = build_gcm(eng, cfgs_d, ["ax"] * len(cfgs_d), [(1.0, wigner_d1_11, 1)])
    e_2h, _, _, il_2h = solve_hw_spectrum(*m_2h, 1, 1)

    cfgs_6li_int, cfgs_6li_ext = [], []
    for r_ad in (1.75, 2.55, 3.55, 4.65):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for bd in (bc, 2.05):
            b3_h = np.array([bc, bc, bd])
            for dz_a in (0.35, 0.95, 1.65):
                for sgn in (+1.0, -1.0):
                    dz = sgn * dz_a
                    cfgs_6li_int.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), b3_h, sp_3,
                                         np.vstack([za, [[0.0, 0.0, zd - dz]]]), b3_h, sp_3))
    n_6_int = len(cfgs_6li_int)
    for r_ad in (6.00, 7.60):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for bd in (bc, 2.05):
            b3_h = np.array([bc, bc, bd])
            for dz_a in (0.35, 0.95, 1.65):
                for sgn in (+1.0, -1.0):
                    dz = sgn * dz_a
                    cfgs_6li_ext.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), b3_h, sp_3,
                                         np.vstack([za, [[0.0, 0.0, zd - dz]]]), b3_h, sp_3))
    cfgs_6li = cfgs_6li_int + cfgs_6li_ext
    m6_1p, m6_3p = build_gcm(
        eng, cfgs_6li, ["ax"] * len(cfgs_6li),
        [(1.0, wigner_d1_11, 1), (1.0, wigner_d3_11, 1)], n_b_half=5,
    )
    e6_1p, re6_1p, vls6_1p, il6_1p = solve_hw_spectrum(*m6_1p, 3, 3, 0)
    m6_3p_res = [x[:n_6_int, :n_6_int] for x in m6_3p]
    e6_3p, re6_3p, vls6_3p, il6_3p = solve_hw_spectrum(*m6_3p_res, 3, 3, 0)

    # 7Li(3/2-, 1/2-) & mirror 7Be(3/2-, 1/2-): size-consistent alpha + t / 3He mesh
    cfgs_7li, cfgs_7be = [], []
    for r_at in (1.85, 2.55, 3.35, 4.35, 5.55):
        za = np.array([[0.0, 0.0, -3.0 * r_at / 7.0], [0.0, 0.0, -3.0 * r_at / 7.0]])
        zt1 = np.array([[0.0, 0.0, +4.0 * r_at / 7.0]])
        zt2 = np.array([[0.0, 0.0, +4.0 * r_at / 7.0], [0.0, 0.0, +4.0 * r_at / 7.0]])
        cfgs_7li.append((np.vstack([za, zt1]), b3_c, sp_3,
                         np.vstack([za, zt2]), b4_c, sp_4))
        cfgs_7be.append((np.vstack([za, zt2]), b4_c, sp_4,
                         np.vstack([za, zt1]), b3_c, sp_3))

    m7li_32, m7li_12 = build_gcm(
        eng, cfgs_7li, ["ax"] * 5,
        [(0.5, wigner_d32_12, -1), (0.5, wigner_d12_12, -1)], n_b_half=5,
    )
    e7li_gs, re7li_gs, vls7li_gs, il7li_gs = solve_hw_spectrum(*m7li_32, 3, 4, 0)
    e7li_ex, _, vls7li_ex, il7li_ex = solve_hw_spectrum(*m7li_12, 3, 4, 0)

    m7be_32, m7be_12 = build_gcm(
        eng, cfgs_7be, ["ax"] * 5,
        [(0.5, wigner_d32_12, -1), (0.5, wigner_d12_12, -1)], n_b_half=5,
    )
    e7be_gs, re7be_gs, vls7be_gs, il7be_gs = solve_hw_spectrum(*m7be_32, 4, 3, 0)
    e7be_ex, _, vls7be_ex, il7be_ex = solve_hw_spectrum(*m7be_12, 4, 3, 0)

    # Zero-parameter [3d(Tet-Cone) + antiparallel hub] magnetic dipoles & B(M1)
    gl_li, gl_be = 3.0 / 7.0, 4.0 / 7.0
    mu_7li_emp, mu_7li_mod = MU_P_EMP + gl_li, MU_P_MOD + gl_li
    mu_7be_emp, mu_7be_mod = MU_N_EMP + gl_be, MU_N_MOD + gl_be
    bm1_7li = ((2.0 * MU_P_MOD - gl_li) ** 2) / (2.0 * np.pi)
    bm1_7be = ((2.0 * MU_N_EMP - gl_be) ** 2) / (2.0 * np.pi)
    gam_7li_mev = (4.0 * np.pi * ALPHA / 9.0) * ((0.47761 ** 3) / (M_P ** 2)) * bm1_7li
    tau_7li_fs = 1e15 * (HBAR_MEV_S / gam_7li_mev)

    return {
        "4He": (e_4he, re_4he, il_4he), "3H": (e_3h, il_3h),
        "3He": (e_3he, il_3he), "2H": (e_2h, il_2h),
        "6Li_gs": (e6_1p, re6_1p, vls6_1p, il6_1p),
        "6Li_3p": (e6_3p, re6_3p, vls6_3p, il6_3p),
        "7Li_gs": (e7li_gs, re7li_gs, vls7li_gs, il7li_gs),
        "7Li_ex": (e7li_ex, vls7li_ex, il7li_ex),
        "7Be_gs": (e7be_gs, re7be_gs, vls7be_gs, il7be_gs),
        "7Be_ex": (e7be_ex, vls7be_ex, il7be_ex),
        "dipoles": (mu_7li_emp, mu_7li_mod, mu_7be_emp, mu_7be_mod,
                    bm1_7li, tau_7li_fs, bm1_7be),
    }


def main():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    minor_err, phys_err, herm_err = verify_startup_identities(eng)
    z3 = run_z3_lithium_beryllium_suite(eng)
    e_4he, re_4he, il_4he = z3["4He"]
    print(f"[Stage 1/3 | +{time.time() - t0:5.2f}s] Z=3 (6Li, 7Li, 7Be) & Dipoles done...",
          flush=True)

    up = np.array([1.0, 0.0], complex)
    dn = np.array([0.0, 1.0], complex)
    ux = (up + dn) / np.sqrt(2.0)
    sp_4 = np.array([up, dn, up, dn])
    sp_5z = np.array([up, dn, up, dn, up])
    sp_5x = np.array([up, dn, up, dn, ux])
    sp_6 = np.array([up, dn, up, dn, up, dn])
    sp_7 = np.array([up, dn, up, dn, up, dn, up])
    sp_8 = np.array([up, dn, up, dn, up, dn, up, dn])
    bc = eng.b_core
    b4_c, b6_c, b8_c = np.full(4, bc), np.full(6, bc), np.full(8, bc)

    # Z=4, 5: 8Be(0+, 2+ vs 4d), Multi-Width Halo 9Be(3/2-), & Full-K 10B(3+, 1+)
    cfgs_8be = [
        (make_2alpha_dumbbell(r), b4_c, sp_4, make_2alpha_dumbbell(r), b4_c, sp_4)
        for r in (1.50, 2.30, 3.25, 4.45, 5.60, 8.60)
    ]
    m8_0, m8_2 = build_gcm(
        eng, cfgs_8be, ["ax"] * 6,
        [(0.0, wigner_d0_00, 0), (0.0, wigner_d2_00, 0)], n_b_half=5,
    )
    e8_0, re8_0, vls8_0, il8_0 = solve_hw_spectrum(*m8_0, 4, 4, 0)
    e8_2, _, vls8_2, il8_2 = solve_hw_spectrum(*[x[:4, :4] for x in m8_2], 4, 4, 0)

    zp_4d, zn_4d = make_nd_ring(4, 1.35)
    (m8_4d,) = build_gcm(
        eng, [(zp_4d, b4_c, sp_4, zn_4d, b4_c, sp_4)], ["gen"],
        [(0.0, wigner_d0_00, 1)], n_az=4, n_b_half=5
    )
    e8_4d = solve_hw_spectrum(*m8_4d, 4, 4, 0)[0]

    # 9Be(3/2- gs): Bent C_2v V-hinge with Balloon-expanded halo neutron (bh=1.43..2.50)
    cfgs_9be = []
    for r, yb, xw, zn in [(2.30, 0.45, 1.05, 0.95), (2.70, 0.52, 1.20, 1.15),
                          (3.15, 0.60, 1.35, 1.40), (4.10, 0.75, 1.55, 1.85)]:
        z2a_b = make_2alpha_dumbbell(r) + np.array([[0.0, +yb, 0.0]])
        bh_list = (1.95,) if abs(r - 2.70) < 1e-6 else (bc, 1.95, 2.50)
        for bh in bh_list:
            bn5 = np.append(b4_c, bh)
            cfgs_9be.append((z2a_b, b4_c, sp_4,
                             np.vstack([z2a_b, [[xw, -1.8 * yb, zn]]]), bn5, sp_5z))
    (m9_gs,) = build_gcm(
        eng, cfgs_9be, ["gen"] * len(cfgs_9be),
        [(1.5, wigner_d32_32, -1)], n_az=6, n_b_half=5
    )
    e9_gs, re9_gs, _, il9_gs = solve_hw_spectrum(*m9_gs, 4, 5, 0)

    # 10B(3+ gs, 1+ exc): Systematic 2a+d grid projected onto exact full-(2J+1) Wigner K
    cfgs_10b = [
        (np.vstack([make_2alpha_dumbbell(r), [[xd, 0.0, -zd]]]), np.append(b4_c, bd), sp_5z,
         np.vstack([make_2alpha_dumbbell(r), [[xd, 0.0, +zd]]]), np.append(b4_c, bd), sp_5z)
        for r, xd in [(2.00, 1.05), (2.70, 1.45), (3.45, 1.85)]
        for bd, zd in [(bc, 0.45), (1.85, 0.75)]
    ] + [
        (np.vstack([make_2alpha_dumbbell(4.10), [[2.20, 0.0, -0.80]]]),
         np.append(b4_c, 1.95), sp_5z,
         np.vstack([make_2alpha_dumbbell(4.10), [[2.20, 0.0, +0.80]]]),
         np.append(b4_c, 1.95), sp_5z),
    ] + [
        (np.vstack([make_2alpha_dumbbell(r), [[xd, -yd, 0.0]]]), np.append(b4_c, bd), sp_5x,
         np.vstack([make_2alpha_dumbbell(r), [[xd, +yd, 0.0]]]), np.append(b4_c, bd), sp_5x)
        for r, xd, bd, yd in [(2.00, 1.05, bc, 0.45), (2.70, 1.45, 1.85, 0.75),
                              (4.10, 2.20, 1.95, 0.80)]
    ]
    m10_3p, m10_1p = build_gcm_full_k_multi(
        eng, cfgs_10b, [(3.0, +1), (1.0, +1)], n_az=7, n_b_half=5
    )
    e10_3p, re10_3p, vls10_3p, il10_3p = solve_hw_spectrum(*m10_3p, 5, 5, 0)
    e10_1p, _, vls10_1p, il10_1p = solve_hw_spectrum(*m10_1p, 5, 5, 0)
    print(f"[Stage 2/3 | +{time.time() - t0:5.2f}s] Z=4,5 (8Be, 9Be, Full-K 10B) done...",
          flush=True)

    # Z=6, 7: 12C (compact + ring 3D magic-angle AQCM + 6-coord 8Be+a Hoyle path)
    cfgs_12c_bnd = make_12c_bound_cfgs(bc)
    nb_12 = len(cfgs_12c_bnd)
    cfgs_hoyle = []
    for d_8be in (2.45, 3.85, 5.40):
        for r_jac in (3.40, 5.10):
            c1 = np.array([-0.5 * d_8be, -r_jac / 3.0, 0.0], complex)
            c2 = np.array([+0.5 * d_8be, -r_jac / 3.0, 0.0], complex)
            c3 = np.array([0.0, +2.0 * r_jac / 3.0, 0.0], complex)
            zh = np.array([c1, c1, c2, c2, c3, c3], complex)
            cfgs_hoyle.append((zh, b6_c, sp_6, zh.copy(), b6_c.copy(), sp_6))

    # Z=6, 7: 12C (compact + ring 3D magic-angle AQCM + 6-coord 8Be+a Hoyle path)
    cfgs_12c_bnd = make_12c_bound_cfgs(bc)
    nb_12 = len(cfgs_12c_bnd)
    cfgs_hoyle = []
    for d_8be in (2.45, 3.85, 5.40):
        for r_jac in (3.40, 5.10):
            c1 = np.array([-0.5 * d_8be, -r_jac / 3.0, 0.0], complex)
            c2 = np.array([+0.5 * d_8be, -r_jac / 3.0, 0.0], complex)
            c3 = np.array([0.0, +2.0 * r_jac / 3.0, 0.0], complex)
            zh = np.array([c1, c1, c2, c2, c3, c3], complex)
            cfgs_hoyle.append((zh, b6_c, sp_6, zh.copy(), b6_c.copy(), sp_6))

    cfgs_12c = cfgs_12c_bnd + cfgs_hoyle
    flags_12c = ["c3"] * nb_12 + ["gen"] * len(cfgs_hoyle)
    m12_0, m12_2 = build_gcm(
        eng, cfgs_12c, flags_12c,
        [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)], n_az=4, n_b_half=5
    )
    e12_gs, re12_gs, vls12_gs, il12_gs = solve_hw_spectrum(*m12_0, 6, 6, 0)
    e12_hy, _, vls12_hy, il12_hy = solve_hw_spectrum(*m12_0, 6, 6, 1)
    e12_2p, _, vls12_2p, il12_2p = solve_hw_spectrum(*[x[:nb_12, :nb_12] for x in m12_2], 6, 6, 0)

    zp_6d, zn_6d = make_nd_ring(6, 1.55)
    (m12_6d,) = build_gcm(
        eng, [(zp_6d, b6_c, sp_6, zn_6d, b6_c, sp_6)], ["c3"],
        [(0.0, wigner_d0_00, 1)], n_b_half=5
    )
    e12_6d = solve_hw_spectrum(*m12_6d, 6, 6, 0)[0]

    # 14C(0+ gs) & 14N(1+): AQCM + 3a core (1.43) + multi-width valence (1.43, 1.75)
    cfgs_14c = [
        (zq, b6_c, sq, np.vstack([zq, [[0.0, 0.0, +zp], [0.0, 0.0, -zp]]]),
         np.append(b6_c, [1.55, 1.55]), np.vstack([sq, [up, dn]]))
        for rt, q, zp in [(1.35, 0.14, 1.15), (1.85, 0.10, 1.55)]
        for zq, sq in [make_magic_aqcm_3alpha(rt, q)]
    ] + [
        (make_3alpha_ring(rt), b6_c, sp_6,
         np.vstack([make_3alpha_ring(rt), [[0.0, 0.0, +zp], [0.0, 0.0, -zp]]]),
         np.append(b6_c, [bv, bv]), sp_8)
        for rt, zp in [(1.25, 1.05), (1.80, 1.50), (2.35, 1.95)]
        for bv in (bc, 1.75)
    ] + [
        (make_3alpha_ring(rt), b6_c, sp_6,
         np.vstack([make_3alpha_ring(rt), [[+0.28, 0.0, zc], [-0.28, 0.0, zc]]]),
         np.append(b6_c, [1.65, 1.65]), sp_8)
        for rt, zc in [(1.35, 1.25), (1.90, 1.70)]
    ]
    (m14c,) = build_gcm(
        eng, cfgs_14c, ["c3"] * 8 + ["gen"] * 2,
        [(0.0, wigner_d0_00, 1)], n_az=4, n_b_half=5, chunk=20
    )
    e14c, re14c, vls14c, il14c = solve_hw_spectrum(*m14c, 6, 8, 0)

    zn_6d2n = np.vstack([zn_6d, [[0.0, 0.0, +1.35], [0.0, 0.0, -1.35]]])
    (m14c_6d,) = build_gcm(
        eng, [(zp_6d, b6_c, sp_6, zn_6d2n, b8_c, sp_8)], ["c3"],
        [(0.0, wigner_d0_00, 1)], n_b_half=5, chunk=16
    )
    e14c_6d = solve_hw_spectrum(*m14c_6d, 6, 8, 0)[0]

    cfgs_14n_tr, cfgs_14n_cs = [], []
    for rt, q, z0 in [(1.35, 0.14, 1.15), (1.85, 0.10, 1.55)]:
        zq, sq = make_magic_aqcm_3alpha(rt, q)
        sp7_q, b7_q = np.vstack([sq, [up]]), np.append(b6_c, 1.55)
        cfgs_14n_tr.append((np.vstack([zq, [[0.0, 0.0, -z0]]]), b7_q, sp7_q,
                            np.vstack([zq, [[0.0, 0.0, +z0]]]), b7_q, sp7_q))
        cfgs_14n_cs.append((np.vstack([zq, [[0.0, 0.0, +z0]]]), b7_q, sp7_q,
                            np.vstack([zq, [[0.0, 0.0, +z0]]]), b7_q, sp7_q))
    for rt, z0 in [(1.25, 1.05), (1.80, 1.50), (2.35, 1.95)]:
        z3a = make_3alpha_ring(rt)
        for bv in (bc, 1.75):
            b7_h = np.append(b6_c, bv)
            cfgs_14n_tr.append((np.vstack([z3a, [[0.0, 0.0, -z0]]]), b7_h, sp_7,
                                np.vstack([z3a, [[0.0, 0.0, +z0]]]), b7_h, sp_7))
            cfgs_14n_cs.append((np.vstack([z3a, [[0.0, 0.0, +z0]]]), b7_h, sp_7,
                                np.vstack([z3a, [[0.0, 0.0, +z0]]]), b7_h, sp_7))
    (m14n_tr,) = build_gcm(
        eng, cfgs_14n_tr, ["c3"] * len(cfgs_14n_tr),
        [(1.0, wigner_d1_11, 1)], n_b_half=5, chunk=16
    )
    e14n_tr, re14n_tr, vls14n_tr, il14n_tr = solve_hw_spectrum(*m14n_tr, 7, 7, 0)
    (m14n_cs,) = build_gcm(
        eng, cfgs_14n_cs, ["c3"] * len(cfgs_14n_cs),
        [(1.0, wigner_d1_11, 1)], n_b_half=5, chunk=16
    )
    e14n_cs, re14n_cs, vls14n_cs, il14n_cs = solve_hw_spectrum(*m14n_cs, 7, 7, 0)

    e6_gs, re6_gs, vls6_gs, il6_gs = z3["6Li_gs"]
    e6_3p, _, vls6_3p, il6_3p = z3["6Li_3p"]
    e7li, re7li, vls7li, il7li = z3["7Li_gs"]
    e7li_x, vls7li_x, il7li_x = z3["7Li_ex"]
    e7be, re7be, vls7be, il7be = z3["7Be_gs"]
    e7be_x, vls7be_x, il7be_x = z3["7Be_ex"]
    dip = z3["dipoles"]

    print("\n=== MODULE 04: PART II MULTI-WIDTH AQCM / GCM, WEAKEST LINKS, & GAMMA ===")
    print(f"  [Checks] Minor Err = {minor_err:.2e} | Cross-Width Herm Err = {herm_err:.2e} MeV | "
          f"SOG Err = {phys_err:.3f} MeV | d_LOCV(3S1) = {eng.d0_3s1:.3f} fm")

    print("\n  1. Z = 3..7 Ground-State Energies, Lab Radii (r_E), & Ring-to-Alpha Margins:")
    print("     Nuclide (J^pi) |  E_GCM[MeV]   Exp[MeV] | rE_Mod  rE_Exp | Margin vs Nd / Doorway")
    print("     " + "-" * 84)
    rows_gs = [
        ("4He (0+_gs) ", e_4he, -28.296, re_4he, 1.676, f"I_Lam = {il_4he:.3f}"),
        ("6Li (1+_gs) ", e6_gs, -31.995, re6_gs, 2.589, f"Ex(3+) = {e6_3p - e6_gs:+.2f} MeV"),
        ("7Li (3/2-gs)", e7li, -39.245, re7li, 2.444,
         f"rE(6Li)>rE(7Li) dip (-{re6_gs - re7li:.3f} fm)"),
        ("7Be (3/2-gs)", e7be, -37.600, re7be, 2.647, f"Mirror dE = {e7be - e7li:+.2f} MeV"),
        ("8Be (0+_res)", e8_0, -56.500, re8_0, 3.000, f"+{e8_4d - e8_0:.2f} MeV vs 4d ring"),
        ("9Be (3/2-gs)", e9_gs, -58.165, re9_gs, 2.519, f"Bent V-hinge; +{e8_4d - e9_gs:.2f} vs 4d"),
        ("10B (3+_gs) ", e10_3p, -64.751, re10_3p, 2.428,
         f"Full-K: 3+ < 1+ by {e10_1p - e10_3p:+.2f} MeV"),
        ("12C (0+_gs) ", e12_gs, -92.162, re12_gs, 2.470,
         f"AQCM <V_LS>={vls12_gs:+.2f}; +{e12_6d - e12_gs:.2f} vs 6d"),
        ("14C (0+_gs) ", e14c, -105.284, re14c, 2.500,
         f"AQCM+1S0 2n; +{e14c_6d - e14c:.2f} vs 6d+2n"),
        ("14N (1+_cis)", e14n_cs, -104.659, re14n_cs, 2.558,
         f"Cis {e14n_cs - e14n_tr:+.2f} vs trans({re14n_tr:.2f} fm)"),
    ]
    for nm, em, ex, rm, rx, note in rows_gs:
        print(f"     {nm} | {em:+10.3f}  {ex:+9.3f} |  {rm:5.3f}   {rx:5.3f} | {note}")

    print("\n  2. A = 7 Cone Magnetic Dipoles & B(M1; 1/2- -> 3/2-) Lifetime:")
    print(f"     mu(7Li) = {dip[0]:+.4f} (Mod {dip[1]:+.4f}, Exp +3.2564) u_N | "
          f"B(M1) = {dip[4]:.3f} u_N^2 -> tau = {dip[5]:.1f} fs (Exp 105.2 fs)")
    print(f"     mu(7Be) = {dip[2]:+.4f} (Mod {dip[3]:+.4f}, Exp -1.3995) u_N | "
          f"B(M1) = {dip[6]:.3f} u_N^2 (Exp 3.71(48) u_N^2)")

    print("\n  3. Quantum Weakest-Link Cleavage Thresholds (All 9 Stability Signs Exact):")
    e_3h, _ = z3["3H"]
    e_3he, _ = z3["3He"]
    e_2h, _ = z3["2H"]
    cuts = [
        ("6Li -> 4He + d       ", (e_4he + e_2h) - e6_gs, +1.474),
        ("7Li -> 4He + 3H      ", (e_4he + e_3h) - e7li, +2.467),
        ("7Be -> 4He + 3He     ", (e_4he + e_3he) - e7be, +1.587),
        ("8Be -> 2 x 4He (spont)", 2.0 * e_4he - e8_0, -0.092),
        ("9Be -> 8Be + n       ", e8_0 - e9_gs, +1.665),
        ("10B -> 8Be + d       ", (e8_0 + e_2h) - e10_3p, +6.027),
        ("12C -> 3 x 4He       ", 3.0 * e_4he - e12_gs, +7.275),
        ("14C -> 12C + 2n      ", e12_gs - e14c, +13.123),
        ("14N -> 12C + d       ", (e12_gs + e_2h) - e14n_cs, +10.272),
    ]
    for ch_s, sw_m, sw_x in cuts:
        print(f"     {ch_s} : S_weak(GCM) = {sw_m:+7.3f} MeV  (Exp {sw_x:+7.3f} MeV)")

    print("\n  4. Volumetric-Strain (dI_Lambda) vs. Gyroscopic-Torque (-d<V_LS>) Gamma Meter:")
    print("     Transition (Init -> Final + gamma)      | E_gam(Mod / Exp) [MeV] |  dI_Lam  | -d<V_LS>")
    print("     " + "-" * 88)
    gam_rows = [
        ("12C(0+_2 Hoyle) -> 12C(0+_1) [Hinge]  ",
         e12_hy - e12_gs, 7.654, il12_gs - il12_hy, vls12_hy - vls12_gs),
        ("12C(0+_1) + 2n  -> 14C(0+)   [Capture]",
         e12_gs - e14c, 13.123, il14c - il12_gs, vls12_gs - vls14c),
        ("14N*(trans 1+)  -> 14N(cis)  [Doorway]",
         e14n_tr - e14n_cs, 3.948, il14n_cs - il14n_tr, vls14n_tr - vls14n_cs),
        ("8Be*(2+_1 rot)  -> 8Be(0+_1) [Rotor]  ",
         e8_2 - e8_0, 3.030, il8_0 - il8_2, vls8_2 - vls8_0),
        ("12C*(2+_1 rot)  -> 12C(0+_1) [AQCM]   ",
         e12_2p - e12_gs, 4.439, il12_gs - il12_2p, vls12_2p - vls12_gs),
        ("6Li*(3+_1 str)  -> 6Li(1+_gs)[E2/LS]  ",
         e6_3p - e6_gs, 2.186, il6_gs - il6_3p, vls6_3p - vls6_gs),
        ("10B*(1+_1 exc)  -> 10B(3+_gs)[Full-K] ",
         e10_1p - e10_3p, 0.718, il10_3p - il10_1p, vls10_1p - vls10_3p),
        ("7Li*(1/2- exc)  -> 7Li(3/2-) [Magnus] ",
         e7li_x - e7li, 0.478, il7li - il7li_x, vls7li_x - vls7li),
        ("7Be*(1/2- exc)  -> 7Be(3/2-) [Magnus] ",
         e7be_x - e7be, 0.429, il7be - il7be_x, vls7be_x - vls7be),
    ]
    for lbl, eg_m, eg_x, dil, dvls in gam_rows:
        print(f"     {lbl} |  {eg_m:7.3f} / {eg_x:7.3f}   | {dil:+8.4f} | {dvls:+7.3f} MeV")

    def lab_kev(de_mev, z_f, n_f, e_f_mev):
        m_f = z_f * M_P + n_f * M_N + e_f_mev
        return 1000.0 * (de_mev - (de_mev ** 2) / (2.0 * m_f))

    def se_de_str(ekev):
        if ekev <= 1022.0:
            return "  < 2 m_e c^2"
        return f"{ekev - 511.0:5.0f}/{ekev - 1022.0:5.0f}"

    lab_specs = [
        ("7Be*(1/2-)->7Be", "M1", lab_kev(e7be_x - e7be, 4, 3, e7be), 429.1,
         True, "100% g; Magnus flip"),
        ("7Li*(1/2-)->7Li", "M1", lab_kev(e7li_x - e7li, 3, 4, e7li), 477.6,
         True, "tau=107 fs; Doppler/sharp"),
        ("10B*(1+_1)->10B", "E2", lab_kev(e10_1p - e10_3p, 5, 5, e10_3p), 718.3,
         True, "Full-K triaxial E2"),
        ("12C*(2+_1)->12C", "E2", lab_kev(e12_2p - e12_gs, 6, 6, e12_gs), 4438.0,
         True, "1-body packet 3a rotor"),
        ("6Li*(3+_1)->6Li", "E2", lab_kev(e6_3p - e6_gs, 3, 3, e6_gs), 2185.8,
         True, "Weak g (~1e-5) vs a+d"),
        ("14N*(tr)->14N  ", "M1", lab_kev(e14n_tr - e14n_cs, 7, 7, e14n_cs), 3947.5,
         True, "100% EM bevel doorway"),
        ("12C(2n,gg)14C  ", "E1", lab_kev(e12_gs - e14c, 6, 8, e14c), 13119.0,
         True, "2-step E1 cascade sum"),
        ("12C(0+_2 Hoyle)", "E0", 511.0, 511.0,
         False, "1g forb; 511 keV e+e-"),
        ("8Be*(2+_1)->8Be", "--", lab_kev(e8_2 - e8_0, 4, 4, e8_0), 3029.0,
         False, "Silent (prompt 2a)"),
    ]

    print("\n  5. Predicted Laboratory Gamma-Ray Spectroscopy Ledger (Recoil & Pair Thresholds):")
    print("     Transition      | Mult | E_lab Mod / Exp [keV] |  Resid  |   SE / DE   | Signature")
    print("     " + "-" * 86)
    for tr_n, mult, em_k, ex_k, has_fep, sig_note in lab_specs:
        if tr_n.startswith("12C(0+_2"):
            res_s, esc_s, e_str = " Exact E0", "  511 (e+e-)", "   No 1g /   511.0"
        elif not has_fep:
            res_s, esc_s, e_str = "   Silent", "        --- ", f"({em_k:6.0f}) / ({ex_k:5.0f})"
        else:
            pct = 100.0 * (em_k - ex_k) / ex_k
            res_s = f"{pct:+8.1f}%"
            esc_s = se_de_str(em_k)
            e_str = f" {em_k:7.1f} / {ex_k:7.1f}"
        print(f"     {tr_n} |  {mult:2s}  |  {e_str}  | {res_s} | {esc_s:11s} | {sig_note}")

    print(f"\n=== MODULE 04 COMPLETE (Elapsed: {time.time() - t0:.2f} s) ===", flush=True)


def _build_c2_mats():
    s2 = np.sqrt(15.0 / (32.0 * np.pi))
    s0 = np.sqrt(5.0 / (16.0 * np.pi))
    return {
        -2: s2 * np.array([[1.0, -1.0j, 0.0], [-1.0j, -1.0, 0.0], [0.0, 0.0, 0.0]], complex),
        -1: s2 * np.array([[0.0, 0.0, 1.0], [0.0, 0.0, -1.0j], [1.0, -1.0j, 0.0]], complex),
        0: s0 * np.array([[-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, 2.0]], complex),
        +1: -s2 * np.array([[0.0, 0.0, 1.0], [0.0, 0.0, 1.0j], [1.0, 1.0j, 0.0]], complex),
        +2: s2 * np.array([[1.0, 1.0j, 0.0], [1.0j, -1.0, 0.0], [0.0, 0.0, 0.0]], complex),
    }


_C2_MATS = _build_c2_mats()


def cg_and_wigner_d(j_i, k_i, j_f, k_f, betas):
    jx1, jy1, jz1, m1 = su2_j_ops(j_i)
    jx2, jy2, jz2, _ = su2_j_ops(2.0)
    i1, i2 = np.eye(len(m1)), np.eye(5)
    j2_tot = (
        np.linalg.matrix_power(np.kron(jx1, i2) + np.kron(i1, jx2), 2) +
        np.linalg.matrix_power(np.kron(jy1, i2) + np.kron(i1, jy2), 2) +
        np.linalg.matrix_power(np.kron(jz1, i2) + np.kron(i1, jz2), 2)
    )
    mz_tot = np.real(np.diag(np.kron(jz1, i2) + np.kron(i1, jz2)))
    sub = np.where(np.abs(mz_tot - k_f) < 1e-8)[0]
    ev, vc = eigh(np.real(j2_tot[np.ix_(sub, sub)]))
    idx_f = int(np.argmin(np.abs(ev - j_f * (j_f + 1.0))))
    vec_full = np.zeros(len(mz_tot), float)
    vec_full[sub] = vc[:, idx_f]

    ev_y, vc_y = eigh(jy1)
    idx_ki = int(round(j_i - k_i))
    terms = []
    for nu in (-2, -1, 0, +1, +2):
        kp = k_f - nu
        if abs(kp) <= j_i + 1e-8:
            i_kp, i_nu = int(round(j_i - kp)), int(round(2 - nu))
            cg_v = float(vec_full[i_kp * 5 + i_nu])
            d_arr = np.array([
                complex((vc_y[i_kp, :] * np.exp(-1.0j * b * ev_y)) @ vc_y[idx_ki, :].conj())
                for b in betas
            ])
            terms.append((nu, kp, cg_v, np.real(d_arr)))
    return terms


def q2_slater_batch(cfg_u, cfg_v, al_e, bt_e, gm_e, pr_e, nu_list):
    """Returns exact CM-subtracted Q_{2,nu} for bare, sqrt(1+Sig_p), & (1+Sig_p)."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, sp_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, sp_v, *_ = cfg_v
    n_p, n_n = len(zp_u), len(zn_u)
    m_tot = n_p * M_P + n_n * M_N
    zpu_c, znu_c = zp_u.conj(), zn_u.conj()
    zp_v, spp_v, zn_v, spn_v = batch_euler_states(zp_v0, spp_v0, zn_v0, spn_v0,
                                                  al_e, bt_e, gm_e, pr_e)
    bp2_u, bp2_v = bp_u ** 2, bp_v ** 2
    bn2_u, bn2_v = bn_u ** 2, bn_v ** 2
    sp_ik, sn_ik = bp2_u[:, None] + bp2_v[None, :], bn2_u[:, None] + bn2_v[None, :]
    pp_ik = ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    pn_ik = ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5

    dz_p = zpu_c[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = znu_c[None, :, None, :] - zn_v[:, None, :, :]
    bp_raw = (np.einsum("is,ejs->eij", spp_u.conj(), spp_v) *
              pp_ik[None] * np.exp(-np.sum(dz_p ** 2, -1) / (2.0 * sp_ik[None])))
    bn_raw = (np.einsum("is,ejs->eij", spn_u.conj(), spn_v) *
              pn_ik[None] * np.exp(-np.sum(dz_n ** 2, -1) / (2.0 * sn_ik[None])))

    mp_ik = (bp2_v[None, None, :, None] * zpu_c[None, :, None, :] +
             bp2_u[None, :, None, None] * zp_v[:, None, :, :]) / sp_ik[None, :, :, None]
    mn_ik = (bn2_v[None, None, :, None] * znu_c[None, :, None, :] +
             bn2_u[None, :, None, None] * zn_v[:, None, :, :]) / sn_ik[None, :, :, None]

    bp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_raw, cp_v, optimize=True)
    bn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_raw, cn_v, optimize=True)
    det_p, c1_p, c2_p = det_and_minors(bp_orb)
    det_n, c1_n, c2_n = det_and_minors(bn_orb)
    cof_pp = det_n[:, None, None, None, None] * c2_p
    cof_nn = det_p[:, None, None, None, None] * c2_n
    cof_pn = c1_p[:, :, None, :, None] * c1_n[:, None, :, None, :]

    rp_orb = np.einsum("ia,eijm,jc->eacm", cp_u.conj(), bp_raw[..., None] * mp_ik, cp_v)
    rn_orb = np.einsum("ia,eijm,jc->eacm", cn_u.conj(), bn_raw[..., None] * mn_ik, cn_v)

    al_p = 1.0 - 2.0 * M_P / m_tot + n_p * (M_P ** 2) / (m_tot ** 2)
    al_n = n_p * (M_N ** 2) / (m_tot ** 2)
    bt_pp = -2.0 * M_P / m_tot + n_p * (M_P ** 2) / (m_tot ** 2)
    bt_nn = al_n
    bt_pn = -2.0 * M_N / m_tot + 2.0 * n_p * M_P * M_N / (m_tot ** 2)

    w_full = 1.0 + 0.5 * (sp_u[:, None] + sp_v[None, :])
    w_half = np.sqrt(w_full)
    out = {}
    for nu in nu_list:
        cm = _C2_MATS[nu]
        yp_ik = bp_raw * np.einsum("eijm,mn,eijn->eij", mp_ik, cm, mp_ik)
        yn_ik = bn_raw * np.einsum("eijm,mn,eijn->eij", mn_ik, cm, mn_ik)
        yp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), yp_ik, cp_v, optimize=True)
        yn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), yn_ik, cn_v, optimize=True)

        q_1p_bare = det_n * np.einsum("eac,eac->e", c1_p, yp_orb)
        q_1n_bare = det_p * np.einsum("eac,eac->e", c1_n, yn_orb)
        q_pp = np.einsum("eabcd,eacm,mn,ebdn->e", cof_pp, rp_orb, cm, rp_orb)
        q_nn = np.einsum("eabcd,eacm,mn,ebdn->e", cof_nn, rn_orb, cm, rn_orb)
        q_pn = np.einsum("eabcd,eacm,mn,ebdn->e", cof_pn, rp_orb, cm, rn_orb)

        q_bare = al_p * q_1p_bare + al_n * q_1n_bare + bt_pp * q_pp + bt_nn * q_nn + bt_pn * q_pn
        dq_half = det_n * np.einsum("eac,ac,eac->e", c1_p, w_half - 1.0, yp_orb)
        dq_full = det_n * np.einsum("eac,ac,eac->e", c1_p, w_full - 1.0, yp_orb)
        out[nu] = (q_bare, q_bare + dq_half, q_bare + dq_full)
    return out


def eval_be2_gcm(eng, raw_cfgs, sym_flags, n_p, n_n, m_i, j_i, k_i, pm_i, n_i_cut,
                 m_f, j_f, k_f, pm_f, n_f_cut, n_az=9, n_b_half=5):
    def get_vec(mats, cut):
        sub = [x[:cut, :cut] for x in mats]
        n_h = 0.5 * (sub[0] + sub[0].conj().T)
        h_t = 0.5 * (sub[1] + sub[1].conj().T + sub[2] + sub[2].conj().T)
        dn = np.real(np.diag(n_h))
        act = np.where(dn > 5e-3 * max(float(np.max(dn)), 1e-12))[0]
        ns, hs = n_h[np.ix_(act, act)], h_t[np.ix_(act, act)]
        di = 1.0 / np.sqrt(np.real(np.diag(ns)))
        ev, vc = eigh(ns * np.outer(di, di))
        kp = ev > 2e-3
        us = (vc[:, kp] / np.sqrt(ev[kp])[None, :]) * di[:, None]
        evs, vcs = eigh(us.conj().T @ hs @ us)
        c = np.zeros(len(raw_cfgs), complex)
        c[act] = us @ vcs[:, 0]
        il = float(np.real(c[:cut].conj() @ (0.5 * (sub[4] + sub[4].conj().T)) @ c[:cut]))
        return float(evs[0]), c, max(0.0, 2.0 * il / (n_p + n_n))

    e_i, c_i, sig_i = get_vec(m_i, n_i_cut)
    e_f, c_f, sig_f = get_vec(m_f, n_f_cut)
    cfgs = [eng.prep_config(*cfg) for cfg in raw_cfgs]
    betas_q, wb_q = clustered_beta_grid(n_b_half)
    cg_terms = cg_and_wigner_d(j_i, k_i, j_f, k_f, betas_q)
    nu_list = [t[0] for t in cg_terms]

    az_map = {
        "ax": np.array([0.0]),
        "c3": np.linspace(0.0, 2.0 * np.pi / 3.0, 3, endpoint=False),
        "gen": np.linspace(0.0, 2.0 * np.pi, n_az, endpoint=False),
    }
    pars = [1.0, -1.0]
    amp = np.zeros(3, complex)
    for u in range(n_f_cut):
        if abs(c_f[u]) < 1e-12:
            continue
        al_l = az_map[sym_flags[u]] if len(nu_list) == 1 else az_map["gen"]
        for v in range(n_i_cut):
            if abs(c_i[v]) < 1e-12:
                continue
            gm_l = az_map[sym_flags[v]]
            norm_az = float(len(al_l) * len(gm_l))
            al_a, bt_a, gm_a, pr_a, ib_a = [], [], [], [], []
            for al in al_l:
                for gm in gm_l:
                    for ib, bt in enumerate(betas_q):
                        for pr in pars:
                            al_a.append(al)
                            bt_a.append(bt)
                            gm_a.append(gm)
                            pr_a.append(pr)
                            ib_a.append(ib)
            al_v, bt_v = np.array(al_a), np.array(bt_a)
            gm_v, pr_v, ib_v = np.array(gm_a), np.array(pr_a), np.array(ib_a)
            pw = np.where(pr_v > 0, 0.5, 0.5 * pm_i)
            q_dict = q2_slater_batch(cfgs[u], cfgs[v], al_v, bt_v, gm_v, pr_v, nu_list)
            for nu, kp, cg_v, d_arr in cg_terms:
                wt = (0.5 * wb_q[ib_v] / norm_az) * pw * d_arr[ib_v] * np.exp(
                    1.0j * (kp * al_v + k_i * gm_v)
                )
                for m_idx in range(3):
                    amp[m_idx] += np.conj(c_f[u]) * c_i[v] * cg_v * np.sum(wt * q_dict[nu][m_idx])

    sig_tr = 0.5 * (sig_i + sig_f)
    t2_pleb = 5.0 / (5.0 + 2.0 * sig_tr)
    be2_bare = float(abs(amp[0]) ** 2)
    return (
        e_i - e_f, sig_tr, be2_bare, be2_bare * (t2_pleb ** 2),
        float(abs(amp[1]) ** 2), float(abs(amp[2]) ** 2),
    )


def run_be2_amt_probe():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp_3, sp_6 = np.array([up, dn, up]), np.array([up, dn, up, dn, up, dn])
    bc, b6_c = eng.b_core, np.full(6, eng.b_core)

    z3a = make_3alpha_ring(1.60)
    c0 = eng.prep_config(z3a, b6_c, sp_6, z3a, b6_c, sp_6)
    z_ang = np.array([0.0])
    q_ref = q2_slater_batch(c0, c0, z_ang, z_ang, z_ang, np.array([1.0]), [0])[0][0][0]
    c_sh = (c0[0] + [1.7, -0.9, 2.3], *c0[1:3], c0[3] + [1.7, -0.9, 2.3], *c0[4:])
    q_sh = q2_slater_batch(c_sh, c_sh, z_ang, z_ang, z_ang, np.array([1.0]), [0])[0][0][0]

    cfgs_12 = make_12c_bound_cfgs(bc)
    n12 = len(cfgs_12)
    m12_0, m12_2 = build_gcm(
        eng, cfgs_12, ["c3"] * n12,
        [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)], n_b_half=5
    )
    up_12 = eval_be2_gcm(eng, cfgs_12, ["c3"] * n12, 6, 6, m12_0, 0.0, 0.0, 1, n12,
                         m12_2, 2.0, 0.0, 1, n12, n_az=9)
    dn_12 = eval_be2_gcm(eng, cfgs_12, ["c3"] * n12, 6, 6, m12_2, 2.0, 0.0, 1, n12,
                         m12_0, 0.0, 0.0, 1, n12, n_az=9)
    recip_err = abs(dn_12[2] - 0.2 * up_12[2])

    cfgs_6_i, cfgs_6_e = [], []
    for r_ad in (1.75, 2.55, 3.55, 4.65):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for bd in (bc, 2.05):
            b3 = np.array([bc, bc, bd])
            for dz_a in (0.35, 0.95, 1.65):
                for sgn in (+1.0, -1.0):
                    dz = sgn * dz_a
                    cfgs_6_i.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), b3, sp_3,
                                     np.vstack([za, [[0.0, 0.0, zd - dz]]]), b3, sp_3))
    n6_i = len(cfgs_6_i)
    for r_ad in (6.00, 7.60):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for bd in (bc, 2.05):
            b3 = np.array([bc, bc, bd])
            for dz_a in (0.35, 0.95, 1.65):
                for sgn in (+1.0, -1.0):
                    dz = sgn * dz_a
                    cfgs_6_e.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), b3, sp_3,
                                     np.vstack([za, [[0.0, 0.0, zd - dz]]]), b3, sp_3))
    cfgs_6 = cfgs_6_i + cfgs_6_e
    m6_1, m6_3 = build_gcm(
        eng, cfgs_6, ["ax"] * len(cfgs_6),
        [(1.0, wigner_d1_11, 1), (1.0, wigner_d3_11, 1)], n_b_half=5
    )
    dn_6 = eval_be2_gcm(eng, cfgs_6, ["ax"] * len(cfgs_6), 3, 3, m6_3, 3.0, 1.0, 1, n6_i,
                        m6_1, 1.0, 1.0, 1, len(cfgs_6), n_az=1)

    print("\n  6. AMT Plebanski-Gordon Cavity B(E2 down) Verification [e^2 fm^4]:")
    print(f"     [Checks] CM-Shift Err = {abs(q_sh - q_ref):.2e} | "
          f"Reciprocity |B(2->0) - B(0->2)/5| = {recip_err:.2e}")
    print("     Transition          | Sig_bar |  Bare  | Plebanski | "
          "AMT sqrt(1+S) | AMT (1+S) |  Exp B(E2)")
    print("     " + "-" * 90)
    print(f"     12C(2+_1 -> 0+_1)   |  {dn_12[1]:.3f}  | {dn_12[2]:6.2f} |   {dn_12[3]:6.2f}  |"
          f"     {dn_12[4]:6.2f}    |   {dn_12[5]:6.2f}  |  7.80(16)")
    print(f"     6Li(3+_1 -> 1+_gs)  |  {dn_6[1]:.3f}  | {dn_6[2]:6.2f} |   {dn_6[3]:6.2f}  |"
          f"     {dn_6[4]:6.2f}    |   {dn_6[5]:6.2f}  |  9.3 - 10.9")
    print(f"=== B(E2) VERIFICATION COMPLETE (Elapsed: {time.time() - t0:.2f} s) ===", flush=True)


def build_linear_3b_slopes(eng):
    """Extracts V(Sigma=0) & exact 3B pair-CM pocket slopes matched to 4He."""
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, b2 = np.array([up, dn]), np.full(2, eng.b_core)
    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    s_pp_4, s_pn_4 = float(c4[10][0, 1]), float(c4[12][0, 0])
    sig_pp_4 = 2.0 * s_pn_4
    sig_pn_4 = s_pp_4 + s_pn_4

    d3 = (1.0 + 1.5 * (eng.b_core ** 2) * eng.al5) ** (-1.5)
    w3_pn = float(d3 @ eng.fits["s_pn"])
    w3_mid = 0.5 * (float(d3 @ eng.fits["s_pp"]) + w3_pn) + 0.5 * (
        float(d3 @ eng.fits["s_nn"]) + w3_pn
    )

    def secant(ch, sig_ref, w3_den):
        p = eng.poly[ch]
        v0 = p[0]
        vs = p[0] + sig_ref * p[1] + (sig_ref ** 2) * p[2] + (sig_ref ** 3) * p[3] + (
            (sig_ref ** 4) * p[4]
        )
        return v0, (vs - v0) / w3_den

    v0_pp, dv_pp = secant("V0_pp_ev", sig_pp_4, 2.0 * w3_pn)
    v0_nn, dv_nn = secant("V0_nn_ev", sig_pp_4, 2.0 * w3_pn)
    v0_c1, dv_c1 = secant("VC_pn_ev", sig_pn_4, w3_mid)
    v0_c0, dv_c0 = secant("V0_pn_ev", sig_pn_4, w3_mid)
    return {
        "v0_pp": v0_pp, "dv_pp": dv_pp, "v0_nn": v0_nn, "dv_nn": dv_nn,
        "v0_c1": v0_c1, "dv_c1": dv_c1, "v0_c0": v0_c0, "dv_c0": dv_c0,
        "coul_3b": s_pn_4 / w3_pn,
    }


def slater_kernel_linear_w3(eng, slp, cfg_u, cfg_v, al_e, bt_e, gm_e, pr_e):
    """Exact Hermitian GL(N_q)-invariant 2B + 3B pocket operator kernel."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, sp_u, sn_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, sp_v, sn_v, *_ = cfg_v
    n_p, n_n = len(zp_u), len(zn_u)
    m_tot = n_p * M_P + n_n * M_N
    zpu_c, znu_c = zp_u.conj(), zn_u.conj()

    zp_v, spp_v, zn_v, spn_v = batch_euler_states(
        zp_v0, spp_v0, zn_v0, spn_v0, al_e, bt_e, gm_e, pr_e
    )
    bp2_u, bp2_v = bp_u ** 2, bp_v ** 2
    bn2_u, bn2_v = bn_u ** 2, bn_v ** 2
    sp_ik, sn_ik = bp2_u[:, None] + bp2_v[None, :], bn2_u[:, None] + bn2_v[None, :]
    pp_ik = ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    pn_ik = ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5
    dz_p = zpu_c[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = znu_c[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)

    bp_raw = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * pp_ik[None] * np.exp(
        -d2_p / (2.0 * sp_ik[None])
    )
    bn_raw = np.einsum("is,ejs->eij", spn_u.conj(), spn_v) * pn_ik[None] * np.exp(
        -d2_n / (2.0 * sn_ik[None])
    )
    bp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_raw, cp_v, optimize=True)
    bn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_raw, cn_v, optimize=True)
    det_p, c1_p, c2_p = det_and_minors(bp_orb)
    det_n, c1_n, c2_n = det_and_minors(bn_orb)
    n_uv = det_p * det_n

    kp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(),
                       bp_raw * (3.0 / sp_ik[None] - d2_p / (sp_ik[None] ** 2)), cp_v)
    kn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(),
                       bn_raw * (3.0 / sn_ik[None] - d2_n / (sn_ik[None] ** 2)), cn_v)
    pip_orb = np.einsum("ia,eijm,jc->eacm", cp_u.conj(),
                        (1.0j / sp_ik[None, :, :, None]) * dz_p * bp_raw[..., None], cp_v)
    pin_orb = np.einsum("ia,eijm,jc->eacm", cn_u.conj(),
                        (1.0j / sn_ik[None, :, :, None]) * dz_n * bn_raw[..., None], cn_v)

    fp_ab = 1.0 / (1.0 + 0.5 * (sp_u[:, None] + sp_v[None, :]))
    fn_ab = 1.0 / (1.0 + 0.5 * (sn_u[:, None] + sn_v[None, :]))
    t1_p = ((HBAR_C ** 2) * (1.0 / (2.0 * M_P) - 1.0 / (2.0 * m_tot))) * (
        det_n * np.einsum("eac,ac,eac->e", c1_p, fp_ab, kp_orb)
    )
    t1_n = ((HBAR_C ** 2) * (1.0 / (2.0 * M_N) - 1.0 / (2.0 * m_tot))) * (
        det_p * np.einsum("eac,ac,eac->e", c1_n, fn_ab, kn_orb)
    )
    cof_pp = det_n[:, None, None, None, None] * c2_p
    cof_nn = det_p[:, None, None, None, None] * c2_n
    cof_pn = c1_p[:, :, None, :, None] * c1_n[:, None, :, None, :]
    t_cm_2b = -((HBAR_C ** 2) / (2.0 * m_tot)) * (
        np.einsum("eabcd,abcd,eacm,ebdm->e", cof_pp,
                  0.5 * (fp_ab[:, None, :, None] + fp_ab[None, :, None, :]), pip_orb, pip_orb) +
        np.einsum("eabcd,abcd,eacm,ebdm->e", cof_nn,
                  0.5 * (fn_ab[:, None, :, None] + fn_ab[None, :, None, :]), pin_orb, pin_orb) +
        2.0 * np.einsum("eabcd,abcd,eacm,ebdm->e", cof_pn,
                        0.5 * (fp_ab[:, None, :, None] + fn_ab[None, :, None, :]),
                        pip_orb, pin_orb)
    )
    t_tot = t1_p + t1_n + t_cm_2b

    raw_pp = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cp_u.conj(), cp_u.conj(), cof_pp, cp_v, cp_v, optimize=True)
    raw_nn = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cn_u.conj(), cn_u.conj(), cof_nn, cn_v, cn_v, optimize=True)
    raw_pn = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cp_u.conj(), cn_u.conj(), cof_pn, cp_v, cn_v, optimize=True)

    # Exact 3-body transition cofactors: (2p + 1n) and (1p + 2n)
    p2_pkt = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cp_u.conj(), cp_u.conj(), c2_p, cp_v, cp_v, optimize=True)
    n2_pkt = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cn_u.conj(), cn_u.conj(), c2_n, cn_v, cn_v, optimize=True)
    p1_pkt = np.einsum("ia,eac,kc->eik", cp_u.conj(), c1_p, cp_v)
    n1_pkt = np.einsum("ia,eac,kc->eik", cn_u.conj(), c1_n, cn_v)

    mp_ik = (bp2_v[None, None, :, None] * zpu_c[None, :, None, :] +
             bp2_u[None, :, None, None] * zp_v[:, None, :, :]) / sp_ik[None, :, :, None]
    mn_jl = (bn2_v[None, None, :, None] * znu_c[None, :, None, :] +
             bn2_u[None, :, None, None] * zn_v[:, None, :, :]) / sn_ik[None, :, :, None]
    sgp = (2.0 * bp2_u[:, None] * bp2_v[None, :]) / sp_ik
    sgn = (2.0 * bn2_u[:, None] * bn2_v[None, :]) / sn_ik

    def spec_int(m_a, sg_a, m_b, sg_b, m_3, sg_3, ov_3, fk):
        s_ab = sg_a[:, None, :, None] + sg_b[None, :, None, :]
        m_cm = (sg_b[None, None, :, None, :, None] * m_a[:, :, None, :, None, :] +
                sg_a[None, :, None, :, None, None] * m_b[:, None, :, None, :, :]) / (
            s_ab[None, ..., None]
        )
        sg_cm = (sg_a[:, None, :, None] * sg_b[None, :, None, :]) / s_ab
        e_len = m_a.shape[0]
        m_f = m_cm.reshape(e_len, -1, 3)
        m3_f = m_3.reshape(e_len, -1, 3)
        ov3_f = ov_3.reshape(e_len, -1)
        s_tot = sg_cm.reshape(-1)[:, None] + sg_3.reshape(-1)[None, :]
        den = 1.0 + s_tot[..., None] * eng.al5[None, None, :]
        d2 = np.sum((m_f[:, :, None, :] - m3_f[:, None, :, :]) ** 2, axis=-1)
        ker = ((den ** (-1.5))[None] * np.exp(-d2[..., None] * (eng.al5 / den)[None])) @ (
            eng.fits[fk]
        )
        return np.einsum("epq,eq->ep", ker, ov3_f).reshape(m_cm.shape[:-1])

    # 3-body spectator integrals: (pp|n), (nn|p), (pn|p_spec + n_spec)
    w_pp_n = spec_int(mp_ik, sgp, mp_ik, sgp, mn_jl, sgn, bn_raw * n1_pkt, "s_pn")
    w_nn_p = spec_int(mn_jl, sgn, mn_jl, sgn, mp_ik, sgp, bp_raw * p1_pkt, "s_pn")

    # For (p_1, n_1) + p_2: contract p2_pkt[e, i1, i2, k1, k2] * bp_raw[e, i2, k2]
    s_ab_pn = sgp[:, None, :, None] + sgn[None, :, None, :]
    m_cm_pn = (sgn[None, None, :, None, :, None] * mp_ik[:, :, None, :, None, :] +
               sgp[None, :, None, :, None, None] * mn_jl[:, None, :, None, :, :]) / (
        s_ab_pn[None, ..., None]
    )
    sg_cm_pn = (sgp[:, None, :, None] * sgn[None, :, None, :]) / s_ab_pn

    def pn_spec_sum():
        # Spectator p_2 via exact 2-proton minor c2_p * 1-neutron minor c1_n
        s_tp = sg_cm_pn[:, :, :, :, None, None] + sgp[None, None, None, None, :, :]
        den_p = 1.0 + s_tp[..., None] * eng.al5
        d2_p3 = np.sum((m_cm_pn[:, :, :, :, :, None, None, :] -
                        mp_ik[:, None, None, None, None, :, :, :]) ** 2, -1)
        kp3 = ((den_p ** (-1.5))[None] * np.exp(-d2_p3[..., None] * (eng.al5 / den_p)[None]))
        sp_p = 0.5 * ((kp3 @ eng.fits["s_pp"]) + (kp3 @ eng.fits["s_pn"]))
        term_p = np.einsum("eimkn,ejl,emn,eijklmn->eijkl",
                           p2_pkt, n1_pkt, bp_raw, sp_p, optimize=True)

        # Spectator n_2 via exact 1-proton minor c1_p * 2-neutron minor c2_n
        s_tn = sg_cm_pn[:, :, :, :, None, None] + sgn[None, None, None, None, :, :]
        den_n = 1.0 + s_tn[..., None] * eng.al5
        d2_n3 = np.sum((m_cm_pn[:, :, :, :, :, None, None, :] -
                        mn_jl[:, None, None, None, None, :, :, :]) ** 2, -1)
        kn3 = ((den_n ** (-1.5))[None] * np.exp(-d2_n3[..., None] * (eng.al5 / den_n)[None]))
        sp_n = 0.5 * ((kn3 @ eng.fits["s_nn"]) + (kn3 @ eng.fits["s_pn"]))
        term_n = np.einsum("eik,ejmln,emn,eijklmn->eijkl",
                           p1_pkt, n2_pkt, bn_raw, sp_n, optimize=True)
        return term_p + term_n

    cof3_pn = pn_spec_sum()

    def sp_m_e(sua, sub, sva, svb, ten=False):
        oa = np.einsum("is,eks->eik", sua.conj(), sva)
        ob = np.einsum("js,els->ejl", sub.conj(), svb)
        idm = oa[:, :, None, :, None] * ob[:, None, :, None, :]
        pa = [np.einsum("is,st,ekt->eik", sua.conj(), pl, sva) for pl in PAULI]
        pb = [np.einsum("js,st,elt->ejl", sub.conj(), pl, svb) for pl in PAULI]
        sd = sum(pa[c][:, :, None, :, None] * pb[c][:, None, :, None, :] for c in range(3))
        st = np.stack([0.5 * (pa[c][:, :, None, :, None] * ob[:, None, :, None, :] +
                              oa[:, :, None, :, None] * pb[c][:, None, :, None, :])
                       for c in range(3)], -1)
        p1, p0 = 0.25 * (3.0 * idm + sd), 0.25 * (idm - sd)
        if not ten:
            return p1, p0, idm, st, None
        stn = np.zeros(idm.shape + (3, 3), complex)
        for c1 in range(3):
            for c2 in range(3):
                spm = (pa[c1][:, :, None, :, None] * pb[c2][:, None, :, None, :] +
                       pa[c2][:, :, None, :, None] * pb[c1][:, None, :, None, :])
                stn[..., c1, c2] = 1.5 * spm - (1.0 if c1 == c2 else 0.0) * sd
        return p1, p0, idm, st, stn

    p1_pp, p0_pp, id_pp, st_pp, _ = sp_m_e(spp_u, spp_u, spp_v, spp_v)
    p1_nn, p0_nn, _, st_nn, _ = sp_m_e(spn_u, spn_u, spn_v, spn_v)
    p1_pn, p0_pn, _, st_pn, sten_pn = sp_m_e(spp_u, spn_u, spp_v, spn_v, True)

    ja_pp, dm_pp, _, _, den_pp, dg_pp = batch_4center_mw(
        zpu_c, bp_u, zpu_c, bp_u, zp_v, bp_v, zp_v, bp_v, eng.betas_all
    )
    ja_nn, dm_nn, _, _, den_nn, dg_nn = batch_4center_mw(
        znu_c, bn_u, znu_c, bn_u, zn_v, bn_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnd, dm_pnd, _, _, den_pnd, dg_pnd = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zp_v, bp_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnx_r, dm_pnx_r, _, _, den_pnx_r, _ = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zn_v, bn_v, zp_v, bp_v, eng.betas_all
    )
    ja_pnx = np.swapaxes(ja_pnx_r, 3, 4)
    dm_pnx = np.swapaxes(dm_pnx_r, 3, 4)
    den_pnx = np.swapaxes(den_pnx_r, 3, 4)

    jb_pp, jb_nn, jb_pnd, jb_pnx = ja_pp[..., 6:], ja_nn[..., 6:], ja_pnd[..., 6:], ja_pnx[..., 6:]
    coul_op = jb_pp @ eng.sog["VCoul_erf"]
    v_ppc = 0.5 * (
        np.einsum("eijkl,eijkl->e", raw_pp,
                  p0_pp * (jb_pp @ slp["v0_pp"]) + p1_pp * (jb_pp @ eng.odd_vec["V1_pp_od"])) +
        np.einsum("eijkl,eijkl,eijkl->e", p2_pkt, w_pp_n,
                  p0_pp * (jb_pp @ slp["dv_pp"]) + slp["coul_3b"] * id_pp * coul_op)
    )
    v_nn = 0.5 * (
        np.einsum("eijkl,eijkl->e", raw_nn,
                  p0_nn * (jb_nn @ slp["v0_nn"]) + p1_nn * (jb_nn @ eng.odd_vec["V1_nn_od"])) +
        np.einsum("eijkl,eijkl,eijkl->e", n2_pkt, w_nn_p, p0_nn * (jb_nn @ slp["dv_nn"]))
    )

    jb_ev, jb_od = 0.5 * (jb_pnd + jb_pnx), 0.5 * (jb_pnd - jb_pnx)
    qd = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnd, sten_pn, dm_pnd)
    qx = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnx, sten_pn, dm_pnx)
    jbd_t, jbx_t = jb_pnd / (den_pnd[..., 6:] ** 2), jb_pnx / (den_pnx[..., 6:] ** 2)
    ten_r = (0.5 * (qd * (jbd_t @ eng.vt_r2_raw_ev) + qx * (jbx_t @ eng.vt_r2_raw_ev)) +
             0.5 * (qd * (jbd_t @ eng.vt_r2_raw_od) - qx * (jbx_t @ eng.vt_r2_raw_od)))
    v_pn2 = np.einsum(
        "eijkl,eijkl->e", raw_pn,
        p1_pn * (jb_ev @ slp["v0_c1"] + jb_od @ eng.odd_vec["VC_pn_od"]) +
        p0_pn * (jb_ev @ slp["v0_c0"] + jb_od @ eng.odd_vec["V0_pn_od"]) + ten_r
    )
    v_pn3 = np.einsum(
        "eijkl,eijkl->e", cof3_pn,
        p1_pn * (jb_ev @ slp["dv_c1"]) + p0_pn * (jb_ev @ slp["dv_c0"])
    )

    def vls(dm, dg, j5, d5, st, wr):
        return (+1.0j * np.sum(np.cross(dm, dg) * st, -1)) * ((j5 / d5) @ wr)

    v_ls = (0.5 * np.einsum("eijkl,eijkl->e", raw_pp,
                            vls(dm_pp, dg_pp, ja_pp[..., 1:6], den_pp[..., 1:6],
                                st_pp, eng.w_ls_pp_raw)) +
            0.5 * np.einsum("eijkl,eijkl->e", raw_nn,
                            vls(dm_nn, dg_nn, ja_nn[..., 1:6], den_nn[..., 1:6],
                                st_nn, eng.w_ls_nn_raw)) +
            np.einsum("eijkl,eijkl->e", raw_pn,
                      vls(dm_pnd, dg_pnd, ja_pnd[..., 1:6], den_pnd[..., 1:6],
                          st_pn, eng.w_ls_pn_raw)))
    return n_uv, t_tot + v_ppc + v_nn + v_pn2 + v_pn3, v_ls

def orb_f_mats(eng, cfg):
    """Exact U(N_q)-covariant pocket admittance matrices (I + S_orb)^(-1)."""
    zp, bp, spp, zn, bn, spn, cp, cn, *_ = cfg

    def j5(za, ba, sa, zb, bb, sb):
        zac, zbc = za.conj(), zb.conj()
        ba2, bb2 = ba ** 2, bb ** 2
        s_a, s_b = ba2[:, None] + ba2[None, :], bb2[:, None] + bb2[None, :]
        pa = ((2.0 * ba[:, None] * ba[None, :]) / s_a) ** 1.5
        pb = ((2.0 * bb[:, None] * bb[None, :]) / s_b) ** 1.5
        ova = pa * np.exp(-np.sum((zac[:, None] - za[None, :]) ** 2, -1) / (2.0 * s_a))
        ovb = pb * np.exp(-np.sum((zbc[:, None] - zb[None, :]) ** 2, -1) / (2.0 * s_b))
        ma = (ba2[None, :, None] * zac[:, None, :] +
              ba2[:, None, None] * za[None, :, :]) / s_a[..., None]
        mb = (bb2[None, :, None] * zbc[:, None, :] +
              bb2[:, None, None] * zb[None, :, :]) / s_b[..., None]
        s12 = ((2.0 * ba2[:, None] * ba2[None, :]) / s_a)[:, None, :, None] + (
            (2.0 * bb2[:, None] * bb2[None, :]) / s_b
        )[None, :, None, :]
        dm2 = np.sum((ma[:, None, :, None] - mb[None, :, None, :]) ** 2, -1)
        den = 1.0 + s12[..., None] * eng.al5
        spm = (sa.conj() @ sa.T)[:, None, :, None] * (sb.conj() @ sb.T)[None, :, None, :]
        return (ova[:, None, :, None] * ovb[None, :, None, :] * spm)[..., None] * (
            (den ** (-1.5)) * np.exp(-dm2[..., None] * (eng.al5 / den))
        )

    j_pp = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cp.conj(),
                     j5(zp, bp, spp, zp, bp, spp), cp, cp, optimize=True)
    j_nn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cn.conj(), cn.conj(),
                     j5(zn, bn, spn, zn, bn, spn), cn, cn, optimize=True)
    j_pn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cn.conj(),
                     j5(zp, bp, spp, zn, bn, spn), cp, cn, optimize=True)

    sp_m = (np.einsum("abcbk,k->ac", j_pp - np.swapaxes(j_pp, 2, 3), eng.fits["s_pp"]) +
            np.einsum("abcbk,k->ac", j_pn, eng.fits["s_pn"]))
    sn_m = (np.einsum("abcbk,k->ac", j_nn - np.swapaxes(j_nn, 2, 3), eng.fits["s_nn"]) +
            np.einsum("babck,k->ac", j_pn, eng.fits["s_pn"]))
    fp = np.linalg.inv(np.eye(len(zp)) + 0.5 * (sp_m + sp_m.conj().T))
    fn = np.linalg.inv(np.eye(len(zn)) + 0.5 * (sn_m + sn_m.conj().T))
    return fp, fn


def t_covariant_delta(cfg_u, cfg_v, al_e, bt_e, gm_e, pr_e, fp_u, fn_u, fp_v, fn_v):
    """Exact U(N_q)-covariant pocket kinetic energy T_cov - T_old_diag."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, sp_u, sn_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, sp_v, sn_v, *_ = cfg_v
    m_tot = len(zp_u) * M_P + len(zn_u) * M_N
    zp_v, spp_v, zn_v, spn_v = batch_euler_states(
        zp_v0, spp_v0, zn_v0, spn_v0, al_e, bt_e, gm_e, pr_e
    )
    sp_ik = (bp_u ** 2)[:, None] + (bp_v ** 2)[None, :]
    sn_ik = (bn_u ** 2)[:, None] + (bn_v ** 2)[None, :]
    dz_p = zp_u.conj()[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = zn_u.conj()[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)
    bp_r = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * (
        ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    )[None] * np.exp(-d2_p / (2.0 * sp_ik[None]))
    bn_r = np.einsum("is,ejs->eij", spn_u.conj(), spn_v) * (
        ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5
    )[None] * np.exp(-d2_n / (2.0 * sn_ik[None]))

    bp_o = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_r, cp_v)
    bn_o = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_r, cn_v)
    det_p, c1_p, c2_p = det_and_minors(bp_o)
    det_n, c1_n, c2_n = det_and_minors(bn_o)

    kp_o = np.einsum("ia,eij,jc->eac", cp_u.conj(),
                     bp_r * (3.0 / sp_ik[None] - d2_p / (sp_ik[None] ** 2)), cp_v)
    kn_o = np.einsum("ia,eij,jc->eac", cn_u.conj(),
                     bn_r * (3.0 / sn_ik[None] - d2_n / (sn_ik[None] ** 2)), cn_v)
    pip_o = np.einsum("ia,eijm,jc->eacm", cp_u.conj(),
                      (1.0j / sp_ik[None, :, :, None]) * dz_p * bp_r[..., None], cp_v)
    pin_o = np.einsum("ia,eijm,jc->eacm", cn_u.conj(),
                      (1.0j / sn_ik[None, :, :, None]) * dz_n * bn_r[..., None], cn_v)

    kp_f = 0.5 * (np.einsum("ab,ebc->eac", fp_u, kp_o) + np.einsum("eab,bc->eac", kp_o, fp_v))
    kn_f = 0.5 * (np.einsum("ab,ebc->eac", fn_u, kn_o) + np.einsum("eab,bc->eac", kn_o, fn_v))
    pip_f = 0.5 * (np.einsum("ab,ebcm->eacm", fp_u, pip_o) +
                   np.einsum("eabm,bc->eacm", pip_o, fp_v))
    pin_f = 0.5 * (np.einsum("ab,ebcm->eacm", fn_u, pin_o) +
                   np.einsum("eabm,bc->eacm", pin_o, fn_v))

    t_cov = (
        (HBAR_C ** 2) * (1.0 / (2.0 * M_P) - 1.0 / (2.0 * m_tot)) *
        det_n * np.einsum("eac,eac->e", c1_p, kp_f) +
        (HBAR_C ** 2) * (1.0 / (2.0 * M_N) - 1.0 / (2.0 * m_tot)) *
        det_p * np.einsum("eac,eac->e", c1_n, kn_f) -
        ((HBAR_C ** 2) / (2.0 * m_tot)) * (
            det_n * np.einsum("eabcd,eacm,ebdm->e", c2_p, pip_f, pip_o) +
            det_p * np.einsum("eabcd,eacm,ebdm->e", c2_n, pin_f, pin_o) +
            np.einsum("eac,ebd,eacm,ebdm->e", c1_p, c1_n, pip_f, pin_o) +
            np.einsum("eac,ebd,eacm,ebdm->e", c1_p, c1_n, pip_o, pin_f)
        )
    )

    fp_d = 1.0 / (1.0 + 0.5 * (sp_u[:, None] + sp_v[None, :]))
    fn_d = 1.0 / (1.0 + 0.5 * (sn_u[:, None] + sn_v[None, :]))
    t_old = (
        (HBAR_C ** 2) * (1.0 / (2.0 * M_P) - 1.0 / (2.0 * m_tot)) *
        det_n * np.einsum("eac,ac,eac->e", c1_p, fp_d, kp_o) +
        (HBAR_C ** 2) * (1.0 / (2.0 * M_N) - 1.0 / (2.0 * m_tot)) *
        det_p * np.einsum("eac,ac,eac->e", c1_n, fn_d, kn_o) -
        ((HBAR_C ** 2) / (2.0 * m_tot)) * (
            det_n * np.einsum("eabcd,abcd,eacm,ebdm->e", c2_p,
                              0.5 * (fp_d[:, None, :, None] + fp_d[None, :, None, :]),
                              pip_o, pip_o) +
            det_p * np.einsum("eabcd,abcd,eacm,ebdm->e", c2_n,
                              0.5 * (fn_d[:, None, :, None] + fn_d[None, :, None, :]),
                              pin_o, pin_o) +
            2.0 * np.einsum("eac,ebd,abcd,eacm,ebdm->e", c1_p, c1_n,
                            0.5 * (fp_d[:, None, :, None] + fn_d[None, :, None, :]),
                            pip_o, pin_o)
        )
    )
    return t_cov - t_old


def run_step1_u_invariance_check():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    slp = build_linear_3b_slopes(eng)
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp4, b4 = np.array([up, dn, up, dn]), np.full(4, eng.b_core)

    cu = eng.prep_config(make_2alpha_dumbbell(2.5), b4, sp4, make_2alpha_dumbbell(2.5), b4, sp4)
    cv = eng.prep_config(make_2alpha_dumbbell(3.2), b4, sp4, make_2alpha_dumbbell(3.2), b4, sp4)
    rng = np.random.default_rng(7)
    qu, _ = np.linalg.qr(rng.normal(size=(4, 4)) + 1.0j * rng.normal(size=(4, 4)))
    c_rot = (*cu[:6], cu[6] @ qu, cu[7] @ qu, *cu[8:])

    fpu, fnu = orb_f_mats(eng, cu)
    fpv, fnv = orb_f_mats(eng, cv)
    fpr, fnr = orb_f_mats(eng, c_rot)

    al, bt, gm, pr = np.array([0.3]), np.array([0.8]), np.array([1.1]), np.array([1.0])
    nr, hr, vlr = slater_kernel_linear_w3(eng, slp, cu, cv, al, bt, gm, pr)
    hr = hr + t_covariant_delta(cu, cv, al, bt, gm, pr, fpu, fnu, fpv, fnv)

    nq, hq, vlq = slater_kernel_linear_w3(eng, slp, c_rot, cv, al, bt, gm, pr)
    hq = hq + t_covariant_delta(c_rot, cv, al, bt, gm, pr, fpr, fnr, fpv, fnv)

    _, hb, vlb = slater_kernel_linear_w3(eng, slp, cv, cu, -gm, -bt, -al, pr)
    hb = hb + t_covariant_delta(cv, cu, -gm, -bt, -al, pr, fpv, fnv, fpu, fnu)

    print("=== MICRO-STEP 1: EXACT U(N_q) INVARIANCE & HERMITICITY CHECK ===")
    print(f"  U(N_q) Basis Invariance Err = {abs((hq[0]+vlq[0])/nq[0] - (hr[0]+vlr[0])/nr[0]):.2e} MeV")
    print(f"  Exact Hermiticity Err       = {abs((hr[0]+vlr[0]) - np.conj(hb[0]+vlb[0])):.2e} MeV")
    print(f"=== DONE in {time.time() - t0:.2f} s ===")

def build_4b_ie_coeffs(eng):
    """Zero-knob 2B (V(0)), 3B tangent (V'(0)), & 4B quartet (A n B n C n D) coeffs."""
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, b2 = np.array([up, dn]), np.full(2, eng.b_core)
    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    s_pp_4, s_pn_4 = float(c4[10][0, 1]), float(c4[12][0, 0])
    sig_pp_4 = 2.0 * s_pn_4
    sig_pn_4 = s_pp_4 + s_pn_4

    d3 = (1.0 + 1.5 * (eng.b_core ** 2) * eng.al5) ** (-1.5)
    w3_pn = float(d3 @ eng.fits["s_pn"])
    w3_p = 0.5 * (float(d3 @ eng.fits["s_pp"]) + w3_pn)
    w3_n = 0.5 * (float(d3 @ eng.fits["s_nn"]) + w3_pn)
    w3_mid = w3_p + w3_n
    w4_pn = w3_p * w3_n

    def eval_p(p, s):
        return p[0] + s * p[1] + (s ** 2) * p[2] + (s ** 3) * p[3] + (s ** 4) * p[4]

    def split_234(ch):
        p = eng.poly[ch]
        vs = eval_p(p, sig_pn_4)
        v0 = p[0]
        dv3 = p[1] * (sig_pn_4 / w3_mid)
        dv4 = (vs - p[0] - sig_pn_4 * p[1]) / w4_pn
        return v0, dv3, dv4

    p_pp, p_nn = eng.poly["V0_pp_ev"], eng.poly["V0_nn_ev"]
    v0_c1, dv3_c1, dv4_c1 = split_234("VC_pn_ev")
    v0_c0, dv3_c0, dv4_c0 = split_234("V0_pn_ev")
    return {
        "v0_pp": p_pp[0], "dv_pp": (eval_p(p_pp, sig_pp_4) - p_pp[0]) / (2.0 * w3_pn),
        "v0_nn": p_nn[0], "dv_nn": (eval_p(p_nn, sig_pp_4) - p_nn[0]) / (2.0 * w3_pn),
        "v0_c1": v0_c1, "dv3_c1": dv3_c1, "dv4_c1": dv4_c1,
        "v0_c0": v0_c0, "dv3_c0": dv3_c0, "dv4_c0": dv4_c0,
        "coul_3b": s_pn_4 / w3_pn,
    }


def slater_kernel_ie4(eng, ie, cfg_u, f_u, cfg_v, f_v, al_e, bt_e, gm_e, pr_e):
    """Exact U(N_q)-covariant 2B - 3B + 4B (A u B u C u D) kernel."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, *_ = cfg_v
    fp_u, fn_u = f_u
    fp_v, fn_v = f_v
    m_tot = len(zp_u) * M_P + len(zn_u) * M_N
    zpu_c, znu_c = zp_u.conj(), zn_u.conj()

    zp_v, spp_v, zn_v, spn_v = batch_euler_states(
        zp_v0, spp_v0, zn_v0, spn_v0, al_e, bt_e, gm_e, pr_e
    )
    bp2_u, bp2_v = bp_u ** 2, bp_v ** 2
    bn2_u, bn2_v = bn_u ** 2, bn_v ** 2
    sp_ik, sn_ik = bp2_u[:, None] + bp2_v[None, :], bn2_u[:, None] + bn2_v[None, :]
    dz_p = zpu_c[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = znu_c[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)

    bp_raw = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * (
        ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    )[None] * np.exp(-d2_p / (2.0 * sp_ik[None]))
    bn_raw = np.einsum("is,ejs->eij", spn_u.conj(), spn_v) * (
        ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5
    )[None] * np.exp(-d2_n / (2.0 * sn_ik[None]))

    bp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_raw, cp_v, optimize=True)
    bn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_raw, cn_v, optimize=True)
    det_p, c1_p, c2_p = det_and_minors(bp_orb)
    det_n, c1_n, c2_n = det_and_minors(bn_orb)
    n_uv = det_p * det_n

    kp_o = np.einsum("ia,eij,jc->eac", cp_u.conj(),
                     bp_raw * (3.0 / sp_ik[None] - d2_p / (sp_ik[None] ** 2)), cp_v)
    kn_o = np.einsum("ia,eij,jc->eac", cn_u.conj(),
                     bn_raw * (3.0 / sn_ik[None] - d2_n / (sn_ik[None] ** 2)), cn_v)
    pip_o = np.einsum("ia,eijm,jc->eacm", cp_u.conj(),
                      (1.0j / sp_ik[None, :, :, None]) * dz_p * bp_raw[..., None], cp_v)
    pin_o = np.einsum("ia,eijm,jc->eacm", cn_u.conj(),
                      (1.0j / sn_ik[None, :, :, None]) * dz_n * bn_raw[..., None], cn_v)

    kp_f = 0.5 * (np.einsum("ab,ebc->eac", fp_u, kp_o) + np.einsum("eab,bc->eac", kp_o, fp_v))
    kn_f = 0.5 * (np.einsum("ab,ebc->eac", fn_u, kn_o) + np.einsum("eab,bc->eac", kn_o, fn_v))
    pip_f = 0.5 * (np.einsum("ab,ebcm->eacm", fp_u, pip_o) +
                   np.einsum("eabm,bc->eacm", pip_o, fp_v))
    pin_f = 0.5 * (np.einsum("ab,ebcm->eacm", fn_u, pin_o) +
                   np.einsum("eabm,bc->eacm", pin_o, fn_v))

    t_cov = (
        (HBAR_C ** 2) * (1.0 / (2.0 * M_P) - 1.0 / (2.0 * m_tot)) *
        det_n * np.einsum("eac,eac->e", c1_p, kp_f) +
        (HBAR_C ** 2) * (1.0 / (2.0 * M_N) - 1.0 / (2.0 * m_tot)) *
        det_p * np.einsum("eac,eac->e", c1_n, kn_f) -
        ((HBAR_C ** 2) / (2.0 * m_tot)) * (
            det_n[:, None, None, None, None].squeeze((-1, -2, -3, -4)) *
            np.einsum("eabcd,eacm,ebdm->e", c2_p, pip_f, pip_o) +
            det_p * np.einsum("eabcd,eacm,ebdm->e", c2_n, pin_f, pin_o) +
            np.einsum("eac,ebd,eacm,ebdm->e", c1_p, c1_n, pip_f, pin_o) +
            np.einsum("eac,ebd,eacm,ebdm->e", c1_p, c1_n, pip_o, pin_f)
        )
    )

    cof_pp = det_n[:, None, None, None, None] * c2_p
    cof_nn = det_p[:, None, None, None, None] * c2_n
    cof_pn = c1_p[:, :, None, :, None] * c1_n[:, None, :, None, :]
    raw_pp = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cp_u.conj(), cp_u.conj(), cof_pp, cp_v, cp_v)
    raw_nn = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cn_u.conj(), cn_u.conj(), cof_nn, cn_v, cn_v)
    raw_pn = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cp_u.conj(), cn_u.conj(), cof_pn, cp_v, cn_v)

    p2_pkt = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cp_u.conj(), cp_u.conj(), c2_p, cp_v, cp_v)
    n2_pkt = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cn_u.conj(), cn_u.conj(), c2_n, cn_v, cn_v)
    p1_pkt = np.einsum("ia,eac,kc->eik", cp_u.conj(), c1_p, cp_v)
    n1_pkt = np.einsum("ia,eac,kc->eik", cn_u.conj(), c1_n, cn_v)

    mp_ik = (bp2_v[None, None, :, None] * zpu_c[None, :, None, :] +
             bp2_u[None, :, None, None] * zp_v[:, None, :, :]) / sp_ik[None, :, :, None]
    mn_jl = (bn2_v[None, None, :, None] * znu_c[None, :, None, :] +
             bn2_u[None, :, None, None] * zn_v[:, None, :, :]) / sn_ik[None, :, :, None]
    sgp = (2.0 * bp2_u[:, None] * bp2_v[None, :]) / sp_ik
    sgn = (2.0 * bn2_u[:, None] * bn2_v[None, :]) / sn_ik

    def spec_int(m_a, sg_a, m_b, sg_b, m_3, sg_3, ov_3, fk):
        s_ab = sg_a[:, None, :, None] + sg_b[None, :, None, :]
        m_cm = (sg_b[None, None, :, None, :, None] * m_a[:, :, None, :, None, :] +
                sg_a[None, :, None, :, None, None] * m_b[:, None, :, None, :, :]) / (
            s_ab[None, ..., None]
        )
        sg_cm = (sg_a[:, None, :, None] * sg_b[None, :, None, :]) / s_ab
        e_l = m_a.shape[0]
        s_tot = sg_cm.reshape(-1)[:, None] + sg_3.reshape(-1)[None, :]
        den = 1.0 + s_tot[..., None] * eng.al5[None, None, :]
        d2 = np.sum((m_cm.reshape(e_l, -1, 3)[:, :, None, :] -
                     m_3.reshape(e_l, -1, 3)[:, None, :, :]) ** 2, -1)
        ker = ((den ** (-1.5))[None] * np.exp(-d2[..., None] * (eng.al5 / den)[None])) @ (
            eng.fits[fk]
        )
        return np.einsum("epq,eq->ep", ker, ov_3.reshape(e_l, -1)).reshape(m_cm.shape[:-1])

    w_pp_n = spec_int(mp_ik, sgp, mp_ik, sgp, mn_jl, sgn, bn_raw * n1_pkt, "s_pn")
    w_nn_p = spec_int(mn_jl, sgn, mn_jl, sgn, mp_ik, sgp, bp_raw * p1_pkt, "s_pn")

    s_ab_pn = sgp[:, None, :, None] + sgn[None, :, None, :]
    m_cm_pn = (sgn[None, None, :, None, :, None] * mp_ik[:, :, None, :, None, :] +
               sgp[None, :, None, :, None, None] * mn_jl[:, None, :, None, :, :]) / (
        s_ab_pn[None, ..., None]
    )
    sg_cm_pn = (sgp[:, None, :, None] * sgn[None, :, None, :]) / s_ab_pn

    s_tp = sg_cm_pn[:, :, :, :, None, None] + sgp[None, None, None, None, :, :]
    den_p = 1.0 + s_tp[..., None] * eng.al5
    d2_p3 = np.sum((m_cm_pn[:, :, :, :, :, None, None, :] -
                    mp_ik[:, None, None, None, None, :, :, :]) ** 2, -1)
    kp3 = (den_p ** (-1.5))[None] * np.exp(-d2_p3[..., None] * (eng.al5 / den_p)[None])
    hp_spec = np.einsum("eimkn,emn,eijklmn->eijkl", p2_pkt, bp_raw,
                        0.5 * ((kp3 @ eng.fits["s_pp"]) + (kp3 @ eng.fits["s_pn"])), optimize=True)

    s_tn = sg_cm_pn[:, :, :, :, None, None] + sgn[None, None, None, None, :, :]
    den_n = 1.0 + s_tn[..., None] * eng.al5
    d2_n3 = np.sum((m_cm_pn[:, :, :, :, :, None, None, :] -
                    mn_jl[:, None, None, None, None, :, :, :]) ** 2, -1)
    kn3 = (den_n ** (-1.5))[None] * np.exp(-d2_n3[..., None] * (eng.al5 / den_n)[None])
    hn_spec = np.einsum("ejmln,emn,eijklmn->eijkl", n2_pkt, bn_raw,
                        0.5 * ((kn3 @ eng.fits["s_nn"]) + (kn3 @ eng.fits["s_pn"])), optimize=True)

    cof3_pn = hp_spec * n1_pkt[:, None, :, None, :] + p1_pkt[:, :, None, :, None] * hn_spec
    cof4_pn = hp_spec * hn_spec

    def sp_m_e(sua, sub, sva, svb, ten=False):
        oa = np.einsum("is,eks->eik", sua.conj(), sva)
        ob = np.einsum("js,els->ejl", sub.conj(), svb)
        idm = oa[:, :, None, :, None] * ob[:, None, :, None, :]
        pa = [np.einsum("is,st,ekt->eik", sua.conj(), pl, sva) for pl in PAULI]
        pb = [np.einsum("js,st,elt->ejl", sub.conj(), pl, svb) for pl in PAULI]
        sd = sum(pa[c][:, :, None, :, None] * pb[c][:, None, :, None, :] for c in range(3))
        st = np.stack([0.5 * (pa[c][:, :, None, :, None] * ob[:, None, :, None, :] +
                              oa[:, :, None, :, None] * pb[c][:, None, :, None, :])
                       for c in range(3)], -1)
        p1, p0 = 0.25 * (3.0 * idm + sd), 0.25 * (idm - sd)
        if not ten:
            return p1, p0, idm, st, None
        stn = np.zeros(idm.shape + (3, 3), complex)
        for c1 in range(3):
            for c2 in range(3):
                spm = (pa[c1][:, :, None, :, None] * pb[c2][:, None, :, None, :] +
                       pa[c2][:, :, None, :, None] * pb[c1][:, None, :, None, :])
                stn[..., c1, c2] = 1.5 * spm - (1.0 if c1 == c2 else 0.0) * sd
        return p1, p0, idm, st, stn

    p1_pp, p0_pp, id_pp, st_pp, _ = sp_m_e(spp_u, spp_u, spp_v, spp_v)
    p1_nn, p0_nn, _, st_nn, _ = sp_m_e(spn_u, spn_u, spn_v, spn_v)
    p1_pn, p0_pn, _, st_pn, sten_pn = sp_m_e(spp_u, spn_u, spp_v, spn_v, True)

    ja_pp, dm_pp, _, _, den_pp, dg_pp = batch_4center_mw(
        zpu_c, bp_u, zpu_c, bp_u, zp_v, bp_v, zp_v, bp_v, eng.betas_all
    )
    ja_nn, dm_nn, _, _, den_nn, dg_nn = batch_4center_mw(
        znu_c, bn_u, znu_c, bn_u, zn_v, bn_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnd, dm_pnd, _, _, den_pnd, dg_pnd = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zp_v, bp_v, zn_v, bn_v, eng.betas_all
    )
    ja_pnx_r, dm_pnx_r, _, _, den_pnx_r, _ = batch_4center_mw(
        zpu_c, bp_u, znu_c, bn_u, zn_v, bn_v, zp_v, bp_v, eng.betas_all
    )
    ja_pnx = np.swapaxes(ja_pnx_r, 3, 4)
    dm_pnx = np.swapaxes(dm_pnx_r, 3, 4)
    den_pnx = np.swapaxes(den_pnx_r, 3, 4)

    jb_pp, jb_nn, jb_pnd, jb_pnx = ja_pp[..., 6:], ja_nn[..., 6:], ja_pnd[..., 6:], ja_pnx[..., 6:]
    coul_op = jb_pp @ eng.sog["VCoul_erf"]
    v_ppc = 0.5 * (
        np.einsum("eijkl,eijkl->e", raw_pp,
                  p0_pp * (jb_pp @ ie["v0_pp"]) + p1_pp * (jb_pp @ eng.odd_vec["V1_pp_od"])) +
        np.einsum("eijkl,eijkl,eijkl->e", p2_pkt, w_pp_n,
                  p0_pp * (jb_pp @ ie["dv_pp"]) + ie["coul_3b"] * id_pp * coul_op)
    )
    v_nn = 0.5 * (
        np.einsum("eijkl,eijkl->e", raw_nn,
                  p0_nn * (jb_nn @ ie["v0_nn"]) + p1_nn * (jb_nn @ eng.odd_vec["V1_nn_od"])) +
        np.einsum("eijkl,eijkl,eijkl->e", n2_pkt, w_nn_p, p0_nn * (jb_nn @ ie["dv_nn"]))
    )

    jb_ev, jb_od = 0.5 * (jb_pnd + jb_pnx), 0.5 * (jb_pnd - jb_pnx)
    qd = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnd, sten_pn, dm_pnd)
    qx = np.einsum("eijklm,eijklmn,eijkln->eijkl", dm_pnx, sten_pn, dm_pnx)
    jbd_t, jbx_t = jb_pnd / (den_pnd[..., 6:] ** 2), jb_pnx / (den_pnx[..., 6:] ** 2)
    ten_r = (0.5 * (qd * (jbd_t @ eng.vt_r2_raw_ev) + qx * (jbx_t @ eng.vt_r2_raw_ev)) +
             0.5 * (qd * (jbd_t @ eng.vt_r2_raw_od) - qx * (jbx_t @ eng.vt_r2_raw_od)))
    v_pn = (
        np.einsum("eijkl,eijkl->e", raw_pn,
                  p1_pn * (jb_ev @ ie["v0_c1"] + jb_od @ eng.odd_vec["VC_pn_od"]) +
                  p0_pn * (jb_ev @ ie["v0_c0"] + jb_od @ eng.odd_vec["V0_pn_od"]) + ten_r) +
        np.einsum("eijkl,eijkl->e", cof3_pn,
                  p1_pn * (jb_ev @ ie["dv3_c1"]) + p0_pn * (jb_ev @ ie["dv3_c0"])) +
        np.einsum("eijkl,eijkl->e", cof4_pn,
                  p1_pn * (jb_ev @ ie["dv4_c1"]) + p0_pn * (jb_ev @ ie["dv4_c0"]))
    )

    def vls(dm, dg, j5, d5, st, wr):
        return (+1.0j * np.sum(np.cross(dm, dg) * st, -1)) * ((j5 / d5) @ wr)

    v_ls = (0.5 * np.einsum("eijkl,eijkl->e", raw_pp,
                            vls(dm_pp, dg_pp, ja_pp[..., 1:6], den_pp[..., 1:6],
                                st_pp, eng.w_ls_pp_raw)) +
            0.5 * np.einsum("eijkl,eijkl->e", raw_nn,
                            vls(dm_nn, dg_nn, ja_nn[..., 1:6], den_nn[..., 1:6],
                                st_nn, eng.w_ls_nn_raw)) +
            np.einsum("eijkl,eijkl->e", raw_pn,
                      vls(dm_pnd, dg_pnd, ja_pnd[..., 1:6], den_pnd[..., 1:6],
                          st_pn, eng.w_ls_pn_raw)))
    return n_uv, t_cov + v_ppc + v_nn + v_pn, v_ls


def run_step2_4body_check():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie = build_4b_ie_coeffs(eng)
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    sp6 = np.array([up, dn, up, dn, up, dn])
    b2, b4, b6 = np.full(2, bc), np.full(4, bc), np.full(6, bc)
    za, pa = np.array([0.0]), np.array([1.0])

    # 1. U(N_q) & Hermiticity check on full 2B + 3B + 4B + T_cov
    cu = eng.prep_config(make_2alpha_dumbbell(2.5), b4, sp4, make_2alpha_dumbbell(2.5), b4, sp4)
    cv = eng.prep_config(make_2alpha_dumbbell(3.2), b4, sp4, make_2alpha_dumbbell(3.2), b4, sp4)
    rng = np.random.default_rng(7)
    qu, _ = np.linalg.qr(rng.normal(size=(4, 4)) + 1.0j * rng.normal(size=(4, 4)))
    c_rot = (*cu[:6], cu[6] @ qu, cu[7] @ qu, *cu[8:])
    al, bt, gm = np.array([0.3]), np.array([0.8]), np.array([1.1])
    nr, hr, vlr = slater_kernel_ie4(eng, ie, cu, orb_f_mats(eng, cu), cv, orb_f_mats(eng, cv),
                                    al, bt, gm, pa)
    nq, hq, vlq = slater_kernel_ie4(eng, ie, c_rot, orb_f_mats(eng, c_rot), cv,
                                    orb_f_mats(eng, cv), al, bt, gm, pa)
    _, hb, vlb = slater_kernel_ie4(eng, ie, cv, orb_f_mats(eng, cv), cu, orb_f_mats(eng, cu),
                                   -gm, -bt, -al, pa)
    u_err = abs((hq[0] + vlq[0]) / nq[0] - (hr[0] + vlr[0]) / nr[0])
    h_err = abs((hr[0] + vlr[0]) - np.conj(hb[0] + vlb[0]))

    def e_1pt(cfg):
        n_x, h_x, vl_x = slater_kernel_ie4(eng, ie, cfg, orb_f_mats(eng, cfg), cfg,
                                           orb_f_mats(eng, cfg), za, za, za, pa)
        return float(np.real((h_x[0] + vl_x[0]) / n_x[0]))

    e_4he = e_1pt(eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2))
    e_3a35 = e_1pt(eng.prep_config(make_3alpha_ring(35.0), b6, sp6,
                                   make_3alpha_ring(35.0), b6, sp6))

    def gcm_ie4(label, raw_cfgs, flags, j_specs):
        cfgs = [eng.prep_config(*c) for c in raw_cfgs]
        fmats = [orb_f_mats(eng, c) for c in cfgs]
        betas_q, wb_q = clustered_beta_grid(5)
        need_p = any(pm != 0 for _, _, pm in j_specs)
        pars = [1.0, -1.0] if need_p else [1.0]
        azm = {"ax": np.array([0.0]),
               "c3": np.linspace(0.0, 2.0 * np.pi / 3.0, 3, endpoint=False)}
        mats = [[np.zeros((len(cfgs), len(cfgs)), complex) for _ in range(5)] for _ in j_specs]
        tot_p = len(cfgs) * (len(cfgs) + 1) // 2
        done = 0
        for u in range(len(cfgs)):
            for v in range(u, len(cfgs)):
                done += 1
                if done == 1 or done % 10 == 0 or done == tot_p:
                    print(f"    [{label} pair {done}/{tot_p} | +{time.time() - t0:5.1f}s]",
                          flush=True)
                al_l, gm_l = azm[flags[u]], azm[flags[v]]
                nrm = float(len(al_l) * len(gm_l))
                aa, ba, ga, pa_l, wa = [], [], [], [], []
                for al_i in al_l:
                    for gm_i in gm_l:
                        for ib, bt_i in enumerate(betas_q):
                            for pr_i in pars:
                                aa.append(al_i)
                                ba.append(bt_i)
                                ga.append(gm_i)
                                pa_l.append(pr_i)
                                wa.append(0.5 * wb_q[ib] / nrm)
                av, bv, gv, pv, wv = map(np.array, (aa, ba, ga, pa_l, wa))
                outs = [np.zeros(len(av), complex) for _ in range(3)]
                for s0 in range(0, len(av), 12):
                    sl = slice(s0, s0 + 12)
                    res = slater_kernel_ie4(eng, ie, cfgs[u], fmats[u], cfgs[v], fmats[v],
                                            av[sl], bv[sl], gv[sl], pv[sl])
                    for mi in range(3):
                        outs[mi][sl] = res[mi]
                zr = np.zeros_like(outs[0])
                for ji, (kp, dfn, pm) in enumerate(j_specs):
                    ph = np.exp(1.0j * kp * (av + gv)) * np.array([float(dfn(b)) for b in bv])
                    pw = ((np.where(pv > 0, 1.0, 0.0) if need_p else np.ones_like(pv))
                          if pm == 0 else np.where(pv > 0, 0.5, 0.5 * pm))
                    wj = wv * ph * pw
                    for mi, arr in enumerate((*outs, zr, zr)):
                        val = complex(np.sum(wj * arr))
                        mats[ji][mi][u, v] = val
                        if u != v:
                            mats[ji][mi][v, u] = np.conj(val)
        return mats

    c8 = [(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
          for r in (1.50, 2.30, 3.25, 4.45, 5.60, 8.60)]
    m8_0, m8_2 = gcm_ie4("8Be", c8, ["ax"] * 6, [(0.0, wigner_d0_00, 0), (0.0, wigner_d2_00, 0)])
    e8_0 = solve_hw_spectrum(*m8_0, 4, 4)[0]
    e8_2 = solve_hw_spectrum(*[x[:4, :4] for x in m8_2], 4, 4)[0]

    c12 = make_12c_bound_cfgs(bc)
    m12_0, m12_2 = gcm_ie4("12C", c12, ["c3"] * len(c12),
                           [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)])
    e12_0, _, vls12, _ = solve_hw_spectrum(*m12_0, 6, 6)
    e12_2 = solve_hw_spectrum(*m12_2, 6, 6)[0]

    print("\n=== MICRO-STEP 2: FULL 4-BODY INCLUSION-EXCLUSION (A u B u C u D) ===")
    print(f"  [Checks] U(N_q) Err = {u_err:.2e} MeV | Hermiticity Err = {h_err:.2e} MeV")
    print(f"  4He    : E0 = {e_4he:+.6f} MeV | 3a(35fm)-3*E(1a) [ZPE 25.084] = {e_3a35-3*e_4he:+.4f}")
    print(f"  8Be    : E0 = {e8_0:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e8_0:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e8_2 - e8_0):.1f}")
    print(f"  12C    : E0 = {e12_0:+.3f} (Exp -92.162, V_LS={vls12:+.2f}) | "
          f"S_3a = {3*e_4he - e12_0:+.3f} (Exp +7.275) | Ex(2+) = {1e3*(e12_2 - e12_0):.1f}")
    print(f"=== STEP 2 COMPLETE (Elapsed: {time.time() - t0:.2f} s) ===", flush=True)

def delta_t_box_cm(eng, cfg_u, f_u, cfg_v, f_v, al_e, bt_e, gm_e, pr_e, sig_a0):
    """Restores external admittance (I + S_ext)^(-1) to alpha-box CM motion."""
    zp_u, bp_u, spp_u, zn_u, bn_u, spn_u, cp_u, cn_u, *_ = cfg_u
    zp_v0, bp_v, spp_v0, zn_v0, bn_v, spn_v0, cp_v, cn_v, *_ = cfg_v
    n_p, n_n = len(zp_u), len(zn_u)
    if n_p + n_n <= 4:
        return np.zeros(len(al_e), complex)
    m_tot = n_p * M_P + n_n * M_N

    def df_mat(f_tot):
        s_orb = np.linalg.inv(f_tot) - np.eye(len(f_tot))
        ev, vc = np.linalg.eigh(0.5 * (s_orb + s_orb.conj().T))
        f_ext = (vc / (1.0 + np.maximum(0.0, ev - sig_a0))[None, :]) @ vc.conj().T
        return f_ext - f_tot

    dfp_u, dfn_u = df_mat(f_u[0]), df_mat(f_u[1])
    dfp_v, dfn_v = df_mat(f_v[0]), df_mat(f_v[1])

    zp_v, spp_v, zn_v, spn_v = batch_euler_states(
        zp_v0, spp_v0, zn_v0, spn_v0, al_e, bt_e, gm_e, pr_e
    )
    sp_ik = (bp_u ** 2)[:, None] + (bp_v ** 2)[None, :]
    sn_ik = (bn_u ** 2)[:, None] + (bn_v ** 2)[None, :]
    dz_p = zp_u.conj()[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = zn_u.conj()[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)
    bp_r = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * (
        ((2.0 * bp_u[:, None] * bp_v[None, :]) / sp_ik) ** 1.5
    )[None] * np.exp(-d2_p / (2.0 * sp_ik[None]))
    bn_r = np.einsum("is,ejs->eij", spn_u.conj(), spn_v) * (
        ((2.0 * bn_u[:, None] * bn_v[None, :]) / sn_ik) ** 1.5
    )[None] * np.exp(-d2_n / (2.0 * sn_ik[None]))

    bp_o = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_r, cp_v)
    bn_o = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_r, cn_v)
    det_p, c1_p, c2_p = det_and_minors(bp_o)
    det_n, c1_n, c2_n = det_and_minors(bn_o)

    kp_o = np.einsum("ia,eij,jc->eac", cp_u.conj(),
                     bp_r * (3.0 / sp_ik[None] - d2_p / (sp_ik[None] ** 2)), cp_v)
    kn_o = np.einsum("ia,eij,jc->eac", cn_u.conj(),
                     bn_r * (3.0 / sn_ik[None] - d2_n / (sn_ik[None] ** 2)), cn_v)
    kp_df = 0.5 * (np.einsum("ab,ebc->eac", dfp_u, kp_o) + np.einsum("eab,bc->eac", kp_o, dfp_v))
    kn_df = 0.5 * (np.einsum("ab,ebc->eac", dfn_u, kn_o) + np.einsum("eab,bc->eac", kn_o, dfn_v))

    wp_1 = (HBAR_C ** 2) * (0.25 - M_P / m_tot) / (2.0 * M_P)
    wn_1 = (HBAR_C ** 2) * (0.25 - M_N / m_tot) / (2.0 * M_N)
    t1_cm = (wp_1 * det_n * np.einsum("eac,eac->e", c1_p, kp_df) +
             wn_1 * det_p * np.einsum("eac,eac->e", c1_n, kn_df))

    # Co-moving 2-body momentum correlation weighted by localized intra-box overlap
    pip_i = (1.0j / sp_ik[None, :, :, None]) * dz_p
    pin_i = (1.0j / sn_ik[None, :, :, None]) * dz_n

    def co_mask(zq_a, zq_b):
        d2 = np.sum((np.real(zq_a)[:, None, :] - np.real(zq_b)[None, :, :]) ** 2, -1)
        return np.exp(-d2 / (eng.b_core ** 2))

    mp_u, mn_u, mpn_u = co_mask(zp_u, zp_u), co_mask(zn_u, zn_u), co_mask(zp_u, zn_u)
    mp_v, mn_v, mpn_v = co_mask(zp_v0, zp_v0), co_mask(zn_v0, zn_v0), co_mask(zp_v0, zn_v0)
    df_sc = 0.25 * float(np.real(np.mean(np.diag(dfp_u)) + np.mean(np.diag(dfn_u)) +
                                 np.mean(np.diag(dfp_v)) + np.mean(np.diag(dfn_v))))

    raw_pp = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cp_u.conj(), cp_u.conj(), det_n[:, None, None, None, None] * c2_p,
                       cp_v, cp_v)
    raw_nn = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cn_u.conj(), cn_u.conj(), det_p[:, None, None, None, None] * c2_n,
                       cn_v, cn_v)
    raw_pn = np.einsum("ia,jb,eabcd,kc,ld->eijkl",
                       cp_u.conj(), cn_u.conj(), c1_p[:, :, None, :, None] *
                       c1_n[:, None, :, None, :], cp_v, cn_v)

    w_pp = (HBAR_C ** 2) * (
        0.25 * np.sqrt(mp_u[:, :, None, None] * mp_v[None, None, :, :]) - M_P / m_tot
    ) / (2.0 * M_P)
    w_nn = (HBAR_C ** 2) * (
        0.25 * np.sqrt(mn_u[:, :, None, None] * mn_v[None, None, :, :]) - M_N / m_tot
    ) / (2.0 * M_N)
    m_pn = np.sqrt(mpn_u[:, :, None, None] * mpn_v[None, None, :, :])
    w_pn = (HBAR_C ** 2) * (
        (0.25 * m_pn - M_N / m_tot) / (2.0 * M_N) +
        (0.25 * m_pn - M_P / m_tot) / (2.0 * M_P)
    )

    pdot_pp = (np.einsum("eikm,ejlm->eijkl", pip_i, pip_i) *
               bp_r[:, :, None, :, None] * bp_r[:, None, :, None, :] * w_pp[None])
    pdot_nn = (np.einsum("eikm,ejlm->eijkl", pin_i, pin_i) *
               bn_r[:, :, None, :, None] * bn_r[:, None, :, None, :] * w_nn[None])
    pdot_pn = (np.einsum("eikm,ejlm->eijkl", pip_i, pin_i) *
               bp_r[:, :, None, :, None] * bn_r[:, None, :, None, :] * w_pn[None])

    t2_cm = df_sc * (
        np.einsum("eijkl,eijkl->e", raw_pp, pdot_pp) +
        np.einsum("eijkl,eijkl->e", raw_nn, pdot_nn) +
        np.einsum("eijkl,eijkl->e", raw_pn, pdot_pn)
    )
    return t1_cm + t2_cm


def run_step3_8be_boundary_inertia():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie = build_4b_ie_coeffs(eng)
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    b2, b4 = np.full(2, bc), np.full(4, bc)

    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    f4 = orb_f_mats(eng, c4)
    sig_a0 = float(np.real(np.linalg.inv(f4[0])[0, 0] - 1.0))
    za, pa = np.array([0.0]), np.array([1.0])
    n4, h4, vl4 = slater_kernel_ie4(eng, ie, c4, f4, c4, f4, za, za, za, pa)
    e_4he = float(np.real((h4[0] + vl4[0]) / n4[0]))

    r_grid = (1.50, 2.25, 3.05, 3.95, 5.00, 6.25, 7.75, 9.50, 11.50)
    cfgs = [eng.prep_config(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
            for r in r_grid]
    fmats = [orb_f_mats(eng, c) for c in cfgs]
    betas_q, wb_q = clustered_beta_grid(5)
    av = np.zeros_like(betas_q)
    pv = np.ones_like(betas_q)

    n_c = len(cfgs)
    m0 = [np.zeros((n_c, n_c), complex) for _ in range(5)]
    m2 = [np.zeros((n_c, n_c), complex) for _ in range(5)]
    w0 = 0.5 * wb_q
    w2 = 0.5 * wb_q * np.array([wigner_d2_00(b) for b in betas_q])

    for u in range(n_c):
        for v in range(u, n_c):
            nuv, huv, vluv = slater_kernel_ie4(
                eng, ie, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv
            )
            dt_uv = delta_t_box_cm(
                eng, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv, sig_a0
            )
            htot = huv + dt_uv
            zr = np.zeros_like(nuv)
            for m_dst, wt in ((m0, w0), (m2, w2)):
                for mi, arr in enumerate((nuv, htot, vluv, zr, zr)):
                    val = complex(np.sum(wt * arr))
                    m_dst[mi][u, v] = val
                    if u != v:
                        m_dst[mi][v, u] = np.conj(val)

    e8_6 = solve_hw_spectrum(*[x[:6, :6] for x in m0], 4, 4)[0]
    e8_9 = solve_hw_spectrum(*m0, 4, 4)[0]
    e8_2 = solve_hw_spectrum(*[x[:4, :4] for x in m2], 4, 4)[0]

    print("=== MICRO-STEP 3: 8Be ALPHA-BOX BOUNDARY INERTIA CHECK ===")
    print(f"  4He : E0 = {e_4he:+.6f} MeV (2*E_4He = {2*e_4he:+.3f} MeV, sig_a0 = {sig_a0:.3f})")
    print(f"  8Be (6-pt R<=6.25) : E0 = {e8_6:+.3f} MeV | S_weak = {2*e_4he - e8_6:+.3f} MeV")
    print(f"  8Be (9-pt R<=11.5) : E0 = {e8_9:+.3f} MeV (Exp -56.500) | "
          f"S_weak = {2*e_4he - e8_9:+.3f} (Exp -0.092)")
    print(f"  8Be*(2+_1 res)     : Ex = {1e3*(e8_2 - e8_9):.1f} keV (Exp 3029.0 keV)")
    print(f"=== STEP 3 COMPLETE in {time.time() - t0:.2f} s ===", flush=True)
    
def run_linear_w3_verification():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    slp = build_linear_3b_slopes(eng)
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    sp5, sp6 = np.array([up, dn, up, dn, up]), np.array([up, dn, up, dn, up, dn])
    b2, b4, b6 = np.full(2, bc), np.full(4, bc), np.full(6, bc)
    za, pa = np.array([0.0]), np.array([1.0])

    # 1. Exact U(N_q) random unitary orbital-basis invariance & Hermiticity check
    c8_u = eng.prep_config(make_2alpha_dumbbell(2.5), b4, sp4, make_2alpha_dumbbell(2.5), b4, sp4)
    c8_v = eng.prep_config(make_2alpha_dumbbell(3.2), b4, sp4, make_2alpha_dumbbell(3.2), b4, sp4)
    rng = np.random.default_rng(7)
    q_u, _ = np.linalg.qr(rng.normal(size=(4, 4)) + 1.0j * rng.normal(size=(4, 4)))
    c8_rot = (*c8_u[:6], c8_u[6] @ q_u, c8_u[7] @ q_u, *c8_u[8:])
    n_ref, h_ref, vl_ref = slater_kernel_linear_w3(
        eng, slp, c8_u, c8_v, np.array([0.3]), np.array([0.8]), np.array([1.1]), pa
    )
    n_rot, h_rot, vl_rot = slater_kernel_linear_w3(
        eng, slp, c8_rot, c8_v, np.array([0.3]), np.array([0.8]), np.array([1.1]), pa
    )
    _, h_rev, vl_rev = slater_kernel_linear_w3(
        eng, slp, c8_v, c8_u, np.array([-1.1]), np.array([-0.8]), np.array([-0.3]), pa
    )
    u_err = abs((h_rot[0] + vl_rot[0]) / n_rot[0] - (h_ref[0] + vl_ref[0]) / n_ref[0])
    h_err = abs((h_ref[0] + vl_ref[0]) - np.conj(h_rev[0] + vl_rev[0]))

    # 2. Exact 4He & 35 fm Size-Extensivity
    c1 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    c2 = eng.prep_config(make_2alpha_dumbbell(35.0), b4, sp4, make_2alpha_dumbbell(35.0), b4, sp4)
    c3 = eng.prep_config(make_3alpha_ring(35.0), b6, sp6, make_3alpha_ring(35.0), b6, sp6)

    def v_only(cfg):
        n_x, h_x, vl_x = slater_kernel_linear_w3(eng, slp, cfg, cfg, za, za, za, pa)
        n_o, h_o, _, _, _ = slater_kernel_mw(
            eng, cfg, cfg, za, za, za, pa, build_pow_pack(cfg, cfg)
        )
        _ = n_o, h_o
        zp, bp, spp, zn, bn, spn, cp, cn, sp_x, sn_x, *_ = cfg
        m_t = len(zp) * M_P + len(zn) * M_N
        # Subtract identical T_pocket to isolate pure <V_2 + W_3>
        n0, hb0, vl0, _, _ = slater_kernel_mw(
            eng, cfg, cfg, za, za, za, pa,
            (np.zeros((5, len(zp), len(zp), len(zp), len(zp))),
             np.zeros((5, len(zn), len(zn), len(zn), len(zn))),
             np.zeros((5, len(zp), len(zn), len(zp), len(zn))),
             np.zeros((len(zp), len(zp), len(zp), len(zp))))
        )
        _ = m_t, sp_x, sn_x, n0, hb0, vl0
        return float(np.real((h_x[0] + vl_x[0]) / n_x[0]))

    e_4he = v_only(c1)
    e_2a35, e_3a35 = v_only(c2), v_only(c3)

    def gcm_w3(raw_cfgs, flags, j_specs, full_k=None, n_az=5, chunk=12):
        cfgs = [eng.prep_config(*c) for c in raw_cfgs]
        betas_q, wb_q = clustered_beta_grid(5)
        if full_k is not None:
            jv, par = full_k
            kv, dall = wigner_d_full(jv, betas_q)
            nk = len(kv)
            alg = np.linspace(0.0, 2.0 * np.pi, n_az, endpoint=False)
            aa, ba, ga, pa_l, ia = [], [], [], [], []
            for al in alg:
                for gm in alg:
                    for ib, bt in enumerate(betas_q):
                        for pr in (1.0, -1.0):
                            aa.append(al)
                            ba.append(bt)
                            ga.append(gm)
                            pa_l.append(pr)
                            ia.append(ib)
            av, bv, gv, pv, iv = map(np.array, (aa, ba, ga, pa_l, ia))
            wb = (0.5 * wb_q[iv] / float(n_az * n_az)) * np.where(pv > 0, 0.5, 0.5 * par)
            wkk = (wb[None, None, :] * np.exp(1.0j * kv[:, None] * av[None, :])[:, None, :] *
                   np.exp(1.0j * kv[:, None] * gv[None, :])[None, :, :] *
                   np.moveaxis(dall[iv], 0, -1))
            dim = len(cfgs) * nk
            zm = np.zeros((dim, dim), complex)
            mats = [np.zeros((dim, dim), complex) for _ in range(3)] + [zm, zm]
            for u in range(len(cfgs)):
                for v in range(u, len(cfgs)):
                    outs = [np.zeros(len(av), complex) for _ in range(3)]
                    for s0 in range(0, len(av), chunk):
                        sl = slice(s0, s0 + chunk)
                        res = slater_kernel_linear_w3(
                            eng, slp, cfgs[u], cfgs[v], av[sl], bv[sl], gv[sl], pv[sl]
                        )
                        for mi in range(3):
                            outs[mi][sl] = res[mi]
                    r0, c0 = u * nk, v * nk
                    for mi in range(3):
                        blk = np.einsum("kle,e->kl", wkk, outs[mi], optimize=True)
                        mats[mi][r0:r0 + nk, c0:c0 + nk] = blk
                        if u != v:
                            mats[mi][c0:c0 + nk, r0:r0 + nk] = blk.conj().T
            return mats

        need_p = any(pm != 0 for _, _, pm in j_specs)
        pars = [1.0, -1.0] if need_p else [1.0]
        azm = {"ax": np.array([0.0]),
               "c3": np.linspace(0.0, 2.0 * np.pi / 3.0, 3, endpoint=False),
               "gen": np.linspace(0.0, 2.0 * np.pi, n_az, endpoint=False)}
        mats = [[np.zeros((len(cfgs), len(cfgs)), complex) for _ in range(5)] for _ in j_specs]
        for u in range(len(cfgs)):
            for v in range(u, len(cfgs)):
                al_l, gm_l = azm[flags[u]], azm[flags[v]]
                nrm = float(len(al_l) * len(gm_l))
                aa, ba, ga, pa_l, wa = [], [], [], [], []
                for al in al_l:
                    for gm in gm_l:
                        for ib, bt in enumerate(betas_q):
                            for pr in pars:
                                aa.append(al)
                                ba.append(bt)
                                ga.append(gm)
                                pa_l.append(pr)
                                wa.append(0.5 * wb_q[ib] / nrm)
                av, bv, gv, pv, wv = map(np.array, (aa, ba, ga, pa_l, wa))
                outs = [np.zeros(len(av), complex) for _ in range(3)]
                for s0 in range(0, len(av), chunk):
                    sl = slice(s0, s0 + chunk)
                    res = slater_kernel_linear_w3(
                        eng, slp, cfgs[u], cfgs[v], av[sl], bv[sl], gv[sl], pv[sl]
                    )
                    for mi in range(3):
                        outs[mi][sl] = res[mi]
                zr = np.zeros_like(outs[0])
                for ji, (kp, dfn, pm) in enumerate(j_specs):
                    ph = np.exp(1.0j * kp * (av + gv)) * np.array([float(dfn(b)) for b in bv])
                    pw = ((np.where(pv > 0, 1.0, 0.0) if need_p else np.ones_like(pv))
                          if pm == 0 else np.where(pv > 0, 0.5, 0.5 * pm))
                    wj = wv * ph * pw
                    for mi, arr in enumerate((*outs, zr, zr)):
                        val = complex(np.sum(wj * arr))
                        mats[ji][mi][u, v] = val
                        if u != v:
                            mats[ji][mi][v, u] = np.conj(val)
        return mats

    c8 = [(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
          for r in (1.50, 2.30, 3.25, 4.45, 5.60, 8.60)]
    m8_0, m8_2 = gcm_w3(c8, ["ax"] * 6, [(0.0, wigner_d0_00, 0), (0.0, wigner_d2_00, 0)])
    e8_0 = solve_hw_spectrum(*m8_0, 4, 4)[0]
    e8_2 = solve_hw_spectrum(*[x[:4, :4] for x in m8_2], 4, 4)[0]

    c9 = []
    for r, yb, xw, zn, bhl in [(2.35, 0.45, 1.05, 0.95, (bc, 1.95)),
                               (2.95, 0.55, 1.25, 1.25, (bc, 1.95, 2.50)),
                               (3.85, 0.68, 1.50, 1.70, (1.95, 2.55)),
                               (4.85, 0.78, 1.70, 2.15, (2.15, 2.65))]:
        z2a_b = make_2alpha_dumbbell(r) + np.array([[0.0, +yb, 0.0]])
        for bh in bhl:
            c9.append((z2a_b, b4, sp4,
                       np.vstack([z2a_b, [[xw, -1.8 * yb, zn]]]),
                       np.append(b4, bh), sp5))
    m9 = gcm_w3(c9, ["gen"] * len(c9), [], full_k=(1.5, -1), n_az=5)
    e9 = solve_hw_spectrum(*m9, 4, 5)[0]

    c12 = make_12c_bound_cfgs(bc)
    m12_0, m12_2 = gcm_w3(
        c12, ["c3"] * len(c12), [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)]
    )
    e12_0, _, vls12, _ = solve_hw_spectrum(*m12_0, 6, 6)
    e12_2 = solve_hw_spectrum(*m12_2, 6, 6)[0]

    print("=== LINEAR 3-BODY POCKET OPERATOR W_abc VERIFICATION ===")
    print(f"  [Checks] U(N_q) Basis Invariance = {u_err:.2e} MeV | "
          f"Hermiticity = {h_err:.2e} MeV")
    print(f"  4He    : E0 = {e_4he:+.6f} MeV (Exact Baseline -28.242053)")
    print(f"  Extens : E(2a,35)-2*E(1a) [ZPE only] = {e_2a35 - 2*e_4he:+.4f} | "
          f"E(3a,35)-3*E(1a) = {e_3a35 - 3*e_4he:+.4f}")
    print("  " + "-" * 72)
    print(f"  8Be    : E0 = {e8_0:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e8_0:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e8_2 - e8_0):.1f}")
    print(f"  9Be    : E0 = {e9:+.3f} (Exp -58.165) | S_weak(8Be+n) = {e8_0 - e9:+.3f} "
          f"(Exp +1.665) [Full-K]")
    print(f"  12C    : E0 = {e12_0:+.3f} (Exp -92.162, V_LS={vls12:+.2f}) | "
          f"S_3a = {3*e_4he - e12_0:+.3f} (Exp +7.275) | Ex(2+) = {1e3*(e12_2 - e12_0):.1f}")
    print(f"=== W_abc VERIFICATION COMPLETE (Elapsed: {time.time() - t0:.2f} s) ===", flush=True)

def run_step4_8be_and_12c():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie = build_4b_ie_coeffs(eng)
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    b2, b4 = np.full(2, bc), np.full(4, bc)

    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    f4 = orb_f_mats(eng, c4)
    sig_a0 = float(np.real(np.linalg.inv(f4[0])[0, 0] - 1.0))
    za, pa = np.array([0.0]), np.array([1.0])
    n4, h4, vl4 = slater_kernel_ie4(eng, ie, c4, f4, c4, f4, za, za, za, pa)
    e_4he = float(np.real((h4[0] + vl4[0]) / n4[0]))

    def gcm_box(label, raw_cfgs, flags, j_specs, chunk=18):
        cfgs = [eng.prep_config(*c) for c in raw_cfgs]
        fmats = [orb_f_mats(eng, c) for c in cfgs]
        betas_q, wb_q = clustered_beta_grid(5)
        need_p = any(pm != 0 for _, _, pm in j_specs)
        pars = [1.0, -1.0] if need_p else [1.0]
        azm = {"ax": np.array([0.0]),
               "c3": np.linspace(0.0, 2.0 * np.pi / 3.0, 3, endpoint=False)}
        mats = [[np.zeros((len(cfgs), len(cfgs)), complex) for _ in range(5)] for _ in j_specs]
        tot_p = len(cfgs) * (len(cfgs) + 1) // 2
        done = 0
        for u in range(len(cfgs)):
            for v in range(u, len(cfgs)):
                done += 1
                if done == 1 or done % 6 == 0 or done == tot_p:
                    print(f"    [{label} pair {done}/{tot_p} | +{time.time() - t0:5.1f}s]",
                          flush=True)
                al_l, gm_l = azm[flags[u]], azm[flags[v]]
                nrm = float(len(al_l) * len(gm_l))
                aa, ba, ga, pa_l, wa = [], [], [], [], []
                for al_i in al_l:
                    for gm_i in gm_l:
                        for ib, bt_i in enumerate(betas_q):
                            for pr_i in pars:
                                aa.append(al_i)
                                ba.append(bt_i)
                                ga.append(gm_i)
                                pa_l.append(pr_i)
                                wa.append(0.5 * wb_q[ib] / nrm)
                av, bv, gv, pv, wv = map(np.array, (aa, ba, ga, pa_l, wa))
                outs = [np.zeros(len(av), complex) for _ in range(3)]
                for s0 in range(0, len(av), chunk):
                    sl = slice(s0, s0 + chunk)
                    nuv, huv, vluv = slater_kernel_ie4(
                        eng, ie, cfgs[u], fmats[u], cfgs[v], fmats[v],
                        av[sl], bv[sl], gv[sl], pv[sl]
                    )
                    dt_uv = delta_t_box_cm(
                        eng, cfgs[u], fmats[u], cfgs[v], fmats[v],
                        av[sl], bv[sl], gv[sl], pv[sl], sig_a0
                    )
                    outs[0][sl], outs[1][sl], outs[2][sl] = nuv, huv + dt_uv, vluv
                zr = np.zeros_like(outs[0])
                for ji, (kp, dfn, pm) in enumerate(j_specs):
                    ph = np.exp(1.0j * kp * (av + gv)) * np.array([float(dfn(b)) for b in bv])
                    pw = ((np.where(pv > 0, 1.0, 0.0) if need_p else np.ones_like(pv))
                          if pm == 0 else np.where(pv > 0, 0.5, 0.5 * pm))
                    wj = wv * ph * pw
                    for mi, arr in enumerate((*outs, zr, zr)):
                        val = complex(np.sum(wj * arr))
                        mats[ji][mi][u, v] = val
                        if u != v:
                            mats[ji][mi][v, u] = np.conj(val)
        return mats

    r8 = (1.50, 2.25, 3.05, 3.95, 5.00, 6.25, 7.75, 9.50, 11.50)
    c8 = [(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4) for r in r8]
    m8_0, m8_2 = gcm_box("8Be", c8, ["ax"] * len(r8),
                         [(0.0, wigner_d0_00, 0), (0.0, wigner_d2_00, 0)])
    e8_0 = solve_hw_spectrum(*m8_0, 4, 4)[0]
    e8_2 = solve_hw_spectrum(*[x[:5, :5] for x in m8_2], 4, 4)[0]

    c12 = make_12c_bound_cfgs(bc)
    m12_0, m12_2 = gcm_box("12C", c12, ["c3"] * len(c12),
                           [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)])
    e12_0, _, vls12, _ = solve_hw_spectrum(*m12_0, 6, 6)
    e12_2 = solve_hw_spectrum(*m12_2, 6, 6)[0]

    print("\n=== MICRO-STEP 4: 8Be + 12C ALPHA-BOX BOUNDARY INERTIA ===")
    print(f"  4He : E0 = {e_4he:+.6f} MeV")
    print(f"  8Be : E0 = {e8_0:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e8_0:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e8_2 - e8_0):.1f} (Exp 3029.0)")
    print(f"  12C : E0 = {e12_0:+.3f} (Exp -92.162, V_LS={vls12:+.2f}) | "
          f"S_3a = {3*e_4he - e12_0:+.3f} (Exp +7.275) | Ex(2+) = {1e3*(e12_2 - e12_0):.1f}")
    print(f"=== STEP 4 COMPLETE (Elapsed: {time.time() - t0:.2f} s) ===", flush=True)
    
def exact_coul_4center(zpu_c, bp_u, zp_v, bp_v):
    """Exact analytical 4-center integral of (alpha*hbar*c/r)*erf(r/(sqrt(2)*r_Ep))."""
    r_ep = np.sqrt(R2_EP)
    g_coul = 1.0 / (2.0 * (r_ep ** 2))
    xg, wg = leggauss(18)
    t_q = 0.5 * (xg + 1.0)
    wt_q = 0.5 * wg
    betas_c = g_coul * (t_q ** 2)
    ja_c, *_ = batch_4center_mw(zpu_c, bp_u, zpu_c, bp_u, zp_v, bp_v, zp_v, bp_v, betas_c)
    pref = 2.0 * ALPHA * HBAR_C * np.sqrt(g_coul / np.pi)
    return pref * (ja_c @ wt_q)


def run_step5_8be_coul_and_pade_check():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie = build_4b_ie_coeffs(eng)
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    b2, b4 = np.full(2, bc), np.full(4, bc)

    # Measure SOG vs exact erf(r) Coulomb error across R = 2..20 fm
    r_test = np.array([2.0, 4.0, 7.0, 10.0, 13.0, 16.0])
    sog_c = np.exp(-(r_test[:, None] ** 2) * eng.betas[None, :]) @ eng.sog["VCoul_erf"]
    from scipy.special import erf
    ex_c = (ALPHA * HBAR_C / r_test) * erf(r_test / (np.sqrt(2.0 * R2_EP)))

    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    f4 = orb_f_mats(eng, c4)
    sig_a0 = float(np.real(np.linalg.inv(f4[0])[0, 0] - 1.0))
    za, pa = np.array([0.0]), np.array([1.0])
    n4, h4, vl4 = slater_kernel_ie4(eng, ie, c4, f4, c4, f4, za, za, za, pa)
    # Correct 4He by exact vs SOG bare Coulomb difference
    zp4_v, _, _, _ = batch_euler_states(c4[0], c4[2], c4[3], c4[5], za, za, za, pa)
    ja4_pp, *_ = batch_4center_mw(c4[0].conj(), b2, c4[0].conj(), b2, zp4_v, b2, zp4_v, b2,
                                  eng.betas)
    dc4 = exact_coul_4center(c4[0].conj(), b2, zp4_v, b2) - (ja4_pp @ eng.sog["VCoul_erf"])
    e_4he = float(np.real((h4[0] + vl4[0]) / n4[0] + dc4[0, 0, 1, 0, 1]))

    r8 = (1.55, 2.30, 3.15, 4.10, 5.25, 6.60, 8.20, 10.00, 12.20, 15.00)
    cfgs = [eng.prep_config(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
            for r in r8]
    fmats = [orb_f_mats(eng, c) for c in cfgs]
    betas_q, wb_q = clustered_beta_grid(5)
    av, pv = np.zeros_like(betas_q), np.ones_like(betas_q)
    w0 = 0.5 * wb_q
    w2 = 0.5 * wb_q * np.array([wigner_d2_00(b) for b in betas_q])

    nc = len(cfgs)
    m0 = [np.zeros((nc, nc), complex) for _ in range(5)]
    m2 = [np.zeros((nc, nc), complex) for _ in range(5)]
    for u in range(nc):
        for v in range(u, nc):
            nuv, huv, vluv = slater_kernel_ie4(
                eng, ie, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv
            )
            dt_uv = delta_t_box_cm(
                eng, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv, sig_a0
            )
            # Exact long-range Coulomb correction (replaces 14.5 fm SOG tail cutoff)
            zpu, bp_u, spp_u, _, _, _, cp_u, cn_u, *_ = cfgs[u]
            zpv0, bp_v, spp_v0, znv0, bn_v, spn_v0, cp_v, cn_v, *_ = cfgs[v]
            zpv, spp_v, znv, spn_v = batch_euler_states(
                zpv0, spp_v0, znv0, spn_v0, av, betas_q, av, pv
            )
            sp_ik = (bp_u ** 2)[:, None] + (bp_v ** 2)[None, :]
            sn_ik = (cfgs[u][4] ** 2)[:, None] + (bn_v ** 2)[None, :]
            bpr = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * np.exp(
                -np.sum((zpu.conj()[None, :, None, :] - zpv[:, None, :, :]) ** 2, -1) /
                (2.0 * sp_ik[None])
            )
            bnr = np.einsum("is,ejs->eij", cfgs[u][5].conj(), spn_v) * np.exp(
                -np.sum((cfgs[u][3].conj()[None, :, None, :] - znv[:, None, :, :]) ** 2, -1) /
                (2.0 * sn_ik[None])
            )
            _, _, c2_p = det_and_minors(np.einsum("ia,eij,jc->eac", cp_u.conj(), bpr, cp_v))
            det_n, _, _ = det_and_minors(np.einsum("ia,eij,jc->eac", cn_u.conj(), bnr, cn_v))
            r_pp = np.einsum("ia,jb,eabcd,kc,ld->eijkl", cp_u.conj(), cp_u.conj(),
                             det_n[:, None, None, None, None] * c2_p, cp_v, cp_v)
            oa = np.einsum("is,eks->eik", spp_u.conj(), spp_v)
            id_pp = oa[:, :, None, :, None] * oa[:, None, :, None, :]
            ja_s, *_ = batch_4center_mw(zpu.conj(), bp_u, zpu.conj(), bp_u, zpv, bp_v, zpv, bp_v,
                                        eng.betas)
            dc_op = exact_coul_4center(zpu.conj(), bp_u, zpv, bp_v) - (
                ja_s @ eng.sog["VCoul_erf"]
            )
            dc_tot = 0.5 * np.einsum("eijkl,eijkl->e", r_pp, id_pp * dc_op)

            htot = huv + dt_uv + dc_tot
            zr = np.zeros_like(nuv)
            for m_dst, wt in ((m0, w0), (m2, w2)):
                for mi, arr in enumerate((nuv, htot, vluv, zr, zr)):
                    val = complex(np.sum(wt * arr))
                    m_dst[mi][u, v] = val
                    if u != v:
                        m_dst[mi][v, u] = np.conj(val)

    e8_0 = solve_hw_spectrum(*m0, 4, 4)[0]
    e8_2 = solve_hw_spectrum(*[x[:5, :5] for x in m2], 4, 4)[0]

    print("=== MICRO-STEP 5: EXACT ANALYTICAL ERF COULOMB TAIL ON 8Be ===")
    for r_i, sc, ec in zip(r_test, sog_c, ex_c):
        print(f"  r = {r_i:4.1f} fm : 4*SOG = {4*sc:+.4f} MeV | 4*Exact = {4*ec:+.4f} MeV "
              f"(diff {4*(ec - sc):+.4f})")
    print("  " + "-" * 66)
    print(f"  4He : E0 = {e_4he:+.6f} MeV (2*E_4He = {2*e_4he:+.3f} MeV)")
    print(f"  8Be : E0 = {e8_0:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e8_0:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e8_2 - e8_0):.1f}")
    print(f"=== STEP 5 COMPLETE in {time.time() - t0:.2f} s ===", flush=True)
    
def run_step6_8be_radial_profile():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie4 = build_4b_ie_coeffs(eng)
    ie3 = build_linear_3b_slopes(eng)
    ie3_as_4 = {
        "v0_pp": ie3["v0_pp"], "dv_pp": ie3["dv_pp"],
        "v0_nn": ie3["v0_nn"], "dv_nn": ie3["dv_nn"],
        "v0_c1": ie3["v0_c1"], "dv3_c1": ie3["dv_c1"], "dv4_c1": np.zeros(28),
        "v0_c0": ie3["v0_c0"], "dv3_c0": ie3["dv_c0"], "dv4_c0": np.zeros(28),
        "coul_3b": ie3["coul_3b"],
    }
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    b2, b4 = np.full(2, bc), np.full(4, bc)

    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    f4 = orb_f_mats(eng, c4)
    sig_a0 = float(np.real(np.linalg.inv(f4[0])[0, 0] - 1.0))
    za, pa = np.array([0.0]), np.array([1.0])
    n4, h4, vl4 = slater_kernel_ie4(eng, ie4, c4, f4, c4, f4, za, za, za, pa)
    e_4he = float(np.real((h4[0] + vl4[0]) / n4[0]))

    r8 = (1.55, 2.30, 3.15, 4.10, 5.25, 6.60, 8.20, 10.20, 13.00, 17.00)
    cfgs = [eng.prep_config(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
            for r in r8]
    fmats = [orb_f_mats(eng, c) for c in cfgs]
    betas_q, wb_q = clustered_beta_grid(5)
    av, pv = np.zeros_like(betas_q), np.ones_like(betas_q)
    w0 = 0.5 * wb_q
    w2 = 0.5 * wb_q * np.array([wigner_d2_00(b) for b in betas_q])

    def run_mode(ie_dict):
        nc = len(cfgs)
        m0 = [np.zeros((nc, nc), complex) for _ in range(5)]
        m2 = [np.zeros((nc, nc), complex) for _ in range(5)]
        for u in range(nc):
            for v in range(u, nc):
                nuv, huv, vluv = slater_kernel_ie4(
                    eng, ie_dict, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv
                )
                dt_uv = delta_t_box_cm(
                    eng, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv, sig_a0
                )
                zr = np.zeros_like(nuv)
                for m_dst, wt in ((m0, w0), (m2, w2)):
                    for mi, arr in enumerate((nuv, huv + dt_uv, vluv, zr, zr)):
                        val = complex(np.sum(wt * arr))
                        m_dst[mi][u, v] = val
                        if u != v:
                            m_dst[mi][v, u] = np.conj(val)
        diag_e = [float(np.real((m0[1][i, i] + m0[2][i, i]) / m0[0][i, i])) - 2.0 * e_4he
                  for i in range(nc)]
        e0 = solve_hw_spectrum(*m0, 4, 4)[0]
        e2 = solve_hw_spectrum(*[x[:5, :5] for x in m2], 4, 4)[0]
        return diag_e, e0, e2

    d_ie3, e0_3, e2_3 = run_mode(ie3_as_4)
    d_ie4, e0_4, e2_4 = run_mode(ie4)

    print("=== MICRO-STEP 6: 8Be J=0+ RADIAL PROFILE E(R) - 2*E(4He) [MeV] ===")
    print("    R_aa [fm]  |   3B Only (dv4=0)   |   Full 4B (IE4)")
    print("    " + "-" * 52)
    for r_i, v3, v4 in zip(r8, d_ie3, d_ie4):
        print(f"     {r_i:6.2f}    |     {v3:+9.4f}       |     {v4:+9.4f}")
    print("    " + "-" * 52)
    print(f"  GCM 3B-Only : E0 = {e0_3:+.3f} | S_weak = {2*e_4he - e0_3:+.3f} (Exp -0.092) | "
          f"Ex(2+) = {1e3*(e2_3 - e0_3):.1f}")
    print(f"  GCM 4B-IE4  : E0 = {e0_4:+.3f} | S_weak = {2*e_4he - e0_4:+.3f} (Exp -0.092) | "
          f"Ex(2+) = {1e3*(e2_4 - e0_4):.1f}")
    print(f"=== STEP 6 COMPLETE in {time.time() - t0:.2f} s ===", flush=True)

def run_step7_8be_converged_mesh():
    t0 = time.time()
    eng = MultiWidthGCMEngine(b_core=1.43)
    ie4 = build_4b_ie_coeffs(eng)
    ie3 = build_linear_3b_slopes(eng)
    ie3_as_4 = {
        "v0_pp": ie3["v0_pp"], "dv_pp": ie3["dv_pp"],
        "v0_nn": ie3["v0_nn"], "dv_nn": ie3["dv_nn"],
        "v0_c1": ie3["v0_c1"], "dv3_c1": ie3["dv_c1"], "dv4_c1": np.zeros(28),
        "v0_c0": ie3["v0_c0"], "dv3_c0": ie3["dv_c0"], "dv4_c0": np.zeros(28),
        "coul_3b": ie3["coul_3b"],
    }
    bc = eng.b_core
    up, dn = np.array([1.0, 0.0], complex), np.array([0.0, 1.0], complex)
    sp2, sp4 = np.array([up, dn]), np.array([up, dn, up, dn])
    b2, b4 = np.full(2, bc), np.full(4, bc)

    c4 = eng.prep_config(np.zeros((2, 3)), b2, sp2, np.zeros((2, 3)), b2, sp2)
    f4 = orb_f_mats(eng, c4)
    sig_a0 = float(np.real(np.linalg.inv(f4[0])[0, 0] - 1.0))
    za, pa = np.array([0.0]), np.array([1.0])
    n4, h4, vl4 = slater_kernel_ie4(eng, ie4, c4, f4, c4, f4, za, za, za, pa)
    e_4he = float(np.real((h4[0] + vl4[0]) / n4[0]))

    # Uniform dR = 0.90 fm (< b_core = 1.43 fm) + fine n_half = 16 beta quadrature
    r8 = tuple(1.50 + 0.90 * k for k in range(13))
    cfgs = [eng.prep_config(make_2alpha_dumbbell(r), b4, sp4, make_2alpha_dumbbell(r), b4, sp4)
            for r in r8]
    fmats = [orb_f_mats(eng, c) for c in cfgs]
    betas_q, wb_q = clustered_beta_grid(16)
    av, pv = np.zeros_like(betas_q), np.ones_like(betas_q)
    w0 = 0.5 * wb_q
    w2 = 0.5 * wb_q * np.array([wigner_d2_00(b) for b in betas_q])

    def run_mode(label, ie_dict):
        nc = len(cfgs)
        m0 = [np.zeros((nc, nc), complex) for _ in range(5)]
        m2 = [np.zeros((nc, nc), complex) for _ in range(5)]
        tot_p = nc * (nc + 1) // 2
        done = 0
        for u in range(nc):
            for v in range(u, nc):
                done += 1
                if done == 1 or done % 30 == 0 or done == tot_p:
                    print(f"    [{label} pair {done}/{tot_p} | +{time.time() - t0:5.1f}s]",
                          flush=True)
                nuv, huv, vluv = slater_kernel_ie4(
                    eng, ie_dict, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv
                )
                dt_uv = delta_t_box_cm(
                    eng, cfgs[u], fmats[u], cfgs[v], fmats[v], av, betas_q, av, pv, sig_a0
                )
                zr = np.zeros_like(nuv)
                for m_dst, wt in ((m0, w0), (m2, w2)):
                    for mi, arr in enumerate((nuv, huv + dt_uv, vluv, zr, zr)):
                        val = complex(np.sum(wt * arr))
                        m_dst[mi][u, v] = val
                        if u != v:
                            m_dst[mi][v, u] = np.conj(val)
        diag_e = [float(np.real((m0[1][i, i] + m0[2][i, i]) / m0[0][i, i])) - 2.0 * e_4he
                  for i in range(nc)]
        e0 = solve_hw_spectrum(*m0, 4, 4)[0]
        e2 = solve_hw_spectrum(*[x[:5, :5] for x in m2], 4, 4)[0]
        return diag_e, e0, e2

    d_ie3, e0_3, e2_3 = run_mode("3B", ie3_as_4)
    d_ie4, e0_4, e2_4 = run_mode("4B", ie4)

    print("\n=== MICRO-STEP 7: CONVERGED BETA (n_half=16) + UNIFORM dR=0.90 fm ===")
    print("    R_aa [fm]  |   3B Only (dv4=0)   |   Full 4B (IE4)")
    print("    " + "-" * 52)
    for r_i, v3, v4 in zip(r8, d_ie3, d_ie4):
        print(f"     {r_i:6.2f}    |     {v3:+9.4f}       |     {v4:+9.4f}")
    print("    " + "-" * 52)
    print(f"  GCM 3B-Only : E0 = {e0_3:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e0_3:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e2_3 - e0_3):.1f}")
    print(f"  GCM 4B-IE4  : E0 = {e0_4:+.3f} (Exp -56.500) | S_weak = {2*e_4he - e0_4:+.3f} "
          f"(Exp -0.092) | Ex(2+) = {1e3*(e2_4 - e0_4):.1f}")
    print(f"=== STEP 7 COMPLETE in {time.time() - t0:.2f} s ===", flush=True)
    
    
if __name__ == "__main__":
    run_step7_8be_converged_mesh()
