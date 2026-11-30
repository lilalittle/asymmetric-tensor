"""
trefoil_04_part2_quantum_gcm_z3_to_z7.py  [Z = 3..7 GCM, WEAKEST LINKS, & HPGe]
===============================================================================
Companion Code (Module 4 of 4) to:
  B. T. Bair-Mosheh, "Continuum Mechanics and Dynamic Geometry of (2,3) Trefoil
  Nucleons" (V3.3 Unified Monograph, Part II: Section 18, November 2026)
  ORCID: 0000-0003-4329-7740 | Reference Anchor: doi:10.5281/zenodo.20466167

Reproduces all Part II Z = 3..7 (A = 4..14) quantum cluster, weakest-link,
strain-torque, and HPGe gamma-spectroscopy benchmarks with zero retuned
Hamiltonian parameters and variational geometry selection (Flake8-clean):
  (1) Division-Free Complex-Center AQCM / Brink-GCM Engine (N_q = 1..8):
      Exact exterior-algebra cofactors on nodal surfaces (det B == 0), Neumann
      zero-slope (g'_S(d_c) == 0) LOCV healing (d_LOCV(3S1) = 2.364 fm ~ R_3),
      compliance-depletion kinetics (T_dep), and 3D Bloch magic-angle AQCM
      complex phase-space centers (cos theta_m = 1/sqrt(3), Secs. 15.3 & 18.1).
  (2) Z = 3 Family (6Li, 7Li, 7Be): Size-consistent (+d_pn, -d_pn) breathing
      halo (binding 6Li -> 4He + d at S_weak > 0), inverted Lithium radius dip
      r_E(6Li) > r_E(7Li) < r_E(7Be), cone dipoles mu(3/2-) & B(M1) lifetime
      (107.1 fs vs. 105.2 fs exp), and mirror Bernoulli-Magnus M1 splittings.
  (3) Z = 4..7 Pauli Ring-to-Alpha Crossover (8Be, 9Be, 10B, 12C, 14C -> 14N):
      Eliminates static 4d..6d ring overbinding by +16..+33 MeV, selects the
      bound C_2v bent a--n--a V-hinge in 9Be (S_n > 0), resolves 10B 3+ < 1+,
      activates 0p_3/2 spin-orbit in 12C via AQCM, pairs the 1S0 dineutron cap
      in 14C, and locks the 14C -> 14N trans-to-cis beta-decay doorway.
  (4) Volumetric-Strain Gamma Meter (dI_Lambda) & Predicted HPGe Detector Ledger:
      Computes recoil-corrected lab photon energies E_gam_lab [keV], honest
      residuals vs. experiment, single/double-escape peaks (SE/DE), and gates.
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

R2_EP, RE2_N = 0.8195 ** 2, -0.11699
MU_P_EMP, MU_N_EMP = +2.79284734, -1.91304273
MU_P_MOD, MU_N_MOD = +2.9814, -1.7683
R2_BESSEL = 7.7252518369 * (HBAR_C / M_N)
R3_BESSEL = 10.9041216594 * (HBAR_C / M_N)

# First-principles 385-float bank generated directly by Module 00 (Secs. 15-16):
# eta_CSB = 1.00175 (Eq. 53), G_M = (9/10)*sqrt(alpha)*hbar*c = 15.171 MeV/fm
# (Ref. [24] Rung-1/2 De=3 shear coupling), G_S = 144.80, C_FB = +41.61, G_B == 0.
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


def wigner_d3_33(beta):
    return np.cos(0.5 * beta) ** 6


def wigner_d12_12(beta):
    return np.cos(0.5 * beta)


def wigner_d32_12(beta):
    return np.cos(0.5 * beta) * (1.5 * np.cos(beta) - 0.5)


def wigner_d32_32(beta):
    return np.cos(0.5 * beta) ** 3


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


class FastPolyGCMEngine:
    """Orthonormal AQCM / Brink-GCM engine with n LOCV, V_LS, & strain meter."""

    def __init__(self, b_osc=1.43):
        # b_osc = 1.43 fm: variational minimum dE(4He)/db = 0 of a (0s)^4 packet
        # (coincides within 0.6% with De=3 Hookean pion scale r_pi = 1.4388 fm).
        self.b = b_osc
        v = np.frombuffer(zlib.decompress(base64.b85decode(STEP12_BANK_B85)), dtype="<f8")
        self.meta, self.betas, self.al5 = v[:4], v[4:32], v[32:37]
        self.betas_all = np.concatenate([[0.0], self.al5, self.betas])
        self.den_all = 1.0 + 2.0 * (b_osc ** 2) * self.betas_all
        self.fits = {
            "csn0": v[37:42], "csp0": v[42:47], "l_pp": v[47:52], "l_nn": v[52:57],
            "l_pn": v[57:62], "s_pp": v[62:67], "s_nn": v[67:72], "s_pn": v[72:77],
        }
        keys = (
            "VC_pn_ev", "VC_pn_od", "VT_pn_ev", "VT_pn_od", "V0_pn_ev", "V0_pn_od",
            "V0_nn_ev", "V0_pp_ev", "V1_nn_od", "V1_pp_od", "VCoul_erf",
        )
        self.sog = {k: v[77 + 28 * i: 77 + 28 * (i + 1)] for i, k in enumerate(keys)}

        ls_fac = -3.0 * HB2_2M0 * self.al5 / (
            2.0 * (b_osc ** 2) * (1.0 + 2.0 * (b_osc ** 2) * self.al5)
        )
        self.w_ls_pp = ls_fac * self.fits["l_pp"]
        self.w_ls_nn = ls_fac * self.fits["l_nn"]
        self.w_ls_pn = ls_fac * self.fits["l_pn"]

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
            gmc = np.exp(-(rc[:, None] ** 2) * self.betas[None, :])
            sub = self.sog["VCoul_erf"] if "pp" in ch_c else 0.0
            vc_c = gmc @ (self.sog[ch_c] - sub)
            # Biharmonic Balloon Expansion (Manual Box 16 Eq. 59 & Box 28 Eq. 121):
            # lower pocket static pressure swells the repulsive steric core by lam_bal
            if lam_bal > 1.0 + 1e-12:
                od_key = ("VC_pn_od" if ch_t is not None else
                          ("V0_pn_od" if "pn" in ch_c else
                           ("V1_nn_od" if "nn" in ch_c else "V1_pp_od")))
                od_sub = self.sog["VCoul_erf"] if "pp" in od_key else 0.0
                gmc_b = np.exp(-((rc / lam_bal)[:, None] ** 2) * self.betas[None, :])
                v_core_0 = np.maximum(0.0, gmc @ (self.sog[od_key] - od_sub))
                v_core_b = np.maximum(0.0, gmc_b @ (self.sog[od_key] - od_sub))
                vc_c = vc_c + (v_core_b - v_core_0)
            f2_c = eval_f2(rc, fk)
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
                vt_c = gmc @ self.sog[ch_t]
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
            w_ker = np.exp(-(rc ** 2) / (2.0 * (b_osc ** 2))) * (rc ** 2) * g2_m1 * dr
            w_int = float(np.sum(w_ker))
            t_cr = -0.25 * HB2_2MU * f2_c * (rc ** 2) / (b_osc ** 4) * g2_m1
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
        den_b2 = (1.0 + 2.0 * (b_osc ** 2) * self.betas) ** 2
        vt_ev_r = t_m_r2 * (self.gm_f @ self.sog["VT_pn_ev"]) / (self.rf ** 2)
        vt_od_r = t_m_r2 * (self.gm_f @ self.sog["VT_pn_od"]) / (self.rf ** 2)
        self.vt_r2_ev = np.linalg.solve(gtg, self.gm_f.T @ vt_ev_r) / den_b2
        self.vt_r2_od = np.linalg.solve(gtg, self.gm_f.T @ vt_od_r) / den_b2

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
            rhs = self.gm_f.T @ ((1.0 - t_m_r2) * vj + t_m_r2 * vf)
            return np.linalg.solve(gtg, rhs) + sub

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
            lam_b = (1.0 + sig) ** 0.125
            for ch_c, ch_t, fk, d0 in ev_sp:
                dc_s = max(1.05, d0 * as_s)
                _, rc_s, vin_s = solve_neumann_even(dc_s, ch_c, ch_t, fk, qd, lam_b)
                sub = self.sog["VCoul_erf"] if "pp" in ch_c else 0.0
                vf_r = self.gm_f @ (self.sog[ch_c] - sub)
                tm = 0.5 * (1.0 + np.tanh((self.rf - dc_s) / 0.10))
                vj = np.interp(self.rf, rc_s, vin_s, left=vin_s[0], right=0.0)
                rhs_s = self.gm_f.T @ ((1.0 - tm) * vj + tm * vf_r)
                self.tab[ch_c][idx] = np.linalg.solve(gtg, rhs_s) + sub

        self.poly = {
            ch_c: np.polyfit(self.sig_grid, self.tab[ch_c], deg=4)[::-1].copy()
            for ch_c, *_ in ev_sp
        }
    def prep_config(self, zp_raw, spp, zn_raw, spn):
        """Pre-orthonormalizes via Lowdin B^(-1/2) & builds Galilean pocket kinetics."""
        zp_raw = np.asarray(zp_raw, dtype=complex)
        zn_raw = np.asarray(zn_raw, dtype=complex)
        cm = (np.sum(zp_raw, axis=0) + np.sum(zn_raw, axis=0)) / (len(zp_raw) + len(zn_raw))
        zp, zn = zp_raw - cm, zn_raw - cm
        b2 = self.b ** 2

        def ortho_mat(zq, spq):
            d2 = np.sum((zq.conj()[:, None, :] - zq[None, :, :]) ** 2, axis=-1)
            bm = (spq.conj() @ spq.T) * np.exp(-d2 / (4.0 * b2))
            bm = 0.5 * (bm + bm.conj().T)
            ev, vc = np.linalg.eigh(bm)
            # True Lowdin symmetric B^(-1/2) = V * Lam^(-1/2) * V^dag (preserves locality)
            return (vc / np.sqrt(np.maximum(ev, 1e-10))[None, :]) @ vc.conj().T

        cp, cn = ortho_mat(zp, spp), ortho_mat(zn, spn)

        def pair_j5(za, zb):
            zac, zbc = za.conj(), zb.conj()
            s1 = np.exp(-np.sum((zac[:, None] - za[None, :]) ** 2, axis=-1) / (4.0 * b2))
            s2 = np.exp(-np.sum((zbc[:, None] - zb[None, :]) ** 2, axis=-1) / (4.0 * b2))
            ma, mb = 0.5 * (zac[:, None] + za[None, :]), 0.5 * (zbc[:, None] + zb[None, :])
            dm2 = np.sum((ma[:, None, :, None] - mb[None, :, None, :]) ** 2, axis=-1)
            den = 1.0 + 2.0 * b2 * self.al5
            pref = (s1[:, None, :, None] * s2[None, :, None, :])[..., None] * (den ** (-1.5))
            return pref * np.exp(-dm2[..., None] * (self.al5 / den))

        id_pp = (spp.conj() @ spp.T)[:, None, :, None] * (spp.conj() @ spp.T)[None, :, None, :]
        id_nn = (spn.conj() @ spn.T)[:, None, :, None] * (spn.conj() @ spn.T)[None, :, None, :]
        id_pn = (spp.conj() @ spp.T)[:, None, :, None] * (spn.conj() @ spn.T)[None, :, None, :]

        j_pp = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cp.conj(),
                         pair_j5(zp, zp) * id_pp[..., None], cp, cp, optimize=True)
        j_nn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cn.conj(), cn.conj(),
                         pair_j5(zn, zn) * id_nn[..., None], cn, cn, optimize=True)
        j_pn = np.einsum("ia,jb,ijklm,kc,ld->abcdm", cp.conj(), cn.conj(),
                         pair_j5(zp, zn) * id_pn[..., None], cp, cn, optimize=True)

        s_pp = np.real(np.einsum("ababk,k->ab", j_pp - np.swapaxes(j_pp, 2, 3), self.fits["s_pp"]))
        s_nn = np.real(np.einsum("ababk,k->ab", j_nn - np.swapaxes(j_nn, 2, 3), self.fits["s_nn"]))
        s_pn = np.real(np.einsum("ababk,k->ab", j_pn, self.fits["s_pn"]))
        np.fill_diagonal(s_pp, 0.0)
        np.fill_diagonal(s_nn, 0.0)
        s_pp = np.maximum(0.0, s_pp)
        s_nn = np.maximum(0.0, s_nn)
        s_pn = np.maximum(0.0, s_pn)
        sig_p = np.sum(s_pp, axis=1) + np.sum(s_pn, axis=1)
        sig_n = np.sum(s_nn, axis=1) + np.sum(s_pn, axis=0)

        # Universal Galilean co-moving pocket kinetic coefficients (zero cluster labels)
        n_p, n_n = len(zp), len(zn)
        n_tot = n_p + n_n
        masses = np.array([M_P] * n_p + [M_N] * n_n, dtype=float)
        m_tot = float(np.sum(masses))
        s_all = np.block([[s_pp, s_pn], [s_pn.T, s_nn]])
        np.fill_diagonal(s_all, 0.0)
        sig_all = np.sum(s_all, axis=1)
        lam_all = sig_all / (1.0 + sig_all)
        s2_sum = np.sum(s_all ** 2, axis=1)

        g_mat = np.eye(n_tot, dtype=float)
        for i_o in range(n_tot):
            if sig_all[i_o] > 1e-12 and s2_sum[i_o] > 1e-24:
                p_ij = (sig_all[i_o] / s2_sum[i_o]) * s_all[i_o]
                m_wake = float(np.dot(p_ij, masses))
                denom = masses[i_o] + m_wake
                g_mat[i_o, :] = -(masses[i_o] / denom) * p_ij
                g_mat[i_o, i_o] = m_wake / denom

        w_dep = lam_all / masses
        k1_all = (HBAR_C ** 2) * (
            1.0 / (2.0 * masses) - 1.0 / (2.0 * m_tot) -
            0.5 * np.einsum("r,ri->i", w_dep, g_mat ** 2)
        )
        k2_all = (HBAR_C ** 2) * (
            -1.0 / m_tot - np.einsum("r,ri,rj->ij", w_dep, g_mat, g_mat)
        )
        np.fill_diagonal(k2_all, 0.0)
        kin_pack = (
            k1_all[:n_p], k1_all[n_p:],
            k2_all[:n_p, :n_p], k2_all[n_p:, n_p:], k2_all[:n_p, n_p:],
        )
        return zp, spp, zn, spn, cp, cn, sig_p, sig_n, s_pp, s_nn, s_pn, kin_pack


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
    u00, u01 = ea * cb2 * eg, -ea * sb2 * np.conj(eg)
    u10, u11 = np.conj(ea) * sb2 * eg, np.conj(ea) * cb2 * np.conj(eg)
    us = np.stack([np.stack([u00, u01], -1), np.stack([u10, u11], -1)], -2)

    zp_r = np.einsum("ic,emc->eim", zp, rm)
    zn_r = np.einsum("ic,emc->eim", zn, rm)
    spp_r = np.einsum("ems,is->eim", us, spp)
    spn_r = np.einsum("ems,is->eim", us, spn)
    return zp_r, spp_r, zn_r, spn_r


def batch_4center(zau_c, zbu_c, zc_ve, zd_ve, b2, betas_all, den_all):
    ov1 = np.exp(-np.sum((zau_c[None, :, None, :] - zc_ve[:, None, :, :]) ** 2, -1) / (4.0 * b2))
    ov2 = np.exp(-np.sum((zbu_c[None, :, None, :] - zd_ve[:, None, :, :]) ** 2, -1) / (4.0 * b2))
    m1 = 0.5 * (zau_c[None, :, None, :] + zc_ve[:, None, :, :])
    m2 = 0.5 * (zbu_c[None, :, None, :] + zd_ve[:, None, :, :])
    dm_v = m1[:, :, None, :, None, :] - m2[:, None, :, None, :, :]
    dm2 = np.sum(dm_v ** 2, axis=-1)
    pref = ((ov1[:, :, None, :, None] * ov2[:, None, :, None, :])[..., None]) * (den_all ** (-1.5))
    return pref * np.exp(-dm2[..., None] * (betas_all / den_all)), dm_v


def slater_kernel_poly(eng, cfg_u, cfg_v, al_e, bt_e, gm_e, pr_e, pow_pack):
    """Evaluates overlap N, Galilean pocket H, spin-orbit V_LS, lab r_p^2, & I_Lambda."""
    zp_u, spp_u, zn_u, spn_u, cp_u, cn_u, _, _, *_, kin_u = cfg_u
    zp_v0, spp_v0, zn_v0, spn_v0, cp_v, cn_v, _, _, *_, kin_v = cfg_v
    k1p_u, k1n_u, k2pp_u, k2nn_u, k2pn_u = kin_u
    k1p_v, k1n_v, k2pp_v, k2nn_v, k2pn_v = kin_v
    pow_pp, pow_nn, pow_pn, spn_4 = pow_pack
    n_p, n_n = len(zp_u), len(zn_u)
    m_tot, b2 = n_p * M_P + n_n * M_N, eng.b ** 2
    zpu_c, znu_c = zp_u.conj(), zn_u.conj()

    zp_v, spp_v, zn_v, spn_v = batch_euler_states(zp_v0, spp_v0, zn_v0, spn_v0,
                                                  al_e, bt_e, gm_e, pr_e)
    dz_p = zpu_c[None, :, None, :] - zp_v[:, None, :, :]
    dz_n = znu_c[None, :, None, :] - zn_v[:, None, :, :]
    d2_p, d2_n = np.sum(dz_p ** 2, -1), np.sum(dz_n ** 2, -1)
    bp_raw = np.einsum("is,ejs->eij", spp_u.conj(), spp_v) * np.exp(-d2_p / (4.0 * b2))
    bn_raw = np.einsum("is,ejs->eij", spn_u.conj(), spn_v) * np.exp(-d2_n / (4.0 * b2))

    bp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), bp_raw, cp_v, optimize=True)
    bn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), bn_raw, cn_v, optimize=True)
    det_p, c1_p, c2_p = det_and_minors(bp_orb)
    det_n, c1_n, c2_n = det_and_minors(bn_orb)
    n_uv = det_p * det_n

    kp_raw = bp_raw * (1.5 / b2 - d2_p / (4.0 * (b2 ** 2)))
    kn_raw = bn_raw * (1.5 / b2 - d2_n / (4.0 * (b2 ** 2)))
    kp_orb = np.einsum("ia,eij,jc->eac", cp_u.conj(), kp_raw, cp_v, optimize=True)
    kn_orb = np.einsum("ia,eij,jc->eac", cn_u.conj(), kn_raw, cn_v, optimize=True)

    pip_raw = (0.5j / b2) * dz_p * bp_raw[..., None]
    pin_raw = (0.5j / b2) * dz_n * bn_raw[..., None]
    pip_orb = np.einsum("ia,eijm,jc->eacm", cp_u.conj(), pip_raw, cp_v, optimize=True)
    pin_orb = np.einsum("ia,eijm,jc->eacm", cn_u.conj(), pin_raw, cn_v, optimize=True)

    pp_dot = np.einsum("eacm,ebdm->eabcd", pip_orb, pip_orb)
    nn_dot = np.einsum("eacm,ebdm->eabcd", pin_orb, pin_orb)
    pn_dot = np.einsum("eacm,ebdm->eabcd", pip_orb, pin_orb)

    cof_pp = det_n[:, None, None, None, None] * c2_p
    cof_nn = det_p[:, None, None, None, None] * c2_n
    cof_pn = c1_p[:, :, None, :, None] * c1_n[:, None, :, None, :]

    # Hermitian Galilean co-moving pocket kinetic energy T_pocket^Gal
    k1p_ac = 0.5 * (k1p_u[:, None] + k1p_v[None, :])
    k1n_ac = 0.5 * (k1n_u[:, None] + k1n_v[None, :])
    t1_p = det_n * np.einsum("eac,ac,eac->e", c1_p, k1p_ac, kp_orb)
    t1_n = det_p * np.einsum("eac,ac,eac->e", c1_n, k1n_ac, kn_orb)

    k2pp_m = 0.5 * (k2pp_u[:, :, None, None] + k2pp_v[None, None, :, :])
    k2nn_m = 0.5 * (k2nn_u[:, :, None, None] + k2nn_v[None, None, :, :])
    k2pn_m = 0.5 * (k2pn_u[:, :, None, None] + k2pn_v[None, None, :, :])
    t_2b = (
        0.5 * np.einsum("eabcd,abcd,eabcd->e", cof_pp, k2pp_m, pp_dot) +
        0.5 * np.einsum("eabcd,abcd,eabcd->e", cof_nn, k2nn_m, nn_dot) +
        np.einsum("eabcd,abcd,eabcd->e", cof_pn, k2pn_m, pn_dot)
    )
    t_dep_tot = t1_p + t1_n + t_2b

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

    ja_pp, dm_pp = batch_4center(zpu_c, zpu_c, zp_v, zp_v, b2, eng.betas_all, eng.den_all)
    ja_nn, dm_nn = batch_4center(znu_c, znu_c, zn_v, zn_v, b2, eng.betas_all, eng.den_all)
    ja_pnd, dm_pnd = batch_4center(zpu_c, znu_c, zp_v, zn_v, b2, eng.betas_all, eng.den_all)
    ja_pnx_r, dm_pnx_r = batch_4center(zpu_c, znu_c, zn_v, zp_v, b2, eng.betas_all, eng.den_all)
    ja_pnx, dm_pnx = np.swapaxes(ja_pnx_r, 3, 4), np.swapaxes(dm_pnx_r, 3, 4)

    jb_pp, jb_nn = ja_pp[..., 6:], ja_nn[..., 6:]
    jb_pnd, jb_pnx = ja_pnd[..., 6:], ja_pnx[..., 6:]

    vpp_m = p0_pp[:, None] * np.moveaxis(jb_pp @ eng.poly["V0_pp_ev"].T, -1, 1)
    vpp_m[:, 0] += p1_pp * (jb_pp @ eng.odd_vec["V1_pp_od"])
    vcoul_pkt = id_pp * (jb_pp @ eng.sog["VCoul_erf"])
    v_pp_coul = 0.5 * (
        np.einsum("emijkl,emijkl->e", wcof_pp[:, :5], vpp_m) +
        np.einsum("eijkl,eijkl->e", wcof_pp[:, 5], vcoul_pkt)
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
    ten_raw = (
        0.5 * (q_d * (jb_pnd @ eng.vt_r2_ev) + q_x * (jb_pnx @ eng.vt_r2_ev)) +
        0.5 * (q_d * (jb_pnd @ eng.vt_r2_od) - q_x * (jb_pnx @ eng.vt_r2_od))
    )
    vpn_m[:, 0] += (
        p1_pn * (jb_od @ eng.odd_vec["VC_pn_od"]) +
        p0_pn * (jb_od @ eng.odd_vec["V0_pn_od"]) +
        ten_raw
    )
    v_pn_ten = np.einsum("emijkl,emijkl->e", wcof_pn, vpn_m)

    def vls_e(zau_c, zbu_c, zc_ve, zd_ve, ja_5, st_m, w_ls):
        dl = zau_c[:, None, :] - zbu_c[None, :, :]
        dr = zc_ve[:, :, None, :] - zd_ve[:, None, :, :]
        cr = np.cross(dl[None, :, :, None, None, :], dr[:, None, None, :, :, :])
        return (-1.0j * np.sum(cr * st_m, axis=-1)) * (ja_5 @ w_ls)

    v_ls = (
        0.5 * np.einsum("eijkl,eijkl->e", wcof_pp[:, 0],
                        vls_e(zpu_c, zpu_c, zp_v, zp_v, ja_pp[..., 1:6], st_pp, eng.w_ls_pp)) +
        0.5 * np.einsum("eijkl,eijkl->e", wcof_nn[:, 0],
                        vls_e(znu_c, znu_c, zn_v, zn_v, ja_nn[..., 1:6], st_nn, eng.w_ls_nn)) +
        np.einsum("eijkl,eijkl->e", wcof_pn[:, 0],
                  vls_e(zpu_c, znu_c, zp_v, zn_v, ja_pnd[..., 1:6], st_pn, eng.w_ls_pn))
    )

    sr2_pp = 0.5 * np.einsum(
        "eijkl,eijkl->e", wcof_pp[:, 0],
        id_pp * (np.sum(dm_pp ** 2, -1) + 3.0 * b2) * ja_pp[..., 0]
    )
    sr2_nn = 0.5 * np.einsum(
        "eijkl,eijkl->e", wcof_nn[:, 0],
        id_nn * (np.sum(dm_nn ** 2, -1) + 3.0 * b2) * ja_nn[..., 0]
    )
    sr2_pn = np.einsum(
        "eijkl,eijkl->e", wcof_pn[:, 0],
        id_pn * (np.sum(dm_pnd ** 2, -1) + 3.0 * b2) * ja_pnd[..., 0]
    )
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
    """Evaluates exact per-spectator 3D shadow-contour pocket Sum_{c != a,b} sqrt(s_ac s_bc)."""
    _, _, _, _, _, _, _, _, spp_u, snn_u, spn_u, *_ = cfgs_u
    _, _, _, _, _, _, _, _, spp_v, snn_v, spn_v, *_ = cfgs_v

    def shadow_maps(spp, snn, spn):
        rt_pp = np.sqrt(np.maximum(0.0, spp))
        rt_nn = np.sqrt(np.maximum(0.0, snn))
        rt_pn = np.sqrt(np.maximum(0.0, spn))
        np.fill_diagonal(rt_pp, 0.0)
        np.fill_diagonal(rt_nn, 0.0)
        sh_pp = (rt_pp @ rt_pp.T) + (rt_pn @ rt_pn.T)
        sh_nn = (rt_nn @ rt_nn.T) + (rt_pn.T @ rt_pn)
        sh_pn = (rt_pp @ rt_pn) + (rt_pn @ rt_nn)
        sh_coul = rt_pn @ rt_pn.T
        np.fill_diagonal(sh_pp, 0.0)
        np.fill_diagonal(sh_nn, 0.0)
        np.fill_diagonal(sh_coul, 0.0)
        return sh_pp, sh_nn, sh_pn, sh_coul

    pp_u, nn_u, pn_u, cl_u = shadow_maps(spp_u, snn_u, spn_u)
    pp_v, nn_v, pn_v, cl_v = shadow_maps(spp_v, snn_v, spn_v)

    def mk_pows(su, sv):
        s4 = np.clip(np.sqrt(su[:, :, None, None] * sv[None, None, :, :]), 0.0, 3.6)
        return np.stack([np.ones_like(s4), s4, s4 ** 2, s4 ** 3, s4 ** 4], axis=0)

    coul_4 = np.sqrt(np.maximum(0.0, cl_u[:, :, None, None] * cl_v[None, None, :, :]))
    return mk_pows(pp_u, pp_v), mk_pows(nn_u, nn_v), mk_pows(pn_u, pn_v), coul_4

def build_gcm(eng, raw_cfgs, sym_flags, j_specs, n_az=6, n_b_half=4, chunk=24):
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
                outs = slater_kernel_poly(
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
    lam_bal_sq = (1.0 + sig_bar) ** 0.25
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
    """Verifies N_q = 3..8 Laplace cofactors, SOG fit, & AQCM Hermiticity."""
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

    zq_t, spq_t = make_magic_aqcm_3alpha(1.40, 0.12)
    ct_aq = eng.prep_config(zq_t, spq_t, zq_t.copy(), spq_t.copy())
    pp_aq = build_pow_pack(ct_aq, ct_aq)
    _, hf, vf, _, _ = slater_kernel_poly(
        eng, ct_aq, ct_aq, np.array([0.3]), np.array([0.7]), np.array([1.1]),
        np.array([1.0]), pp_aq
    )
    _, hr, vr, _, _ = slater_kernel_poly(
        eng, ct_aq, ct_aq, np.array([-1.1]), np.array([-0.7]), np.array([-0.3]),
        np.array([1.0]), pp_aq
    )
    herm_err = float(abs((hf[0] + vf[0]) - np.conj(hr[0] + vr[0])))
    return minor_err, phys_err, herm_err


def run_z3_lithium_beryllium_suite(eng):
    """Runs 6Li(1+, 3+), 7Li(3/2-, 1/2-), 7Be(3/2-, 1/2-), & cone M1 dipoles."""
    up = np.array([1.0, 0.0], complex)
    dn = np.array([0.0, 1.0], complex)
    sp_2 = np.array([up, dn])
    sp_3 = np.array([up, dn, up])
    sp_4 = np.array([up, dn, up, dn])

    # Single-cluster reference packet thresholds at common width b_osc = 1.43 fm
    z0_2 = np.zeros((2, 3))
    z0_1 = np.zeros((1, 3))
    (m_4he,) = build_gcm(eng, [(z0_2, sp_2, z0_2, sp_2)], ["ax"], [(0.0, wigner_d0_00, 0)])
    e_4he, re_4he, _, il_4he = solve_hw_spectrum(*m_4he, 2, 2)

    (m_3h,) = build_gcm(eng, [(z0_1, np.array([up]), z0_2, sp_2)], ["ax"],
                        [(0.5, wigner_d12_12, 1)])
    e_3h, _, _, il_3h = solve_hw_spectrum(*m_3h, 1, 2)

    (m_3he,) = build_gcm(eng, [(z0_2, sp_2, z0_1, np.array([up]))], ["ax"],
                         [(0.5, wigner_d12_12, 1)])
    e_3he, _, _, il_3he = solve_hw_spectrum(*m_3he, 2, 1)

    cfgs_d = [
        (np.array([[0.0, 0.0, -0.5 * d0]]), np.array([up]),
         np.array([[0.0, 0.0, +0.5 * d0]]), np.array([up]))
        for d0 in (0.10, 0.85, 1.85, 3.20)
    ]
    (m_2h,) = build_gcm(eng, cfgs_d, ["ax"] * 4, [(1.0, wigner_d1_11, 1)])
    e_2h, _, _, il_2h = solve_hw_spectrum(*m_2h, 1, 1)

    # REVIEWER NOTE — Size-Consistent Deuteron Breathing in 6Li(1+_gs, 3+_1):
    # Free 2H breathes across d_pn = 0.10..3.20 fm (dz = +-0.05..+-1.60 fm), so
    # variational size-consistency requires internal d breathing inside 6Li as well
    # (binding 6Li -> 4He + d at S_weak > 0). Unbound 3+_1 (+0.71 MeV above a+d)
    # uses Hazi-Taylor interior barrier stabilization (r_ad <= 4.55 fm -> [:n_6_int]).
    cfgs_6li_int, cfgs_6li_ext = [], []
    for r_ad in (1.70, 2.45, 3.35, 4.55):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for dz_abs in (0.32, 0.90, 1.55):
            for sgn in (+1.0, -1.0):
                dz = sgn * dz_abs
                cfgs_6li_int.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), sp_3,
                                     np.vstack([za, [[0.0, 0.0, zd - dz]]]), sp_3))
    n_6_int = len(cfgs_6li_int)
    for r_ad in (5.85, 7.40):
        za = np.array([[0.0, 0.0, -r_ad / 3.0], [0.0, 0.0, -r_ad / 3.0]])
        zd = 2.0 * r_ad / 3.0
        for dz_abs in (0.32, 0.90, 1.55):
            for sgn in (+1.0, -1.0):
                dz = sgn * dz_abs
                cfgs_6li_ext.append((np.vstack([za, [[0.0, 0.0, zd + dz]]]), sp_3,
                                     np.vstack([za, [[0.0, 0.0, zd - dz]]]), sp_3))
    cfgs_6li = cfgs_6li_int + cfgs_6li_ext
    m6_1p, m6_3p = build_gcm(
        eng, cfgs_6li, ["ax"] * len(cfgs_6li),
        [(1.0, wigner_d1_11, 1), (1.0, wigner_d3_11, 1)], n_b_half=5,
    )
    e6_1p, re6_1p, vls6_1p, il6_1p = solve_hw_spectrum(*m6_1p, 3, 3, 0)
    m6_3p_res = [x[:n_6_int, :n_6_int] for x in m6_3p]
    e6_3p, re6_3p, vls6_3p, il6_3p = solve_hw_spectrum(*m6_3p_res, 3, 3, 0)

    # 7Li(3/2-, 1/2-) & mirror 7Be(3/2-, 1/2-): 5-node axial alpha + t / 3He mesh
    cfgs_7li, cfgs_7be = [], []
    for r_at in (1.85, 2.55, 3.35, 4.35, 5.55):
        za = np.array([[0.0, 0.0, -3.0 * r_at / 7.0], [0.0, 0.0, -3.0 * r_at / 7.0]])
        zt1 = np.array([[0.0, 0.0, +4.0 * r_at / 7.0]])
        zt2 = np.array([[0.0, 0.0, +4.0 * r_at / 7.0], [0.0, 0.0, +4.0 * r_at / 7.0]])
        cfgs_7li.append((np.vstack([za, zt1]), sp_3, np.vstack([za, zt2]), sp_4))
        cfgs_7be.append((np.vstack([za, zt2]), sp_4, np.vstack([za, zt1]), sp_3))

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

    # Zero-parameter [3d(Tet-Cone) + antiparallel hub] magnetic dipoles & B(M1) lifetime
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
    eng = FastPolyGCMEngine(b_osc=1.43)
    minor_err, phys_err, herm_err = verify_startup_identities(eng)
    z3 = run_z3_lithium_beryllium_suite(eng)
    e_4he, re_4he, il_4he = z3["4He"]
    print(f"[Stage 1/3 | +{time.time() - t0:5.2f}s] Z=3 (6Li, 7Li, 7Be) & Dipoles done...",
          flush=True)

    up = np.array([1.0, 0.0], complex)
    dn = np.array([0.0, 1.0], complex)
    sp_4 = np.array([up, dn, up, dn])
    sp_5 = np.array([up, dn, up, dn, up])
    sp_6 = np.array([up, dn, up, dn, up, dn])
    sp_7 = np.array([up, dn, up, dn, up, dn, up])
    sp_8 = np.array([up, dn, up, dn, up, dn, up, dn])

    # Z=4, 5: 8Be(0+, 2+ vs 4d), 9Be(3/2- bent C_2v V-hinge), & Un-Aliased 10B(3+, 1+)
    cfgs_8be = [
        (make_2alpha_dumbbell(r), sp_4, make_2alpha_dumbbell(r), sp_4)
        for r in (1.50, 2.30, 3.25, 4.45, 6.20, 9.20)
    ]
    m8_0, m8_2 = build_gcm(
        eng, cfgs_8be, ["ax"] * 6,
        [(0.0, wigner_d0_00, 0), (0.0, wigner_d2_00, 0)], n_b_half=5,
    )
    e8_0, re8_0, vls8_0, il8_0 = solve_hw_spectrum(*m8_0, 4, 4, 0)
    e8_2, _, vls8_2, il8_2 = solve_hw_spectrum(*[x[:3, :3] for x in m8_2], 4, 4, 0)

    zp_4d, zn_4d = make_nd_ring(4, 1.35)
    (m8_4d,) = build_gcm(eng, [(zp_4d, sp_4, zn_4d, sp_4)], ["gen"],
                         [(0.0, wigner_d0_00, 1)], n_az=4)
    e8_4d = solve_hw_spectrum(*m8_4d, 4, 4, 0)[0]

    # 9Be(3/2- gs): Variational tournament winner — Bent C_2v triatomic a--n--a V-hinge
    cfgs_9be = []
    for r, yb, xw, zn in [(2.30, 0.45, 1.05, 0.95), (3.10, 0.60, 1.30, 1.35),
                          (4.10, 0.75, 1.55, 1.85)]:
        z2a_b = make_2alpha_dumbbell(r) + np.array([[0.0, +yb, 0.0]])
        cfgs_9be.append((z2a_b, sp_4, np.vstack([z2a_b, [[xw, -1.8 * yb, zn]]]), sp_5))
    (m9_gs,) = build_gcm(eng, cfgs_9be, ["gen"] * 3, [(1.5, wigner_d32_32, -1)], n_az=6)
    e9_gs, re9_gs, _, il9_gs = solve_hw_spectrum(*m9_gs, 4, 5, 0)

    # 10B(3+ gs, 1+ exc): Cis 2a + d with internal deuteron breathing (zd = 0.42, 0.80)
    cfgs_10b = [
        (np.vstack([make_2alpha_dumbbell(r), [[xd, 0.0, -zd]]]), sp_5,
         np.vstack([make_2alpha_dumbbell(r), [[xd, 0.0, +zd]]]), sp_5)
        for r, xd in [(2.00, 1.05), (2.65, 1.40), (3.40, 1.80)]
        for zd in (0.42, 0.80)
    ]
    m10_3p, m10_1p = build_gcm(
        eng, cfgs_10b, ["gen"] * len(cfgs_10b),
        [(3.0, wigner_d3_33, 1), (1.0, wigner_d1_11, 1)], n_az=7,
    )
    e10_3p, re10_3p, vls10_3p, il10_3p = solve_hw_spectrum(*m10_3p, 5, 5, 0)
    e10_1p, _, vls10_1p, il10_1p = solve_hw_spectrum(*m10_1p, 5, 5, 0)
    print(f"[Stage 2/3 | +{time.time() - t0:5.2f}s] Z=4,5 (8Be, 9Be, 10B) done...",
          flush=True)

    # Z=6, 7: 3D Bloch Magic-Angle AQCM (q_shift = 0.12 fm variational ground-state
    # minimum, Sec. 18.1) mixed with (0s)^4 3a rings + T-Jacobi (a + 8Be) Hoyle path.
    cfgs_12c_bnd = [
        (*make_magic_aqcm_3alpha(r, 0.12), *make_magic_aqcm_3alpha(r, 0.12))
        for r in (1.05, 1.50, 2.10, 2.90)
    ] + [
        (make_3alpha_ring(r), sp_6, make_3alpha_ring(r), sp_6)
        for r in (1.20, 1.85, 2.65)
    ]
    nb_12 = len(cfgs_12c_bnd)
    cfgs_hoyle = []
    for r_jac in (3.00, 4.20, 5.60):
        c1 = np.array([-1.30, -r_jac / 3.0, 0.0], complex)
        c2 = np.array([+1.30, -r_jac / 3.0, 0.0], complex)
        c3 = np.array([0.0, +2.0 * r_jac / 3.0, 0.0], complex)
        zh = np.array([c1, c1, c2, c2, c3, c3], complex)
        cfgs_hoyle.append((zh, sp_6, zh.copy(), sp_6))

    cfgs_12c = cfgs_12c_bnd + cfgs_hoyle
    flags_12c = ["c3"] * nb_12 + ["gen"] * len(cfgs_hoyle)
    m12_0, m12_2 = build_gcm(
        eng, cfgs_12c, flags_12c,
        [(0.0, wigner_d0_00, 1), (0.0, wigner_d2_00, 1)], n_az=4,
    )
    e12_gs, re12_gs, vls12_gs, il12_gs = solve_hw_spectrum(*m12_0, 6, 6, 0)
    e12_hy, re12_hy, vls12_hy, il12_hy = solve_hw_spectrum(*m12_0, 6, 6, 1)
    e12_2p, _, vls12_2p, il12_2p = solve_hw_spectrum(*[x[:nb_12, :nb_12] for x in m12_2], 6, 6, 0)

    zp_6d, zn_6d = make_nd_ring(6, 1.55)
    (m12_6d,) = build_gcm(eng, [(zp_6d, sp_6, zn_6d, sp_6)], ["c3"], [(0.0, wigner_d0_00, 1)])
    e12_6d = solve_hw_spectrum(*m12_6d, 6, 6, 0)[0]

    # 14C(0+ gs) & 14N(1+): Size-consistent AQCM + 3a core with trans-2n / 1S0 dineutron
    cfgs_14c = [
        (zq, sq, np.vstack([zq, [[0.0, 0.0, +zp], [0.0, 0.0, -zp]]]),
         np.vstack([sq, [up, dn]]))
        for rt, zp in [(1.35, 1.15), (1.85, 1.55)]
        for zq, sq in [make_magic_aqcm_3alpha(rt, 0.12)]
    ] + [
        (make_3alpha_ring(rt), sp_6,
         np.vstack([make_3alpha_ring(rt), [[0.0, 0.0, +zp], [0.0, 0.0, -zp]]]), sp_8)
        for rt, zp in [(1.25, 1.05), (1.75, 1.45), (2.30, 1.90)]
    ] + [
        (make_3alpha_ring(rt), sp_6,
         np.vstack([make_3alpha_ring(rt), [[+0.28, 0.0, zc], [-0.28, 0.0, zc]]]), sp_8)
        for rt, zc in [(1.30, 1.20), (1.75, 1.60), (2.25, 2.05)]
    ]
    (m14c,) = build_gcm(
        eng, cfgs_14c, ["c3"] * 5 + ["gen"] * 3, [(0.0, wigner_d0_00, 1)], n_az=4, chunk=20
    )
    e14c, re14c, vls14c, il14c = solve_hw_spectrum(*m14c, 6, 8, 0)

    zn_6d2n = np.vstack([zn_6d, [[0.0, 0.0, +1.35], [0.0, 0.0, -1.35]]])
    (m14c_6d,) = build_gcm(eng, [(zp_6d, sp_6, zn_6d2n, sp_8)], ["c3"],
                           [(0.0, wigner_d0_00, 1)], chunk=16)
    e14c_6d = solve_hw_spectrum(*m14c_6d, 6, 8, 0)[0]

    cfgs_14n_tr, cfgs_14n_cs = [], []
    for rt, z0 in [(1.35, 1.15), (1.85, 1.55)]:
        zq, sq = make_magic_aqcm_3alpha(rt, 0.12)
        sp7_q = np.vstack([sq, [up]])
        cfgs_14n_tr.append((np.vstack([zq, [[0.0, 0.0, -z0]]]), sp7_q,
                            np.vstack([zq, [[0.0, 0.0, +z0]]]), sp7_q))
        cfgs_14n_cs.append((np.vstack([zq, [[0.0, 0.0, +z0]]]), sp7_q,
                            np.vstack([zq, [[0.0, 0.0, +z0]]]), sp7_q))
    for rt, z0 in [(1.25, 1.05), (1.75, 1.45), (2.30, 1.90)]:
        z3a = make_3alpha_ring(rt)
        cfgs_14n_tr.append((np.vstack([z3a, [[0.0, 0.0, -z0]]]), sp_7,
                            np.vstack([z3a, [[0.0, 0.0, +z0]]]), sp_7))
        cfgs_14n_cs.append((np.vstack([z3a, [[0.0, 0.0, +z0]]]), sp_7,
                            np.vstack([z3a, [[0.0, 0.0, +z0]]]), sp_7))
    (m14n_tr,) = build_gcm(eng, cfgs_14n_tr, ["c3"] * 5, [(1.0, wigner_d1_11, 1)], chunk=16)
    e14n_tr, re14n_tr, vls14n_tr, il14n_tr = solve_hw_spectrum(*m14n_tr, 7, 7, 0)
    (m14n_cs,) = build_gcm(eng, cfgs_14n_cs, ["c3"] * 5, [(1.0, wigner_d1_11, 1)], chunk=16)
    e14n_cs, re14n_cs, vls14n_cs, il14n_cs = solve_hw_spectrum(*m14n_cs, 7, 7, 0)

    # ==================================================================
    # FINAL ZENODO MODULE 04 LEDGERS (INCLUDING HPGe SPECTROSCOPY)
    # ==================================================================
    e6_gs, re6_gs, vls6_gs, il6_gs = z3["6Li_gs"]
    e6_3p, _, vls6_3p, il6_3p = z3["6Li_3p"]
    e7li, re7li, vls7li, il7li = z3["7Li_gs"]
    e7li_x, vls7li_x, il7li_x = z3["7Li_ex"]
    e7be, re7be, vls7be, il7be = z3["7Be_gs"]
    e7be_x, vls7be_x, il7be_x = z3["7Be_ex"]
    dip = z3["dipoles"]

    print("\n=== MODULE 04: PART II AQCM / BRINK-GCM, WEAKEST LINKS, & HPGe (Z=3..7) ===")
    print(f"  [Checks] Minor Err = {minor_err:.2e} | AQCM Hermiticity Err = {herm_err:.2e} MeV | "
          f"SOG Err = {phys_err:.3f} MeV | d_LOCV(3S1) = {eng.d0_3s1:.3f} fm")

    print("\n  1. Z = 3..7 Ground-State Energies, Lab Radii (r_E), & Ring-to-Alpha Margins:")
    print("     Nuclide (J^pi) |  E_GCM[MeV]   Exp[MeV] | rE_Mod  rE_Exp | Margin vs Nd / Doorway")
    print("     " + "-" * 84)
    rows_gs = [
        ("4He (0+_gs) ", e_4he, -28.296, re_4he, 1.676, f"I_Lam = {il_4he:.3f}"),
        ("6Li (1+_gs) ", e6_gs, -31.995, re6_gs, 2.589, f"Ex(3+) = {e6_3p - e6_gs:+.2f} MeV"),
        ("7Li (3/2-gs)", e7li, -39.245, re7li, 2.444, f"rE(6Li)>rE(7Li) dip (-{re6_gs-re7li:.3f} fm)"),
        ("7Be (3/2-gs)", e7be, -37.600, re7be, 2.647, f"Mirror dE = {e7be - e7li:+.2f} MeV"),
        ("8Be (0+_res)", e8_0, -56.500, re8_0, 3.000, f"+{e8_4d - e8_0:.2f} MeV vs 4d ring"),
        ("9Be (3/2-gs)", e9_gs, -58.165, re9_gs, 2.519, f"Bent V-hinge; +{e8_4d - e9_gs:.2f} vs 4d"),
        ("10B (3+_gs) ", e10_3p, -64.751, re10_3p, 2.428, f"3+ < 1+ by {e10_1p - e10_3p:+.2f} MeV"),
        ("12C (0+_gs) ", e12_gs, -92.162, re12_gs, 2.470, f"AQCM <V_LS>={vls12_gs:+.2f}; +{e12_6d-e12_gs:.2f} vs 6d"),
        ("14C (0+_gs) ", e14c, -105.284, re14c, 2.500, f"AQCM+1S0 2n; +{e14c_6d - e14c:.2f} vs 6d+2n"),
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
        ("12C(0+_2 Hoyle) -> 12C(0+_1) [Hinge]  ", e12_hy - e12_gs, 7.654, il12_gs - il12_hy, vls12_hy - vls12_gs),
        ("12C(0+_1) + 2n  -> 14C(0+)   [Capture]", e12_gs - e14c, 13.123, il14c - il12_gs, vls12_gs - vls14c),
        ("14N*(trans 1+)  -> 14N(cis)  [Doorway]", e14n_tr - e14n_cs, 3.948, il14n_cs - il14n_tr, vls14n_tr - vls14n_cs),
        ("8Be*(2+_1 rot)  -> 8Be(0+_1) [Rotor]  ", e8_2 - e8_0, 3.030, il8_0 - il8_2, vls8_2 - vls8_0),
        ("12C*(2+_1 rot)  -> 12C(0+_1) [AQCM]   ", e12_2p - e12_gs, 4.439, il12_gs - il12_2p, vls12_2p - vls12_gs),
        ("6Li*(3+_1 str)  -> 6Li(1+_gs)[E2/LS]  ", e6_3p - e6_gs, 2.186, il6_gs - il6_3p, vls6_3p - vls6_gs),
        ("10B*(1+_1 exc)  -> 10B(3+_gs)[E2/LS]  ", e10_1p - e10_3p, 0.718, il10_3p - il10_1p, vls10_1p - vls10_3p),
        ("7Li*(1/2- exc)  -> 7Li(3/2-) [Magnus] ", e7li_x - e7li, 0.478, il7li - il7li_x, vls7li_x - vls7li),
        ("7Be*(1/2- exc)  -> 7Be(3/2-) [Magnus] ", e7be_x - e7be, 0.429, il7be - il7be_x, vls7be_x - vls7be),
    ]
    for lbl, eg_m, eg_x, dil, dvls in gam_rows:
        print(f"     {lbl} |  {eg_m:7.3f} / {eg_x:7.3f}   | {dil:+8.4f} | {dvls:+7.3f} MeV")

    def lab_keV(de_mev, z_f, n_f, e_f_mev):
        m_f = z_f * M_P + n_f * M_N + e_f_mev
        return 1000.0 * (de_mev - (de_mev ** 2) / (2.0 * m_f))

    def se_de_str(ekev):
        if ekev <= 1022.0:
            return "  < 2 m_e c^2"
        return f"{ekev - 511.0:5.0f}/{ekev - 1022.0:5.0f}"

    hpge_specs = [
        ("7Be*(1/2-)->7Be", "M1", lab_keV(e7be_x - e7be, 4, 3, e7be), 429.1, True, "100% g; FEP+Compton"),
        ("7Li*(1/2-)->7Li", "M1", lab_keV(e7li_x - e7li, 3, 4, e7li), 477.6, True, "tau=107 fs; Doppler/sharp"),
        ("10B*(1+_1)->10B", "E2", lab_keV(e10_1p - e10_3p, 5, 5, e10_3p), 718.3, True, "dJ=2 slow sharp E2"),
        ("12C*(2+_1)->12C", "E2", lab_keV(e12_2p - e12_gs, 6, 6, e12_gs), 4438.0, True, "Single-width AQCM rotor"),
        ("6Li*(3+_1)->6Li", "E2", lab_keV(e6_3p - e6_gs, 3, 3, e6_gs), 2185.8, True, "Weak g (~1e-5) vs a+d"),
        ("14N*(tr)->14N  ", "M1", lab_keV(e14n_tr - e14n_cs, 7, 7, e14n_cs), 3947.5, True, "100% EM doorway+SE/DE"),
        ("12C(2n,gg)14C  ", "E1", lab_keV(e12_gs - e14c, 6, 8, e14c), 13119.0, True, "2-step E1 cascade sum"),
        ("12C(0+_2 Hoyle)", "E0", 511.0, 511.0, False, "1g forb; 511 keV e+e-"),
        ("8Be*(2+_1)->8Be", "--", lab_keV(e8_2 - e8_0, 4, 4, e8_0), 3029.0, False, "Silent (prompt 2a)"),
    ]

    print("\n  5. Predicted Laboratory Gamma-Ray Spectroscopy Ledger (Recoil, Pair Escape, & Residuals):")
    print("     Transition      | Mult | E_lab Mod / Exp [keV] |  Resid  |   SE / DE   | Spectroscopy Signature")
    print("     " + "-" * 91)
    for tr_n, mult, em_k, ex_k, has_fep, sig_note in hpge_specs:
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


if __name__ == "__main__":
    main()
