import AsymmetricTensor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The redshift-coordinate optical-path integral (issue #26, partial)

`r_opt_closed_form R_h z = R_h * (z / 2 + (1 / 4) * log (2z + 1))` is stated in
`FutureTargets` as a closed form, and Theorem 180
(`optical_path_closed_form_antiderivative`) takes the two derivatives it needs
as hypotheses. This file proves, from Mathlib alone:

* `cle_optical_path_integral`: the closed form is a real `intervalIntegral`,
  `∫₀ᶻ (1 + t) / (2t + 1) dt = z / 2 + log (2z + 1) / 4` for `z ≥ 0`;
* `r_opt_closed_form_eq_integral`: so `r_opt_closed_form R_h z` is `R_h` times
  that integral;
* `r_opt_closed_form_bounds`: `R_h z / 2 ≤ r_opt(z) ≤ R_h z` for `R_h, z ≥ 0`;
* `optical_path_closed_form_antiderivative_discharged`: Theorem 180 with both
  `HasDerivAt` hypotheses proved rather than assumed.

Scope: this is the redshift-coordinate half only. It does not yet meet the
radial-coordinate acceptance criteria of #26 (`r_opt = ∫₀ʳ n(s) ds` with
`n ≥ 1` and `r_opt > r`), and it checks the mathematics of the Fermat
optical-path ansatz, not that the ansatz is a geodesic distance or that it fits
supernova data (#130).
-/

open AsymmetricTensor

namespace OpticalPathIntegral

/-- The redshift-coordinate integrand `(1 + t) / (2t + 1)`. -/
noncomputable def integrand (t : ℝ) : ℝ := (1 + t) / (2 * t + 1)

/-- Its antiderivative `t / 2 + log (2t + 1) / 4`. -/
noncomputable def antideriv (t : ℝ) : ℝ := t / 2 + Real.log (2 * t + 1) / 4

lemma two_mul_add_one_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 2 * t + 1 := by linarith

/-- `d/dt log (2t + 1) = 2 / (2t + 1)` wherever `2t + 1 > 0`. -/
lemma hasDerivAt_log_two_mul_add_one {t : ℝ} (ht : 0 < 2 * t + 1) :
    HasDerivAt (fun x => Real.log (2 * x + 1)) (2 / (2 * t + 1)) t := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  simpa using hlin.log ht.ne'

lemma hasDerivAt_antideriv {t : ℝ} (ht : 0 < 2 * t + 1) :
    HasDerivAt antideriv (integrand t) t := by
  have h : HasDerivAt (fun x => x / 2 + Real.log (2 * x + 1) / 4)
      (1 / 2 + 2 / (2 * t + 1) / 4) t :=
    ((hasDerivAt_id' t).div_const 2).add ((hasDerivAt_log_two_mul_add_one ht).div_const 4)
  unfold antideriv integrand
  convert h using 1
  have hne : 2 * t + 1 ≠ 0 := ht.ne'
  rw [div_div, div_add_div _ _ two_ne_zero (mul_ne_zero hne four_ne_zero),
    div_eq_div_iff hne (mul_ne_zero two_ne_zero (mul_ne_zero hne four_ne_zero))]
  ring

lemma continuousOn_integrand (z : ℝ) (hz : 0 ≤ z) :
    ContinuousOn integrand (Set.uIcc 0 z) := by
  rw [Set.uIcc_of_le hz]
  intro t ht
  have hpos := two_mul_add_one_pos ht.1
  exact ((continuous_const.add continuous_id).continuousAt.div
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    hpos.ne').continuousWithinAt

/-- The closed form of `r_opt(z) / R_h` is a genuine interval integral. -/
theorem cle_optical_path_integral (z : ℝ) (hz : 0 ≤ z) :
    ∫ t in (0 : ℝ)..z, (1 + t) / (2 * t + 1) = z / 2 + Real.log (2 * z + 1) / 4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := antideriv) (f' := integrand)
    (fun t ht => by
      rw [Set.uIcc_of_le hz] at ht
      exact hasDerivAt_antideriv (two_mul_add_one_pos ht.1))
    ((continuousOn_integrand z hz).intervalIntegrable)
  simp only [integrand, antideriv] at h
  rw [h]
  simp

/-- The library's `r_opt_closed_form` is `R_h` times that integral. -/
theorem r_opt_closed_form_eq_integral (R_h z : ℝ) (hz : 0 ≤ z) :
    r_opt_closed_form R_h z = R_h * ∫ t in (0 : ℝ)..z, (1 + t) / (2 * t + 1) := by
  rw [cle_optical_path_integral z hz, r_opt_closed_form]
  ring

/-- For `t ≥ 0` the integrand lies in `[1/2, 1]`. -/
lemma integrand_mem (t : ℝ) (ht : 0 ≤ t) :
    1 / 2 ≤ (1 + t) / (2 * t + 1) ∧ (1 + t) / (2 * t + 1) ≤ 1 := by
  have hpos := two_mul_add_one_pos ht
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- `R_h z / 2 ≤ r_opt(z) ≤ R_h z` for nonnegative `R_h` and `z`. -/
theorem r_opt_closed_form_bounds (R_h z : ℝ) (hR : 0 ≤ R_h) (hz : 0 ≤ z) :
    R_h * z / 2 ≤ r_opt_closed_form R_h z ∧ r_opt_closed_form R_h z ≤ R_h * z := by
  have hint := (continuousOn_integrand z hz).intervalIntegrable (μ := MeasureTheory.volume)
  have hlo : ∫ _ in (0 : ℝ)..z, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..z, (1 + t) / (2 * t + 1) :=
    intervalIntegral.integral_mono_on hz intervalIntegrable_const hint
      (fun t ht => (integrand_mem t ht.1).1)
  have hhi : ∫ t in (0 : ℝ)..z, (1 + t) / (2 * t + 1) ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hz hint intervalIntegrable_const
      (fun t ht => (integrand_mem t ht.1).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlo hhi
  rw [r_opt_closed_form_eq_integral R_h z hz]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hR]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hR]

/-- Theorem 180 (`optical_path_closed_form_antiderivative`) with its two
  `HasDerivAt` hypotheses proved instead of assumed. -/
theorem optical_path_closed_form_antiderivative_discharged (R_h z : ℝ) (hz : 0 ≤ z) :
    R_h * ((0 : ℝ) / 2 + (1 / 4) * Real.log (2 * 0 + 1)) = 0 ∧
    HasDerivAt (fun x => x / 2 + (1 / 4) * Real.log (2 * x + 1))
      ((1 + z) / (2 * z + 1)) z ∧
    R_h * (1 / 2 + 1 / (2 * (2 * z + 1))) = R_h * ((1 + z) / (2 * z + 1)) := by
  have hpos := two_mul_add_one_pos hz
  have h_dlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := by
    simpa using (hasDerivAt_id z).div_const 2
  have h_dlog : HasDerivAt (fun x => (1 / 4) * Real.log (2 * x + 1))
      (1 / (2 * (2 * z + 1))) z := by
    convert (hasDerivAt_log_two_mul_add_one hpos).const_mul (1 / 4) using 1
    field_simp
    ring
  exact optical_path_closed_form_antiderivative R_h z hpos.ne' h_dlin h_dlog

end OpticalPathIntegral
