import AsymmetricTensor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# What the Lean conservation law does and does not constrain (issue #129)

`DynamicClebschFields.conservation` is the library's only field equation:
`∂_μ U_hat^{μν} = 0` at every point, with `U_hat` built from the scalar fields
`alpha_s, alpha, v_x, v_y, v_z, lambda_Omega, beta_Omega`. This file records
three checked facts about it. None of them changes the library.

1. **Counting.** The law is one `V4`-valued equation, so four scalar equations,
   on seven scalar fields. The structure's eighth field, `h_phase_f`, does not
   enter it at all (`h_phase_unconstrained`). Four equations cannot fix the
   evolution of seven fields without further closure (the subject of #129).
2. **No viscous term.** Every steady parallel shear flow
   `v_x = f(y)`, `v_y = v_z = 0`, with `alpha_s = 1`, constant `alpha` and no
   Clebsch vorticity, satisfies the law for any differentiable profile `f`
   (`steady_parallel_shear_conserved`). So it is a second, non-vacuum witness
   of `DynamicClebschFields` (`steady_parallel_shear_witness`), but one with
   constant `alpha_s`.
3. **Comoving zero shear forces constant `alpha_s`.** With `v = 0` and zero
   Clebsch vorticity, the law reduces to `∂_0(-alpha_s²) = 0` and
   `∂_i(1/alpha_s²) = 0`, so a positive differentiable `alpha_s` is constant
   (`comoving_zero_shear_alpha_s_const`). This is the Lean form of Binyamin's
   argument in #129 (2026-12-16): a non-trivial `alpha_s` witness has to come
   from the moving-frame stress, not from comoving `U_hat`.

The theorems that go through the opaque `dyn_state` still have only the vacuum
as a known witness with non-trivial content checked here; an admissible `C²`
solution with non-constant `alpha_s` remains open.
-/

open AsymmetricTensor

namespace ConservationAudit

/-- The library's conservation law as a predicate on any seven scalar fields. -/
def Conserved (a_s a vx vy vz lam bet : ScalarField) : Prop :=
  ∀ x : SpaceTime,
    metric_divergence
      (fun y => U_hat (a_s y) (a y) (vx y) (vy y) (vz y)
        (d_scalar_field lam y) (d_scalar_field bet y) t_p) x = 0

/-- `DynamicClebschFields.conservation` is exactly `Conserved` on its fields. -/
theorem conservation_iff (D : DynamicClebschFields) :
    Conserved D.alpha_s_f D.alpha_f D.v_x_f D.v_y_f D.v_z_f
      D.lambda_Omega_f D.beta_Omega_f := D.conservation

/-- Fact 1: the law is four scalar equations (one per component of a `V4`). -/
example (U : MetricField) (x : SpaceTime) :
    metric_divergence U x = 0 ↔ ∀ ν : Fin 4, metric_divergence U x ν = 0 :=
  funext_iff

/-- Fact 1: `h_phase_f` never enters the law; any replacement keeps a witness. -/
def h_phase_unconstrained (D : DynamicClebschFields) (h : ScalarField) :
    DynamicClebschFields :=
  { D with h_phase_f := h }

/-- The basis direction used by `partial_deriv`. -/
lemma basis_eq_single (μ : Fin 4) :
    (fun i : Fin 4 => if i = μ then (1 : ℝ) else 0) = Pi.single μ 1 := by
  ext i
  simp [Pi.single_apply]

lemma d_scalar_field_const (k : ℝ) (y : SpaceTime) :
    d_scalar_field (fun _ : SpaceTime => k) y = fun _ => 0 := by
  ext μ
  simp [d_scalar_field, partial_deriv]

lemma partial_deriv_const (k : ℝ) (μ : Fin 4) (x : SpaceTime) :
    partial_deriv (fun _ : SpaceTime => k) μ x = 0 := by
  simp [partial_deriv]

/-- A field depending only on the coordinate `y 2` has zero derivative along
  every other coordinate direction. -/
lemma partial_deriv_of_coord_two (G : ℝ → ℝ) (hG : Differentiable ℝ G)
    (μ : Fin 4) (hμ : μ ≠ 2) (x : SpaceTime) :
    partial_deriv (fun y : SpaceTime => G (y 2)) μ x = 0 := by
  have h : HasFDerivAt (fun y : SpaceTime => G (y 2))
      ((fderiv ℝ G (x 2)).comp (ContinuousLinearMap.proj (R := ℝ) 2)) x :=
    (hG (x 2)).hasFDerivAt.comp x (hasFDerivAt_apply 2 x)
  unfold partial_deriv
  rw [h.fderiv]
  simp [Ne.symm hμ]

section Shear

variable (α₀ : ℝ) (f : ℝ → ℝ)

/-- The steady parallel shear flow `v_x = f(y)` with `alpha_s = 1`. -/
noncomputable def shearU : MetricField :=
  fun y => U_hat 1 α₀ (f (y 2)) 0 0 (fun _ => 0) (fun _ => 0) t_p

/-- Fact 2: every steady parallel shear flow satisfies the conservation law. -/
theorem steady_parallel_shear_conserved (hf : Differentiable ℝ f) :
    Conserved (fun _ => 1) (fun _ => α₀) (fun y => f (y 2)) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) := by
  intro x
  have hd : ∀ y : SpaceTime, d_scalar_field (fun _ : SpaceTime => (0 : ℝ)) y = fun _ => 0 :=
    d_scalar_field_const 0
  simp only [hd]
  have hG : Differentiable ℝ (fun s => α₀ * (f s / c)) :=
    fun s => ((hf s).div_const c).const_mul α₀
  have hG' : Differentiable ℝ (fun s => -(α₀ * (f s / c))) := hG.neg
  have h01 := partial_deriv_of_coord_two (fun s => -(α₀ * (f s / c))) hG' 0 (by decide) x
  have h10 := partial_deriv_of_coord_two (fun s => α₀ * (f s / c)) hG 1 (by decide) x
  ext ν
  fin_cases ν <;>
    simp [metric_divergence, Fin.sum_univ_four, U_hat, Omega_x_clebsch, Omega_y_clebsch,
      Omega_z_clebsch, omega_clebsch_2form, wedge_covec, partial_deriv_const, h01, h10]

/-- Fact 2: the shear flow is a non-vacuum `DynamicClebschFields` witness. -/
noncomputable def steady_parallel_shear_witness (hf : Differentiable ℝ f) :
    DynamicClebschFields where
  alpha_s_f      := fun _ => 1
  alpha_f        := fun _ => α₀
  h_phase_f      := fun _ => 0
  v_x_f          := fun y => f (y 2)
  v_y_f          := fun _ => 0
  v_z_f          := fun _ => 0
  lambda_Omega_f := fun _ => 0
  beta_Omega_f   := fun _ => 0
  conservation   := steady_parallel_shear_conserved α₀ f hf

end Shear

section Comoving

/-- The comoving, zero-vorticity tensor field is diagonal. -/
lemma comoving_U_eq (a_s a lam bet : ScalarField)
    (hΩ : ∀ y, Omega_x_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0 ∧
      Omega_y_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0 ∧
      Omega_z_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0) :
    (fun y => U_hat (a_s y) (a y) 0 0 0 (d_scalar_field lam y) (d_scalar_field bet y) t_p) =
      fun y => Matrix.diagonal ![-(a_s y) ^ 2, 1 / a_s y ^ 2, 1 / a_s y ^ 2, 1 / a_s y ^ 2] := by
  funext y
  obtain ⟨hx, hy, hz⟩ := hΩ y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U_hat, Matrix.diagonal, hx, hy, hz]

/-- Every partial derivative of `g` vanishing at `x` forces `fderiv ℝ g x = 0`. -/
lemma fderiv_eq_zero_of_partials (g : ScalarField) (x : SpaceTime)
    (h : ∀ μ : Fin 4, partial_deriv g μ x = 0) : fderiv ℝ g x = 0 := by
  have hb : ∀ μ : Fin 4, (fderiv ℝ g x) (fun j => if μ = j then (1 : ℝ) else 0) = 0 := by
    intro μ
    have hμ := h μ
    unfold partial_deriv at hμ
    have hfun : (fun j : Fin 4 => if μ = j then (1 : ℝ) else 0) =
        fun j => if j = μ then 1 else 0 :=
      funext fun j => by rcases eq_or_ne j μ with rfl | hj <;> simp [*, Ne.symm]
    rw [hfun]
    exact hμ
  apply ContinuousLinearMap.ext
  intro v
  rw [pi_eq_sum_univ v, map_sum]
  simp [map_smul, hb]

/-- Fact 3: comoving zero shear forces a positive differentiable `alpha_s` to be
  constant (Binyamin, #129, 2026-12-16). -/
theorem comoving_zero_shear_alpha_s_const (a_s a lam bet : ScalarField)
    (hd : Differentiable ℝ a_s) (hpos : ∀ y, 0 < a_s y)
    (hΩ : ∀ y, Omega_x_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0 ∧
      Omega_y_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0 ∧
      Omega_z_clebsch (d_scalar_field lam y) (d_scalar_field bet y) = 0)
    (hcons : Conserved a_s a (fun _ => 0) (fun _ => 0) (fun _ => 0) lam bet) :
    ∀ x y, a_s x = a_s y := by
  refine is_const_of_fderiv_eq_zero hd (fun x => ?_)
  have hc := hcons x
  rw [comoving_U_eq a_s a lam bet hΩ] at hc
  -- Component equations of the diagonal divergence.
  have hcomp : ∀ ν : Fin 4,
      partial_deriv (fun y => (Matrix.diagonal
        ![-(a_s y) ^ 2, 1 / a_s y ^ 2, 1 / a_s y ^ 2, 1 / a_s y ^ 2]) ν ν) ν x = 0 := by
    intro ν
    have h := congrFun hc ν
    fin_cases ν <;>
      simpa [metric_divergence, Fin.sum_univ_four, Matrix.diagonal, partial_deriv_const] using h
  have h0 : partial_deriv (fun y => -(a_s y ^ 2)) 0 x = 0 := by
    simpa [Matrix.diagonal_apply_eq] using hcomp 0
  have h1 : partial_deriv (fun y => (a_s y ^ 2)⁻¹) 1 x = 0 := by
    simpa [Matrix.diagonal_apply_eq] using hcomp 1
  have h2 : partial_deriv (fun y => (a_s y ^ 2)⁻¹) 2 x = 0 := by
    simpa [Matrix.diagonal_apply_eq] using hcomp 2
  have h3 : partial_deriv (fun y => (a_s y ^ 2)⁻¹) 3 x = 0 := by
    simpa [Matrix.diagonal_apply_eq] using hcomp 3
  have hax := hpos x
  have hsq : HasFDerivAt (fun y => a_s y ^ 2) ((2 * a_s x) • fderiv ℝ a_s x) x := by
    have := (hasDerivAt_pow 2 (a_s x)).comp_hasFDerivAt x (hd x).hasFDerivAt
    convert this using 1 <;> first | rfl | norm_num
  have hinv : HasFDerivAt (fun y => (a_s y ^ 2)⁻¹)
      (-((a_s x ^ 2) ^ 2)⁻¹ • ((2 * a_s x) • fderiv ℝ a_s x)) x :=
    (hasDerivAt_inv (pow_ne_zero 2 hax.ne')).comp_hasFDerivAt x hsq
  have hneg : HasFDerivAt (fun y => -(a_s y ^ 2)) (-((2 * a_s x) • fderiv ℝ a_s x)) x :=
    hsq.neg
  apply fderiv_eq_zero_of_partials
  intro μ
  unfold partial_deriv at h0 h1 h2 h3 ⊢
  rw [hneg.fderiv] at h0
  rw [hinv.fderiv] at h1 h2 h3
  fin_cases μ
  · simpa [hax.ne'] using h0
  · simpa [hax.ne'] using h1
  · simpa [hax.ne'] using h2
  · simpa [hax.ne'] using h3

end Comoving

end ConservationAudit
