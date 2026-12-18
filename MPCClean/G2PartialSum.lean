import Mathlib
import MPCClean.G2WeightIntegral
import MPCClean.G2Explicit

/-!
# Angle 13 step 28 (run 38): G2d, partial summation, first half

After weight removal (G2c, `weightRemoval_of_vonKoch`, run 38) the window side of G2 is
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du`. G2d rewrites it as Goldston's weighted variance (notes,
arXiv math/0412313, eq. 9.9): with `δ = e^{2κ} - 1`, `Δ(y) = ψ((1 + δ)y) - ψ(y) - δy` (`relDelta`) and
`I₀(Y) = ∫_0^Y Δ(y)² dy`,
`∫_ℝ a(e^u/X)² Δ(e^u)² du = ∫_{y>0} Δ(y)² X³ max(X, y)⁻⁴ dy = 4X³ ∫_X^∞ I₀(Y) Y⁻⁵ dY`.

This file proves the first equality (`integral_weighted_windowDelta_sq`): the change of variables
`y = e^u` (`integral_exp_mul_comp_exp`, from Mathlib's
`integral_image_eq_integral_abs_deriv_smul`) and the weight identity `a(y/X)² = y · X³ max(X, y)⁻⁴`
(`contWeight_sq_eq_mul_psWeight`). Under RH and the stated (unproved) `VonKochStatement` the
integrand is integrable (`integrable_weighted_windowDelta_sq`: it is at most
`2W_X² + 2(W_X - AΔ_κ)²`), so `y ↦ Δ(y)² X³ max(X, y)⁻⁴` is integrable on `y > 0`
(`integrableOn_weighted_relDelta_sq`). The second equality is Tonelli's theorem with
`X³ max(X, y)⁻⁴ = 4X³ ∫_{max(X, y)}^∞ Y⁻⁵ dY`; it is stated here as a pure measure-theory `Prop`,
`TonelliWeightStatement`, and `g2d_of_tonelli` derives G2d from it under RH and `VonKochStatement`.
`TonelliWeightStatement` is not proved here; run 39 proves it in `G2Tonelli.lean`
(`tonelliWeight_holds`), together with an RH-free G2d (`g2d_uncond`).

Classical (Goldston–Montgomery 1987; Goldston's notes §9), only formalized. Nothing here bears on
whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The window error in the `y`-variable and the weight -/

/-- `Δ(y) = ψ(e^{2κ} y) - ψ(y) - (e^{2κ} y - y)`: with `δ = e^{2κ} - 1` this is
`ψ((1 + δ)y) - ψ(y) - δy`. -/
noncomputable def relDelta (κ y : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp (2 * κ) * y) - Chebyshev.psi y - (Real.exp (2 * κ) * y - y)

theorem windowDelta_eq_relDelta (κ u : ℝ) : windowDelta κ u = relDelta κ (Real.exp u) := rfl

theorem measurable_relDelta (κ : ℝ) : Measurable (relDelta κ) := by
  have hψ : Measurable Chebyshev.psi := wr_psi_mono.measurable
  have h1 : Measurable (fun y : ℝ => Real.exp (2 * κ) * y) := measurable_const.mul measurable_id
  exact ((hψ.comp h1).sub hψ).sub (h1.sub measurable_id)

/-- The partial-summation weight `w_X(y) = X³ max(X, y)⁻⁴`: `1/X` for `y ≤ X`, `X³/y⁴` for `y ≥ X`. -/
noncomputable def psWeight (X y : ℝ) : ℝ := X ^ 3 * (max X y)⁻¹ ^ 4

/-- **The weight identity**: `a(y/X)² = y · X³ max(X, y)⁻⁴` for `X, y > 0`. -/
theorem contWeight_sq_eq_mul_psWeight {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    contWeight X y ^ 2 = y * psWeight X y := by
  unfold psWeight
  rcases le_total y X with h | h
  · rw [contWeight_of_le hX hy h, Real.sq_sqrt (div_nonneg hy.le hX.le), max_eq_left h]
    have e : X ^ 3 * X⁻¹ ^ 4 = (X * X⁻¹) ^ 3 * X⁻¹ := by ring
    rw [e, mul_inv_cancel₀ hX.ne', one_pow, one_mul, div_eq_mul_inv]
  · rw [contWeight_of_ge hX h, max_eq_right h, sq, ← Real.rpow_add (div_pos hX hy),
      show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e : y * (X ^ 3 * y⁻¹ ^ 4) = (y * y⁻¹) * (X ^ 3 * y⁻¹ ^ 3) := by ring
    rw [e, mul_inv_cancel₀ hy.ne', one_mul, div_pow, div_eq_mul_inv, inv_pow]

theorem psWeight_nonneg {X : ℝ} (hX : 0 ≤ X) (y : ℝ) : 0 ≤ psWeight X y := by
  unfold psWeight
  have hm : 0 ≤ max X y := hX.trans (le_max_left X y)
  exact mul_nonneg (pow_nonneg hX 3) (pow_nonneg (inv_nonneg.mpr hm) 4)

/-! ## The change of variables `y = e^u` -/

/-- `∫_ℝ e^u g(e^u) du = ∫_{y>0} g(y) dy` for every `g` (equality of Bochner integrals). -/
theorem integral_exp_mul_comp_exp (g : ℝ → ℝ) :
    ∫ u, Real.exp u * g (Real.exp u) = ∫ y in Ioi 0, g y := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun _ _ _ _ hxy => Real.exp_injective hxy) g
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos u)]

/-- `g ∈ L¹(y > 0)` iff `u ↦ e^u g(e^u)` is in `L¹(ℝ)`. -/
theorem integrableOn_Ioi_iff_integrable_exp_mul (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 0) ↔ Integrable (fun u => Real.exp u * g (Real.exp u)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun _ _ _ _ hxy => Real.exp_injective hxy) g
  rw [image_univ, Real.range_exp, integrableOn_univ] at h
  constructor
  · intro hg
    refine (h.mp hg).congr (ae_of_all _ (fun u => ?_))
    simp only [smul_eq_mul, abs_of_pos (Real.exp_pos u)]
  · intro hi
    refine h.mpr (hi.congr (ae_of_all _ (fun u => ?_)))
    simp only [smul_eq_mul, abs_of_pos (Real.exp_pos u)]

/-- **G2d, first half**: for `X > 0` and every `κ`,
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = ∫_{y>0} Δ(y)² X³ max(X, y)⁻⁴ dy`. -/
theorem integral_weighted_windowDelta_sq {X : ℝ} (hX : 0 < X) (κ : ℝ) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = ∫ y in Ioi 0, relDelta κ y ^ 2 * psWeight X y := by
  have h := integral_exp_mul_comp_exp (fun y => relDelta κ y ^ 2 * psWeight X y)
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  show contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
    = Real.exp u * (relDelta κ (Real.exp u) ^ 2 * psWeight X (Real.exp u))
  rw [contWeight_sq_eq_mul_psWeight hX (Real.exp_pos u), windowDelta_eq_relDelta]
  ring

/-! ## Integrability under RH and von Koch's bound -/

/-- Under RH and `VonKochStatement`, for `X ≥ 2` and `0 < κ ≤ 1`, `u ↦ a(e^u/X)² Δ_κ(e^u)²` is
integrable: it is at most `2 W_X(u)² + 2 (W_X(u) - a(e^u/X) Δ_κ(e^u))²`. -/
theorem integrable_weighted_windowDelta_sq (hVK : VonKochStatement) (hRH : RiemannHypothesis) :
    ∀ X : ℝ, 2 ≤ X → ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      Integrable (fun u => contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2) := by
  obtain ⟨C₂, hC₂⟩ := weightRemoval_of_vonKoch hVK hRH
  intro X hX κ hκ0 hκ1
  have hX0 : 0 < X := by linarith
  have h1 := integrable_windowMass_sq hX0 hκ0.le
  have h2 := (hC₂ X hX κ hκ0 hκ1).1
  have hm : AEStronglyMeasurable
      (fun u => contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2) volume :=
    ((((measurable_contWeight X).comp Real.measurable_exp).pow_const 2).mul
      ((measurable_windowDelta κ).pow_const 2)).aestronglyMeasurable
  refine ((h1.add h2).const_mul 2).mono' hm (ae_of_all _ (fun u => ?_))
  show ‖contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2‖
    ≤ 2 * (windowMass X κ u ^ 2
      + (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (2 * windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u)]

/-- Under RH and `VonKochStatement`, for `X ≥ 2` and `0 < κ ≤ 1`, `y ↦ Δ(y)² X³ max(X, y)⁻⁴` is
integrable on `y > 0`. -/
theorem integrableOn_weighted_relDelta_sq (hVK : VonKochStatement) (hRH : RiemannHypothesis)
    {X : ℝ} (hX : 2 ≤ X) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    IntegrableOn (fun y => relDelta κ y ^ 2 * psWeight X y) (Ioi 0) := by
  have hX0 : 0 < X := by linarith
  rw [integrableOn_Ioi_iff_integrable_exp_mul]
  refine (integrable_weighted_windowDelta_sq hVK hRH X hX κ hκ0 hκ1).congr
    (ae_of_all _ (fun u => ?_))
  show contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
    = Real.exp u * (relDelta κ (Real.exp u) ^ 2 * psWeight X (Real.exp u))
  rw [contWeight_sq_eq_mul_psWeight hX0 (Real.exp_pos u), windowDelta_eq_relDelta]
  ring

/-! ## The second half, stated: Tonelli -/

/-- STATEMENT (Tonelli's theorem, with `X³ max(X, y)⁻⁴ = 4X³ ∫_{max(X, y)}^∞ Y⁻⁵ dY`): for `X > 0`
and measurable `g ≥ 0` with `y ↦ g(y) X³ max(X, y)⁻⁴` integrable on `y > 0`,
`∫_{y>0} g(y) X³ max(X, y)⁻⁴ dy = 4X³ ∫_{Y>X} (∫_{0<y≤Y} g) Y⁻⁵ dY`. True (the integrability
hypothesis also makes `g` integrable on each `(0, Y]`, since the weight is at least
`X³ max(X, Y)⁻⁴ > 0` there); proved in `G2Tonelli.lean` (`tonelliWeight_holds`, run 39). -/
def TonelliWeightStatement : Prop :=
  ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, Measurable g → (∀ y, 0 ≤ g y) →
    IntegrableOn (fun y => g y * psWeight X y) (Ioi 0) →
    ∫ y in Ioi 0, g y * psWeight X y
      = 4 * X ^ 3 * ∫ Y in Ioi X, (∫ y in Ioc 0 Y, g y) * Y⁻¹ ^ 5

/-- **G2d from Tonelli**: under RH, `VonKochStatement` and `TonelliWeightStatement`, for `X ≥ 2` and
`0 < κ ≤ 1`,
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} I₀(Y) Y⁻⁵ dY` with `I₀(Y) = ∫_{0<y≤Y} Δ(y)² dy`. -/
theorem g2d_of_tonelli (hT : TonelliWeightStatement) (hVK : VonKochStatement)
    (hRH : RiemannHypothesis) {X : ℝ} (hX : 2 ≤ X) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = 4 * X ^ 3 * ∫ Y in Ioi X, (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5 := by
  have hX0 : 0 < X := by linarith
  rw [integral_weighted_windowDelta_sq hX0 κ]
  exact hT X hX0 (fun y => relDelta κ y ^ 2) ((measurable_relDelta κ).pow_const 2)
    (fun y => sq_nonneg _) (integrableOn_weighted_relDelta_sq hVK hRH hX hκ0 hκ1)

end MPCClean

#print axioms MPCClean.windowDelta_eq_relDelta
#print axioms MPCClean.measurable_relDelta
#print axioms MPCClean.contWeight_sq_eq_mul_psWeight
#print axioms MPCClean.psWeight_nonneg
#print axioms MPCClean.integral_exp_mul_comp_exp
#print axioms MPCClean.integrableOn_Ioi_iff_integrable_exp_mul
#print axioms MPCClean.integral_weighted_windowDelta_sq
#print axioms MPCClean.integrable_weighted_windowDelta_sq
#print axioms MPCClean.integrableOn_weighted_relDelta_sq
#print axioms MPCClean.g2d_of_tonelli
