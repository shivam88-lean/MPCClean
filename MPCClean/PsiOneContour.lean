import Mathlib
import MPCClean.PsiOnePerron

/-!
# Angle 13 step 34 (run 44): truncation and the residue theorem on rectangles

`PsiOnePerron.lean` (run 43) proves the Perron identity for `ψ₁` on `Re s = 2`:
`ψ₁(x) = (x/2π) ∫_ℝ (-ζ'/ζ)(2 + iy) x^{2+iy} / ((2 + iy)(3 + iy)) dy` for `x > 0`.
Turning it into `PsiOneExplicitStatement` (`VonKoch.lean`) needs a contour shift. This file proves
the first links of that shift, with no hypothesis about ζ:

* **Pointwise bound and integrability** (run 43's review): with `perronSum = ∑ ‖Λ(n) n^{-2}‖`,
  `‖integrand(y)‖ ≤ perronSum · x² · (1 + y²)⁻¹` (`norm_perronIntegrand_le`), and the `-ζ'/ζ` form of
  the integrand is integrable (`integrable_perronIntegrand`).
* **S2, truncation.** For `x > 0` and `T > 0`,
  `‖ψ₁(x) - (x/2π) ∫_{-T}^{T} integrand‖ ≤ x³ · perronSum / (π T)` (`psiOne_perron_trunc`), from the
  pointwise bound, `∫_{|y|>T} (1 + y²)⁻¹ dy = π - 2 arctan T` (`integral_compl_Ioc_inv_one_add_sq`) and
  `π - 2 arctan T ≤ 2/T` (`pi_sub_two_arctan_le`).
* **S3, the rectangle lemma.** `rectBdry f a b c d` is the boundary integral of `f` over
  `[a, b] × [c, d]` in the orientation of Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (bottom left to right, minus top left to
  right, plus `I` times right side bottom to top, minus `I` times left side bottom to top). For `p`
  strictly inside, `rectBdry (fun s => (s - p)⁻¹) a b c d = 2πi` (`rectBdry_inv_sub`): each side is
  integrated exactly with a branch of `log` (`log (s - p)` on the bottom, top and right sides,
  `log (p - s)` on the left side), the inner terms cancel, and the two left corners give
  `log w - log (-w) = ±πi` (`log_sub_log_neg_of_im_pos`, `log_sub_log_neg_of_im_neg`).
* **S4, the residue theorem for simple poles on a rectangle, given the principal parts.** If
  `f = ∑_{p∈P} R(p)/(s - p) + g` on the closed rectangle off the finite set `P` of interior points, and
  `g` is complex differentiable on the closed rectangle, then
  `rectBdry f a b c d = 2πi ∑_{p∈P} R(p)` (`rectBdry_residues`), by linearity (`rectBdry_add`,
  `rectBdry_const_mul`), induction over `P` (`rectBdry_sum_inv`) and Cauchy's theorem for `g`
  (`rectBdry_eq_zero`, Mathlib).

Here the `R(p)` are the coefficients of an assumed principal-part decomposition, not residues defined
from `f`. What is still missing for the contour shift (run 43's plan, S5–S9) includes: the
decomposition of `h(s) = (-ζ'/ζ)(s) x^{s+1}/(s(s + 1))` into principal parts at `1`, `0` and the zeros
plus a differentiable `g` (removable singularities); heights `T` off the ordinates; the passage from
`∑ R(p)` to `psiOneZeroSum`, which needs `ζ(1/2) ≠ 0` and equal orders at `ρ` and `ρ̄` (conjugate
symmetry); `ζ ≠ 0` and bounds for `ζ'/ζ` on `Re s = -1/2` and on horizontal lines; and the limit
`T → ∞`. The decomposition and the residues are proved in `PsiOneResidues.lean` (run 45,
`rectBdry_residues_of_isBigO`, `rectBdry_perronH`, with `x^s` in place of `x^{s+1}` and the factor `x`
kept outside). Everything here is classical (Ingham ch. IV; Titchmarsh §3.12 for
truncation; any complex analysis text for the residue theorem), only formalized. Nothing here bears
on `AvgPairHyp η`.
-/

open MeasureTheory Filter
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The integrand on `Re s = 2`: pointwise bound and integrability -/

/-- `perronSum = ∑_n ‖Λ(n) n^{-2}‖ = ∑ Λ(n)/n²` (numerically `0.56996…`; it equals `-ζ'(2)/ζ(2)`, which
is not used or proved here). The series converges (`LSeriesSummable_vonMangoldt` at `s = 2`). -/
noncomputable def perronSum : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖

theorem perronSum_nonneg : 0 ≤ perronSum := tsum_nonneg fun _ => norm_nonneg _

/-- The Perron integrand in `-ζ'/ζ` form: `(-ζ'/ζ)(2 + iy) x^{2+iy} / ((2 + iy)(3 + iy))`. -/
noncomputable def perronIntegrand (x y : ℝ) : ℂ :=
  (-deriv riemannZeta ((2 : ℂ) + y * I) / riemannZeta ((2 : ℂ) + y * I)) *
    ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y)

theorem perronIntegrand_eq_LSeries (x y : ℝ) :
    perronIntegrand x y = LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) := by
  rw [perronIntegrand, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]

/-- **Pointwise bound.** `‖integrand(y)‖ ≤ perronSum · x² · (1 + y²)⁻¹` for `x > 0`. -/
theorem norm_perronIntegrand_le {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖perronIntegrand x y‖ ≤ perronSum * x ^ (2 : ℝ) * (1 + y ^ 2)⁻¹ := by
  rw [perronIntegrand_eq_LSeries, perron_integrand_eq_tsum]
  calc ‖∑' n : ℕ, perronF x n y‖ ≤ ∑' n : ℕ, ‖perronF x n y‖ :=
        norm_tsum_le_tsum_norm (summable_norm_perronF hx y)
    _ = perronSum * x ^ (2 : ℝ) * ‖perronM y‖ := by
        simp_rw [norm_perronF hx]
        rw [tsum_mul_right, tsum_mul_right, perronSum]
    _ ≤ perronSum * x ^ (2 : ℝ) * (1 + y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_perronM_le y)
          (mul_nonneg perronSum_nonneg (Real.rpow_nonneg hx.le _))

/-- The `-ζ'/ζ` form of the Perron integrand is integrable on `ℝ`. -/
theorem integrable_perronIntegrand {x : ℝ} (hx : 0 < x) : Integrable (perronIntegrand x) :=
  (integrable_perron_integrand hx).congr
    (ae_of_all _ fun y => (perronIntegrand_eq_LSeries x y).symm)

/-- `psiOne_perron_zeta` in terms of `perronIntegrand`. -/
theorem psiOne_eq_integral_perronIntegrand {x : ℝ} (hx : 0 < x) :
    (psiOne x : ℂ) = (x : ℂ) / (2 * π) * ∫ y : ℝ, perronIntegrand x y :=
  psiOne_perron_zeta hx

/-! ## S2: truncation at height `T` -/

/-- `∫_{|y|>T} (1 + y²)⁻¹ dy = π - 2 arctan T` (the complement of `(-T, T]`). -/
theorem integral_compl_Ioc_inv_one_add_sq {T : ℝ} (hT : 0 ≤ T) :
    ∫ y in (Set.Ioc (-T) T)ᶜ, (1 + y ^ 2)⁻¹ = π - 2 * Real.arctan T := by
  have h := integral_add_compl (μ := volume) (s := Set.Ioc (-T) T) measurableSet_Ioc
    integrable_inv_one_add_sq
  have hmid : ∫ y in (-T)..T, (1 + y ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [integral_inv_one_add_sq, Real.arctan_neg]
    ring
  rw [integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    hmid] at h
  linarith

/-- `π - 2 arctan T ≤ 2/T` for `T > 0`, from `π/2 - arctan T = arctan(1/T) < 1/T`. -/
theorem pi_sub_two_arctan_le {T : ℝ} (hT : 0 < T) : π - 2 * Real.arctan T ≤ 2 / T := by
  have h1 : Real.arctan T⁻¹ = π / 2 - Real.arctan T := Real.arctan_inv_of_pos hT
  have hpos : 0 < Real.arctan T⁻¹ := by
    have := Real.arctan_strictMono (inv_pos.mpr hT)
    rwa [Real.arctan_zero] at this
  have h2 : Real.arctan T⁻¹ < T⁻¹ := by
    have h := Real.lt_tan hpos (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h
  have h3 : 2 / T = 2 * T⁻¹ := div_eq_mul_inv 2 T
  rw [h3]
  linarith

/-- **S2, truncation.** For `x > 0` and `T > 0`,
`‖ψ₁(x) - (x/2π) ∫_{-T}^{T} (-ζ'/ζ)(2 + iy) x^{2+iy}/((2 + iy)(3 + iy)) dy‖ ≤ x³ · perronSum/(πT)`. -/
theorem psiOne_perron_trunc {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    ‖(psiOne x : ℂ) - (x : ℂ) / (2 * π) * ∫ y in (-T)..T, perronIntegrand x y‖ ≤
      x ^ 3 * perronSum / (π * T) := by
  have hint := integrable_perronIntegrand hx
  have hsplit := integral_add_compl (μ := volume) (s := Set.Ioc (-T) T) measurableSet_Ioc hint
  have hI : ∫ y in (-T)..T, perronIntegrand x y = ∫ y in Set.Ioc (-T) T, perronIntegrand x y :=
    intervalIntegral.integral_of_le (by linarith)
  have hdiff : (psiOne x : ℂ) - (x : ℂ) / (2 * π) * ∫ y in (-T)..T, perronIntegrand x y =
      (x : ℂ) / (2 * π) * ∫ y in (Set.Ioc (-T) T)ᶜ, perronIntegrand x y := by
    rw [psiOne_eq_integral_perronIntegrand hx, hI, ← hsplit]
    ring
  have hC : 0 ≤ perronSum * x ^ (2 : ℝ) :=
    mul_nonneg perronSum_nonneg (Real.rpow_nonneg hx.le _)
  have htail : ‖∫ y in (Set.Ioc (-T) T)ᶜ, perronIntegrand x y‖ ≤
      perronSum * x ^ (2 : ℝ) * (π - 2 * Real.arctan T) := by
    calc ‖∫ y in (Set.Ioc (-T) T)ᶜ, perronIntegrand x y‖
        ≤ ∫ y in (Set.Ioc (-T) T)ᶜ, perronSum * x ^ (2 : ℝ) * (1 + y ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _).integrableOn
            (ae_of_all _ fun y => norm_perronIntegrand_le hx y)
      _ = perronSum * x ^ (2 : ℝ) * (π - 2 * Real.arctan T) := by
          rw [integral_const_mul, integral_compl_Ioc_inv_one_add_sq hT.le]
  have hxpi : 0 ≤ x / (2 * π) := div_nonneg hx.le (by positivity)
  have hnorm : ‖(x : ℂ) / (2 * π)‖ = x / (2 * π) := by
    have hcast : (x : ℂ) / (2 * π) = ((x / (2 * π) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hxpi]
  have hpiT := pi_sub_two_arctan_le hT
  rw [hdiff, norm_mul, hnorm]
  calc x / (2 * π) * ‖∫ y in (Set.Ioc (-T) T)ᶜ, perronIntegrand x y‖
      ≤ x / (2 * π) * (perronSum * x ^ (2 : ℝ) * (π - 2 * Real.arctan T)) :=
        mul_le_mul_of_nonneg_left htail hxpi
    _ ≤ x / (2 * π) * (perronSum * x ^ (2 : ℝ) * (2 / T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpiT hC) hxpi
    _ = x ^ 3 * perronSum / (π * T) := by
        rw [Real.rpow_two]
        ring

/-! ## The boundary integral of a rectangle -/

/-- The boundary integral of `f` over `[a, b] × [c, d]`, in the orientation and form of Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (counterclockwise when `a ≤ b`, `c ≤ d`). -/
noncomputable def rectBdry (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (((∫ x : ℝ in a..b, f (x + c * I)) - ∫ x : ℝ in a..b, f (x + d * I)) +
      I • ∫ y : ℝ in c..d, f (b + y * I)) - I • ∫ y : ℝ in c..d, f (a + y * I)

/-- **Cauchy's theorem on a rectangle** (Mathlib), in `rectBdry` form. -/
theorem rectBdry_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d))) :
    rectBdry f a b c d = 0 := by
  have h1 : ((a : ℂ) + c * I).re = a := by simp
  have h2 : ((a : ℂ) + c * I).im = c := by simp
  have h3 : ((b : ℂ) + d * I).re = b := by simp
  have h4 : ((b : ℂ) + d * I).im = d := by simp
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((a : ℂ) + c * I)
    ((b : ℂ) + d * I) (by rw [h1, h2, h3, h4]; exact hf)
  rw [h1, h2, h3, h4] at h
  exact h

theorem rectBdry_const_mul (R : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectBdry (fun s => R * f s) a b c d = R * rectBdry f a b c d := by
  simp only [rectBdry, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem rectBdry_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + c * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + d * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (b + y * I)) volume c d)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (a + y * I)) volume c d) :
    rectBdry (fun s => f s + g s) a b c d = rectBdry f a b c d + rectBdry g a b c d := by
  simp only [rectBdry, smul_eq_mul]
  rw [intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3, intervalIntegral.integral_add hf4 hg4]
  ring

theorem rectBdry_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h1 : ∀ x ∈ Set.uIcc a b, f (x + c * I) = g (x + c * I))
    (h2 : ∀ x ∈ Set.uIcc a b, f (x + d * I) = g (x + d * I))
    (h3 : ∀ y ∈ Set.uIcc c d, f (b + y * I) = g (b + y * I))
    (h4 : ∀ y ∈ Set.uIcc c d, f (a + y * I) = g (a + y * I)) :
    rectBdry f a b c d = rectBdry g a b c d := by
  simp only [rectBdry]
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]

/-! ## S3: `∮ (s - p)⁻¹ ds = 2πi` on a rectangle around `p` -/

/-- FTC for a logarithm along a path in the slit plane: if `g' = v` and `g` stays in the slit plane,
`∫_α^β v/g(t) dt = log g(β) - log g(α)`. -/
theorem integral_log_deriv {g : ℝ → ℂ} {v : ℂ} {α β : ℝ} (hd : ∀ t, HasDerivAt g v t)
    (hmem : ∀ t, g t ∈ Complex.slitPlane) :
    ∫ t in α..β, v * (g t)⁻¹ = Complex.log (g β) - Complex.log (g α) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Complex.log (g t))
  · intro t _
    exact ((hd t).clog_real (hmem t)).congr_deriv (div_eq_mul_inv _ _)
  · have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    exact Continuous.intervalIntegrable
      (continuous_const.mul (hc.inv₀ fun t => Complex.slitPlane_ne_zero (hmem t))) _ _

theorem side_h_ne_zero {e : ℝ} {q : ℂ} (he : e ≠ q.im) (x : ℝ) : (x : ℂ) + e * I - q ≠ 0 := by
  intro h
  have h2 : ((x : ℂ) + e * I - q).im = e - q.im := by simp
  rw [h, Complex.zero_im] at h2
  exact he (by linarith)

theorem side_v_ne_zero {e : ℝ} {q : ℂ} (he : e ≠ q.re) (y : ℝ) : (e : ℂ) + y * I - q ≠ 0 := by
  intro h
  have h2 : ((e : ℂ) + y * I - q).re = e - q.re := by simp
  rw [h, Complex.zero_re] at h2
  exact he (by linarith)

theorem continuous_inv_side_h {e : ℝ} {q : ℂ} (he : e ≠ q.im) :
    Continuous fun x : ℝ => ((x : ℂ) + e * I - q)⁻¹ :=
  ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ (side_h_ne_zero he)

theorem continuous_inv_side_v {e : ℝ} {q : ℂ} (he : e ≠ q.re) :
    Continuous fun y : ℝ => ((e : ℂ) + y * I - q)⁻¹ :=
  ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
    continuous_const).inv₀ (side_v_ne_zero he)

theorem continuous_mul_inv_side_h (R : ℂ) {e : ℝ} {q : ℂ} (he : e ≠ q.im) :
    Continuous fun x : ℝ => R * ((x : ℂ) + e * I - q)⁻¹ :=
  continuous_const.mul (continuous_inv_side_h he)

theorem continuous_mul_inv_side_v (R : ℂ) {e : ℝ} {q : ℂ} (he : e ≠ q.re) :
    Continuous fun y : ℝ => R * ((e : ℂ) + y * I - q)⁻¹ :=
  continuous_const.mul (continuous_inv_side_v he)

theorem continuous_sum_inv_side_h (P : Finset ℂ) (R : ℂ → ℂ) {e : ℝ} (he : ∀ p ∈ P, e ≠ p.im) :
    Continuous fun x : ℝ => ∑ p ∈ P, R p * ((x : ℂ) + e * I - p)⁻¹ := by
  classical
  revert he
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact continuous_const
  · intro q P hq ih he
    simp only [Finset.sum_insert hq]
    exact (continuous_mul_inv_side_h (R q) (he q (Finset.mem_insert_self q P))).add
      (ih fun p hp => he p (Finset.mem_insert_of_mem hp))

theorem continuous_sum_inv_side_v (P : Finset ℂ) (R : ℂ → ℂ) {e : ℝ} (he : ∀ p ∈ P, e ≠ p.re) :
    Continuous fun y : ℝ => ∑ p ∈ P, R p * ((e : ℂ) + y * I - p)⁻¹ := by
  classical
  revert he
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact continuous_const
  · intro q P hq ih he
    simp only [Finset.sum_insert hq]
    exact (continuous_mul_inv_side_v (R q) (he q (Finset.mem_insert_self q P))).add
      (ih fun p hp => he p (Finset.mem_insert_of_mem hp))

/-- A horizontal side: `∫_a^b (x + ic - p)⁻¹ dx = log(b + ic - p) - log(a + ic - p)` for `c ≠ Im p`. -/
theorem integral_side_h {a b c : ℝ} {p : ℂ} (hc : c ≠ p.im) :
    ∫ x in a..b, ((x : ℂ) + c * I - p)⁻¹ =
      Complex.log ((b : ℂ) + c * I - p) - Complex.log ((a : ℂ) + c * I - p) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) + c * I - p) 1 t := fun t => by
    simpa using ((hasDerivAt_id' t).ofReal_comp.add_const ((c : ℂ) * I)).sub_const p
  have hmem : ∀ t : ℝ, (t : ℂ) + c * I - p ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff]
    right
    have him : ((t : ℂ) + c * I - p).im = c - p.im := by simp
    rw [him]
    exact sub_ne_zero.mpr hc
  have h := integral_log_deriv (g := fun x : ℝ => (x : ℂ) + c * I - p) (α := a) (β := b) hd hmem
  simp only [one_mul] at h
  exact h

/-- The right side: `I ∫_c^d (b + iy - p)⁻¹ dy = log(b + id - p) - log(b + ic - p)` for `Re p < b`. -/
theorem integral_side_right {b c d : ℝ} {p : ℂ} (hb : p.re < b) :
    I * ∫ y in c..d, ((b : ℂ) + y * I - p)⁻¹ =
      Complex.log ((b : ℂ) + d * I - p) - Complex.log ((b : ℂ) + c * I - p) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ => (b : ℂ) + y * I - p) I t := fun t => by
    simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (b : ℂ)).sub_const p
  have hmem : ∀ t : ℝ, (b : ℂ) + t * I - p ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : ((b : ℂ) + t * I - p).re = b - p.re := by simp
    rw [hre]
    linarith
  rw [← intervalIntegral.integral_const_mul]
  exact integral_log_deriv (g := fun y : ℝ => (b : ℂ) + y * I - p) hd hmem

/-- The left side: `I ∫_c^d (a + iy - p)⁻¹ dy = log(p - a - id) - log(p - a - ic)` for `a < Re p`
(the branch `log (p - s)`, since `s - p` crosses the cut there). -/
theorem integral_side_left {a c d : ℝ} {p : ℂ} (ha : a < p.re) :
    I * ∫ y in c..d, ((a : ℂ) + y * I - p)⁻¹ =
      Complex.log (p - ((a : ℂ) + d * I)) - Complex.log (p - ((a : ℂ) + c * I)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ => p - ((a : ℂ) + y * I)) (-I) t := fun t => by
    simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (a : ℂ)).const_sub p
  have hmem : ∀ t : ℝ, p - ((a : ℂ) + t * I) ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (p - ((a : ℂ) + t * I)).re = p.re - a := by simp
    rw [hre]
    linarith
  have h := integral_log_deriv (g := fun y : ℝ => p - ((a : ℂ) + y * I)) (α := c) (β := d) hd hmem
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  show I * ((a : ℂ) + y * I - p)⁻¹ = -I * (p - ((a : ℂ) + y * I))⁻¹
  rw [show p - ((a : ℂ) + y * I) = -((a : ℂ) + y * I - p) by ring, inv_neg, neg_mul_neg]

/-- `log w - log(-w) = πi` when `Im w > 0`. -/
theorem log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

/-- `log w - log(-w) = -πi` when `Im w < 0`. -/
theorem log_sub_log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(π * I) := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

/-- **S3, the rectangle lemma.** For `a < Re p < b` and `c < Im p < d`,
`∮_{∂([a,b]×[c,d])} (s - p)⁻¹ ds = 2πi` (counterclockwise, Mathlib's orientation). -/
theorem rectBdry_inv_sub {a b c d : ℝ} {p : ℂ} (ha : a < p.re) (hb : p.re < b) (hc : c < p.im)
    (hd : p.im < d) : rectBdry (fun s => (s - p)⁻¹) a b c d = 2 * π * I := by
  simp only [rectBdry, smul_eq_mul]
  rw [integral_side_h hc.ne, integral_side_h hd.ne', integral_side_right hb, integral_side_left ha]
  have h1 := log_sub_log_neg_of_im_pos (w := (a : ℂ) + d * I - p) (by simp; linarith)
  have h2 := log_sub_log_neg_of_im_neg (w := (a : ℂ) + c * I - p) (by simp; linarith)
  have e1 : p - ((a : ℂ) + d * I) = -((a : ℂ) + d * I - p) := by ring
  have e2 : p - ((a : ℂ) + c * I) = -((a : ℂ) + c * I - p) := by ring
  rw [e1, e2]
  linear_combination h1 - h2

/-! ## S4: the residue theorem for simple poles on a rectangle -/

/-- `∮ ∑_{p∈P} R(p)/(s - p) ds = 2πi ∑_{p∈P} R(p)` for a finite set `P` of interior points. -/
theorem rectBdry_sum_inv {a b c d : ℝ} (P : Finset ℂ) (R : ℂ → ℂ)
    (hP : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    rectBdry (fun s => ∑ p ∈ P, R p * (s - p)⁻¹) a b c d = 2 * π * I * ∑ p ∈ P, R p := by
  classical
  revert hP
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp [rectBdry]
  · intro q P hq ih hP
    have hq' := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d :=
      fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hfun : (fun s : ℂ => ∑ p ∈ insert q P, R p * (s - p)⁻¹) =
        fun s => R q * (s - q)⁻¹ + ∑ p ∈ P, R p * (s - p)⁻¹ := by
      funext s
      rw [Finset.sum_insert hq]
    rw [hfun, Finset.sum_insert hq,
      rectBdry_add (f := fun s => R q * (s - q)⁻¹) (g := fun s => ∑ p ∈ P, R p * (s - p)⁻¹)
        (Continuous.intervalIntegrable (continuous_mul_inv_side_h (R q) hq'.2.2.1.ne) _ _)
        (Continuous.intervalIntegrable
          (continuous_sum_inv_side_h P R fun p hp => (hP' p hp).2.2.1.ne) _ _)
        (Continuous.intervalIntegrable (continuous_mul_inv_side_h (R q) hq'.2.2.2.ne') _ _)
        (Continuous.intervalIntegrable
          (continuous_sum_inv_side_h P R fun p hp => (hP' p hp).2.2.2.ne') _ _)
        (Continuous.intervalIntegrable (continuous_mul_inv_side_v (R q) hq'.2.1.ne') _ _)
        (Continuous.intervalIntegrable
          (continuous_sum_inv_side_v P R fun p hp => (hP' p hp).2.1.ne') _ _)
        (Continuous.intervalIntegrable (continuous_mul_inv_side_v (R q) hq'.1.ne) _ _)
        (Continuous.intervalIntegrable
          (continuous_sum_inv_side_v P R fun p hp => (hP' p hp).1.ne) _ _),
      rectBdry_const_mul (R q) (fun s => (s - q)⁻¹),
      rectBdry_inv_sub hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2, ih hP']
    ring

/-- A horizontal side of a function continuous on the closed rectangle is interval integrable. -/
theorem intervalIntegrable_side_h {g : ℂ → ℂ} {a b c d e : ℝ}
    (hg : ContinuousOn g (Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d)))
    (he : e ∈ Set.uIcc c d) : IntervalIntegrable (fun x : ℝ => g (x + e * I)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hg.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
  intro x hx
  rw [Complex.mem_reProdIm]
  exact ⟨by simpa using hx, by simpa using he⟩

/-- A vertical side of a function continuous on the closed rectangle is interval integrable. -/
theorem intervalIntegrable_side_v {g : ℂ → ℂ} {a b c d e : ℝ}
    (hg : ContinuousOn g (Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d)))
    (he : e ∈ Set.uIcc a b) : IntervalIntegrable (fun y : ℝ => g (e + y * I)) volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hg.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
  intro y hy
  rw [Complex.mem_reProdIm]
  exact ⟨by simpa using he, by simpa using hy⟩

/-- **S4, the residue theorem for simple poles on a rectangle, given the principal parts.** Let `P` be a finite set of points
strictly inside `[a, b] × [c, d]`, `R : ℂ → ℂ` the residues, and `g` complex differentiable on the closed
rectangle. If `f(s) = ∑_{p∈P} R(p)/(s - p) + g(s)` at every point of the closed rectangle outside `P`,
then `∮_{∂([a,b]×[c,d])} f = 2πi ∑_{p∈P} R(p)`. -/
theorem rectBdry_residues {a b c d : ℝ} {f g : ℂ → ℂ} (P : Finset ℂ) (R : ℂ → ℂ)
    (hP : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : DifferentiableOn ℂ g (Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d)))
    (hfg : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ∉ P →
      f s = ∑ p ∈ P, R p * (s - p)⁻¹ + g s) :
    rectBdry f a b c d = 2 * π * I * ∑ p ∈ P, R p := by
  have hc' : c ∈ Set.uIcc c d := Set.left_mem_uIcc
  have hd' : d ∈ Set.uIcc c d := Set.right_mem_uIcc
  have ha' : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hb' : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have hcong : rectBdry f a b c d =
      rectBdry (fun s => ∑ p ∈ P, R p * (s - p)⁻¹ + g s) a b c d := by
    apply rectBdry_congr
    · intro x hx
      refine hfg _ ?_ ?_
      · rw [Complex.mem_reProdIm]
        exact ⟨by simpa using hx, by simp⟩
      · intro hmem
        have := (hP _ hmem).2.2.1
        simp at this
    · intro x hx
      refine hfg _ ?_ ?_
      · rw [Complex.mem_reProdIm]
        exact ⟨by simpa using hx, by simp⟩
      · intro hmem
        have := (hP _ hmem).2.2.2
        simp at this
    · intro y hy
      refine hfg _ ?_ ?_
      · rw [Complex.mem_reProdIm]
        exact ⟨by simp, by simpa using hy⟩
      · intro hmem
        have := (hP _ hmem).2.1
        simp at this
    · intro y hy
      refine hfg _ ?_ ?_
      · rw [Complex.mem_reProdIm]
        exact ⟨by simp, by simpa using hy⟩
      · intro hmem
        have := (hP _ hmem).1
        simp at this
  have hgc := hg.continuousOn
  rw [hcong,
    rectBdry_add (f := fun s => ∑ p ∈ P, R p * (s - p)⁻¹) (g := g)
      (Continuous.intervalIntegrable
        (continuous_sum_inv_side_h P R fun p hp => (hP p hp).2.2.1.ne) _ _)
      (intervalIntegrable_side_h hgc hc')
      (Continuous.intervalIntegrable
        (continuous_sum_inv_side_h P R fun p hp => (hP p hp).2.2.2.ne') _ _)
      (intervalIntegrable_side_h hgc hd')
      (Continuous.intervalIntegrable
        (continuous_sum_inv_side_v P R fun p hp => (hP p hp).2.1.ne') _ _)
      (intervalIntegrable_side_v hgc hb')
      (Continuous.intervalIntegrable
        (continuous_sum_inv_side_v P R fun p hp => (hP p hp).1.ne) _ _)
      (intervalIntegrable_side_v hgc ha'),
    rectBdry_sum_inv P R hP, rectBdry_eq_zero hg, add_zero]

end MPCClean

#print axioms MPCClean.perronSum_nonneg
#print axioms MPCClean.perronIntegrand_eq_LSeries
#print axioms MPCClean.norm_perronIntegrand_le
#print axioms MPCClean.integrable_perronIntegrand
#print axioms MPCClean.psiOne_eq_integral_perronIntegrand
#print axioms MPCClean.integral_compl_Ioc_inv_one_add_sq
#print axioms MPCClean.pi_sub_two_arctan_le
#print axioms MPCClean.psiOne_perron_trunc
#print axioms MPCClean.rectBdry_eq_zero
#print axioms MPCClean.rectBdry_const_mul
#print axioms MPCClean.rectBdry_add
#print axioms MPCClean.rectBdry_congr
#print axioms MPCClean.integral_log_deriv
#print axioms MPCClean.side_h_ne_zero
#print axioms MPCClean.side_v_ne_zero
#print axioms MPCClean.continuous_inv_side_h
#print axioms MPCClean.continuous_inv_side_v
#print axioms MPCClean.continuous_mul_inv_side_h
#print axioms MPCClean.continuous_mul_inv_side_v
#print axioms MPCClean.continuous_sum_inv_side_h
#print axioms MPCClean.continuous_sum_inv_side_v
#print axioms MPCClean.integral_side_h
#print axioms MPCClean.integral_side_right
#print axioms MPCClean.integral_side_left
#print axioms MPCClean.log_sub_log_neg_of_im_pos
#print axioms MPCClean.log_sub_log_neg_of_im_neg
#print axioms MPCClean.rectBdry_inv_sub
#print axioms MPCClean.rectBdry_sum_inv
#print axioms MPCClean.intervalIntegrable_side_h
#print axioms MPCClean.intervalIntegrable_side_v
#print axioms MPCClean.rectBdry_residues
