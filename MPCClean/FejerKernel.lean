import Mathlib
import MPCClean.FejerTauber

/-!
# Angle 13 step 15 (run 25): the Fejér kernel integral K1

Proves `FejerKernelIntegralStatement` (`FejerTauber.lean`):
`∫_{t>0} (sin κt / t)² dt = πκ/2` for `κ > 0` (`fejerKernelIntegral_holds`). Mathlib v4.36.0 has
no Dirichlet or Fejér integral (run 24 name probe), so the proof is self-contained.

Route (all integrands are nonnegative, so every step is an absolutely convergent integral):

* `lap_integral_mul_exp`: `∫_{y>0} y e^{-ty} dy = 1/t²` for `t > 0`;
* `lap_integral_exp_sin_sq`: `∫_{t>0} e^{-yt} sin² t dt = 2/(y(y² + 4))` for `y > 0`, from the
  explicit primitive `-e^{-yt}(1/(2y) + (2 sin 2t - y cos 2t)/(2(y² + 4)))`;
* `lap_integral_two_div`: `∫_{y>0} 2/(y² + 4) dy = π/2` (primitive `arctan(y/2)`);
* `integrable_lapF` and Fubini (`integral_integral_swap`) for
  `F(t, y) = sin² t · y e^{-ty}` on `(0, ∞)²`, which give `∫_{t>0} (sin t/t)² dt = π/2`
  (`integral_fejerKer_one`);
* the scaling `(sin κt/t)² = κ² (sin(κt)/(κt))²` and `t ↦ κt` (`fejerKer_eq_scale`).

This is classical (it is equivalent to Dirichlet's integral). A Lean 4 formalization by a
different route (differentiation under the integral sign) is Goldberg–Vinciguerra,
arXiv 2608.07366, outside Mathlib. Nothing here bears on `AvgPairHyp η` (the core barrier).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## `∫_{y>0} y e^{-ty} dy = 1/t²` -/

/-- Primitive of `y ↦ y e^{-ty}`: `-(ty + 1) e^{-ty} / t²`. -/
noncomputable def lapPrimA (t y : ℝ) : ℝ := -((t * y + 1) * Real.exp (-(t * y))) / t ^ 2

theorem hasDerivAt_lapPrimA {t : ℝ} (ht : t ≠ 0) (y : ℝ) :
    HasDerivAt (lapPrimA t) (y * Real.exp (-(t * y))) y := by
  have h1 : HasDerivAt (fun x : ℝ => t * x + 1) (t * 1) y :=
    ((hasDerivAt_id' y).const_mul t).add_const 1
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(t * x))) (Real.exp (-(t * y)) * -(t * 1)) y :=
    ((hasDerivAt_id' y).const_mul t).neg.exp
  have h3 := ((h1.mul h2).neg).div_const (t ^ 2)
  refine h3.congr_deriv ?_
  first | (field_simp; done) | (field_simp; ring)

theorem tendsto_lapPrimA {t : ℝ} (ht : 0 < t) : Tendsto (lapPrimA t) atTop (𝓝 0) := by
  have hs : Tendsto (fun y : ℝ => t * y) atTop atTop := tendsto_id.const_mul_atTop ht
  have h1 : Tendsto (fun y : ℝ => (t * y) ^ 1 * Real.exp (-(t * y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs
  have h2 : Tendsto (fun y : ℝ => Real.exp (-(t * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have h3 := ((h1.add h2).div_const (t ^ 2)).neg
  rw [add_zero, zero_div, neg_zero] at h3
  refine h3.congr (fun y => ?_)
  unfold lapPrimA
  ring

theorem lap_integrableOn_mul_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => y * Real.exp (-(t * y))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_lapPrimA ht.ne' 0).continuousAt.continuousWithinAt
    (fun y _ => hasDerivAt_lapPrimA ht.ne' y)
    (fun y hy => mul_nonneg (le_of_lt hy) (Real.exp_pos _).le) (tendsto_lapPrimA ht)

/-- `∫_{y>0} y e^{-ty} dy = 1/t²` for `t > 0`. -/
theorem lap_integral_mul_exp {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-(t * y)) = 1 / t ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_lapPrimA ht.ne' 0).continuousAt.continuousWithinAt
    (fun y _ => hasDerivAt_lapPrimA ht.ne' y)
    (fun y hy => mul_nonneg (le_of_lt hy) (Real.exp_pos _).le) (tendsto_lapPrimA ht)]
  simp only [lapPrimA, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
  ring

/-! ## `∫_{t>0} e^{-yt} sin² t dt = 2/(y(y² + 4))` -/

/-- Primitive of `t ↦ e^{-yt} sin² t`:
`-e^{-yt} (1/(2y) + (2 sin 2t - y cos 2t)/(2(y² + 4)))`. -/
noncomputable def lapPrimB (y t : ℝ) : ℝ :=
  -(Real.exp (-(y * t)) *
    (1 / (2 * y) + (2 * Real.sin (2 * t) - y * Real.cos (2 * t)) / (2 * (y ^ 2 + 4))))

theorem fejer_sin_sq_eq (t : ℝ) : Real.sin t ^ 2 = 1 / 2 - Real.cos (2 * t) / 2 := by
  rw [Real.cos_two_mul]
  linear_combination Real.sin_sq_add_cos_sq t

theorem hasDerivAt_lapPrimB {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (lapPrimB y) (Real.exp (-(y * t)) * Real.sin t ^ 2) t := by
  have h0 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(y * x))) (Real.exp (-(y * t)) * -(y * 1)) t :=
    ((hasDerivAt_id' t).const_mul y).neg.exp
  have hS := h0.sin
  have hC := h0.cos
  have hB := (((hS.const_mul 2).sub (hC.const_mul y)).div_const (2 * (y ^ 2 + 4))).const_add
    (1 / (2 * y))
  have h := (hE.mul hB).neg
  refine h.congr_deriv ?_
  have hy4 : y ^ 2 + 4 ≠ 0 := by positivity
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
  rw [fejer_sin_sq_eq t]
  first | (field_simp; done) | (field_simp; ring)

theorem tendsto_lapPrimB {y : ℝ} (hy : 0 < y) : Tendsto (lapPrimB y) atTop (𝓝 0) := by
  have hE : Tendsto (fun t : ℝ => Real.exp (-(y * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hy)
  have hES : Tendsto (fun t : ℝ => Real.exp (-(y * t)) * Real.sin (2 * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hE
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hEC : Tendsto (fun t : ℝ => Real.exp (-(y * t)) * Real.cos (2 * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hE
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have h := ((hE.const_mul (-(1 / (2 * y)))).sub (hES.const_mul (1 / (y ^ 2 + 4)))).add
    (hEC.const_mul (y / (2 * (y ^ 2 + 4))))
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr (fun t => ?_)
  have hy0 : y ≠ 0 := hy.ne'
  have hy4 : y ^ 2 + 4 ≠ 0 := by positivity
  unfold lapPrimB
  first | (field_simp; done) | (field_simp; ring)

/-- `∫_{t>0} e^{-yt} sin² t dt = 2/(y(y² + 4))` for `y > 0`. -/
theorem lap_integral_exp_sin_sq {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(y * t)) * Real.sin t ^ 2 = 2 / (y * (y ^ 2 + 4)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_lapPrimB hy.ne' 0).continuousAt.continuousWithinAt
    (fun t _ => hasDerivAt_lapPrimB hy.ne' t)
    (fun t _ => by positivity) (tendsto_lapPrimB hy)]
  have hy0 : y ≠ 0 := hy.ne'
  have hy4 : y ^ 2 + 4 ≠ 0 := by positivity
  simp only [lapPrimB, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul]
  first | (field_simp; done) | (field_simp; ring)

/-! ## `∫_{y>0} 2/(y² + 4) dy = π/2` -/

theorem lap_hasDerivAt_arctan_half (y : ℝ) :
    HasDerivAt (fun x : ℝ => Real.arctan (x / 2)) (2 / (y ^ 2 + 4)) y := by
  have h := (Real.hasDerivAt_arctan (y / 2)).comp y ((hasDerivAt_id' y).div_const 2)
  refine h.congr_deriv ?_
  have h1 : (1 : ℝ) + (y / 2) ^ 2 ≠ 0 := by positivity
  have h2 : y ^ 2 + 4 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

theorem lap_integral_two_div : ∫ y in Ioi (0 : ℝ), 2 / (y ^ 2 + 4) = π / 2 := by
  have hlim : Tendsto (fun x : ℝ => Real.arctan (x / 2)) atTop (𝓝 (π / 2)) := by
    have h1 : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun t ht => by linarith⟩)
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (lap_hasDerivAt_arctan_half 0).continuousAt.continuousWithinAt
    (fun y _ => lap_hasDerivAt_arctan_half y) (fun y _ => by positivity) hlim]
  simp only [zero_div, Real.arctan_zero, sub_zero]

/-! ## Fubini on `(0, ∞)²` -/

/-- `f ≡ 1` meets the growth condition with `C₀ = 3`. -/
theorem logSqBounded_one : LogSqBounded 3 (fun _ => (1 : ℝ)) := by
  unfold LogSqBounded
  refine ⟨measurable_const, fun t ht => ⟨zero_le_one, ?_⟩⟩
  show (1 : ℝ) ≤ 3 * Real.log (t + 2) ^ 2
  have h2 : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h3 := Real.log_two_gt_d9
  have h4 : (0.6931471803 : ℝ) ≤ Real.log (t + 2) := by linarith
  nlinarith [mul_self_nonneg (Real.log (t + 2) - 0.6931471803)]

/-- The Fubini integrand `F(t, y) = sin² t · y e^{-ty}`. -/
noncomputable def lapF (t y : ℝ) : ℝ := Real.sin t ^ 2 * (y * Real.exp (-(t * y)))

theorem lapF_nonneg {t y : ℝ} (hy : 0 ≤ y) : 0 ≤ lapF t y :=
  mul_nonneg (sq_nonneg _) (mul_nonneg hy (Real.exp_pos _).le)

theorem continuous_lapF : Continuous (Function.uncurry lapF) := by
  show Continuous fun p : ℝ × ℝ => Real.sin p.1 ^ 2 * (p.2 * Real.exp (-(p.1 * p.2)))
  fun_prop

/-- Inner integral in `y`: `∫_{y>0} F(t, y) dy = (sin t/t)²` for `t > 0`. -/
theorem integral_lapF_y {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), lapF t y = fejerKer 1 t := by
  unfold lapF
  rw [integral_const_mul, lap_integral_mul_exp ht]
  unfold fejerKer
  rw [one_mul]
  ring

theorem integral_norm_lapF_y {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), ‖lapF t y‖ = fejerKer 1 t := by
  rw [← integral_lapF_y ht]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact Real.norm_of_nonneg (lapF_nonneg (le_of_lt hy))

/-- Inner integral in `t`: `∫_{t>0} F(t, y) dt = 2/(y² + 4)` for `y > 0`. -/
theorem integral_lapF_t {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), lapF t y = 2 / (y ^ 2 + 4) := by
  have e : ∀ t : ℝ, lapF t y = y * (Real.exp (-(y * t)) * Real.sin t ^ 2) := by
    intro t
    unfold lapF
    rw [mul_comm t y]
    ring
  simp only [e]
  rw [integral_const_mul, lap_integral_exp_sin_sq hy, mul_div_assoc',
    mul_div_mul_left _ _ hy.ne']

theorem integrable_lapF :
    Integrable (Function.uncurry lapF)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff continuous_lapF.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Integrable.const_mul (lap_integrableOn_mul_exp ht) (Real.sin t ^ 2)
  · have hK : IntegrableOn (fun t => fejerKer 1 t * 1) (Ioi (0 : ℝ)) :=
      fejer_integrableOn logSqBounded_one 1
    refine Integrable.congr hK ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_one]
    exact (integral_norm_lapF_y ht).symm

/-- `∫_{t>0} (sin t / t)² dt = π/2`. -/
theorem integral_fejerKer_one : ∫ t in Ioi (0 : ℝ), fejerKer 1 t = π / 2 := by
  have hswap := integral_integral_swap integrable_lapF
  have hL : ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), lapF t y
      = ∫ t in Ioi (0 : ℝ), fejerKer 1 t := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_lapF_y ht
  have hR : ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), lapF t y
      = ∫ y in Ioi (0 : ℝ), 2 / (y ^ 2 + 4) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact integral_lapF_t hy
  rw [← hL, hswap, hR, lap_integral_two_div]

/-! ## Scaling: the statement for every `κ > 0` -/

theorem fejerKer_eq_scale {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    fejerKer κ t = κ ^ 2 * fejerKer 1 (κ * t) := by
  unfold fejerKer
  rw [one_mul, div_pow, div_pow, mul_pow, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero 2 hκ)]

/-- **K1**: `∫_{t>0} (sin κt / t)² dt = πκ/2` for every `κ > 0`. -/
theorem fejerKernelIntegral_holds : FejerKernelIntegralStatement := by
  intro κ hκ
  have e : ∀ t : ℝ, fejerKer κ t = κ ^ 2 * fejerKer 1 (κ * t) := fejerKer_eq_scale hκ.ne'
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fejerKer 1) 0 hκ, mul_zero,
    integral_fejerKer_one, smul_eq_mul]
  have hκ0 : κ ≠ 0 := hκ.ne'
  first | (field_simp; done) | (field_simp; ring)

/-- The kernel is integrable on `(0, ∞)` for every `κ` (from `fejer_integrableOn` with `f ≡ 1`). -/
theorem integrableOn_fejerKer (κ : ℝ) : IntegrableOn (fejerKer κ) (Ioi (0 : ℝ)) := by
  have h := fejer_integrableOn logSqBounded_one κ
  simpa only [mul_one] using h

end MPCClean

#print axioms MPCClean.hasDerivAt_lapPrimA
#print axioms MPCClean.tendsto_lapPrimA
#print axioms MPCClean.lap_integrableOn_mul_exp
#print axioms MPCClean.lap_integral_mul_exp
#print axioms MPCClean.fejer_sin_sq_eq
#print axioms MPCClean.hasDerivAt_lapPrimB
#print axioms MPCClean.tendsto_lapPrimB
#print axioms MPCClean.lap_integral_exp_sin_sq
#print axioms MPCClean.lap_hasDerivAt_arctan_half
#print axioms MPCClean.lap_integral_two_div
#print axioms MPCClean.logSqBounded_one
#print axioms MPCClean.lapF_nonneg
#print axioms MPCClean.continuous_lapF
#print axioms MPCClean.integral_lapF_y
#print axioms MPCClean.integral_norm_lapF_y
#print axioms MPCClean.integral_lapF_t
#print axioms MPCClean.integrable_lapF
#print axioms MPCClean.integral_fejerKer_one
#print axioms MPCClean.fejerKer_eq_scale
#print axioms MPCClean.fejerKernelIntegral_holds
#print axioms MPCClean.integrableOn_fejerKer
