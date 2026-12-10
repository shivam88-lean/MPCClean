import MPCClean.SVAvgReduce

/-!
# Angle 13 step 12 (run 22): the model main term of `A(Y, Δ)`

The asymptotic clause `AvgBlockMain θ` (`SVAvgReduce.lean`) compares
`A(Y, Δ) = ∫₀^Δ ∫_{Y/2}^Y f(y, δy)² dy dδ` with the same average of the model density
`m(y, h) = h(log(y/h) + 1)`, whose primitive in `y` is the main term `ht log(t/h)` of `J(t, h)`.
On the line `h = δy` the model is `m(y, δy) = δy(log(1/δ) + 1)`, so its average separates.

Proved here (calculus only; no arithmetic input):

* `svModel_line`: `m(y, δy) = δy(log(1/δ) + 1)` for `y ≠ 0`.
* `integral_sub_mul_log`: `∫₀^Δ (δ - δ log δ) dδ = (3/4)Δ² - (Δ/2)(Δ log Δ)` for `Δ ≥ 0`.
* `integral_mul_log_inv_add`: `∫₀^Δ δ(log(1/δ) + 1) dδ = (Δ²/2) log(1/Δ) + (3/4)Δ²`.
* `svModel_avg`, **the model main term**: for `Y > 0` and `Δ ≥ 0`,
  `∫₀^Δ ∫_{Y/2}^Y m(y, δy) dy dδ = (3/16) Δ²Y² log(1/Δ) + (9/32) Δ²Y²`.

So the main term `(3/16) Δ²Y² log(1/Δ)` of `AvgBlockMain θ` is the model average up to
`(9/32) Δ²Y²`, which is `o(Δ²Y² log Y)`. Nothing here is new mathematics, and nothing here bears on
whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-- The model density `m(y, h) = h(log(y/h) + 1)`. For `h > 0` its primitive
`∫₀^t m(y, h) dy` is `ht log(t/h)`, the main term of `J(t, h)` in `ContVarAsymp θ`. -/
noncomputable def svModel (y h : ℝ) : ℝ := h * (Real.log (y / h) + 1)

/-- On the line `h = δy` (`y ≠ 0`): `m(y, δy) = δy(log(1/δ) + 1)`. -/
theorem svModel_line {y : ℝ} (hy : y ≠ 0) (δ : ℝ) :
    svModel y (δ * y) = δ * y * (Real.log (1 / δ) + 1) := by
  unfold svModel
  rw [show y / (δ * y) = 1 / δ by rw [mul_comm δ y, ← div_div, div_self hy]]

/-- `∫₀^Δ (δ - δ log δ) dδ = (3/4)Δ² - (Δ/2)(Δ log Δ)` for `Δ ≥ 0` (the antiderivative
`(3/4)x² - (x/2)(x log x)` is continuous at `0`). -/
theorem integral_sub_mul_log {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ δ in (0 : ℝ)..Δ, (δ - δ * Real.log δ) = 3 / 4 * Δ ^ 2 - Δ / 2 * (Δ * Real.log Δ) := by
  have hF : ∀ x ∈ Set.Ioo (0 : ℝ) Δ,
      HasDerivAt (fun x : ℝ => 3 / 4 * x ^ 2 - x / 2 * (x * Real.log x))
        (x - x * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h4 := (h3.const_mul (3 / 4)).sub (h2.mul h1)
    convert h4 using 1
    rw [mul_inv_cancel₀ hx0]
    ring
  have hcont : ContinuousOn (fun x : ℝ => 3 / 4 * x ^ 2 - x / 2 * (x * Real.log x))
      (Set.Icc 0 Δ) :=
    ((continuous_const.mul (continuous_pow 2)).sub
      ((continuous_id.div_const 2).mul Real.continuous_mul_log)).continuousOn
  have hint : IntervalIntegrable (fun x : ℝ => x - x * Real.log x) MeasureTheory.volume 0 Δ :=
    (continuous_id.sub Real.continuous_mul_log).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΔ hcont hF hint]
  ring

/-- `∫₀^Δ δ(log(1/δ) + 1) dδ = (Δ²/2) log(1/Δ) + (3/4)Δ²` for `Δ ≥ 0`. -/
theorem integral_mul_log_inv_add {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ δ in (0 : ℝ)..Δ, δ * (Real.log (1 / δ) + 1)
      = Δ ^ 2 / 2 * Real.log (1 / Δ) + 3 / 4 * Δ ^ 2 := by
  have e : (fun δ : ℝ => δ * (Real.log (1 / δ) + 1)) = fun δ => δ - δ * Real.log δ := by
    funext δ
    rw [one_div, Real.log_inv]
    ring
  rw [e, integral_sub_mul_log hΔ, one_div, Real.log_inv]
  ring

/-- **The model main term**: for `Y > 0` and `Δ ≥ 0`,
`∫₀^Δ ∫_{Y/2}^Y m(y, δy) dy dδ = (3/16) Δ²Y² log(1/Δ) + (9/32) Δ²Y²`. -/
theorem svModel_avg {Y Δ : ℝ} (hY : 0 < Y) (hΔ : 0 ≤ Δ) :
    ∫ δ in (0 : ℝ)..Δ, ∫ y in (Y / 2)..Y, svModel y (δ * y)
      = 3 / 16 * Δ ^ 2 * Y ^ 2 * Real.log (1 / Δ) + 9 / 32 * Δ ^ 2 * Y ^ 2 := by
  have hYh : Y / 2 ≤ Y := by linarith
  have hinner : ∀ δ : ℝ, ∫ y in (Y / 2)..Y, svModel y (δ * y)
      = 3 / 8 * Y ^ 2 * (δ * (Real.log (1 / δ) + 1)) := by
    intro δ
    have e : ∀ y ∈ Set.uIcc (Y / 2) Y,
        svModel y (δ * y) = δ * (Real.log (1 / δ) + 1) * y := by
      intro y hy
      rw [Set.uIcc_of_le hYh] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [svModel_line hy0.ne']
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [hinner]
  rw [intervalIntegral.integral_const_mul, integral_mul_log_inv_add hΔ]
  ring

end MPCClean

#print axioms MPCClean.svModel_line
#print axioms MPCClean.integral_sub_mul_log
#print axioms MPCClean.integral_mul_log_inv_add
#print axioms MPCClean.svModel_avg
