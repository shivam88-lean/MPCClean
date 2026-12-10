import MPCClean.SVDyadic

/-!
# Angle 13 step 11 (run 21): the unsmoothing step of the Saffari–Vaughan passage

`SVUnsmoothStatement` (`SVPieces.lean`) asks that the averaged block asymptotic
`AvgBlockAsymp θ`, about `A(Y, Δ) = ∫₀^Δ B(Y, δ) dδ`, give the block asymptotic `BlockAsymp θ`,
about `B(Y, Δ) = ∫_{Y/2}^Y f(y, Δy)² dy` itself (`f(y, h) = ψ(y + h) - ψ(y) - h`). This file
proves it (`svUnsmooth_holds`).

Proved here:

* `measurable_svB`, `svB_intervalIntegrable`: `δ ↦ B(Y, δ)` is measurable (a parametric integral
  of the jointly measurable `(δ, y) ↦ f(y, δy)²`, `StronglyMeasurable.integral_prod_right`) and
  bounded on `[0, D]` by `(Y/2)(ψ(Y + DY) + DY)²`, so it is interval integrable on every
  `[a, b] ⊆ [0, ∞)`. So `svA` is a genuine integral, not Mathlib's junk value `0` (the caveat in
  `SVPieces.lean`).
* `shift_term_eq`, `shift_avg_eq`: the exact substitutions. With `δ' = (δ - Δ)/(1 + Δ)`,
  `∫_{Y/2}^Y f((1 + Δ)y, δ'(1 + Δ)y)² dy = (1 + Δ)⁻¹ B((1 + Δ)Y, δ')` (`w = (1 + Δ)y`), and
  `∫_Δ^{Δ(1+η)} (1 + Δ)⁻¹ B(Y', (δ - Δ)/(1 + Δ)) dδ = A(Y', ηΔ/(1 + Δ))`.
* `block_sandwich`, `avg_sandwich`: by `winDev_shift`, `f(y, Δy) = u - v` with `u = f(y, δy)`,
  `v = f(y(1 + Δ), (δ - Δ)y)`, and for every real `t`,
  `t(u - v)² ≤ t(1 + t)u² + (1 + t)v²` and `t(1 - t)u² - (1 - t)v² ≤ t(u - v)²`
  (the differences are `(tu ± v)²`). Integrating over `y ∈ [Y/2, Y]` and then over
  `δ ∈ [Δ, Δ(1 + η)]` gives, for `t > 0`,
  `tηΔ·B(Y, Δ) ≤ t(1 + t)(A(Y, Δ(1 + η)) - A(Y, Δ)) + (1 + t) A((1 + Δ)Y, ηΔ/(1 + Δ))` and the
  matching lower bound. No Cauchy–Schwarz or Minkowski step is needed.
* `unsmooth_combine`, `main_term_bound`, `shifted_upper`: the bookkeeping. With `η = t²`, the
  main terms of `AvgBlockAsymp` give `(3/8)ΔY² log(1/Δ)` up to `O(t ΔY² log Y + ΔY²)`, the
  shifted term is `O(C t⁴ Δ² Y² log Y)` by the upper bound in `AvgBlockAsymp`, and the errors are
  `O(ε₁ t⁻² ΔY² log Y)`; `t = ε/(ε + 5 + 12C)` and `ε₁ = εt²/30` make the total at most
  `ε ΔY² log Y` once `log Y ≥ 9/(2ε)` and `(log Y)⁴ ≤ Y`.
* `svUnsmooth_holds : SVUnsmoothStatement`, and the upper bound of `BlockAsymp θ` with constant
  `12 max(C, 0)` (from `η = t = 1`).

`fNearOne_of_avgPair_sv_one` is the backbone with one Saffari–Vaughan step left
(`SVAvgStatement`, proved in run 23: `svAvg_holds` in `SVAvgMain.lean`), plus `GMConverseStatement`, RH inside `FNearOne` and the open hypothesis
`AvgPairHyp η`.

This is the unsmoothing step of Chan's proof of his Theorem 2.1 (arXiv math/0206292, under RH
there, by Cauchy–Schwarz), at leading order and without RH; here the elementary inequality
`2|uv| ≤ tu² + v²/t` replaces Cauchy–Schwarz. "Without RH" describes the implication only: the
bound on the shifted term at small scales, which Chan takes from RH-type estimates, is here the
upper-bound clause of `AvgBlockAsymp θ`, which `SVAvgStatement` must supply (RH sits inside
`FNearOne` in the backbone anyway). Nothing here is new mathematics, and nothing here bears on
whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## Integrability in `δ` -/

/-- A measurable function bounded on `[a, b]` is interval integrable there. -/
theorem svIntervalIntegrable_of_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hf : Measurable f)
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
    (MeasureTheory.ae_of_all _ (fun x hx => ?_))
  rw [Real.norm_eq_abs]
  exact hM x hx

/-- For `0 ≤ δ ≤ D` and `0 ≤ y ≤ W`: `g_δ(y) ≤ (ψ(W + DW) + DW)²`. -/
theorem relSq_le_of_le {δ D y W : ℝ} (hδ0 : 0 ≤ δ) (hδD : δ ≤ D) (hy0 : 0 ≤ y) (hyW : y ≤ W) :
    relSq δ y ≤ (Chebyshev.psi (W + D * W) + D * W) ^ 2 := by
  have hdy0 : 0 ≤ δ * y := mul_nonneg hδ0 hy0
  have hdyW : δ * y ≤ D * W := mul_le_mul hδD hyW hy0 (le_trans hδ0 hδD)
  have hm1 : Chebyshev.psi y ≤ Chebyshev.psi (y + δ * y) := Chebyshev.psi_mono (by linarith)
  have hm2 : Chebyshev.psi (y + δ * y) ≤ Chebyshev.psi (W + D * W) :=
    Chebyshev.psi_mono (by linarith)
  have hp0 : 0 ≤ Chebyshev.psi y := Chebyshev.psi_nonneg y
  show (Chebyshev.psi (y + δ * y) - Chebyshev.psi y - δ * y) ^ 2
      ≤ (Chebyshev.psi (W + D * W) + D * W) ^ 2
  exact sq_le_sq' (by linarith) (by linarith)

theorem svB_nonneg {Y : ℝ} (hY : 0 ≤ Y) (δ : ℝ) : 0 ≤ svB Y δ := by
  rw [svB_eq_relSq]
  exact relSq_integral_nonneg (by linarith)

/-- `B(Y, 0) = 0`. -/
theorem svB_zero (Y : ℝ) : svB Y 0 = 0 := by
  have e : ∀ y : ℝ, relSq 0 y = 0 := by
    intro y
    show (Chebyshev.psi (y + 0 * y) - Chebyshev.psi y - 0 * y) ^ 2 = 0
    simp
  rw [svB_eq_relSq]
  simp only [e, intervalIntegral.integral_zero]

/-- For `Y ≥ 0` and `0 ≤ δ ≤ D`: `B(Y, δ) ≤ (Y/2)(ψ(Y + DY) + DY)²`. -/
theorem svB_le_of_le {Y δ D : ℝ} (hY : 0 ≤ Y) (hδ0 : 0 ≤ δ) (hδD : δ ≤ D) :
    svB Y δ ≤ Y / 2 * (Chebyshev.psi (Y + D * Y) + D * Y) ^ 2 := by
  rw [svB_eq_relSq]
  have hYh : Y / 2 ≤ Y := by linarith
  have hint : IntervalIntegrable (relSq δ) MeasureTheory.volume (Y / 2) Y :=
    relSq_intervalIntegrable hδ0 (by linarith) hY
  have h1 : ∫ y in (Y / 2)..Y, relSq δ y
      ≤ ∫ _ in (Y / 2)..Y, (Chebyshev.psi (Y + D * Y) + D * Y) ^ 2 :=
    intervalIntegral.integral_mono_on hYh hint intervalIntegrable_const
      (fun y hy => relSq_le_of_le hδ0 hδD (by linarith [hy.1]) hy.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have e : Y - Y / 2 = Y / 2 := by ring
  rw [e] at h1
  exact h1

/-- `(δ, y) ↦ f(y, δy)²` is jointly measurable. -/
theorem measurable_uncurry_relSq : Measurable (Function.uncurry relSq) := by
  have e : Function.uncurry relSq = fun p : ℝ × ℝ =>
      (Chebyshev.psi (p.2 + p.1 * p.2) - Chebyshev.psi p.2 - p.1 * p.2) ^ 2 := by
    funext p
    rfl
  rw [e]
  have h1 : Measurable fun p : ℝ × ℝ => p.1 * p.2 := measurable_fst.mul measurable_snd
  have h2 : Measurable fun p : ℝ × ℝ => p.2 + p.1 * p.2 := measurable_snd.add h1
  exact (((measurable_psi.comp h2).sub (measurable_psi.comp measurable_snd)).sub h1).pow_const 2

/-- `δ ↦ B(Y, δ)` is measurable (`Y ≥ 0`): a parametric integral of a jointly measurable
function. -/
theorem measurable_svB {Y : ℝ} (hY : 0 ≤ Y) : Measurable (svB Y) := by
  have hYh : Y / 2 ≤ Y := by linarith
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict (Set.Ioc (Y / 2) Y))
    measurable_uncurry_relSq.stronglyMeasurable
  have e : svB Y = fun δ =>
      ∫ y, relSq δ y ∂(MeasureTheory.volume.restrict (Set.Ioc (Y / 2) Y)) := by
    funext δ
    rw [svB_eq_relSq, intervalIntegral.integral_of_le hYh]
  rw [e]
  exact h.measurable

/-- `δ ↦ B(Y, δ)` is interval integrable on every `[a, b] ⊆ [0, ∞)` (`Y ≥ 0`). -/
theorem svB_intervalIntegrable {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (svB Y) MeasureTheory.volume a b := by
  refine svIntervalIntegrable_of_bound (M := Y / 2 * (Chebyshev.psi (Y + b * Y) + b * Y) ^ 2)
    hab (measurable_svB hY) ?_
  intro δ hδ
  rw [abs_of_nonneg (svB_nonneg hY δ)]
  exact svB_le_of_le hY (le_trans ha hδ.1) hδ.2

theorem svA_nonneg {Y Δ : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) : 0 ≤ svA Y Δ := by
  unfold svA
  exact intervalIntegral.integral_nonneg hΔ (fun δ _ => svB_nonneg hY δ)

/-- `y ↦ g_δ(cy)` is interval integrable on `[a, b] ⊆ [0, ∞)` (`δ, c ≥ 0`). -/
theorem relSq_comp_intervalIntegrable {δ c a b : ℝ} (hδ0 : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (fun y => relSq δ (c * y)) MeasureTheory.volume a b := by
  refine svIntervalIntegrable_of_bound
    (M := (Chebyshev.psi (c * b + δ * (c * b)) + δ * (c * b)) ^ 2) hab ?_ ?_
  · exact (measurable_relSq δ).comp (measurable_id.const_mul c)
  · intro y hy
    rw [abs_of_nonneg (relSq_nonneg δ _)]
    exact relSq_le hδ0 (mul_nonneg hc (le_trans ha hy.1)) (mul_le_mul_of_nonneg_left hy.2 hc)

/-- `δ ↦ (1 + Δ)⁻¹ B(Y, (δ - Δ)/(1 + Δ))` is interval integrable on `[Δ, Δ(1 + η)]`. -/
theorem svB_shift_intervalIntegrable {Y Δ η : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    IntervalIntegrable (fun δ => (1 + Δ)⁻¹ * svB Y ((δ - Δ) / (1 + Δ))) MeasureTheory.volume
      Δ (Δ * (1 + η)) := by
  have h1Δ : (0 : ℝ) < 1 + Δ := by linarith
  have hab : Δ ≤ Δ * (1 + η) := by nlinarith [mul_nonneg hΔ hη]
  refine svIntervalIntegrable_of_bound
    (M := (1 + Δ)⁻¹ * (Y / 2 * (Chebyshev.psi (Y + η * Δ * Y) + η * Δ * Y) ^ 2)) hab ?_ ?_
  · exact ((measurable_svB hY).comp ((measurable_id.sub_const Δ).div_const (1 + Δ))).const_mul _
  · intro δ hδ
    have hx0 : 0 ≤ (δ - Δ) / (1 + Δ) := div_nonneg (by linarith [hδ.1]) h1Δ.le
    have hx1 : (δ - Δ) / (1 + Δ) ≤ η * Δ := by
      have h2 : (δ - Δ) / (1 + Δ) ≤ δ - Δ := div_le_self (by linarith [hδ.1]) (by linarith)
      have h3 : δ - Δ ≤ η * Δ := by linarith [hδ.2]
      linarith
    have hinv : 0 ≤ (1 + Δ)⁻¹ := inv_nonneg.mpr h1Δ.le
    rw [abs_of_nonneg (mul_nonneg hinv (svB_nonneg hY _))]
    exact mul_le_mul_of_nonneg_left (svB_le_of_le hY hx0 hx1) hinv

/-! ## The exact substitutions -/

/-- `∫_{Y/2}^Y g_{δ'}((1 + Δ)y) dy = (1 + Δ)⁻¹ B((1 + Δ)Y, δ')` (`w = (1 + Δ)y`). -/
theorem shift_term_eq {Y Δ δ' : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ y in (Y / 2)..Y, relSq δ' ((1 + Δ) * y) = (1 + Δ)⁻¹ * svB ((1 + Δ) * Y) δ' := by
  have hc : (1 + Δ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + Δ).ne'
  rw [intervalIntegral.integral_comp_mul_left (relSq δ') hc, smul_eq_mul, svB_eq_relSq,
    mul_div_assoc]

/-- `∫_Δ^{Δ(1+η)} (1 + Δ)⁻¹ B(Y', (δ - Δ)/(1 + Δ)) dδ = A(Y', ηΔ/(1 + Δ))`. -/
theorem shift_avg_eq {Y' Δ η : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ δ in Δ..(Δ * (1 + η)), (1 + Δ)⁻¹ * svB Y' ((δ - Δ) / (1 + Δ))
      = svA Y' (η * Δ / (1 + Δ)) := by
  have hc : (1 + Δ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + Δ).ne'
  have h1 : (∫ δ in Δ..(Δ * (1 + η)), svB Y' ((δ - Δ) / (1 + Δ)))
      = ∫ x in (Δ - Δ)..(Δ * (1 + η) - Δ), svB Y' (x / (1 + Δ)) :=
    intervalIntegral.integral_comp_sub_right (fun x => svB Y' (x / (1 + Δ))) Δ
  have h2 : (∫ x in (Δ - Δ)..(Δ * (1 + η) - Δ), svB Y' (x / (1 + Δ)))
      = (1 + Δ) • ∫ x in (Δ - Δ) / (1 + Δ)..(Δ * (1 + η) - Δ) / (1 + Δ), svB Y' x :=
    intervalIntegral.integral_comp_div (svB Y') hc
  have e1 : (Δ - Δ) / (1 + Δ) = 0 := by rw [sub_self, zero_div]
  have e2 : (Δ * (1 + η) - Δ) / (1 + Δ) = η * Δ / (1 + Δ) := by ring
  unfold svA
  rw [intervalIntegral.integral_const_mul, h1, h2, e1, e2, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

/-! ## The sandwich -/

/-- For every real `t`: `t(a - b)² ≤ t(1 + t)a² + (1 + t)b²` and
`t(1 - t)a² - (1 - t)b² ≤ t(a - b)²` (the differences are `(ta + b)²` and `(ta - b)²`). -/
theorem sq_sandwich (a b t : ℝ) :
    t * (a - b) ^ 2 ≤ t * (1 + t) * a ^ 2 + (1 + t) * b ^ 2 ∧
    t * (1 - t) * a ^ 2 - (1 - t) * b ^ 2 ≤ t * (a - b) ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (t * a + b)]
  · nlinarith [sq_nonneg (t * a - b)]

/-- The three integrands in terms of `u = f(y, δy)` and `v = f(y(1 + Δ), (δ - Δ)y)`:
`g_Δ(y) = (u - v)²`, `g_δ(y) = u²`, `g_{δ'}((1 + Δ)y) = v²` with `δ' = (δ - Δ)/(1 + Δ)`. -/
theorem relSq_shift (y Δ δ : ℝ) (hΔ : 1 + Δ ≠ 0) :
    relSq Δ y = (winDev y (δ * y) - winDev (y * (1 + Δ)) ((δ - Δ) * y)) ^ 2 ∧
    relSq δ y = winDev y (δ * y) ^ 2 ∧
    relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y) = winDev (y * (1 + Δ)) ((δ - Δ) * y) ^ 2 := by
  refine ⟨?_, rfl, ?_⟩
  · have h := winDev_shift y δ Δ
    have e : winDev y (Δ * y) = winDev y (δ * y) - winDev (y * (1 + Δ)) ((δ - Δ) * y) := by
      linarith
    show winSq (Δ * y) y = _
    rw [winSq_eq_winDev_sq, e]
  · have e : (δ - Δ) / (1 + Δ) * ((1 + Δ) * y) = (δ - Δ) * y := by
      rw [div_mul_eq_mul_div, div_eq_iff hΔ]
      ring
    show winSq ((δ - Δ) / (1 + Δ) * ((1 + Δ) * y)) ((1 + Δ) * y) = _
    rw [winSq_eq_winDev_sq, e, mul_comm (1 + Δ) y]

/-- **The block sandwich** (one `δ`): for `Y ≥ 0`, `0 ≤ Δ ≤ δ` and every real `t`, with
`W = ∫_{Y/2}^Y g_{δ'}((1 + Δ)y) dy`, `δ' = (δ - Δ)/(1 + Δ)`:
`t B(Y, Δ) ≤ t(1 + t) B(Y, δ) + (1 + t) W` and `t(1 - t) B(Y, δ) - (1 - t) W ≤ t B(Y, Δ)`. -/
theorem block_sandwich {Y Δ δ t : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) (hΔδ : Δ ≤ δ) :
    t * svB Y Δ ≤ t * (1 + t) * svB Y δ
        + (1 + t) * ∫ y in (Y / 2)..Y, relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y) ∧
    t * (1 - t) * svB Y δ
        - (1 - t) * ∫ y in (Y / 2)..Y, relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y)
      ≤ t * svB Y Δ := by
  have h1Δ : (0 : ℝ) < 1 + Δ := by linarith
  have hYh : Y / 2 ≤ Y := by linarith
  have hY2 : (0 : ℝ) ≤ Y / 2 := by linarith
  have hδ0 : 0 ≤ δ := le_trans hΔ hΔδ
  have hδ'0 : 0 ≤ (δ - Δ) / (1 + Δ) := div_nonneg (by linarith) h1Δ.le
  have hP : IntervalIntegrable (relSq Δ) MeasureTheory.volume (Y / 2) Y :=
    relSq_intervalIntegrable hΔ hY2 hY
  have hQ : IntervalIntegrable (relSq δ) MeasureTheory.volume (Y / 2) Y :=
    relSq_intervalIntegrable hδ0 hY2 hY
  have hR : IntervalIntegrable (fun y => relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y))
      MeasureTheory.volume (Y / 2) Y :=
    relSq_comp_intervalIntegrable hδ'0 h1Δ.le hY2 hYh
  have hpt : ∀ y, t * relSq Δ y ≤ t * (1 + t) * relSq δ y
        + (1 + t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y) ∧
      t * (1 - t) * relSq δ y - (1 - t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y)
        ≤ t * relSq Δ y := by
    intro y
    obtain ⟨e1, e2, e3⟩ := relSq_shift y Δ δ h1Δ.ne'
    rw [e1, e2, e3]
    exact sq_sandwich _ _ t
  have hL : IntervalIntegrable (fun y => t * relSq Δ y) MeasureTheory.volume (Y / 2) Y :=
    hP.const_mul t
  have hRt : IntervalIntegrable (fun y => t * (1 + t) * relSq δ y
      + (1 + t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y)) MeasureTheory.volume (Y / 2) Y :=
    (hQ.const_mul (t * (1 + t))).add (hR.const_mul (1 + t))
  have hRl : IntervalIntegrable (fun y => t * (1 - t) * relSq δ y
      - (1 - t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y)) MeasureTheory.volume (Y / 2) Y :=
    (hQ.const_mul (t * (1 - t))).sub (hR.const_mul (1 - t))
  have i1 : ∫ y in (Y / 2)..Y, t * relSq Δ y
      ≤ ∫ y in (Y / 2)..Y, (t * (1 + t) * relSq δ y
        + (1 + t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y)) :=
    intervalIntegral.integral_mono_on hYh hL hRt (fun y _ => (hpt y).1)
  have i2 : ∫ y in (Y / 2)..Y, (t * (1 - t) * relSq δ y
        - (1 - t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y))
      ≤ ∫ y in (Y / 2)..Y, t * relSq Δ y :=
    intervalIntegral.integral_mono_on hYh hRl hL (fun y _ => (hpt y).2)
  have c1 : ∫ y in (Y / 2)..Y, t * relSq Δ y = t * svB Y Δ := by
    rw [intervalIntegral.integral_const_mul, svB_eq_relSq]
  have c2 : ∫ y in (Y / 2)..Y, (t * (1 + t) * relSq δ y
        + (1 + t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y))
      = t * (1 + t) * svB Y δ
        + (1 + t) * ∫ y in (Y / 2)..Y, relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y) := by
    rw [intervalIntegral.integral_add (hQ.const_mul (t * (1 + t))) (hR.const_mul (1 + t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, svB_eq_relSq]
  have c3 : ∫ y in (Y / 2)..Y, (t * (1 - t) * relSq δ y
        - (1 - t) * relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y))
      = t * (1 - t) * svB Y δ
        - (1 - t) * ∫ y in (Y / 2)..Y, relSq ((δ - Δ) / (1 + Δ)) ((1 + Δ) * y) := by
    rw [intervalIntegral.integral_sub (hQ.const_mul (t * (1 - t))) (hR.const_mul (1 - t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, svB_eq_relSq]
  rw [c1, c2] at i1
  rw [c1, c3] at i2
  exact ⟨i1, i2⟩

/-- **The averaged sandwich**: for `Y, Δ, η ≥ 0` and every real `t`,
`tηΔ·B(Y, Δ) ≤ t(1 + t)(A(Y, Δ(1 + η)) - A(Y, Δ)) + (1 + t) A((1 + Δ)Y, ηΔ/(1 + Δ))` and
`t(1 - t)(A(Y, Δ(1 + η)) - A(Y, Δ)) - (1 - t) A((1 + Δ)Y, ηΔ/(1 + Δ)) ≤ tηΔ·B(Y, Δ)`. -/
theorem avg_sandwich {Y Δ η t : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    t * (η * Δ) * svB Y Δ ≤ t * (1 + t) * (svA Y (Δ * (1 + η)) - svA Y Δ)
        + (1 + t) * svA ((1 + Δ) * Y) (η * Δ / (1 + Δ)) ∧
    t * (1 - t) * (svA Y (Δ * (1 + η)) - svA Y Δ)
        - (1 - t) * svA ((1 + Δ) * Y) (η * Δ / (1 + Δ))
      ≤ t * (η * Δ) * svB Y Δ := by
  have h1Δ : (0 : ℝ) < 1 + Δ := by linarith
  have hY' : 0 ≤ (1 + Δ) * Y := mul_nonneg h1Δ.le hY
  have hab : Δ ≤ Δ * (1 + η) := by nlinarith [mul_nonneg hΔ hη]
  have hB : IntervalIntegrable (svB Y) MeasureTheory.volume Δ (Δ * (1 + η)) :=
    svB_intervalIntegrable hY hΔ hab
  have hS : IntervalIntegrable (fun δ => (1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ)))
      MeasureTheory.volume Δ (Δ * (1 + η)) :=
    svB_shift_intervalIntegrable hY' hΔ hη
  have hBint : ∫ δ in Δ..(Δ * (1 + η)), svB Y δ = svA Y (Δ * (1 + η)) - svA Y Δ :=
    (intervalIntegral.integral_interval_sub_left
      (svB_intervalIntegrable hY le_rfl (le_trans hΔ hab))
      (svB_intervalIntegrable hY le_rfl hΔ)).symm
  have hSint : ∫ δ in Δ..(Δ * (1 + η)), (1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ))
      = svA ((1 + Δ) * Y) (η * Δ / (1 + Δ)) :=
    shift_avg_eq hΔ
  have hpt : ∀ δ ∈ Set.Icc Δ (Δ * (1 + η)),
      t * svB Y Δ ≤ t * (1 + t) * svB Y δ
          + (1 + t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ))) ∧
        t * (1 - t) * svB Y δ
          - (1 - t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ)))
        ≤ t * svB Y Δ := by
    intro δ hδ
    have h := block_sandwich (t := t) hY hΔ hδ.1
    rw [shift_term_eq hΔ] at h
    exact h
  have hc1 : IntervalIntegrable (fun δ => t * (1 + t) * svB Y δ
      + (1 + t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ))))
      MeasureTheory.volume Δ (Δ * (1 + η)) :=
    (hB.const_mul (t * (1 + t))).add (hS.const_mul (1 + t))
  have hc2 : IntervalIntegrable (fun δ => t * (1 - t) * svB Y δ
      - (1 - t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ))))
      MeasureTheory.volume Δ (Δ * (1 + η)) :=
    (hB.const_mul (t * (1 - t))).sub (hS.const_mul (1 - t))
  have i1 : ∫ _ in Δ..(Δ * (1 + η)), t * svB Y Δ
      ≤ ∫ δ in Δ..(Δ * (1 + η)), (t * (1 + t) * svB Y δ
        + (1 + t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ)))) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hc1 (fun δ hδ => (hpt δ hδ).1)
  have i2 : ∫ δ in Δ..(Δ * (1 + η)), (t * (1 - t) * svB Y δ
        - (1 - t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ))))
      ≤ ∫ _ in Δ..(Δ * (1 + η)), t * svB Y Δ :=
    intervalIntegral.integral_mono_on hab hc2 intervalIntegrable_const (fun δ hδ => (hpt δ hδ).2)
  have e0 : ∫ _ in Δ..(Δ * (1 + η)), t * svB Y Δ = t * (η * Δ) * svB Y Δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have eB : ∫ δ in Δ..(Δ * (1 + η)), t * (1 + t) * svB Y δ
      = t * (1 + t) * (svA Y (Δ * (1 + η)) - svA Y Δ) := by
    rw [intervalIntegral.integral_const_mul, hBint]
  have eB' : ∫ δ in Δ..(Δ * (1 + η)), t * (1 - t) * svB Y δ
      = t * (1 - t) * (svA Y (Δ * (1 + η)) - svA Y Δ) := by
    rw [intervalIntegral.integral_const_mul, hBint]
  have eS : ∫ δ in Δ..(Δ * (1 + η)),
      (1 + t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ)))
      = (1 + t) * svA ((1 + Δ) * Y) (η * Δ / (1 + Δ)) := by
    rw [intervalIntegral.integral_const_mul, hSint]
  have eS' : ∫ δ in Δ..(Δ * (1 + η)),
      (1 - t) * ((1 + Δ)⁻¹ * svB ((1 + Δ) * Y) ((δ - Δ) / (1 + Δ)))
      = (1 - t) * svA ((1 + Δ) * Y) (η * Δ / (1 + Δ)) := by
    rw [intervalIntegral.integral_const_mul, hSint]
  rw [intervalIntegral.integral_add (hB.const_mul (t * (1 + t))) (hS.const_mul (1 + t)), eB, eS,
    e0] at i1
  rw [intervalIntegral.integral_sub (hB.const_mul (t * (1 - t))) (hS.const_mul (1 - t)), eB', eS',
    e0] at i2
  exact ⟨i1, i2⟩

/-! ## The bookkeeping -/

/-- **Combining the sandwich**: if `tD·B` lies between `t(1 - t)U - (1 - t)V` and
`t(1 + t)U + (1 + t)V`, `|U - D·M_B| ≤ D a`, `V ≤ tDc` and `M_B ≤ m`
(`0 < t ≤ 1`, `D > 0`), then `|B - M_B| ≤ tm + 2a + 2c`. -/
theorem unsmooth_combine {t D B MB U V a c m : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hD : 0 < D)
    (h1 : t * D * B ≤ t * (1 + t) * U + (1 + t) * V)
    (h2 : t * (1 - t) * U - (1 - t) * V ≤ t * D * B)
    (h3 : |U - D * MB| ≤ D * a) (hV : V ≤ t * D * c) (hM : MB ≤ m) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |B - MB| ≤ t * m + 2 * a + 2 * c := by
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  have htD : 0 < t * D := mul_pos ht0 hD
  have hDa : 0 ≤ D * a := mul_nonneg hD.le ha
  have htDc : 0 ≤ t * D * c := mul_nonneg htD.le hc
  have p1 : t * (1 + t) * (U - D * MB) ≤ t * (1 + t) * (D * a) :=
    mul_le_mul_of_nonneg_left h3b (mul_nonneg ht0.le (by linarith))
  have p1' : t * (1 - t) * (-(D * a)) ≤ t * (1 - t) * (U - D * MB) :=
    mul_le_mul_of_nonneg_left h3a (mul_nonneg ht0.le (by linarith))
  have p2 : (1 + t) * V ≤ (1 + t) * (t * D * c) := mul_le_mul_of_nonneg_left hV (by linarith)
  have p2' : (1 - t) * V ≤ (1 - t) * (t * D * c) := mul_le_mul_of_nonneg_left hV (by linarith)
  have p3 : t * t * D * MB ≤ t * t * D * m :=
    mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg ht0.le ht0.le) hD.le)
  have p4 : t * (1 + t) * (D * a) ≤ t * 2 * (D * a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ht0.le) hDa
  have p4' : t * (1 - t) * (D * a) ≤ t * 2 * (D * a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ht0.le) hDa
  have p5 : (1 + t) * (t * D * c) ≤ 2 * (t * D * c) :=
    mul_le_mul_of_nonneg_right (by linarith) htDc
  have p5' : (1 - t) * (t * D * c) ≤ 2 * (t * D * c) :=
    mul_le_mul_of_nonneg_right (by linarith) htDc
  have hup : t * D * (B - MB) ≤ t * D * (t * m + 2 * a + 2 * c) := by
    linarith [h1, p1, p2, p3, p4, p5]
  have hlo : t * D * (MB - B) ≤ t * D * (t * m + 2 * a + 2 * c) := by
    linarith [h2, p1', p2', p3, p4', p5']
  rw [abs_le]
  constructor
  · nlinarith [hlo, htD]
  · nlinarith [hup, htD]

/-- **The main terms**: for `0 ≤ η ≤ 1`, `K ≥ 0`, `0 ≤ L ≤ 2 lY` and `0 ≤ ℓ ≤ η`,
`|(3/16)(1 + η)² K (L - ℓ) - (3/16) K L - η (3/8) K L| ≤ (3/8) η² K lY + (3/4) η K`.
(With `K = Δ²Y²`, `L = log(1/Δ)`, `ℓ = log(1 + η)`, this is the main term of
`A(Y, Δ(1 + η)) - A(Y, Δ)` against `ηΔ·(3/8)ΔY² log(1/Δ)`.) -/
theorem main_term_bound {η L ℓ K lY : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hK : 0 ≤ K)
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * lY) (hℓ0 : 0 ≤ ℓ) (hℓη : ℓ ≤ η) :
    |3 / 16 * (1 + η) ^ 2 * K * (L - ℓ) - 3 / 16 * K * L - η * (3 / 8 * K * L)|
      ≤ 3 / 8 * η ^ 2 * K * lY + 3 / 4 * η * K := by
  have e : 3 / 16 * (1 + η) ^ 2 * K * (L - ℓ) - 3 / 16 * K * L - η * (3 / 8 * K * L)
      = 3 / 16 * K * (η ^ 2 * L) - 3 / 16 * K * ((1 + η) ^ 2 * ℓ) := by ring
  rw [e]
  have hK' : 0 ≤ 3 / 16 * K := by linarith
  have p1 : 0 ≤ η ^ 2 * L := mul_nonneg (sq_nonneg η) hL0
  have p2 : η ^ 2 * L ≤ η ^ 2 * (2 * lY) := mul_le_mul_of_nonneg_left hL2 (sq_nonneg η)
  have p3 : 0 ≤ (1 + η) ^ 2 * ℓ := mul_nonneg (sq_nonneg _) hℓ0
  have h4 : (1 + η) ^ 2 ≤ 4 := by nlinarith
  have p4 : (1 + η) ^ 2 * ℓ ≤ 4 * η := mul_le_mul h4 hℓη hℓ0 (by norm_num)
  have q1 : 3 / 16 * K * (η ^ 2 * L) ≤ 3 / 16 * K * (η ^ 2 * (2 * lY)) :=
    mul_le_mul_of_nonneg_left p2 hK'
  have q2 : 3 / 16 * K * ((1 + η) ^ 2 * ℓ) ≤ 3 / 16 * K * (4 * η) :=
    mul_le_mul_of_nonneg_left p4 hK'
  have q3 : 0 ≤ 3 / 16 * K * (η ^ 2 * L) := mul_nonneg hK' p1
  have q4 : 0 ≤ 3 / 16 * K * ((1 + η) ^ 2 * ℓ) := mul_nonneg hK' p3
  rw [abs_le]
  constructor <;> linarith

/-- **The shifted term**: from the upper bound in `AvgBlockAsymp θ` (constant `C₀ ≤ C`, `C ≥ 0`),
for `Y ≥ max(Y₀, 2)`, `0 ≤ Δ ≤ 1/4`, `ΔY ≤ (Y/2)^θ` and `0 ≤ s ≤ 1`:
`A((1 + Δ)Y, sΔ/(1 + Δ)) ≤ 2C (sΔY)² log Y`. -/
theorem shifted_upper {θ C₀ C Y₀ Y Δ s : ℝ} (hθ0 : 0 < θ) (hC : C₀ ≤ C) (hC0 : 0 ≤ C)
    (hup : ∀ Y ≥ Y₀, ∀ Δ : ℝ, 0 ≤ Δ → Δ * Y ≤ (Y / 2) ^ θ →
      svA Y Δ ≤ C₀ * Δ ^ 2 * Y ^ 2 * Real.log Y)
    (hY : Y₀ ≤ Y) (hY2 : 2 ≤ Y) (hΔ0 : 0 ≤ Δ) (hΔ14 : Δ ≤ 1 / 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hΔY : Δ * Y ≤ (Y / 2) ^ θ) :
    svA ((1 + Δ) * Y) (s * Δ / (1 + Δ)) ≤ 2 * C * (s * Δ * Y) ^ 2 * Real.log Y := by
  have h1Δ : (0 : ℝ) < 1 + Δ := by linarith
  have hY0 : 0 < Y := by linarith
  have hΔY0 : 0 ≤ Δ * Y := mul_nonneg hΔ0 hY0.le
  have hYY' : Y ≤ (1 + Δ) * Y := by linarith
  have hY'pos : 0 < (1 + Δ) * Y := mul_pos h1Δ hY0
  have hprod : s * Δ / (1 + Δ) * ((1 + Δ) * Y) = s * Δ * Y := by
    rw [div_mul_eq_mul_div, div_eq_iff h1Δ.ne']
    ring
  have hcond : s * Δ / (1 + Δ) * ((1 + Δ) * Y) ≤ ((1 + Δ) * Y / 2) ^ θ := by
    rw [hprod]
    have h1 : s * (Δ * Y) ≤ 1 * (Δ * Y) := mul_le_mul_of_nonneg_right hs1 hΔY0
    have h2 : (Y / 2) ^ θ ≤ ((1 + Δ) * Y / 2) ^ θ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hθ0.le
    linarith
  have hs' : 0 ≤ s * Δ / (1 + Δ) := div_nonneg (mul_nonneg hs0 hΔ0) h1Δ.le
  have hA := hup ((1 + Δ) * Y) (le_trans hY hYY') (s * Δ / (1 + Δ)) hs' hcond
  have hsq : C₀ * (s * Δ / (1 + Δ)) ^ 2 * ((1 + Δ) * Y) ^ 2 * Real.log ((1 + Δ) * Y)
      = C₀ * (s * Δ / (1 + Δ) * ((1 + Δ) * Y)) ^ 2 * Real.log ((1 + Δ) * Y) := by ring
  rw [hsq, hprod] at hA
  have hlog : Real.log ((1 + Δ) * Y) ≤ 2 * Real.log Y := by
    have h1 : (1 + Δ) * Y ≤ Y * Y := mul_le_mul_of_nonneg_right (by linarith) hY0.le
    have h2 := Real.log_le_log hY'pos h1
    rw [Real.log_mul hY0.ne' hY0.ne'] at h2
    linarith
  have hlog0 : 0 ≤ Real.log ((1 + Δ) * Y) := Real.log_nonneg (by linarith)
  have hW : 0 ≤ (s * Δ * Y) ^ 2 := sq_nonneg _
  have k1 : C₀ * (s * Δ * Y) ^ 2 * Real.log ((1 + Δ) * Y)
      ≤ C * (s * Δ * Y) ^ 2 * Real.log ((1 + Δ) * Y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hW) hlog0
  have k2 : C * (s * Δ * Y) ^ 2 * Real.log ((1 + Δ) * Y)
      ≤ C * (s * Δ * Y) ^ 2 * (2 * Real.log Y) :=
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hC0 hW)
  linarith

/-- `(log Y)⁴ ≤ Y` for all large `Y`. -/
theorem eventually_log_pow_four_le : ∀ᶠ Y in atTop, Real.log Y ^ 4 ≤ Y := by
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 4)).def (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with Y hY hY1
  simp only [Real.norm_eq_abs, id_eq] at hY
  rw [abs_of_nonneg (pow_nonneg (Real.log_nonneg hY1) 4),
    abs_of_nonneg (show (0 : ℝ) ≤ Y by linarith), one_mul] at hY
  exact hY

/-! ## The assembly -/

/-- **`SVUnsmoothStatement` holds** (run 21): `AvgBlockAsymp θ` gives `BlockAsymp θ` for
`0 < θ < 1`. -/
theorem svUnsmooth_holds : SVUnsmoothStatement := by
  intro θ hθ0 hθ1 hAvg
  obtain ⟨hasym, C₀, Y₀u, hup⟩ := hAvg
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact le_max_right _ _
  have hC₀C : C₀ ≤ C := by
    rw [hCdef]
    exact le_max_left _ _
  -- on the range, `Δ ≤ 1/4`
  have hrange : ∀ Y Δ : ℝ, 2 ≤ Y → 2 * (Δ * Y) ≤ (Y / 2) ^ θ → Δ ≤ 1 / 4 := by
    intro Y Δ hY2 h
    have h1 : (Y / 2) ^ θ ≤ Y / 2 := by
      have h' := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ Y / 2 by linarith) hθ1.le
      rwa [Real.rpow_one] at h'
    by_contra hcon
    rw [not_le] at hcon
    have h2 : 1 / 4 * Y < Δ * Y := mul_lt_mul_of_pos_right hcon (by linarith)
    linarith
  constructor
  · intro ε hε
    -- the averaging parameter `t`, with averaging length `t²Δ`
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ε / (ε + 5 + 12 * C) := ⟨_, rfl⟩
    have hden : 0 < ε + 5 + 12 * C := by positivity
    have ht0 : 0 < t := by
      rw [htdef]
      exact div_pos hε hden
    have htden : t * (ε + 5 + 12 * C) = ε := by
      rw [htdef]
      exact div_mul_cancel₀ ε hden.ne'
    have ht1 : t ≤ 1 := by
      rw [htdef, div_le_iff₀ hden]
      linarith
    have htC : t * (9 / 2 + 12 * C) ≤ ε := by
      linarith [htden, mul_nonneg ht0.le hε.le]
    have ht2 : t ^ 2 ≤ t := by
      have h := mul_le_mul_of_nonneg_left ht1 ht0.le
      nlinarith
    have ht21 : t ^ 2 ≤ 1 := le_trans ht2 ht1
    obtain ⟨Y₀a, hY₀a⟩ := hasym (ε * t ^ 2 / 30) (by positivity)
    have E1 : ∀ᶠ Y in atTop, max (max Y₀a Y₀u) 2 ≤ Y := eventually_ge_atTop _
    have E2 : ∀ᶠ Y in atTop, 9 / (2 * ε) ≤ Real.log Y :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((E1.and E2).and eventually_log_pow_four_le)
    refine ⟨Y₀, fun Y hY Δ hΔlo hΔhi => ?_⟩
    obtain ⟨⟨hE1, hE2⟩, hE3⟩ := hY₀ Y hY
    have hYa : Y₀a ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hE1
    have hYu : Y₀u ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hE1
    have hY2 : 2 ≤ Y := le_trans (le_max_right _ _) hE1
    have hY0 : 0 < Y := by linarith
    have hlY : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hE2
    have hlY0 : 0 ≤ Real.log Y := hlY.le
    have hlogε : 3 / 2 ≤ ε / 3 * Real.log Y := by
      have h := hE2
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    -- `Δ` on the range
    have hΔY : 0 < Δ * Y := lt_of_lt_of_le (pow_pos (inv_pos.mpr hlY) 4) hΔlo
    have hΔ0 : 0 < Δ := by
      have h := div_pos hΔY hY0
      rwa [mul_div_assoc, div_self hY0.ne', mul_one] at h
    have hΔ14 : Δ ≤ 1 / 4 := hrange Y Δ hY2 hΔhi
    have hΔY1 : Δ * Y ≤ (Y / 2) ^ θ := by linarith
    -- `L = log(1/Δ)` satisfies `0 ≤ L ≤ 2 log Y`
    have hL0 : 0 ≤ Real.log (1 / Δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hΔ0]
      linarith
    have hL2 : Real.log (1 / Δ) ≤ 2 * Real.log Y := by
      have h1 := hΔlo
      rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hlY 4)] at h1
      have h2 : 1 / Δ ≤ Y * Y := by
        rw [div_le_iff₀ hΔ0]
        have h3 : Y * Real.log Y ^ 4 ≤ Y * Y := mul_le_mul_of_nonneg_left hE3 hY0.le
        have h5 := mul_le_mul_of_nonneg_left h3 hΔ0.le
        linarith
      have h4 := Real.log_le_log (one_div_pos.mpr hΔ0) h2
      rw [Real.log_mul hY0.ne' hY0.ne'] at h4
      linarith
    -- `ℓ = log(1 + t²)` satisfies `0 ≤ ℓ ≤ t²`
    have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hℓ0 : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by linarith [sq_nonneg t])
    have hℓ : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
      have := log_le_sub_one_of_pos' h1t
      linarith
    have hlogsplit : Real.log (1 / (Δ * (1 + t ^ 2)))
        = Real.log (1 / Δ) - Real.log (1 + t ^ 2) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hΔ0.ne' h1t.ne']
      ring
    -- the averaged asymptotic at `Δ` and at `Δ(1 + t²)`
    have hA0 := hY₀a Y hYa Δ hΔlo hΔY1
    have hlo1 : (Real.log Y)⁻¹ ^ 4 ≤ Δ * (1 + t ^ 2) * Y := by
      have : 0 ≤ t ^ 2 * (Δ * Y) := mul_nonneg (sq_nonneg t) hΔY.le
      linarith
    have hhi1 : Δ * (1 + t ^ 2) * Y ≤ (Y / 2) ^ θ := by
      have : t ^ 2 * (Δ * Y) ≤ 1 * (Δ * Y) := mul_le_mul_of_nonneg_right ht21 hΔY.le
      linarith
    have hA1 := hY₀a Y hYa (Δ * (1 + t ^ 2)) hlo1 hhi1
    rw [hlogsplit] at hA1
    -- the shifted term
    have hV := shifted_upper hθ0 hC₀C hC0 hup hYu hY2 hΔ0.le hΔ14 (sq_nonneg t) ht21 hΔY1
    -- the sandwich with `η = t²`
    obtain ⟨s1, s2⟩ := avg_sandwich (η := t ^ 2) (t := t) hY0.le hΔ0.le (sq_nonneg t)
    -- the main terms
    have hR := main_term_bound (η := t ^ 2) (K := Δ ^ 2 * Y ^ 2) (L := Real.log (1 / Δ))
      (ℓ := Real.log (1 + t ^ 2)) (lY := Real.log Y) (sq_nonneg t) ht21 (by positivity) hL0 hL2
      hℓ0 hℓ
    have hsq : (Δ * (1 + t ^ 2)) ^ 2 ≤ (2 * Δ) ^ 2 := by
      have : Δ * t ^ 2 ≤ Δ * 1 := mul_le_mul_of_nonneg_left ht21 hΔ0.le
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have he1 : ε * t ^ 2 / 30 * (Δ * (1 + t ^ 2)) ^ 2 * Y ^ 2 * Real.log Y
        ≤ ε * t ^ 2 / 30 * (2 * Δ) ^ 2 * Y ^ 2 * Real.log Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg Y)) hlY0
    have h3 : |(svA Y (Δ * (1 + t ^ 2)) - svA Y Δ)
          - t ^ 2 * Δ * (3 / 8 * Δ * Y ^ 2 * Real.log (1 / Δ))|
        ≤ t ^ 2 * Δ * (3 / 8 * t ^ 2 * (Δ * Y ^ 2 * Real.log Y) + 3 / 4 * (Δ * Y ^ 2)
          + ε / 6 * (Δ * Y ^ 2 * Real.log Y)) := by
      rw [abs_le] at hA0 hA1 hR ⊢
      constructor <;> linarith [hA0.1, hA0.2, hA1.1, hA1.2, hR.1, hR.2, he1]
    have hT0 : 0 ≤ Δ * Y ^ 2 * Real.log Y := mul_nonneg (by positivity) hlY0
    have hM : 3 / 8 * Δ * Y ^ 2 * Real.log (1 / Δ) ≤ 3 / 4 * (Δ * Y ^ 2 * Real.log Y) := by
      have := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 3 / 8 * Δ * Y ^ 2 by positivity)
      linarith
    have ha : 0 ≤ 3 / 8 * t ^ 2 * (Δ * Y ^ 2 * Real.log Y) + 3 / 4 * (Δ * Y ^ 2)
        + ε / 6 * (Δ * Y ^ 2 * Real.log Y) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hT0) (by positivity))
        (mul_nonneg (by positivity) hT0)
    have hc : 0 ≤ 2 * C * t * (Δ * Y ^ 2 * Real.log Y) := mul_nonneg (by positivity) hT0
    have hV' : svA ((1 + Δ) * Y) (t ^ 2 * Δ / (1 + Δ))
        ≤ t * (t ^ 2 * Δ) * (2 * C * t * (Δ * Y ^ 2 * Real.log Y)) :=
      le_trans hV (le_of_eq (by ring))
    have hcomb := unsmooth_combine (t := t) (D := t ^ 2 * Δ) (B := svB Y Δ)
      (MB := 3 / 8 * Δ * Y ^ 2 * Real.log (1 / Δ))
      (U := svA Y (Δ * (1 + t ^ 2)) - svA Y Δ) (V := svA ((1 + Δ) * Y) (t ^ 2 * Δ / (1 + Δ)))
      (a := 3 / 8 * t ^ 2 * (Δ * Y ^ 2 * Real.log Y) + 3 / 4 * (Δ * Y ^ 2)
        + ε / 6 * (Δ * Y ^ 2 * Real.log Y))
      (c := 2 * C * t * (Δ * Y ^ 2 * Real.log Y)) (m := 3 / 4 * (Δ * Y ^ 2 * Real.log Y))
      ht0 ht1 (by positivity) s1 s2 h3 hV' hM ha hc
    have f1 : t ^ 2 * (Δ * Y ^ 2 * Real.log Y) ≤ t * (Δ * Y ^ 2 * Real.log Y) :=
      mul_le_mul_of_nonneg_right ht2 hT0
    have f2 : t * (9 / 2 + 12 * C) * (Δ * Y ^ 2 * Real.log Y) ≤ ε * (Δ * Y ^ 2 * Real.log Y) :=
      mul_le_mul_of_nonneg_right htC hT0
    have f3 : 3 / 2 * (Δ * Y ^ 2) ≤ ε / 3 * Real.log Y * (Δ * Y ^ 2) :=
      mul_le_mul_of_nonneg_right hlogε (by positivity)
    refine le_trans hcomb ?_
    linarith
  · refine ⟨12 * C, max Y₀u 2, fun Y hY Δ hΔ0 hΔhi => ?_⟩
    have hYu : Y₀u ≤ Y := le_trans (le_max_left _ _) hY
    have hY2 : 2 ≤ Y := le_trans (le_max_right _ _) hY
    have hY0 : 0 < Y := by linarith
    have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    rcases eq_or_lt_of_le hΔ0 with h0 | hpos
    · rw [← h0, svB_zero]
      simp
    · have hΔ14 := hrange Y Δ hY2 hΔhi
      obtain ⟨s1, -⟩ := avg_sandwich (η := 1) (t := 1) hY0.le hΔ0 zero_le_one
      have hS := shifted_upper hθ0 hC₀C hC0 hup hYu hY2 hΔ0 hΔ14 zero_le_one le_rfl
        (by linarith [mul_nonneg hΔ0 hY0.le])
      have hA2 := hup Y hYu (Δ * (1 + 1)) (by positivity) (by linarith)
      have hA0 := svA_nonneg hY0.le hΔ0
      have hq : C₀ * (Δ * (1 + 1)) ^ 2 * Y ^ 2 * Real.log Y
          ≤ C * (Δ * (1 + 1)) ^ 2 * Y ^ 2 * Real.log Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg _)) (sq_nonneg _)) hlY0
      -- name the shifted term, so that `linarith` sees no division inside an atom
      obtain ⟨V, hVdef⟩ : ∃ V, V = svA ((1 + Δ) * Y) (1 * Δ / (1 + Δ)) := ⟨_, rfl⟩
      rw [← hVdef] at s1 hS
      clear hVdef
      have hkey : Δ * svB Y Δ ≤ Δ * (12 * C * Δ * Y ^ 2 * Real.log Y) := by
        linarith
      nlinarith [hkey, hpos]

/-- **The backbone with one Saffari–Vaughan step left**: under RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η`, `SVAvgStatement` and `GMConverseStatement` give `F(α) = 1 + o(1)`
uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. (Run 23 proves `SVAvgStatement`; the backbone
without it is `fNearOne_of_avgPair_gmc` in `SVAvgMain.lean`.) -/
theorem fNearOne_of_avgPair_sv_one (h1 : SVAvgStatement) (h4 : GMConverseStatement) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_sv_two h1 svUnsmooth_holds h4 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.svIntervalIntegrable_of_bound
#print axioms MPCClean.relSq_le_of_le
#print axioms MPCClean.svB_nonneg
#print axioms MPCClean.svB_zero
#print axioms MPCClean.svB_le_of_le
#print axioms MPCClean.measurable_uncurry_relSq
#print axioms MPCClean.measurable_svB
#print axioms MPCClean.svB_intervalIntegrable
#print axioms MPCClean.svA_nonneg
#print axioms MPCClean.relSq_comp_intervalIntegrable
#print axioms MPCClean.svB_shift_intervalIntegrable
#print axioms MPCClean.shift_term_eq
#print axioms MPCClean.shift_avg_eq
#print axioms MPCClean.sq_sandwich
#print axioms MPCClean.relSq_shift
#print axioms MPCClean.block_sandwich
#print axioms MPCClean.avg_sandwich
#print axioms MPCClean.unsmooth_combine
#print axioms MPCClean.main_term_bound
#print axioms MPCClean.shifted_upper
#print axioms MPCClean.eventually_log_pow_four_le
#print axioms MPCClean.svUnsmooth_holds
#print axioms MPCClean.fNearOne_of_avgPair_sv_one
