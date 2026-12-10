import MPCClean.SVAvgModel

/-!
# Angle 13 step 13 (run 23): the pieces of the asymptotic clause `AvgBlockMain θ`

`SVAvgMainStatement` (`SVAvgReduce.lean`) asks that `ContVarAsymp θ` give
`A(Y, Δ) = (3/16) Δ²Y² log(1/Δ) + o(Δ²Y² log Y)` uniformly for `(log Y)⁻⁴ ≤ ΔY ≤ (Y/2)^θ`, where
`A(Y, Δ) = ∫₀^Δ ∫_{Y/2}^Y f(y, δy)² dy dδ`, `f(y, h) = ψ(y + h) - ψ(y) - h`. The plan compares `A`
with the same average of the model density `m(y, h) = h(log(y/h) + 1)` (`svModel`), whose
primitive in `y` is `J_M(t, h) = ht log(t/h)` (`svJM`).

Proved here (no arithmetic hypothesis unless named):

* `genAvg_eq_reduced`, **the reduction for a general integrand**: if `g` is jointly measurable,
  `(δ, y) ↦ g(y, δy)` is measurable and `|g| ≤ M` on `[Y/2, Y] × [0, ΔY]`, then for `Y ≥ 2`, `Δ > 0`,
  `∫₀^Δ ∫_{Y/2}^Y g(y, δy) dy dδ = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y g(y, h)/y dy dh`
  (the proof of `svA_eq_reduced` with `f²` replaced by `g`).
* `svModel_abs_le`: `|m(y, h)| ≤ y + D² + D` for `y ≥ 1`, `0 ≤ h ≤ D`, so `m` is bounded on the
  rectangle (Lean's `log 0 = 0` makes `m(y, 0) = 0`).
* `svModel_integral_div_eq`, **integration by parts for the model** on `[a, b] ⊂ (0, ∞)`, `h > 0`:
  `∫_a^b m(y, h)/y dy = J_M(b, h)/b - J_M(a, h)/a + ∫_a^b J_M(t, h)/t² dt`.
* `winSq_sub_model_integral_div_eq`: the same for `f² - m` with `E = J - J_M` (`svE`).
* `abs_integral_sub_model_le`: if `|E(t, h)| ≤ βt` on `[a, b]` and `b ≤ 2a`, then
  `|∫_a^b (f(y, h)² - m(y, h))/y dy| ≤ 3β`.
* `contVar_small_real`: for `0 < δ ≤ 1` and all large real `X`, uniformly in `0 ≤ h < 1`,
  `|J(X, h) - hX log X| ≤ δ hX log X + (4 + 2·smallC) hX` (unconditional; the first half of the
  proof of `contVarAsymp_small`, which stops at `h = (log X)⁻⁴`).
* `svE_bound`, **the pointwise error**: `ContVarAsymp θ` gives, for all large `Y`, every
  `H ∈ [(log Y)⁻⁴, (Y/2)^θ]`, every `h ∈ (0, H]` and every `t ∈ [Y/2, Y]`,
  `|E(t, h)| ≤ (ε h log Y + (4 + 2·smallC) h + 4h log log Y + H) t`. Windows `h ≥ 1` use
  `ContVarAsymp θ`; windows `h < 1` use `contVar_small_real` and the mismatch
  `h log(1/h) ≤ 4h log log Y + (log Y)⁻⁴`, from `log(ℓ/h) ≤ ℓ/h - 1` with `ℓ = (log Y)⁻⁴ ≤ H`.

This formalizes the averaging step of Chan's proof of his Theorem 2.1 (arXiv math/0206292, eqs.
(7)–(8), under RH there and for `X^ε ≤ h`) at leading order. Windows `h < 1` use unconditional
bounds (the prime number theorem); windows `1 ≤ h ≤ (Y/2)^θ` use the hypothesis `ContVarAsymp θ`,
where Chan uses RH for the small ones. `ContVarAsymp θ` is itself open: it follows from
`AvgPairHyp η` for `θ < η/(1 + η)` through Lean-checked steps. Nothing here is new mathematics, and nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## The reduction for a general integrand -/

/-- **The first swap for a general integrand**: if `(δ, y) ↦ g(y, δy)` is measurable and `|g| ≤ M`
on `[Y/2, Y] × [0, ΔY]`, then `∫₀^Δ ∫_{Y/2}^Y g(y, δy) dy dδ = ∫_{Y/2}^Y ∫₀^Δ g(y, δy) dδ dy`. -/
theorem genAvg_swap {g : ℝ → ℝ → ℝ} {Y Δ M : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ)
    (hgl : Measurable fun p : ℝ × ℝ => g p.2 (p.1 * p.2))
    (hM : ∀ y ∈ Set.Icc (Y / 2) Y, ∀ h ∈ Set.Icc (0 : ℝ) (Δ * Y), |g y h| ≤ M) :
    ∫ δ in (0 : ℝ)..Δ, ∫ y in (Y / 2)..Y, g y (δ * y)
      = ∫ y in (Y / 2)..Y, ∫ δ in (0 : ℝ)..Δ, g y (δ * y) := by
  have hF : Measurable (Function.uncurry fun δ y => g y (δ * y)) := by
    have e : (Function.uncurry fun δ y => g y (δ * y)) = fun p : ℝ × ℝ => g p.2 (p.1 * p.2) := by
      funext p
      rfl
    rw [e]
    exact hgl
  exact intervalIntegral_swap_of_bound (F := fun δ y => g y (δ * y)) (M := M) hΔ (by linarith) hF
    (fun δ hδ y hy => hM y hy (δ * y) ⟨mul_nonneg hδ.1 (by linarith [hy.1]),
      mul_le_mul hδ.2 hy.2 (by linarith [hy.1]) hΔ⟩)

/-- **The substitution `h = δy`** for a general integrand: for `y > 0`,
`∫₀^Δ g(y, δy) dδ = y⁻¹ ∫₀^{Δy} g(y, h) dh`. -/
theorem genAvg_subst {g : ℝ → ℝ → ℝ} {y : ℝ} (hy : 0 < y) (Δ : ℝ) :
    ∫ δ in (0 : ℝ)..Δ, g y (δ * y) = y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), g y h := by
  have h1 : (∫ δ in (0 : ℝ)..Δ, g y (δ * y))
      = y⁻¹ • ∫ h in ((0 : ℝ) * y)..(Δ * y), g y h :=
    intervalIntegral.integral_comp_mul_right (fun h => g y h) hy.ne'
  rw [zero_mul, smul_eq_mul] at h1
  exact h1

/-- `K_g(y, h) = g(y, h)/y` for `h ≤ Δy`, and `0` otherwise. -/
noncomputable def genK (g : ℝ → ℝ → ℝ) (Δ y h : ℝ) : ℝ := if h ≤ Δ * y then g y h / y else 0

theorem genK_abs_le {g : ℝ → ℝ → ℝ} {Δ y h M : ℝ} (hy1 : 1 ≤ y) (hM0 : 0 ≤ M)
    (hg : |g y h| ≤ M) : |genK g Δ y h| ≤ M := by
  unfold genK
  split_ifs
  · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < y)]
    exact le_trans (div_le_self (abs_nonneg _) hy1) hg
  · rw [abs_zero]
    exact hM0

theorem measurable_uncurry_genK {g : ℝ → ℝ → ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (Δ : ℝ) : Measurable (Function.uncurry (genK g Δ)) := by
  have e : Function.uncurry (genK g Δ) = fun p : ℝ × ℝ =>
      if p.2 ≤ Δ * p.1 then g p.1 p.2 / p.1 else 0 := by
    funext p
    rfl
  rw [e]
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Δ * p.1} :=
    measurableSet_le measurable_snd (measurable_fst.const_mul Δ)
  exact Measurable.ite hs (hg.div measurable_fst) measurable_const

/-- For `1 ≤ y ≤ Y` and `Δ ≥ 0`: `y⁻¹ ∫₀^{Δy} g(y, h) dh = ∫₀^{ΔY} K_g(y, h) dh`. -/
theorem genK_inner {g : ℝ → ℝ → ℝ} {Δ y Y M : ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hM0 : 0 ≤ M) (hM : ∀ h ∈ Set.Icc (0 : ℝ) (Δ * Y), |g y h| ≤ M) (hΔ : 0 ≤ Δ)
    (hy1 : 1 ≤ y) (hyY : y ≤ Y) :
    y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), g y h = ∫ h in (0 : ℝ)..(Δ * Y), genK g Δ y h := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 ≤ Δ * y := mul_nonneg hΔ hy0.le
  have h2 : Δ * y ≤ Δ * Y := mul_le_mul_of_nonneg_left hyY hΔ
  have hint : IntervalIntegrable (genK g Δ y) MeasureTheory.volume 0 (Δ * Y) :=
    svIntervalIntegrable_of_bound (M := M) (le_trans h1 h2)
      (measurable_uncurry_genK hg Δ).of_uncurry_left
      (fun h hh => genK_abs_le hy1 hM0 (hM h hh))
  have hA : IntervalIntegrable (genK g Δ y) MeasureTheory.volume 0 (Δ * y) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le (le_trans h1 h2)]
    exact Set.Icc_subset_Icc le_rfl h2
  have hB : IntervalIntegrable (genK g Δ y) MeasureTheory.volume (Δ * y) (Δ * Y) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (le_trans h1 h2)]
    exact Set.Icc_subset_Icc h1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have e1 : ∫ h in (0 : ℝ)..(Δ * y), genK g Δ y h = ∫ h in (0 : ℝ)..(Δ * y), g y h / y := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [Set.uIcc_of_le h1] at hh
    show (if h ≤ Δ * y then g y h / y else 0) = g y h / y
    rw [if_pos hh.2]
  have e2 : ∫ h in (Δ * y)..(Δ * Y), genK g Δ y h = (Δ * Y - Δ * y) * 0 := by
    apply integral_eq_of_eqOn_Ioo h2
    intro h hh
    show (if h ≤ Δ * y then g y h / y else 0) = 0
    rw [if_neg (not_le.mpr hh.1)]
  have e3 : ∫ h in (0 : ℝ)..(Δ * y), g y h / y = y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), g y h := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [e1, e2, mul_zero, add_zero, e3]

/-- `∫₀^Δ ∫_{Y/2}^Y g(y, δy) dy dδ = ∫₀^{ΔY} ∫_{Y/2}^Y K_g(y, h) dy dh` (`Y ≥ 2`, `Δ ≥ 0`). -/
theorem genAvg_eq_genK {g : ℝ → ℝ → ℝ} {Y Δ M : ℝ} (hY : 2 ≤ Y) (hΔ : 0 ≤ Δ)
    (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgl : Measurable fun p : ℝ × ℝ => g p.2 (p.1 * p.2)) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.Icc (Y / 2) Y, ∀ h ∈ Set.Icc (0 : ℝ) (Δ * Y), |g y h| ≤ M) :
    ∫ δ in (0 : ℝ)..Δ, ∫ y in (Y / 2)..Y, g y (δ * y)
      = ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (Y / 2)..Y, genK g Δ y h := by
  have hYh : Y / 2 ≤ Y := by linarith
  rw [genAvg_swap (by linarith) hΔ hgl hM]
  have e : ∫ y in (Y / 2)..Y, ∫ δ in (0 : ℝ)..Δ, g y (δ * y)
      = ∫ y in (Y / 2)..Y, ∫ h in (0 : ℝ)..(Δ * Y), genK g Δ y h := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hYh] at hy
    have hy1 : 1 ≤ y := by linarith [hy.1]
    show ∫ δ in (0 : ℝ)..Δ, g y (δ * y) = ∫ h in (0 : ℝ)..(Δ * Y), genK g Δ y h
    rw [genAvg_subst (g := g) (y := y) (by linarith) Δ]
    exact genK_inner hg hM0 (hM y hy) hΔ hy1 hy.2
  rw [e]
  exact intervalIntegral_swap_of_bound (F := genK g Δ) (M := M) hYh
    (mul_nonneg hΔ (by linarith)) (measurable_uncurry_genK hg Δ)
    (fun y hy h hh => genK_abs_le (by linarith [hy.1]) hM0 (hM y hy h hh))

/-- For `0 < Δ`, `0 ≤ h ≤ ΔY` and `Y ≥ 2`:
`∫_{Y/2}^Y K_g(y, h) dy = ∫_{max(Y/2, h/Δ)}^Y g(y, h)/y dy`. -/
theorem genK_outer {g : ℝ → ℝ → ℝ} {Y Δ h M : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ) (hh0 : 0 ≤ h)
    (hhY : h ≤ Δ * Y) (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.Icc (Y / 2) Y, |g y h| ≤ M) :
    ∫ y in (Y / 2)..Y, genK g Δ y h = ∫ y in (max (Y / 2) (h / Δ))..Y, g y h / y := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max (Y / 2) (h / Δ) := ⟨_, rfl⟩
  rw [← ha]
  have hYh : Y / 2 ≤ Y := by linarith
  have hYa : Y / 2 ≤ a := by
    rw [ha]
    exact le_max_left _ _
  have hha : h / Δ ≤ a := by
    rw [ha]
    exact le_max_right _ _
  have hhΔ : h / Δ ≤ Y := by
    rw [div_le_iff₀ hΔ]
    linarith [mul_comm Δ Y]
  have haY : a ≤ Y := by
    rw [ha]
    exact max_le hYh hhΔ
  have hint : IntervalIntegrable (fun y => genK g Δ y h) MeasureTheory.volume (Y / 2) Y :=
    svIntervalIntegrable_of_bound (M := M) hYh (measurable_uncurry_genK hg Δ).of_uncurry_right
      (fun y hy => genK_abs_le (by linarith [hy.1]) hM0 (hM y hy))
  have hA : IntervalIntegrable (fun y => genK g Δ y h) MeasureTheory.volume (Y / 2) a := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hYa, Set.uIcc_of_le hYh]
    exact Set.Icc_subset_Icc le_rfl haY
  have hB : IntervalIntegrable (fun y => genK g Δ y h) MeasureTheory.volume a Y := by
    apply hint.mono_set
    rw [Set.uIcc_of_le haY, Set.uIcc_of_le hYh]
    exact Set.Icc_subset_Icc hYa le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have e1 : ∫ y in (Y / 2)..a, genK g Δ y h = (a - Y / 2) * 0 := by
    apply integral_eq_of_eqOn_Ioo hYa
    intro y hy
    have hya : y < h / Δ := by
      have h1 : y < max (Y / 2) (h / Δ) := by
        rw [← ha]
        exact hy.2
      rcases lt_max_iff.mp h1 with h2 | h2
      · linarith [hy.1]
      · exact h2
    have hlt : y * Δ < h := (lt_div_iff₀ hΔ).mp hya
    have hlt' : Δ * y < h := by linarith [mul_comm y Δ]
    show (if h ≤ Δ * y then g y h / y else 0) = 0
    rw [if_neg (not_le.mpr hlt')]
  have e2 : ∫ y in a..Y, genK g Δ y h = ∫ y in a..Y, g y h / y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le haY] at hy
    have h1 : h / Δ ≤ y := le_trans hha hy.1
    have h2 : h ≤ Δ * y := by
      rw [div_le_iff₀ hΔ] at h1
      linarith [mul_comm y Δ]
    show (if h ≤ Δ * y then g y h / y else 0) = g y h / y
    rw [if_pos h2]
  rw [e1, e2, mul_zero, zero_add]

/-- **The reduction for a general integrand**: if `g` is jointly measurable, `(δ, y) ↦ g(y, δy)`
is measurable and `|g| ≤ M` on `[Y/2, Y] × [0, ΔY]`, then for `Y ≥ 2` and `Δ > 0`,
`∫₀^Δ ∫_{Y/2}^Y g(y, δy) dy dδ = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y g(y, h)/y dy dh`. -/
theorem genAvg_eq_reduced {g : ℝ → ℝ → ℝ} {Y Δ M : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ)
    (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgl : Measurable fun p : ℝ × ℝ => g p.2 (p.1 * p.2)) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.Icc (Y / 2) Y, ∀ h ∈ Set.Icc (0 : ℝ) (Δ * Y), |g y h| ≤ M) :
    ∫ δ in (0 : ℝ)..Δ, ∫ y in (Y / 2)..Y, g y (δ * y)
      = ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (max (Y / 2) (h / Δ))..Y, g y h / y := by
  rw [genAvg_eq_genK hY hΔ.le hg hgl hM0 hM]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [Set.uIcc_of_le (mul_nonneg hΔ.le (by linarith))] at hh
  exact genK_outer hY hΔ hh.1 hh.2 hg hM0 (fun y hy => hM y hy h hh)

/-! ## The model density -/

/-- `|log x| ≤ x + x⁻¹` for `x > 0`. -/
theorem abs_log_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have hi : 0 < x⁻¹ := inv_pos.mpr hx
  have h1 := log_le_sub_one_of_pos' hx
  have h2 := log_le_sub_one_of_pos' hi
  rw [Real.log_inv] at h2
  rw [abs_le]
  constructor <;> linarith

/-- For `1 ≤ y` and `0 ≤ h ≤ D`: `|m(y, h)| ≤ y + D² + D`. -/
theorem svModel_abs_le {y h D : ℝ} (hy : 1 ≤ y) (hh0 : 0 ≤ h) (hhD : h ≤ D) :
    |svModel y h| ≤ y + D ^ 2 + D := by
  have hy0 : 0 < y := by linarith
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · subst h0
    unfold svModel
    rw [zero_mul, abs_zero]
    nlinarith [sq_nonneg D]
  · have hne : h ≠ 0 := hpos.ne'
    have hx : 0 < y / h := div_pos hy0 hpos
    have hl := abs_log_le_add_inv hx
    have e1 : h * (y / h) = y := by
      rw [← mul_div_assoc, mul_comm h y, mul_div_assoc, div_self hne, mul_one]
    have e2 : h * (y / h)⁻¹ = h ^ 2 / y := by
      rw [inv_div, ← mul_div_assoc, sq]
    have h4 : h ^ 2 / y ≤ D ^ 2 := by
      rw [div_le_iff₀ hy0]
      nlinarith
    have h1 : |Real.log (y / h) + 1| ≤ |Real.log (y / h)| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (y / h))],
        by linarith [le_abs_self (Real.log (y / h))]⟩
    have h2 : h * |Real.log (y / h)| ≤ h * (y / h + (y / h)⁻¹) :=
      mul_le_mul_of_nonneg_left hl hpos.le
    rw [mul_add, e1, e2] at h2
    have h3 : h * |Real.log (y / h) + 1| ≤ h * (|Real.log (y / h)| + 1) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_add, mul_one] at h3
    unfold svModel
    rw [abs_mul, abs_of_pos hpos]
    linarith

/-- `(y, h) ↦ m(y, h)` is jointly measurable. -/
theorem measurable_svModel : Measurable fun p : ℝ × ℝ => svModel p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => svModel p.1 p.2) =
      fun p : ℝ × ℝ => p.2 * (Real.log (p.1 / p.2) + 1) := by
    funext p
    rfl
  rw [e]
  exact measurable_snd.mul
    ((Real.measurable_log.comp (measurable_fst.div measurable_snd)).add_const 1)

/-- `(δ, y) ↦ m(y, δy)` is jointly measurable. -/
theorem measurable_svModel_line : Measurable fun p : ℝ × ℝ => svModel p.2 (p.1 * p.2) := by
  have e : (fun p : ℝ × ℝ => svModel p.2 (p.1 * p.2)) =
      fun p : ℝ × ℝ => (p.1 * p.2) * (Real.log (p.2 / (p.1 * p.2)) + 1) := by
    funext p
    rfl
  rw [e]
  exact (measurable_fst.mul measurable_snd).mul
    ((Real.measurable_log.comp (measurable_snd.div (measurable_fst.mul measurable_snd))).add_const 1)

/-- `∫_{Y/2}^Y m(y, δy) dy = (3/8) Y² δ(log(1/δ) + 1)` for `Y > 0`. -/
theorem svModel_inner {Y : ℝ} (hY : 0 < Y) (δ : ℝ) :
    ∫ y in (Y / 2)..Y, svModel y (δ * y) = 3 / 8 * Y ^ 2 * (δ * (Real.log (1 / δ) + 1)) := by
  have hYh : Y / 2 ≤ Y := by linarith
  have e : ∀ y ∈ Set.uIcc (Y / 2) Y,
      svModel y (δ * y) = δ * (Real.log (1 / δ) + 1) * y := by
    intro y hy
    rw [Set.uIcc_of_le hYh] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [svModel_line hy0.ne']
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, integral_id]
  ring

/-! ## Integration by parts for the model and for `f² - m` -/

/-- `J_M(t, h) = ht log(t/h)`, the main term of `J(t, h)` and the primitive of `m(·, h)`. -/
noncomputable def svJM (t h : ℝ) : ℝ := h * t * Real.log (t / h)

/-- `E(t, h) = J(t, h) - J_M(t, h)`. -/
noncomputable def svE (t h : ℝ) : ℝ := contVar t h - svJM t h

theorem svJM_div {t h : ℝ} (ht : t ≠ 0) : svJM t h / t = h * Real.log (t / h) := by
  unfold svJM
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  linear_combination (h * Real.log (t / h)) * hinv

/-- **Integration by parts for the model**: for `h > 0` and `0 < a ≤ b`,
`∫_a^b m(y, h)/y dy = J_M(b, h)/b - J_M(a, h)/a + ∫_a^b J_M(t, h)/t² dt`. -/
theorem svModel_integral_div_eq {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, svModel y h / y
      = svJM b h / b - svJM a h / a + ∫ t in a..b, svJM t h / t ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hpt : ∀ t ∈ Set.uIcc a b, svModel t h / t = svJM t h / t ^ 2 + h * t⁻¹ := by
    intro t ht
    have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ (hpos t ht).ne'
    unfold svModel svJM
    linear_combination (-(h * Real.log (t / h) * t⁻¹)) * hinv
  have hlog : ContinuousOn (fun t : ℝ => Real.log (t / h)) (Set.uIcc a b) :=
    (continuousOn_id.div_const h).log (fun t ht => (div_pos (hpos t ht) hh).ne')
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_inv₀.mono (fun x hx => Set.mem_compl_singleton_iff.mpr (hpos x hx).ne')
  have i4 : IntervalIntegrable (fun t => svJM t h / t ^ 2) MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun t : ℝ => h * t * Real.log (t / h) / t ^ 2) (Set.uIcc a b) :=
      ((continuousOn_const.mul continuousOn_id).mul hlog).div (continuous_pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
    exact hc.intervalIntegrable
  have i5 : IntervalIntegrable (fun t : ℝ => h * t⁻¹) MeasureTheory.volume a b :=
    (continuousOn_const.mul hinv).intervalIntegrable
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add i4 i5,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb, svJM_div hb.ne',
    svJM_div ha.ne', Real.log_div hb.ne' ha.ne', Real.log_div hb.ne' hh.ne',
    Real.log_div ha.ne' hh.ne']
  ring

/-- **Integration by parts for `f² - m`**: for `h > 0` and `0 < a ≤ b`, with `E = J - J_M`,
`∫_a^b (f(y, h)² - m(y, h))/y dy = E(b, h)/b - E(a, h)/a + ∫_a^b E(t, h)/t² dt`. -/
theorem winSq_sub_model_integral_div_eq {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (winSq h y - svModel y h) / y
      = svE b h / b - svE a h / a + ∫ t in a..b, svE t h / t ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_inv₀.mono (fun x hx => Set.mem_compl_singleton_iff.mpr (hpos x hx).ne')
  have hw : IntervalIntegrable (winSq h) MeasureTheory.volume a b := by
    apply (winSq_intervalIntegrable h hh.le hb.le).mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb.le]
    exact Set.Icc_subset_Icc ha.le le_rfl
  have i1 : IntervalIntegrable (fun y => winSq h y / y) MeasureTheory.volume a b := by
    simpa only [div_eq_mul_inv] using hw.mul_continuousOn hinv
  have hlog : ContinuousOn (fun t : ℝ => Real.log (t / h)) (Set.uIcc a b) :=
    (continuousOn_id.div_const h).log (fun t ht => (div_pos (hpos t ht) hh).ne')
  have i2 : IntervalIntegrable (fun y => svModel y h / y) MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun y : ℝ => h * (Real.log (y / h) + 1) / y) (Set.uIcc a b) :=
      (continuousOn_const.mul (hlog.add continuousOn_const)).div continuousOn_id
        (fun y hy => (hpos y hy).ne')
    exact hc.intervalIntegrable
  have hJc : ContinuousOn (fun t => contVar t h) (Set.uIcc a b) := by
    have hI : MeasureTheory.IntegrableOn (winSq h) (Set.uIcc 0 b) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hb.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp
        (winSq_intervalIntegrable h hh.le hb.le)
    have h0 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, winSq h t) (Set.uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval hI
    rw [Set.uIcc_of_le hb.le] at h0
    rw [Set.uIcc_of_le hab]
    exact h0.mono (Set.Icc_subset_Icc ha.le le_rfl)
  have i3 : IntervalIntegrable (fun t => contVar t h / t ^ 2) MeasureTheory.volume a b :=
    (hJc.div (continuous_pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (hpos t ht).ne')).intervalIntegrable
  have i4 : IntervalIntegrable (fun t => svJM t h / t ^ 2) MeasureTheory.volume a b := by
    have hc : ContinuousOn (fun t : ℝ => h * t * Real.log (t / h) / t ^ 2) (Set.uIcc a b) :=
      ((continuousOn_const.mul continuousOn_id).mul hlog).div (continuous_pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
    exact hc.intervalIntegrable
  have e1 : ∫ y in a..b, (winSq h y - svModel y h) / y
      = ∫ y in a..b, (winSq h y / y - svModel y h / y) := by
    apply intervalIntegral.integral_congr
    intro y _
    show (winSq h y - svModel y h) / y = winSq h y / y - svModel y h / y
    exact sub_div _ _ _
  have e2 : ∫ t in a..b, svE t h / t ^ 2
      = ∫ t in a..b, (contVar t h / t ^ 2 - svJM t h / t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    show (contVar t h - svJM t h) / t ^ 2 = contVar t h / t ^ 2 - svJM t h / t ^ 2
    exact sub_div _ _ _
  rw [e1, e2, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub i3 i4,
    winSq_integral_div_eq h hh.le ha hab, svModel_integral_div_eq hh ha hab]
  unfold svE
  ring

/-- **The inner bound**: if `|E(t, h)| ≤ βt` on `[a, b]`, `0 < a ≤ b ≤ 2a`, then
`|∫_a^b (f(y, h)² - m(y, h))/y dy| ≤ 3β`. -/
theorem abs_integral_sub_model_le {h a b β : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    (hb2 : b ≤ 2 * a) (hβ : 0 ≤ β) (hE : ∀ t ∈ Set.Icc a b, |svE t h| ≤ β * t) :
    |∫ y in a..b, (winSq h y - svModel y h) / y| ≤ 3 * β := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [winSq_sub_model_integral_div_eq hh ha hab]
  have k1 : |svE b h / b| ≤ β := by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
    exact hE b ⟨hab, le_rfl⟩
  have k2 : |svE a h / a| ≤ β := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    exact hE a ⟨le_rfl, hab⟩
  have k3 : ‖∫ t in a..b, svE t h / t ^ 2‖ ≤ β / a * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : a < t ∧ t ≤ b := by simpa [Set.uIoc_of_le hab] using ht
    have ht0 : 0 < t := lt_trans ha ht'.1
    have ht2 : 0 < t ^ 2 := pow_pos ht0 2
    show ‖svE t h / t ^ 2‖ ≤ β / a
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
    have hEt := hE t ⟨ht'.1.le, ht'.2⟩
    have hβt : β * t ≤ β / a * t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left ht'.1.le (mul_nonneg hβ ht0.le)]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - a)] at k3
  have k4 : β / a * (b - a) ≤ β := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left (show b - a ≤ a by linarith) hβ]
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

/-! ## The pointwise error -/

/-- **Windows shorter than 1, at real `X`, down to `h = 0`**: for `0 < δ ≤ 1` and all large real
`X`, uniformly in `0 ≤ h < 1`, `|J(X, h) - hX log X| ≤ δ hX log X + (4 + 2·smallC) hX`.
Unconditional (Mathlib's prime number theorem through `contVar_nat_small_bounds`). -/
theorem contVar_small_real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ h : ℝ, 0 ≤ h → h < 1 →
      |contVar X h - h * X * Real.log X|
        ≤ δ * h * X * Real.log X + (4 + 2 * smallC) * h * X := by
  have hC := smallC_pos
  obtain ⟨N₀, hN₀⟩ := contVar_nat_small_bounds hδ0
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max ((N₀ : ℝ) + 1) (max X₂ 2), fun X hX h hh0 hh1 => ?_⟩
  have hX' : max ((N₀ : ℝ) + 1) (max X₂ 2) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨hXN, hXX₂, hX2⟩ := hX'
  have hL1 : 1 ≤ Real.log X := hX₂ X hXX₂
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLX : Real.log X ≤ X - 1 := log_le_sub_one_of_pos' hX0
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0.le
  have hN2 : X < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one X
  have hNN₀ : N₀ ≤ N := by rw [hNdef]; exact Nat.le_floor (by linarith)
  have hNpos : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hsw1, hsw2⟩ := contVar_floor_sandwich h hh0 X hX0.le
  rw [← hNdef] at hsw1 hsw2
  obtain ⟨lo, -⟩ := hN₀ N hNN₀ h hh0 hh1
  obtain ⟨-, up⟩ := hN₀ (N + 1) (by omega) h hh0 hh1
  push_cast at up
  have hNpos' : (0 : ℝ) < N := by linarith
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log X + 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at h1
    linarith
  have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLNl : Real.log X ≤ Real.log N + 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : Real.log X ≤ Real.log (2 * N) := Real.log_le_log hX0 (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos'.ne'] at h1
    linarith
  -- the upper bound
  have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (X + 1) * (Real.log X + 1) :=
    mul_le_mul (by linarith) hLN1 hLN1' (by linarith)
  have u1' : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ X * Real.log X + 2 * X := by
    linarith
  have u2 : h * ((1 + δ) * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)))
      ≤ h * ((1 + δ) * (X * Real.log X + 2 * X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1' (by linarith)) hh0
  have u3 : h * smallC * ((N : ℝ) + 1) ≤ h * smallC * (X + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh0 hC.le)
  -- the lower bound
  have l1 : (X - 1) * (Real.log X - 1) ≤ (N : ℝ) * Real.log N :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hNpos'.le
  have l1' : X * Real.log X - 2 * X ≤ (N : ℝ) * Real.log N := by linarith
  have l2 : h * ((1 - δ) * (X * Real.log X - 2 * X))
      ≤ h * ((1 - δ) * ((N : ℝ) * Real.log N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1' (by linarith)) hh0
  have l3 : h * smallC * (N : ℝ) ≤ h * smallC * X :=
    mul_le_mul_of_nonneg_left hN1 (mul_nonneg hh0 hC.le)
  -- comparison terms
  have hP0 : 0 ≤ h * X := mul_nonneg hh0 hX0.le
  have g1 : h * X * δ ≤ h * X * 1 := mul_le_mul_of_nonneg_left hδ1 hP0
  have g2 : 0 ≤ h * X * δ := mul_nonneg hP0 hδ0.le
  have g3 : h * smallC * 1 ≤ h * smallC * X :=
    mul_le_mul_of_nonneg_left hX1 (mul_nonneg hh0 hC.le)
  have g4 : 0 ≤ h * smallC * X := mul_nonneg (mul_nonneg hh0 hC.le) hX0.le
  rw [abs_le]
  constructor <;> linarith

/-- **The pointwise error**: `ContVarAsymp θ` (`0 < θ`) and `0 < ε ≤ 1` give `Y₀ ≥ 2` such that for
all `Y ≥ Y₀`, every `H` with `(log Y)⁻⁴ ≤ H ≤ (Y/2)^θ`, every `h ∈ (0, H]` and every
`t ∈ [Y/2, Y]`, `|J(t, h) - ht log(t/h)| ≤ (ε h log Y + (4 + 2·smallC) h + 4h log log Y + H) t`. -/
theorem svE_bound {θ : ℝ} (hθ0 : 0 < θ) (hC : ContVarAsymp θ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y ≥ Y₀, ∀ H : ℝ, (Real.log Y)⁻¹ ^ 4 ≤ H → H ≤ (Y / 2) ^ θ →
      ∀ h : ℝ, 0 < h → h ≤ H → ∀ t ∈ Set.Icc (Y / 2) Y,
        |svE t h| ≤ (ε * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + H) * t := by
  have hsC := smallC_pos
  obtain ⟨X₀, hX₀⟩ := hC ε hε0
  obtain ⟨X₁, hX₁⟩ := contVar_small_real hε0 hε1
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max (max (2 * X₀) (2 * X₁)) (max (2 * X₂) 2), le_max_of_le_right (le_max_right _ _),
    fun Y hY H hHlo hHhi h hh0 hhH t ht => ?_⟩
  have hY' : max (max (2 * X₀) (2 * X₁)) (max (2 * X₂) 2) ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨⟨hYX₀, hYX₁⟩, hYX₂, hY2⟩ := hY'
  have ht0 : 0 < t := by linarith [ht.1]
  have htX₀ : X₀ ≤ t := by linarith [ht.1]
  have htX₁ : X₁ ≤ t := by linarith [ht.1]
  have htX₂ : X₂ ≤ t := by linarith [ht.1]
  have hlt1 : 1 ≤ Real.log t := hX₂ t htX₂
  have hltY : Real.log t ≤ Real.log Y := Real.log_le_log ht0 ht.2
  have hL1 : 1 ≤ Real.log Y := le_trans hlt1 hltY
  have hLpos : 0 < Real.log Y := by linarith
  have hlL : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg hL1
  have hH0 : 0 ≤ H := le_trans hh0.le hhH
  have n1 : 0 ≤ (4 + 2 * smallC) * h * t :=
    mul_nonneg (mul_nonneg (by linarith) hh0.le) ht0.le
  have n2 : 0 ≤ 4 * h * Real.log (Real.log Y) * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh0.le) hlL) ht0.le
  have n3 : 0 ≤ H * t := mul_nonneg hH0 ht0.le
  have e1 : ε * h * t * Real.log t ≤ ε * h * t * Real.log Y :=
    mul_le_mul_of_nonneg_left hltY (mul_nonneg (mul_nonneg hε0.le hh0.le) ht0.le)
  have hexp : (ε * h * Real.log Y + (4 + 2 * smallC) * h
        + 4 * h * Real.log (Real.log Y) + H) * t
      = ε * h * t * Real.log Y + (4 + 2 * smallC) * h * t
        + 4 * h * Real.log (Real.log Y) * t + H * t := by ring
  rw [hexp]
  unfold svE svJM
  by_cases h1 : h < 1
  · -- windows shorter than 1
    have hB := hX₁ t htX₁ h hh0.le h1
    have hlogh : Real.log h ≤ 0 := Real.log_nonpos hh0.le h1.le
    have hmain : Real.log (t / h) = Real.log t - Real.log h := Real.log_div ht0.ne' hh0.ne'
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (Real.log Y)⁻¹ ^ 4 := ⟨_, rfl⟩
    have hℓ0 : 0 < ℓ := by
      rw [hℓ]
      exact pow_pos (inv_pos.mpr hLpos) 4
    have hℓH : ℓ ≤ H := by
      rw [hℓ]
      exact hHlo
    have hlogℓ : Real.log ℓ = -(4 * Real.log (Real.log Y)) := by
      rw [hℓ, Real.log_pow, Real.log_inv]
      push_cast
      ring
    have hq := log_le_sub_one_of_pos' (div_pos hℓ0 hh0)
    rw [Real.log_div hℓ0.ne' hh0.ne', hlogℓ] at hq
    have hq2 : h * (-Real.log h) ≤ 4 * h * Real.log (Real.log Y) + ℓ := by
      have hm := mul_le_mul_of_nonneg_left hq hh0.le
      have e : h * (ℓ / h - 1) = ℓ - h := by
        rw [mul_sub, mul_one, mul_div_assoc', mul_comm h ℓ, mul_div_assoc, div_self hh0.ne',
          mul_one]
      rw [e] at hm
      nlinarith
    have hq3 : h * (-Real.log h) * t ≤ (4 * h * Real.log (Real.log Y) + H) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have hq4 : 0 ≤ h * (-Real.log h) * t :=
      mul_nonneg (mul_nonneg hh0.le (by linarith)) ht0.le
    rw [hmain]
    rw [abs_le] at hB ⊢
    obtain ⟨hB1, hB2⟩ := hB
    constructor <;> linarith
  · -- windows of length at least 1
    have h1' : 1 ≤ h := not_lt.mp h1
    have hltpos : 0 < Real.log t := by linarith
    have hlow : (Real.log t)⁻¹ ^ 4 ≤ h := by
      rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hltpos 4)]
      have hL2 : 1 ≤ Real.log t ^ 2 := by nlinarith
      have hL4 : 1 ≤ Real.log t ^ 4 := by nlinarith
      nlinarith [mul_le_mul h1' hL4 zero_le_one hh0.le]
    have hθt : h ≤ t ^ θ :=
      le_trans hhH (le_trans hHhi (Real.rpow_le_rpow (by linarith) ht.1 hθ0.le))
    have hA := hX₀ t htX₀ h hlow hθt
    rw [abs_le] at hA ⊢
    obtain ⟨hA1, hA2⟩ := hA
    constructor <;> linarith

end MPCClean

#print axioms MPCClean.genAvg_swap
#print axioms MPCClean.genAvg_subst
#print axioms MPCClean.genK_abs_le
#print axioms MPCClean.measurable_uncurry_genK
#print axioms MPCClean.genK_inner
#print axioms MPCClean.genAvg_eq_genK
#print axioms MPCClean.genK_outer
#print axioms MPCClean.genAvg_eq_reduced
#print axioms MPCClean.abs_log_le_add_inv
#print axioms MPCClean.svModel_abs_le
#print axioms MPCClean.measurable_svModel
#print axioms MPCClean.measurable_svModel_line
#print axioms MPCClean.svModel_inner
#print axioms MPCClean.svJM_div
#print axioms MPCClean.svModel_integral_div_eq
#print axioms MPCClean.winSq_sub_model_integral_div_eq
#print axioms MPCClean.abs_integral_sub_model_le
#print axioms MPCClean.contVar_small_real
#print axioms MPCClean.svE_bound
