import MPCClean.SVUnsmooth

/-!
# Angle 13 step 12 (run 22): the exact reduction of `A(Y, Δ)` and the upper clause

`SVAvgStatement` (`SVPieces.lean`) is the last unproved step of `SaffariVaughanStatement`: it
asks that `ContVarAsymp θ`, the fixed-`h` asymptotic for
`J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy`, give `AvgBlockAsymp θ`, the asymptotic and the upper
bound for `A(Y, Δ) = ∫₀^Δ B(Y, δ) dδ`, `B(Y, δ) = ∫_{Y/2}^Y f(y, δy)² dy`,
`f(y, h) = ψ(y + h) - ψ(y) - h`.

Proved here:

* `intervalIntegral_swap_of_bound`: Fubini–Tonelli for interval integrals over a rectangle, for a
  jointly measurable function bounded there.
* `relSq_integral_subst`: for `y > 0`, `∫₀^Δ f(y, δy)² dδ = y⁻¹ ∫₀^{Δy} f(y, h)² dh` (`h = δy`).
* `svA_eq_outer`: `A(Y, Δ) = ∫_{Y/2}^Y y⁻¹ ∫₀^{Δy} f(y, h)² dh dy` (`Y > 0`, `Δ ≥ 0`).
* `svA_eq_svK`: with `K(y, h) = f(y, h)²/y` for `h ≤ Δy` and `0` otherwise,
  `A(Y, Δ) = ∫₀^{ΔY} ∫_{Y/2}^Y K(y, h) dy dh` (`Y ≥ 2`, `Δ ≥ 0`).
* `svA_eq_reduced`, **the exact reduction**: for `Y ≥ 2` and `Δ > 0`,
  `A(Y, Δ) = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y f(y, h)² dy/y dh`.
* `svA_eq_contVar`: the same with the inner integral written through `J` by
  `winSq_integral_div_eq`: with `a = max(Y/2, h/Δ)`,
  `A(Y, Δ) = ∫₀^{ΔY} (J(Y, h)/Y - J(a, h)/a + ∫_a^Y J(t, h) t⁻² dt) dh`.
* `contVar_upper`: `ContVarAsymp θ` gives `J(Y, h) ≤ K hY log Y` for all `0 ≤ h ≤ Y^θ` and all large
  `Y`. Windows `h < 1` use the unconditional bounds of `ContVarSmall.lean`
  (`contVar_nat_small_bounds`, `contVar_floor_sandwich`); windows `h ≥ 1` use `ContVarAsymp θ`
  with `ε = 1` (`h ≥ 1 ≥ (log Y)⁻⁴`).
* `avgBlock_upper`, **the upper clause of `AvgBlockAsymp θ`**: `ContVarAsymp θ` gives
  `A(Y, Δ) ≤ K Δ²Y² log Y` for all `Δ ≥ 0` with `ΔY ≤ (Y/2)^θ` and all large `Y`. The proof bounds
  `∫_{Y/2}^Y K(y, h) dy ≤ (2/Y) J(Y, h) ≤ 2K h log Y` and integrates in `h`.

Stated here, not proved: `SVAvgMainStatement`, the asymptotic clause alone
(`AvgBlockMain θ`). `svAvg_of_main` proves `SVAvgMainStatement → SVAvgStatement`, and
`fNearOne_of_avgPair_svMain` is the backbone with it.

This formalizes the averaging step of Chan's proof of his Theorem 2.1 (arXiv math/0206292, under
RH there) at leading order; the reduction is exact and needs no hypothesis. Nothing here is new
mathematics, and nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## Fubini–Tonelli on a rectangle -/

/-- **Swapping interval integrals** over `[a, b] × [c, d]` for a jointly measurable function
bounded on the rectangle. -/
theorem intervalIntegral_swap_of_bound {F : ℝ → ℝ → ℝ} {a b c d M : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hF : Measurable (Function.uncurry F))
    (hM : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |F x y| ≤ M) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hfin : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (Set.Ioc a b ×ˢ Set.Ioc c d) ≠ ⊤ := by
    rw [MeasureTheory.Measure.prod_prod]
    first
    | exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    | (rw [Real.volume_Ioc, Real.volume_Ioc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hint : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) hfin
      hF.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (MeasureTheory.ae_of_all _ (fun p hp => ?_))
    rw [Real.norm_eq_abs]
    exact hM p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hint

/-! ## The first swap and the substitution `h = δy` -/

/-- `(y, h) ↦ f(y, h)²` is jointly measurable. -/
theorem measurable_uncurry_winSq : Measurable (fun p : ℝ × ℝ => winSq p.2 p.1) := by
  have e : (fun p : ℝ × ℝ => winSq p.2 p.1) = fun p : ℝ × ℝ =>
      (Chebyshev.psi (p.1 + p.2) - Chebyshev.psi p.1 - p.2) ^ 2 := by
    funext p
    rfl
  rw [e]
  exact (((measurable_psi.comp (measurable_fst.add measurable_snd)).sub
    (measurable_psi.comp measurable_fst)).sub measurable_snd).pow_const 2

/-- For `0 ≤ h ≤ D` and `0 ≤ y ≤ W`: `f(y, h)² ≤ (ψ(W + D) + D)²`. -/
theorem winSq_le_of_le {h D y W : ℝ} (hh0 : 0 ≤ h) (hhD : h ≤ D) (hy0 : 0 ≤ y) (hyW : y ≤ W) :
    winSq h y ≤ (Chebyshev.psi (W + D) + D) ^ 2 := by
  have hm1 : Chebyshev.psi y ≤ Chebyshev.psi (y + h) := Chebyshev.psi_mono (by linarith)
  have hm2 : Chebyshev.psi (y + h) ≤ Chebyshev.psi (W + D) := Chebyshev.psi_mono (by linarith)
  have hp0 : 0 ≤ Chebyshev.psi y := Chebyshev.psi_nonneg y
  show (Chebyshev.psi (y + h) - Chebyshev.psi y - h) ^ 2 ≤ (Chebyshev.psi (W + D) + D) ^ 2
  exact sq_le_sq' (by linarith) (by linarith)

/-- **The first swap**: `A(Y, Δ) = ∫_{Y/2}^Y ∫₀^Δ f(y, δy)² dδ dy` (`Y, Δ ≥ 0`). -/
theorem svA_swap {Y Δ : ℝ} (hY : 0 ≤ Y) (hΔ : 0 ≤ Δ) :
    svA Y Δ = ∫ y in (Y / 2)..Y, ∫ δ in (0 : ℝ)..Δ, relSq δ y := by
  unfold svA
  simp only [svB_eq_relSq]
  exact intervalIntegral_swap_of_bound (F := relSq)
    (M := (Chebyshev.psi (Y + Δ * Y) + Δ * Y) ^ 2) hΔ (by linarith) measurable_uncurry_relSq
    (fun δ hδ y hy => by
      rw [abs_of_nonneg (relSq_nonneg δ y)]
      exact relSq_le_of_le hδ.1 hδ.2 (by linarith [hy.1]) hy.2)

/-- **The substitution `h = δy`**: for `y > 0`,
`∫₀^Δ f(y, δy)² dδ = y⁻¹ ∫₀^{Δy} f(y, h)² dh`. -/
theorem relSq_integral_subst {y : ℝ} (hy : 0 < y) (Δ : ℝ) :
    ∫ δ in (0 : ℝ)..Δ, relSq δ y = y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), winSq h y := by
  have h1 : (∫ δ in (0 : ℝ)..Δ, winSq (δ * y) y)
      = y⁻¹ • ∫ h in ((0 : ℝ) * y)..(Δ * y), winSq h y :=
    intervalIntegral.integral_comp_mul_right (fun h => winSq h y) hy.ne'
  rw [zero_mul, smul_eq_mul] at h1
  exact h1

/-- `A(Y, Δ) = ∫_{Y/2}^Y y⁻¹ ∫₀^{Δy} f(y, h)² dh dy` (`Y > 0`, `Δ ≥ 0`). -/
theorem svA_eq_outer {Y Δ : ℝ} (hY : 0 < Y) (hΔ : 0 ≤ Δ) :
    svA Y Δ = ∫ y in (Y / 2)..Y, y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), winSq h y := by
  rw [svA_swap hY.le hΔ]
  apply intervalIntegral.integral_congr
  intro y hy
  have hYh : Y / 2 ≤ Y := by linarith
  rw [Set.uIcc_of_le hYh] at hy
  exact relSq_integral_subst (by linarith [hy.1]) Δ

/-! ## The region `h ≤ Δy` as an integrand on a rectangle -/

/-- `K(y, h) = f(y, h)²/y` for `h ≤ Δy`, and `0` otherwise. -/
noncomputable def svK (Δ y h : ℝ) : ℝ := if h ≤ Δ * y then winSq h y / y else 0

theorem svK_nonneg {Δ y h : ℝ} (hy : 0 ≤ y) : 0 ≤ svK Δ y h := by
  unfold svK
  split_ifs
  · exact div_nonneg (winSq_nonneg h y) hy
  · exact le_refl 0

/-- For `1 ≤ y ≤ Y` and `0 ≤ h ≤ D`: `|K(y, h)| ≤ (ψ(Y + D) + D)²`. -/
theorem svK_abs_le {Δ y Y h D : ℝ} (hy1 : 1 ≤ y) (hyY : y ≤ Y) (hh0 : 0 ≤ h) (hhD : h ≤ D) :
    |svK Δ y h| ≤ (Chebyshev.psi (Y + D) + D) ^ 2 := by
  unfold svK
  split_ifs
  · rw [abs_of_nonneg (div_nonneg (winSq_nonneg h y) (by linarith))]
    exact le_trans (div_le_self (winSq_nonneg h y) hy1)
      (winSq_le_of_le hh0 hhD (by linarith) hyY)
  · rw [abs_zero]
    positivity

/-- For `y ≥ Y/2 > 0`: `K(y, h) ≤ (2/Y) f(y, h)²`. -/
theorem svK_le_two_div {Y Δ y h : ℝ} (hY0 : 0 < Y) (hy : Y / 2 ≤ y) :
    svK Δ y h ≤ 2 / Y * winSq h y := by
  have hy0 : 0 < y := by linarith
  have hw := winSq_nonneg h y
  have h2 : 0 ≤ 2 / Y * winSq h y := mul_nonneg (div_nonneg (by norm_num) hY0.le) hw
  unfold svK
  split_ifs
  · rw [div_le_iff₀ hy0]
    have h1 : 1 ≤ 2 / Y * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hY0]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hw]
  · exact h2

/-- `(y, h) ↦ K(y, h)` is jointly measurable. -/
theorem measurable_uncurry_svK (Δ : ℝ) : Measurable (Function.uncurry (svK Δ)) := by
  have e : Function.uncurry (svK Δ) = fun p : ℝ × ℝ =>
      if p.2 ≤ Δ * p.1 then winSq p.2 p.1 / p.1 else 0 := by
    funext p
    rfl
  rw [e]
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Δ * p.1} :=
    measurableSet_le measurable_snd (measurable_fst.const_mul Δ)
  have hw : Measurable fun p : ℝ × ℝ => winSq p.2 p.1 / p.1 := by
    first
    | exact measurable_uncurry_winSq.div measurable_fst
    | fun_prop
    | measurability
  exact Measurable.ite hs hw measurable_const

theorem measurable_svK_h (Δ y : ℝ) : Measurable (svK Δ y) := by
  first
  | exact (measurable_uncurry_svK Δ).of_uncurry_left
  | exact (measurable_uncurry_svK Δ).comp (measurable_const.prodMk measurable_id)
  | exact (measurable_uncurry_svK Δ).comp (measurable_const.prod_mk measurable_id)

theorem measurable_svK_y (Δ h : ℝ) : Measurable fun y => svK Δ y h := by
  first
  | exact (measurable_uncurry_svK Δ).of_uncurry_right
  | exact (measurable_uncurry_svK Δ).comp (measurable_id.prodMk measurable_const)
  | exact (measurable_uncurry_svK Δ).comp (measurable_id.prod_mk measurable_const)

/-- `h ↦ K(y, h)` is interval integrable on `[0, ΔY]` (`Δ ≥ 0`, `1 ≤ y ≤ Y`). -/
theorem svK_h_intervalIntegrable {Δ y Y : ℝ} (hΔ : 0 ≤ Δ) (hy1 : 1 ≤ y) (hyY : y ≤ Y) :
    IntervalIntegrable (svK Δ y) MeasureTheory.volume 0 (Δ * Y) :=
  svIntervalIntegrable_of_bound (M := (Chebyshev.psi (Y + Δ * Y) + Δ * Y) ^ 2)
    (mul_nonneg hΔ (by linarith)) (measurable_svK_h Δ y)
    (fun _ hh => svK_abs_le hy1 hyY hh.1 hh.2)

/-- `y ↦ K(y, h)` is interval integrable on `[Y/2, Y]` (`Y ≥ 2`, `h ≥ 0`). -/
theorem svK_y_intervalIntegrable {Δ h Y : ℝ} (hY : 2 ≤ Y) (hh : 0 ≤ h) :
    IntervalIntegrable (fun y => svK Δ y h) MeasureTheory.volume (Y / 2) Y :=
  svIntervalIntegrable_of_bound (M := (Chebyshev.psi (Y + h) + h) ^ 2) (by linarith)
    (measurable_svK_y Δ h) (fun _ hy => svK_abs_le (by linarith [hy.1]) hy.2 hh le_rfl)

/-- For `1 ≤ y ≤ Y` and `Δ ≥ 0`: `y⁻¹ ∫₀^{Δy} f(y, h)² dh = ∫₀^{ΔY} K(y, h) dh`. -/
theorem svK_inner {Δ y Y : ℝ} (hΔ : 0 ≤ Δ) (hy1 : 1 ≤ y) (hyY : y ≤ Y) :
    y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), winSq h y = ∫ h in (0 : ℝ)..(Δ * Y), svK Δ y h := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 ≤ Δ * y := mul_nonneg hΔ hy0.le
  have h2 : Δ * y ≤ Δ * Y := mul_le_mul_of_nonneg_left hyY hΔ
  have hint := svK_h_intervalIntegrable hΔ hy1 hyY
  have hA : IntervalIntegrable (svK Δ y) MeasureTheory.volume 0 (Δ * y) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le (le_trans h1 h2)]
    exact Set.Icc_subset_Icc le_rfl h2
  have hB : IntervalIntegrable (svK Δ y) MeasureTheory.volume (Δ * y) (Δ * Y) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (le_trans h1 h2)]
    exact Set.Icc_subset_Icc h1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have e1 : ∫ h in (0 : ℝ)..(Δ * y), svK Δ y h = ∫ h in (0 : ℝ)..(Δ * y), winSq h y / y := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [Set.uIcc_of_le h1] at hh
    show (if h ≤ Δ * y then winSq h y / y else 0) = winSq h y / y
    rw [if_pos hh.2]
  have e2 : ∫ h in (Δ * y)..(Δ * Y), svK Δ y h = (Δ * Y - Δ * y) * 0 := by
    apply integral_eq_of_eqOn_Ioo h2
    intro h hh
    show (if h ≤ Δ * y then winSq h y / y else 0) = 0
    rw [if_neg (not_le.mpr hh.1)]
  have e3 : ∫ h in (0 : ℝ)..(Δ * y), winSq h y / y
      = y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), winSq h y := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [e1, e2, mul_zero, add_zero, e3]

/-- **The second form**: `A(Y, Δ) = ∫₀^{ΔY} ∫_{Y/2}^Y K(y, h) dy dh` (`Y ≥ 2`, `Δ ≥ 0`). -/
theorem svA_eq_svK {Y Δ : ℝ} (hY : 2 ≤ Y) (hΔ : 0 ≤ Δ) :
    svA Y Δ = ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (Y / 2)..Y, svK Δ y h := by
  rw [svA_eq_outer (by linarith) hΔ]
  have hYh : Y / 2 ≤ Y := by linarith
  have e : ∫ y in (Y / 2)..Y, y⁻¹ * ∫ h in (0 : ℝ)..(Δ * y), winSq h y
      = ∫ y in (Y / 2)..Y, ∫ h in (0 : ℝ)..(Δ * Y), svK Δ y h := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hYh] at hy
    exact svK_inner hΔ (by linarith [hy.1]) hy.2
  rw [e]
  exact intervalIntegral_swap_of_bound (F := svK Δ)
    (M := (Chebyshev.psi (Y + Δ * Y) + Δ * Y) ^ 2) hYh (mul_nonneg hΔ (by linarith))
    (measurable_uncurry_svK Δ)
    (fun y hy h hh => svK_abs_le (by linarith [hy.1]) hy.2 hh.1 hh.2)

/-! ## The exact reduction -/

/-- For `0 < Δ`, `0 ≤ h ≤ ΔY` and `Y ≥ 2`:
`∫_{Y/2}^Y K(y, h) dy = ∫_{max(Y/2, h/Δ)}^Y f(y, h)² dy/y`. -/
theorem svK_outer {Y Δ h : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ) (hh0 : 0 ≤ h) (hhY : h ≤ Δ * Y) :
    ∫ y in (Y / 2)..Y, svK Δ y h = ∫ y in (max (Y / 2) (h / Δ))..Y, winSq h y / y := by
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
  have hint := svK_y_intervalIntegrable (Δ := Δ) hY hh0
  have hA : IntervalIntegrable (fun y => svK Δ y h) MeasureTheory.volume (Y / 2) a := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hYa, Set.uIcc_of_le hYh]
    exact Set.Icc_subset_Icc le_rfl haY
  have hB : IntervalIntegrable (fun y => svK Δ y h) MeasureTheory.volume a Y := by
    apply hint.mono_set
    rw [Set.uIcc_of_le haY, Set.uIcc_of_le hYh]
    exact Set.Icc_subset_Icc hYa le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have e1 : ∫ y in (Y / 2)..a, svK Δ y h = (a - Y / 2) * 0 := by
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
    show (if h ≤ Δ * y then winSq h y / y else 0) = 0
    rw [if_neg (not_le.mpr hlt')]
  have e2 : ∫ y in a..Y, svK Δ y h = ∫ y in a..Y, winSq h y / y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le haY] at hy
    have h1 : h / Δ ≤ y := le_trans hha hy.1
    have h2 : h ≤ Δ * y := by
      rw [div_le_iff₀ hΔ] at h1
      linarith [mul_comm y Δ]
    show (if h ≤ Δ * y then winSq h y / y else 0) = winSq h y / y
    rw [if_pos h2]
  rw [e1, e2, mul_zero, zero_add]

/-- **The exact reduction**: for `Y ≥ 2` and `Δ > 0`,
`A(Y, Δ) = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y f(y, h)² dy/y dh`. -/
theorem svA_eq_reduced {Y Δ : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ) :
    svA Y Δ = ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (max (Y / 2) (h / Δ))..Y, winSq h y / y := by
  rw [svA_eq_svK hY hΔ.le]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [Set.uIcc_of_le (mul_nonneg hΔ.le (by linarith))] at hh
  exact svK_outer hY hΔ hh.1 hh.2

/-- **The exact reduction through `J`**: for `Y ≥ 2` and `Δ > 0`, with `a = max(Y/2, h/Δ)`,
`A(Y, Δ) = ∫₀^{ΔY} (J(Y, h)/Y - J(a, h)/a + ∫_a^Y J(t, h) t⁻² dt) dh`. -/
theorem svA_eq_contVar {Y Δ : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ) :
    svA Y Δ = ∫ h in (0 : ℝ)..(Δ * Y),
      (contVar Y h / Y - contVar (max (Y / 2) (h / Δ)) h / max (Y / 2) (h / Δ)
        + ∫ t in (max (Y / 2) (h / Δ))..Y, contVar t h / t ^ 2) := by
  rw [svA_eq_reduced hY hΔ]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [Set.uIcc_of_le (mul_nonneg hΔ.le (by linarith))] at hh
  have ha0 : 0 < max (Y / 2) (h / Δ) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hhΔ : h / Δ ≤ Y := by
    rw [div_le_iff₀ hΔ]
    linarith [hh.2, mul_comm Δ Y]
  have haY : max (Y / 2) (h / Δ) ≤ Y := max_le (by linarith) hhΔ
  exact winSq_integral_div_eq h hh.1 ha0 haY

/-! ## The upper clause -/

/-- `h ↦ ∫_{Y/2}^Y K(y, h) dy` is measurable (`Y ≥ 0`). -/
theorem measurable_svG {Y : ℝ} (hY : 0 ≤ Y) (Δ : ℝ) :
    Measurable fun h => ∫ y in (Y / 2)..Y, svK Δ y h := by
  have hYh : Y / 2 ≤ Y := by linarith
  have hm : Measurable (Function.uncurry fun (h y : ℝ) => svK Δ y h) := by
    have e : (Function.uncurry fun (h y : ℝ) => svK Δ y h)
        = (Function.uncurry (svK Δ)) ∘ Prod.swap := by
      funext p
      rfl
    rw [e]
    exact (measurable_uncurry_svK Δ).comp measurable_swap
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict (Set.Ioc (Y / 2) Y)) hm.stronglyMeasurable
  have e : (fun h => ∫ y in (Y / 2)..Y, svK Δ y h) = fun h =>
      ∫ y, svK Δ y h ∂(MeasureTheory.volume.restrict (Set.Ioc (Y / 2) Y)) := by
    funext h
    rw [intervalIntegral.integral_of_le hYh]
  rw [e]
  exact h.measurable

/-- For `Y ≥ 2` and `0 ≤ h ≤ D`: `|∫_{Y/2}^Y K(y, h) dy| ≤ (Y - Y/2)(ψ(Y + D) + D)²`. -/
theorem svG_bound {Y Δ h D : ℝ} (hY : 2 ≤ Y) (hh0 : 0 ≤ h) (hhD : h ≤ D) :
    |∫ y in (Y / 2)..Y, svK Δ y h| ≤ (Y - Y / 2) * (Chebyshev.psi (Y + D) + D) ^ 2 := by
  have hYh : Y / 2 ≤ Y := by linarith
  have hnn : 0 ≤ ∫ y in (Y / 2)..Y, svK Δ y h :=
    intervalIntegral.integral_nonneg hYh (fun y hy => svK_nonneg (by linarith [hy.1]))
  rw [abs_of_nonneg hnn]
  have h1 : ∫ y in (Y / 2)..Y, svK Δ y h
      ≤ ∫ _ in (Y / 2)..Y, (Chebyshev.psi (Y + D) + D) ^ 2 :=
    intervalIntegral.integral_mono_on hYh (svK_y_intervalIntegrable hY hh0)
      intervalIntegrable_const
      (fun y hy => le_trans (le_abs_self _) (svK_abs_le (by linarith [hy.1]) hy.2 hh0 hhD))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1

/-- For `Y ≥ 2` and `h ≥ 0`: `∫_{Y/2}^Y K(y, h) dy ≤ (2/Y) J(Y, h)`. -/
theorem svG_le_contVar {Y Δ h : ℝ} (hY : 2 ≤ Y) (hh : 0 ≤ h) :
    ∫ y in (Y / 2)..Y, svK Δ y h ≤ 2 / Y * contVar Y h := by
  have hY0 : 0 < Y := by linarith
  have hYh : Y / 2 ≤ Y := by linarith
  have hY20 : (0 : ℝ) ≤ Y / 2 := by linarith
  have hw : IntervalIntegrable (winSq h) MeasureTheory.volume 0 Y :=
    winSq_intervalIntegrable h hh hY0.le
  have hw1 : IntervalIntegrable (winSq h) MeasureTheory.volume 0 (Y / 2) := by
    apply hw.mono_set
    rw [Set.uIcc_of_le hY20, Set.uIcc_of_le hY0.le]
    exact Set.Icc_subset_Icc le_rfl hYh
  have hw2 : IntervalIntegrable (winSq h) MeasureTheory.volume (Y / 2) Y := by
    apply hw.mono_set
    rw [Set.uIcc_of_le hYh, Set.uIcc_of_le hY0.le]
    exact Set.Icc_subset_Icc hY20 le_rfl
  have hsplit : contVar Y h
      = (∫ y in (0 : ℝ)..(Y / 2), winSq h y) + ∫ y in (Y / 2)..Y, winSq h y := by
    unfold contVar
    rw [intervalIntegral.integral_add_adjacent_intervals hw1 hw2]
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..(Y / 2), winSq h y :=
    intervalIntegral.integral_nonneg hY20 (fun y _ => winSq_nonneg h y)
  have hmono : ∫ y in (Y / 2)..Y, svK Δ y h ≤ ∫ y in (Y / 2)..Y, 2 / Y * winSq h y :=
    intervalIntegral.integral_mono_on hYh (svK_y_intervalIntegrable hY hh)
      (hw2.const_mul (2 / Y)) (fun y hy => svK_le_two_div hY0 hy.1)
  rw [intervalIntegral.integral_const_mul] at hmono
  have h2Y : 0 ≤ 2 / Y := div_nonneg (by norm_num) hY0.le
  have hle : ∫ y in (Y / 2)..Y, winSq h y ≤ contVar Y h := by linarith
  have h3 := mul_le_mul_of_nonneg_left hle h2Y
  linarith

/-- **`J(Y, h) ≪ hY log Y` on `0 ≤ h ≤ Y^θ`**: `ContVarAsymp θ` gives constants `K ≥ 0` and `Y₀`
with `J(Y, h) ≤ K hY log Y` for all `Y ≥ Y₀` and `0 ≤ h ≤ Y^θ`. Windows `h < 1` need no hypothesis
(`contVar_nat_small_bounds` with `δ = 1`, `contVar_floor_sandwich`); windows `h ≥ 1` use
`ContVarAsymp θ` with `ε = 1`. -/
theorem contVar_upper {θ : ℝ} (hC : ContVarAsymp θ) : ∃ K Y₀ : ℝ, 0 ≤ K ∧ ∀ Y ≥ Y₀, ∀ h : ℝ,
    0 ≤ h → h ≤ Y ^ θ → contVar Y h ≤ K * h * Y * Real.log Y := by
  obtain ⟨X₀, hX₀⟩ := hC 1 one_pos
  obtain ⟨N₀, hN₀⟩ := contVar_nat_small_bounds (one_pos : (0 : ℝ) < 1)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hsC := smallC_pos
  refine ⟨8 + 2 * smallC, max (max X₀ ((N₀ : ℝ) + 1)) (max X₂ 2), by linarith, ?_⟩
  intro Y hY h hh0 hhY
  have hY' : max (max X₀ ((N₀ : ℝ) + 1)) (max X₂ 2) ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨⟨hYX₀, hYN⟩, hYX₂, hY2⟩ := hY'
  have hL1 : 1 ≤ Real.log Y := hX₂ Y hYX₂
  have hY0 : 0 < Y := by linarith
  have hLpos : 0 < Real.log Y := by linarith
  have hQ : 0 ≤ h * Y * Real.log Y := mul_nonneg (mul_nonneg hh0 hY0.le) hLpos.le
  by_cases h1 : h < 1
  · obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊Y⌋₊ := ⟨_, rfl⟩
    have hN1 : (N : ℝ) ≤ Y := by
      rw [hNdef]
      exact Nat.floor_le hY0.le
    have hNN₀ : N₀ ≤ N := by
      rw [hNdef]
      exact Nat.le_floor (by linarith)
    obtain ⟨-, hsw⟩ := contVar_floor_sandwich h hh0 Y hY0.le
    rw [← hNdef] at hsw
    obtain ⟨-, up⟩ := hN₀ (N + 1) (by omega) h hh0 h1
    push_cast at up
    have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log Y + 1 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
        linarith
      have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * Y) := Real.log_le_log hNp (by linarith)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne'] at h2
      linarith
    have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (2 * Y) * (2 * Real.log Y) :=
      mul_le_mul (by linarith) (by linarith) hLN1' (by linarith)
    have u2 : h * ((1 + 1) * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)))
        ≤ h * ((1 + 1) * ((2 * Y) * (2 * Real.log Y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1 (by norm_num)) hh0
    have u3 : h * smallC * ((N : ℝ) + 1) ≤ h * smallC * (2 * Y * Real.log Y) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh0 hsC.le)
      nlinarith [mul_le_mul_of_nonneg_left hL1 hY0.le]
    have e : (8 + 2 * smallC) * h * Y * Real.log Y
        = h * ((1 + 1) * ((2 * Y) * (2 * Real.log Y))) + h * smallC * (2 * Y * Real.log Y) := by
      ring
    rw [e]
    linarith
  · have h1' : 1 ≤ h := not_lt.mp h1
    have hh0' : 0 < h := by linarith
    have hlow : (Real.log Y)⁻¹ ^ 4 ≤ h := by
      rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hLpos 4)]
      have hL2 : 1 ≤ Real.log Y ^ 2 := by nlinarith
      have hL4 : 1 ≤ Real.log Y ^ 4 := by nlinarith
      nlinarith [mul_le_mul h1' hL4 zero_le_one hh0]
    have hA := hX₀ Y hYX₀ h hlow hhY
    rw [abs_le, Real.log_div hY0.ne' hh0'.ne'] at hA
    have hlogh : 0 ≤ Real.log h := Real.log_nonneg h1'
    have hP : 0 ≤ h * Y * Real.log h := mul_nonneg (mul_nonneg hh0 hY0.le) hlogh
    have f2 : 2 * (h * Y * Real.log Y) ≤ (8 + 2 * smallC) * h * Y * Real.log Y := by
      nlinarith [mul_nonneg hsC.le hQ]
    nlinarith [hA.2, hP, f2]

/-- **The upper clause of `AvgBlockAsymp θ`**: for `0 < θ`, `ContVarAsymp θ` gives `C` and `Y₀`
with `A(Y, Δ) ≤ C Δ²Y² log Y` for all `Y ≥ Y₀`, `Δ ≥ 0` and `ΔY ≤ (Y/2)^θ`. -/
theorem avgBlock_upper {θ : ℝ} (hθ0 : 0 < θ) (hC : ContVarAsymp θ) :
    ∃ C Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, 0 ≤ Δ → Δ * Y ≤ (Y / 2) ^ θ →
      svA Y Δ ≤ C * Δ ^ 2 * Y ^ 2 * Real.log Y := by
  obtain ⟨K, Y₀, hK, hup⟩ := contVar_upper hC
  refine ⟨K, max Y₀ 2, fun Y hY Δ hΔ hΔY => ?_⟩
  have hY' : max Y₀ 2 ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨hYY₀, hY2⟩ := hY'
  have hY0 : 0 < Y := by linarith
  have hYh : Y / 2 ≤ Y := by linarith
  have hb0 : 0 ≤ Δ * Y := mul_nonneg hΔ hY0.le
  have hθY : (Y / 2) ^ θ ≤ Y ^ θ := Real.rpow_le_rpow (by linarith) hYh hθ0.le
  rw [svA_eq_svK hY2 hΔ]
  have hpt : ∀ h ∈ Set.Icc (0 : ℝ) (Δ * Y),
      ∫ y in (Y / 2)..Y, svK Δ y h ≤ 2 * K * Real.log Y * h := by
    intro h hh
    have hJ := hup Y hYY₀ h hh.1 (le_trans hh.2 (le_trans hΔY hθY))
    have hG := svG_le_contVar (Δ := Δ) hY2 hh.1
    have h2Y : 0 ≤ 2 / Y := div_nonneg (by norm_num) hY0.le
    have h3 := mul_le_mul_of_nonneg_left hJ h2Y
    have e : 2 / Y * (K * h * Y * Real.log Y) = 2 * K * Real.log Y * h := by
      rw [div_mul_eq_mul_div, div_eq_iff hY0.ne']
      ring
    linarith
  have hGint : IntervalIntegrable (fun h => ∫ y in (Y / 2)..Y, svK Δ y h)
      MeasureTheory.volume 0 (Δ * Y) :=
    svIntervalIntegrable_of_bound
      (M := (Y - Y / 2) * (Chebyshev.psi (Y + Δ * Y) + Δ * Y) ^ 2) hb0
      (measurable_svG hY0.le Δ) (fun h hh => svG_bound hY2 hh.1 hh.2)
  have hmono : ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (Y / 2)..Y, svK Δ y h
      ≤ ∫ h in (0 : ℝ)..(Δ * Y), 2 * K * Real.log Y * h :=
    intervalIntegral.integral_mono_on hb0 hGint
      ((continuous_mul_left (2 * K * Real.log Y)).intervalIntegrable _ _) hpt
  have hcalc : ∫ h in (0 : ℝ)..(Δ * Y), 2 * K * Real.log Y * h
      = K * Δ ^ 2 * Y ^ 2 * Real.log Y := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

/-! ## The asymptotic clause, stated -/

/-- The asymptotic clause of `AvgBlockAsymp θ` alone:
`A(Y, Δ) = (3/16) Δ² Y² log(1/Δ) + o(Δ² Y² log Y)` uniformly for `(log Y)⁻⁴ ≤ ΔY ≤ (Y/2)^θ`. -/
def AvgBlockMain (θ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, (Real.log Y)⁻¹ ^ 4 ≤ Δ * Y → Δ * Y ≤ (Y / 2) ^ θ →
    |svA Y Δ - 3 / 16 * Δ ^ 2 * Y ^ 2 * Real.log (1 / Δ)|
      ≤ ε * Δ ^ 2 * Y ^ 2 * Real.log Y

/-- STATEMENT, not proved here: `ContVarAsymp θ` gives the asymptotic clause `AvgBlockMain θ`.
Route (run 22 plan): `svA_eq_contVar` writes `A(Y, Δ)` through `J(t, h)` for `t ∈ [Y/2, Y]`;
replace `J(t, h)` by `ht log(t/h)` with error `ε ht log t` where `ContVarAsymp θ` applies
(`(log t)⁻⁴ ≤ h ≤ t^θ`), and by `ht log t` with error `δ ht log t + O(ht)` below that
(`contVar_nat_small_bounds`, `contVar_floor_sandwich`); the main terms integrate to
`(3/16) Δ²Y² log(1/Δ) + O(Δ²Y²)`, and the mismatch `ht log(1/h)` for `h < (log Y)⁻⁴` integrates to
`O(Δ²Y² log log Y)`. -/
def SVAvgMainStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ContVarAsymp θ → AvgBlockMain θ

/-- **`SVAvgStatement` from its asymptotic clause**: the upper clause is `avgBlock_upper`. -/
theorem svAvg_of_main (h : SVAvgMainStatement) : SVAvgStatement := by
  intro θ hθ0 hθ1 hC
  unfold AvgBlockAsymp
  exact ⟨h θ hθ0 hθ1 hC, avgBlock_upper hθ0 hC⟩

/-- **The backbone with the asymptotic clause as the last Saffari–Vaughan input**: under RH
(inside `FNearOne`), the open hypothesis `AvgPairHyp η`, `SVAvgMainStatement` and
`GMConverseStatement` give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_svMain (h1 : SVAvgMainStatement) (h4 : GMConverseStatement)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_sv_one (svAvg_of_main h1) h4 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.intervalIntegral_swap_of_bound
#print axioms MPCClean.measurable_uncurry_winSq
#print axioms MPCClean.winSq_le_of_le
#print axioms MPCClean.svA_swap
#print axioms MPCClean.relSq_integral_subst
#print axioms MPCClean.svA_eq_outer
#print axioms MPCClean.svK_nonneg
#print axioms MPCClean.svK_abs_le
#print axioms MPCClean.svK_le_two_div
#print axioms MPCClean.measurable_uncurry_svK
#print axioms MPCClean.measurable_svK_h
#print axioms MPCClean.measurable_svK_y
#print axioms MPCClean.svK_h_intervalIntegrable
#print axioms MPCClean.svK_y_intervalIntegrable
#print axioms MPCClean.svK_inner
#print axioms MPCClean.svA_eq_svK
#print axioms MPCClean.svK_outer
#print axioms MPCClean.svA_eq_reduced
#print axioms MPCClean.svA_eq_contVar
#print axioms MPCClean.measurable_svG
#print axioms MPCClean.svG_bound
#print axioms MPCClean.svG_le_contVar
#print axioms MPCClean.contVar_upper
#print axioms MPCClean.avgBlock_upper
#print axioms MPCClean.svAvg_of_main
#print axioms MPCClean.fNearOne_of_avgPair_svMain
