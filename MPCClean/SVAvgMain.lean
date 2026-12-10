import MPCClean.SVAvgGeneral

/-!
# Angle 13 step 13 (run 23): `SVAvgMainStatement`, hence `SaffariVaughanStatement`

The assembly of the pieces in `SVAvgGeneral.lean`.

* `svModel_split`: `∫₀^Δ ∫_{Y/2}^Y (f(y, δy)² - m(y, δy)) dy dδ = A(Y, Δ) - M(Y, Δ)` with the model
  average `M(Y, Δ) = (3/16) Δ²Y² log(1/Δ) + (9/32) Δ²Y²` (`svModel_avg`, `svModel_inner`).
* `svA_sub_model_eq`: `A(Y, Δ) - M(Y, Δ) = ∫₀^{ΔY} D(h) dh` with
  `D(h) = ∫_{max(Y/2, h/Δ)}^Y (f(y, h)² - m(y, h))/y dy` (`genAvg_eq_reduced` with `g = f² - m`).
* `svAvgMain_holds`, **`SVAvgMainStatement` proved**: by `abs_integral_sub_model_le` and
  `svE_bound`, `|D(h)| ≤ 3(ε' h log Y + (4 + 2·smallC) h + 4h log log Y + ΔY)` for `h ∈ (0, ΔY]`;
  integrating, `|A - M| ≤ (3/2)(ε' log Y + 4 + 2·smallC + 4 log log Y)(ΔY)² + 3(ΔY)²`, and
  `|M - (3/16) Δ²Y² log(1/Δ)| = (9/32)Δ²Y²`. With `ε' = min(ε/3, 1)`,
  `log log Y ≤ (ε/36) log Y` and `log Y ≥ 3((3/2)(4 + 2·smallC) + 4)/ε`, the total is at most
  `ε Δ²Y² log Y`.
* `svAvg_holds`: `SVAvgStatement` (with `avgBlock_upper`, run 22).
* `saffariVaughan_holds`: `SaffariVaughanStatement`, from `svAvg_holds`, `svUnsmooth_holds`
  (run 21) and `svDyadic_holds` (run 20).
* `fNearOne_of_avgPair_gmc`: the backbone with one named input left, `GMConverseStatement`
  (Goldston–Montgomery 1987, converse direction), plus RH inside `FNearOne` and the open
  hypothesis `AvgPairHyp η`.

This is Chan's averaging step (arXiv math/0206292, eqs. (7)–(8), under RH there) at leading order
and without RH, and with the Saffari–Vaughan passage as a whole it is known mathematics in
substance. It is an implication: its hypothesis `ContVarAsymp θ` is itself open (it follows from
`AvgPairHyp η` for `θ < η/(1 + η)` through Lean-checked steps, `discreteToCont_holds`), so it is
not an unconditional advance on Chan's theorem. `goldstonMontgomery_of_gmConverse` records that
`GoldstonMontgomeryStatement` now follows from `GMConverseStatement` alone. Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-- **The model split on the `δ` side**: for `Y ≥ 2` and `Δ ≥ 0`,
`∫₀^Δ ∫_{Y/2}^Y (f(y, δy)² - m(y, δy)) dy dδ = A(Y, Δ) - ((3/16) Δ²Y² log(1/Δ) + (9/32) Δ²Y²)`. -/
theorem svModel_split {Y Δ : ℝ} (hY : 2 ≤ Y) (hΔ : 0 ≤ Δ) :
    ∫ δ in (0 : ℝ)..Δ, ∫ y in (Y / 2)..Y, (winSq (δ * y) y - svModel y (δ * y))
      = svA Y Δ - (3 / 16 * Δ ^ 2 * Y ^ 2 * Real.log (1 / Δ) + 9 / 32 * Δ ^ 2 * Y ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hYh : Y / 2 ≤ Y := by linarith
  have hin : ∀ δ ∈ Set.uIcc (0 : ℝ) Δ,
      ∫ y in (Y / 2)..Y, (winSq (δ * y) y - svModel y (δ * y))
        = svB Y δ - 3 / 8 * Y ^ 2 * (δ * (Real.log (1 / δ) + 1)) := by
    intro δ hδ
    rw [Set.uIcc_of_le hΔ] at hδ
    have i1 : IntervalIntegrable (fun y => winSq (δ * y) y) MeasureTheory.volume (Y / 2) Y :=
      relSq_intervalIntegrable hδ.1 (by linarith) hY0.le
    have i2 : IntervalIntegrable (fun y => svModel y (δ * y)) MeasureTheory.volume (Y / 2) Y := by
      refine svIntervalIntegrable_of_bound (M := Y + (Δ * Y) ^ 2 + Δ * Y) hYh ?_ ?_
      · have e : (fun y => svModel y (δ * y))
            = fun y => (δ * y) * (Real.log (y / (δ * y)) + 1) := by
          funext y
          rfl
        rw [e]
        exact (measurable_const.mul measurable_id).mul
          ((Real.measurable_log.comp
            (measurable_id.div (measurable_const.mul measurable_id))).add_const 1)
      · intro y hy
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have hδy : δ * y ≤ Δ * Y := mul_le_mul hδ.2 hy.2 hy0 hΔ
        exact le_trans (svModel_abs_le (by linarith [hy.1]) (mul_nonneg hδ.1 hy0) hδy)
          (by linarith [hy.2])
    rw [intervalIntegral.integral_sub i1 i2, svModel_inner hY0 δ]
    rfl
  rw [intervalIntegral.integral_congr hin]
  have j1 : IntervalIntegrable (svB Y) MeasureTheory.volume 0 Δ :=
    svB_intervalIntegrable hY0.le le_rfl hΔ
  have e : (fun δ : ℝ => 3 / 8 * Y ^ 2 * (δ * (Real.log (1 / δ) + 1)))
      = fun δ => 3 / 8 * Y ^ 2 * (δ - δ * Real.log δ) := by
    funext δ
    rw [one_div, Real.log_inv]
    ring
  have j2 : IntervalIntegrable (fun δ : ℝ => 3 / 8 * Y ^ 2 * (δ * (Real.log (1 / δ) + 1)))
      MeasureTheory.volume 0 Δ := by
    rw [e]
    exact (continuous_const.mul (continuous_id.sub Real.continuous_mul_log)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub j1 j2, intervalIntegral.integral_const_mul,
    integral_mul_log_inv_add hΔ]
  unfold svA
  ring

/-- **The difference as one `h`-integral**: for `Y ≥ 2` and `Δ > 0`,
`A(Y, Δ) - M(Y, Δ) = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y (f(y, h)² - m(y, h))/y dy dh`. -/
theorem svA_sub_model_eq {Y Δ : ℝ} (hY : 2 ≤ Y) (hΔ : 0 < Δ) :
    svA Y Δ - (3 / 16 * Δ ^ 2 * Y ^ 2 * Real.log (1 / Δ) + 9 / 32 * Δ ^ 2 * Y ^ 2)
      = ∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (max (Y / 2) (h / Δ))..Y,
          (winSq h y - svModel y h) / y := by
  have hY0 : 0 < Y := by linarith
  have hΔY : 0 < Δ * Y := mul_pos hΔ hY0
  rw [← svModel_split hY hΔ.le]
  refine genAvg_eq_reduced (g := fun y h => winSq h y - svModel y h)
    (M := (Chebyshev.psi (Y + Δ * Y) + Δ * Y) ^ 2 + (Y + (Δ * Y) ^ 2 + Δ * Y)) hY hΔ ?_ ?_ ?_ ?_
  · exact measurable_uncurry_winSq.sub measurable_svModel
  · have e : (fun p : ℝ × ℝ => winSq (p.1 * p.2) p.2 - svModel p.2 (p.1 * p.2))
        = fun p : ℝ × ℝ => Function.uncurry relSq p - svModel p.2 (p.1 * p.2) := by
      funext p
      rfl
    show Measurable fun p : ℝ × ℝ => winSq (p.1 * p.2) p.2 - svModel p.2 (p.1 * p.2)
    rw [e]
    exact measurable_uncurry_relSq.sub measurable_svModel_line
  · exact add_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (Δ * Y)])
  · intro y hy h hh
    have hy1 : 1 ≤ y := by linarith [hy.1]
    have w0 := winSq_nonneg h y
    have w1 := winSq_le_of_le hh.1 hh.2 (by linarith) hy.2
    have m1 := svModel_abs_le hy1 hh.1 hh.2
    show |winSq h y - svModel y h| ≤ _
    rw [abs_le] at m1 ⊢
    constructor <;> linarith [hy.2, m1.1, m1.2]

/-- **`SVAvgMainStatement` holds**: `ContVarAsymp θ` gives the asymptotic clause
`A(Y, Δ) = (3/16) Δ²Y² log(1/Δ) + o(Δ²Y² log Y)` uniformly for `(log Y)⁻⁴ ≤ ΔY ≤ (Y/2)^θ`. -/
theorem svAvgMain_holds : SVAvgMainStatement := by
  intro θ hθ0 _hθ1 hC
  unfold AvgBlockMain
  intro ε hε
  have hsC := smallC_pos
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min (ε / 3) 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by
    rw [hε'def]
    exact lt_min (by linarith) one_pos
  have hε'1 : ε' ≤ 1 := by
    rw [hε'def]
    exact min_le_right _ _
  have hε'ε : ε' ≤ ε / 3 := by
    rw [hε'def]
    exact min_le_left _ _
  obtain ⟨Y₁, -, hY₁⟩ := svE_bound hθ0 hC hε'0 hε'1
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp
    (isLittleO_log_log_log.def (show (0 : ℝ) < ε / 36 by linarith))
  obtain ⟨Y₃, hY₃⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (3 * (3 / 2 * (4 + 2 * smallC) + 4) / ε) 1)))
  refine ⟨max (max Y₁ Y₂) (max Y₃ 2), fun Y hY Δ hlo hhi => ?_⟩
  have hY' : max (max Y₁ Y₂) (max Y₃ 2) ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨⟨hYY₁, hYY₂⟩, hYY₃, hY2⟩ := hY'
  have hY0 : 0 < Y := by linarith
  have hLmax := hY₃ Y hYY₃
  have hL1 : 1 ≤ Real.log Y := le_trans (le_max_right _ _) hLmax
  have hLK : 3 * (3 / 2 * (4 + 2 * smallC) + 4) / ε ≤ Real.log Y :=
    le_trans (le_max_left _ _) hLmax
  rw [div_le_iff₀ hε] at hLK
  have hLpos : 0 < Real.log Y := by linarith
  have hll : Real.log (Real.log Y) ≤ ε / 36 * Real.log Y := by
    have h1 := hY₂ Y hYY₂
    simp only [Real.norm_eq_abs] at h1
    rw [abs_of_pos hLpos] at h1
    exact le_trans (le_abs_self _) h1
  have hlL : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg hL1
  have hΔY : 0 < Δ * Y := lt_of_lt_of_le (pow_pos (inv_pos.mpr hLpos) 4) hlo
  have hΔ : 0 < Δ := by
    rcases lt_or_ge 0 Δ with hc | hc
    · exact hc
    · nlinarith
  -- the exact split
  have hsplit := svA_sub_model_eq hY2 hΔ
  -- the integrated bound
  have hint : ‖∫ h in (0 : ℝ)..(Δ * Y), ∫ y in (max (Y / 2) (h / Δ))..Y,
      (winSq h y - svModel y h) / y‖
      ≤ ∫ h in (0 : ℝ)..(Δ * Y), 3 * (ε' * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + Δ * Y) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hΔY.le
      (MeasureTheory.ae_of_all _ (fun h hh => ?_)) ?_
    · have hh' : 0 < h ∧ h ≤ Δ * Y := by simpa [Set.uIoc_of_le hΔY.le] using hh
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max (Y / 2) (h / Δ) := ⟨_, rfl⟩
      have hYa : Y / 2 ≤ a := by
        rw [ha]
        exact le_max_left _ _
      have haY : a ≤ Y := by
        rw [ha]
        refine max_le (by linarith) ?_
        rw [div_le_iff₀ hΔ]
        linarith [hh'.2, mul_comm Δ Y]
      have ha0 : 0 < a := by linarith
      have p1 : 0 ≤ ε' * h * Real.log Y :=
        mul_nonneg (mul_nonneg hε'0.le hh'.1.le) hLpos.le
      have p2 : 0 ≤ (4 + 2 * smallC) * h := mul_nonneg (by linarith) hh'.1.le
      have p3 : 0 ≤ 4 * h * Real.log (Real.log Y) :=
        mul_nonneg (mul_nonneg (by norm_num) hh'.1.le) hlL
      have hβ : 0 ≤ ε' * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + Δ * Y := by linarith
      show ‖∫ y in (max (Y / 2) (h / Δ))..Y, (winSq h y - svModel y h) / y‖
        ≤ 3 * (ε' * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + Δ * Y)
      rw [Real.norm_eq_abs, ← ha]
      exact abs_integral_sub_model_le hh'.1 ha0 haY (by linarith) hβ
        (fun t ht => hY₁ Y hYY₁ (Δ * Y) hlo hhi h hh'.1 hh'.2 t ⟨le_trans hYa ht.1, ht.2⟩)
    · exact (by fun_prop : Continuous fun h : ℝ => 3 * (ε' * h * Real.log Y
        + (4 + 2 * smallC) * h + 4 * h * Real.log (Real.log Y) + Δ * Y)).intervalIntegrable _ _
  have hcalc : ∫ h in (0 : ℝ)..(Δ * Y), 3 * (ε' * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + Δ * Y)
      = 3 / 2 * (ε' * Real.log Y + (4 + 2 * smallC) + 4 * Real.log (Real.log Y)) * (Δ * Y) ^ 2
        + 3 * (Δ * Y) ^ 2 := by
    have e : ∀ h ∈ Set.uIcc (0 : ℝ) (Δ * Y), 3 * (ε' * h * Real.log Y + (4 + 2 * smallC) * h
          + 4 * h * Real.log (Real.log Y) + Δ * Y)
        = 3 * (ε' * Real.log Y + (4 + 2 * smallC) + 4 * Real.log (Real.log Y)) * h
          + 3 * (Δ * Y) := by
      intro h _
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    · ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact intervalIntegrable_const
  rw [hcalc, Real.norm_eq_abs, ← hsplit, mul_pow] at hint
  -- the coefficients
  have k1 : ε' * Real.log Y ≤ ε / 3 * Real.log Y := mul_le_mul_of_nonneg_right hε'ε hLpos.le
  have hcoef : 3 / 2 * (ε' * Real.log Y + (4 + 2 * smallC) + 4 * Real.log (Real.log Y)) + 3
      + 9 / 32 ≤ ε * Real.log Y := by linarith
  have hS : 0 ≤ Δ ^ 2 * Y ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcoef hS
  rw [abs_le] at hint ⊢
  obtain ⟨hint1, hint2⟩ := hint
  constructor <;> linarith

/-- **`SVAvgStatement` holds** (`svAvg_of_main`, run 22). -/
theorem svAvg_holds : SVAvgStatement := svAvg_of_main svAvgMain_holds

/-- **`SaffariVaughanStatement` holds**: the three Saffari–Vaughan steps are theorems
(`svAvg_holds`, `svUnsmooth_holds`, `svDyadic_holds`). -/
theorem saffariVaughan_holds : SaffariVaughanStatement :=
  saffariVaughan_of_split svAvg_holds svUnsmooth_holds svDyadic_holds

/-- **The backbone with one named input left**: under RH (inside `FNearOne`), the open hypothesis
`AvgPairHyp η` and `GMConverseStatement` give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_gmc (h4 : GMConverseStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_two_split saffariVaughan_holds h4 hη0 hη1 hP

/-- **`GoldstonMontgomeryStatement` from `GMConverseStatement` alone**: the other two inputs of
`goldstonMontgomery_of_split` are theorems (`discreteToCont_holds`, `saffariVaughan_holds`). -/
theorem goldstonMontgomery_of_gmConverse (h : GMConverseStatement) :
    GoldstonMontgomeryStatement :=
  goldstonMontgomery_of_split discreteToCont_holds saffariVaughan_holds h

end MPCClean

#print axioms MPCClean.svModel_split
#print axioms MPCClean.svA_sub_model_eq
#print axioms MPCClean.svAvgMain_holds
#print axioms MPCClean.svAvg_holds
#print axioms MPCClean.saffariVaughan_holds
#print axioms MPCClean.fNearOne_of_avgPair_gmc
#print axioms MPCClean.goldstonMontgomery_of_gmConverse
