import Mathlib
import MPCClean.G2PartialSum
import MPCClean.GMSplit

/-!
# Angle 13 step 29 (run 39): G2d, partial summation, second half (Tonelli)

`G2PartialSum.lean` (run 38) proved the change of variables
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = ∫_{y>0} Δ(y)² w_X(y) dy`, `w_X(y) = X³ max(X, y)⁻⁴` (`psWeight`), and
stated the remaining step, Tonelli's theorem with `w_X(y) = 4X³ ∫_{max(X, y)}^∞ Y⁻⁵ dY`, as the
measure-theory `Prop` `TonelliWeightStatement`. This file proves it and draws the consequences.

* The kernel integral: `∫_{Y>c} Y⁻⁵ dY = c⁻⁴/4` for `c > 0` (`integral_Ioi_inv_pow_five`), from
  Mathlib's `integral_Ioi_rpow_of_lt`.
* The kernel `K_g(y, Y) = g(y) Y⁻⁵ 1{0 < y < Y}` (`tonKer`): its `Y`-sections integrate over `Y > X` to
  `g(y) max(X, y)⁻⁴/4` (`integral_tonKer_left`), its `y`-sections over `y > 0` to
  `(∫_{(0,Y]} g) Y⁻⁵` (`integral_tonKer_right`; the point `y = Y` is null), and it is integrable on
  `(0, ∞) × (X, ∞)` when `g w_X ∈ L¹(0, ∞)` (`integrable_tonKer`, by `integrable_prod_iff`).
* `TonelliWeightStatement` holds (`tonelliWeight_holds`), by Fubini (`integral_integral_swap`).
* `Δ(y)² w_X(y)` is integrable on `y > 0` for `X > 0`, `κ ≥ 0` without RH, from Chebyshev's bound
  `ψ(x) ≤ (log 4 + 4)x` (`relDelta_sq_le`, `integrableOn_weighted_relDelta_sq_uncond`). So G2d holds
  unconditionally (`g2d_uncond`):
  `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} I₀(Y) Y⁻⁵ dY`, `I₀(Y) = ∫_{(0,Y]} Δ²`;
  `g2d_holds` is the same under the hypotheses of `g2d_of_tonelli`. Also unconditional: the
  `u`-side integrability (`integrable_weighted_windowDelta_sq_uncond`) and the integrability of the
  right side, `Y ↦ I₀(Y) Y⁻⁵` on `(X, ∞)` (`integrableOn_tonelli_rhs`,
  `integrableOn_I0_mul_inv_pow_five`).
* The bridge to Goldston's `relVar` (eq. 9.1): with `δ = e^{2κ} - 1`, for `Y ≥ 1`,
  `I₀(Y) = relVar Y δ + ∫_{(0,1]} Δ²` (`integral_Ioc_relDelta_sq_eq`), so
  `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} (relVar Y δ + ∫_{(0,1]} Δ²) Y⁻⁵ dY` for `X ≥ 1`
  (`g2d_relVar`), Goldston's eq. 9.9 form with the unit interval split off. For G2e:
  `Y ↦ relVar(Y, δ) Y⁻⁵` is integrable on `(X, ∞)` for `X ≥ 1` (`integrableOn_relVar_mul_inv_pow_five`),
  `∫_{(0,1]} Δ² ≤ ((log 4 + 5) e^{2κ})²` (`integral_Ioc_zero_one_relDelta_sq_le`), and
  `∫_{Y>c} Y⁻³ dY = c⁻²/2` (`integral_Ioi_inv_pow_three`).

Classical (Goldston–Montgomery 1987; Goldston's notes, arXiv math/0412313, §9), only formalized.
Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The kernel integral -/

/-- `Y^(-n) = (Y⁻¹)^n` for `Y ≥ 0` and natural `n` (real power on the left). -/
theorem ton_rpow_neg_natCast {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : Y ^ (-(n : ℝ)) = Y⁻¹ ^ n := by
  rw [Real.rpow_neg hY, Real.rpow_natCast, inv_pow]

/-- `Y ↦ Y⁻⁵` is integrable on `(c, ∞)` for `c > 0`. -/
theorem integrableOn_inv_pow_five {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun Y : ℝ => Y⁻¹ ^ 5) (Ioi c) := by
  have h : IntegrableOn (fun Y : ℝ => Y ^ (-((5 : ℕ) : ℝ))) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  exact h.congr_fun (fun Y hY => ton_rpow_neg_natCast (lt_trans hc hY).le 5) measurableSet_Ioi

/-- **The kernel integral**: `∫_{Y>c} Y⁻⁵ dY = c⁻⁴/4` for `c > 0`. -/
theorem integral_Ioi_inv_pow_five {c : ℝ} (hc : 0 < c) :
    ∫ Y in Ioi c, Y⁻¹ ^ 5 = c⁻¹ ^ 4 / 4 := by
  have e : ∫ Y in Ioi c, Y⁻¹ ^ 5 = ∫ Y in Ioi c, Y ^ (-((5 : ℕ) : ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
    exact (ton_rpow_neg_natCast (lt_trans hc hY).le 5).symm
  have h4 : -((5 : ℕ) : ℝ) + 1 = -((4 : ℕ) : ℝ) := by norm_num
  rw [e, integral_Ioi_rpow_of_lt (by norm_num) hc, h4, ton_rpow_neg_natCast hc.le 4,
    neg_div_neg_eq]
  norm_num

/-- `Y ↦ Y⁻³` is integrable on `(c, ∞)` for `c > 0`. -/
theorem integrableOn_inv_pow_three {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun Y : ℝ => Y⁻¹ ^ 3) (Ioi c) := by
  have h : IntegrableOn (fun Y : ℝ => Y ^ (-((3 : ℕ) : ℝ))) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  exact h.congr_fun (fun Y hY => ton_rpow_neg_natCast (lt_trans hc hY).le 3) measurableSet_Ioi

/-- `∫_{Y>c} Y⁻³ dY = c⁻²/2` for `c > 0` (the kernel of G2e's main term `½ δ Y² log(1/δ)`). -/
theorem integral_Ioi_inv_pow_three {c : ℝ} (hc : 0 < c) :
    ∫ Y in Ioi c, Y⁻¹ ^ 3 = c⁻¹ ^ 2 / 2 := by
  have e : ∫ Y in Ioi c, Y⁻¹ ^ 3 = ∫ Y in Ioi c, Y ^ (-((3 : ℕ) : ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
    exact (ton_rpow_neg_natCast (lt_trans hc hY).le 3).symm
  have h2 : -((3 : ℕ) : ℝ) + 1 = -((2 : ℕ) : ℝ) := by norm_num
  rw [e, integral_Ioi_rpow_of_lt (by norm_num) hc, h2, ton_rpow_neg_natCast hc.le 2,
    neg_div_neg_eq]
  norm_num

/-! ## The Tonelli kernel -/

/-- The Tonelli kernel: `K_g(y, Y) = g(y) Y⁻⁵` for `0 < y < Y`, and `0` otherwise. -/
noncomputable def tonKer (g : ℝ → ℝ) (y Y : ℝ) : ℝ :=
  if 0 < y ∧ y < Y then g y * Y⁻¹ ^ 5 else 0

theorem tonKer_nonneg {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) (y Y : ℝ) : 0 ≤ tonKer g y Y := by
  unfold tonKer
  split_ifs with h
  · exact mul_nonneg (hg y) (pow_nonneg (inv_nonneg.mpr (h.1.trans h.2).le) 5)
  · exact le_rfl

/-- For `y > 0`, the `Y`-section of the kernel is `g(y) 1{Y > y} Y⁻⁵`. -/
theorem tonKer_left (g : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (Y : ℝ) :
    tonKer g y Y = g y * (Ioi y).indicator (fun Y : ℝ => Y⁻¹ ^ 5) Y := by
  unfold tonKer
  split_ifs with hc
  · rw [Set.indicator_of_mem (show Y ∈ Ioi y from hc.2)]
  · rw [Set.indicator_of_notMem (show Y ∉ Ioi y from fun h' => hc ⟨hy, h'⟩), mul_zero]

/-- The `y`-section of the kernel is `1{0 < y < Y} g(y) Y⁻⁵`. -/
theorem tonKer_right (g : ℝ → ℝ) (y Y : ℝ) :
    tonKer g y Y = (Ioo 0 Y).indicator g y * Y⁻¹ ^ 5 := by
  unfold tonKer
  split_ifs with h
  · rw [Set.indicator_of_mem (show y ∈ Ioo 0 Y from h)]
  · rw [Set.indicator_of_notMem (show y ∉ Ioo 0 Y from h), zero_mul]

theorem measurable_tonKer {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (tonKer g)) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := h1.inter h2
  have hf : Measurable (fun p : ℝ × ℝ => g p.1 * p.2⁻¹ ^ 5) :=
    (hg.comp measurable_fst).mul (measurable_snd.inv.pow_const 5)
  have e : Function.uncurry (tonKer g)
      = fun p : ℝ × ℝ => if 0 < p.1 ∧ p.1 < p.2 then g p.1 * p.2⁻¹ ^ 5 else 0 := rfl
  rw [e]
  exact Measurable.ite hs hf measurable_const

/-- For `0 < X` and `0 < y`: `∫_{Y>X} K_g(y, Y) dY = g(y) max(X, y)⁻⁴/4`. -/
theorem integral_tonKer_left (g : ℝ → ℝ) {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    ∫ Y in Ioi X, tonKer g y Y = g y * ((max X y)⁻¹ ^ 4 / 4) := by
  have e : ∫ Y in Ioi X, tonKer g y Y
      = ∫ Y in Ioi X, g y * (Ioi y).indicator (fun Y : ℝ => Y⁻¹ ^ 5) Y :=
    integral_congr_ae (ae_of_all _ (fun Y => tonKer_left g hy Y))
  have hs : Ioi y ∩ Ioi X = Ioi (max X y) := by
    ext Y
    simp only [mem_inter_iff, mem_Ioi, max_lt_iff]
    exact and_comm
  rw [e, integral_const_mul, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hs,
    integral_Ioi_inv_pow_five (lt_max_of_lt_left hX)]

/-- `∫_{y>0} K_g(y, Y) dy = (∫_{(0,Y]} g) Y⁻⁵` for every `Y` (Bochner integrals; the point `y = Y` is
null). -/
theorem integral_tonKer_right (g : ℝ → ℝ) (Y : ℝ) :
    ∫ y in Ioi (0 : ℝ), tonKer g y Y = (∫ y in Ioc 0 Y, g y) * Y⁻¹ ^ 5 := by
  have e : ∫ y in Ioi (0 : ℝ), tonKer g y Y
      = ∫ y in Ioi (0 : ℝ), (Ioo 0 Y).indicator g y * Y⁻¹ ^ 5 :=
    integral_congr_ae (ae_of_all _ (fun y => tonKer_right g y Y))
  have hs : Ioo 0 Y ∩ Ioi (0 : ℝ) = Ioo 0 Y := inter_eq_left.mpr Ioo_subset_Ioi_self
  rw [e, integral_mul_const, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hs, integral_Ioc_eq_integral_Ioo]

/-- For `0 < X`, `0 < y`, the `Y`-section of the kernel is integrable on `(X, ∞)`. -/
theorem integrable_tonKer_left (g : ℝ → ℝ) {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    Integrable (fun Y => tonKer g y Y) (volume.restrict (Ioi X)) := by
  have h : Integrable (fun Y => g y * (Ioi y).indicator (fun Y : ℝ => Y⁻¹ ^ 5) Y)
      (volume.restrict (Ioi X)) :=
    Integrable.const_mul (Integrable.indicator (integrableOn_inv_pow_five hX) measurableSet_Ioi)
      (g y)
  exact h.congr (ae_of_all _ (fun Y => (tonKer_left g hy Y).symm))

/-- If `g ≥ 0` is measurable and `g w_X ∈ L¹(0, ∞)`, the kernel is integrable on
`(0, ∞) × (X, ∞)`. -/
theorem integrable_tonKer {X : ℝ} (hX : 0 < X) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ y, 0 ≤ g y) (hint : IntegrableOn (fun y => g y * psWeight X y) (Ioi 0)) :
    Integrable (Function.uncurry (tonKer g))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi X))) := by
  rw [integrable_prod_iff (measurable_tonKer hgm).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact integrable_tonKer_left g hX hy
  · refine Integrable.congr (Integrable.const_mul hint (4 * X ^ 3)⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have e : ∫ Y in Ioi X, ‖tonKer g y Y‖ = ∫ Y in Ioi X, tonKer g y Y :=
      integral_congr_ae (ae_of_all _ (fun Y => Real.norm_of_nonneg (tonKer_nonneg hg y Y)))
    show (4 * X ^ 3)⁻¹ * (g y * psWeight X y) = ∫ Y in Ioi X, ‖tonKer g y Y‖
    rw [e, integral_tonKer_left g hX hy]
    unfold psWeight
    have hX3 : X ^ 3 ≠ 0 := pow_ne_zero 3 hX.ne'
    calc (4 * X ^ 3)⁻¹ * (g y * (X ^ 3 * (max X y)⁻¹ ^ 4))
        = (X ^ 3 * (X ^ 3)⁻¹) * (g y * ((max X y)⁻¹ ^ 4 / 4)) := by ring
      _ = g y * ((max X y)⁻¹ ^ 4 / 4) := by rw [mul_inv_cancel₀ hX3, one_mul]

/-! ## Tonelli -/

/-- **`TonelliWeightStatement` holds**: for `X > 0` and measurable `g ≥ 0` with `g w_X ∈ L¹(0, ∞)`,
`∫_{y>0} g(y) X³ max(X, y)⁻⁴ dy = 4X³ ∫_{Y>X} (∫_{(0,Y]} g) Y⁻⁵ dY`. -/
theorem tonelliWeight_holds : TonelliWeightStatement := by
  intro X hX g hgm hg hint
  have hswap := integral_integral_swap (integrable_tonKer hX hgm hg hint)
  have hL : ∫ y in Ioi (0 : ℝ), g y * psWeight X y
      = ∫ y in Ioi (0 : ℝ), 4 * X ^ 3 * ∫ Y in Ioi X, tonKer g y Y := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    show g y * psWeight X y = 4 * X ^ 3 * ∫ Y in Ioi X, tonKer g y Y
    rw [integral_tonKer_left g hX hy]
    unfold psWeight
    ring
  have hR : ∫ Y in Ioi X, ∫ y in Ioi (0 : ℝ), tonKer g y Y
      = ∫ Y in Ioi X, (∫ y in Ioc 0 Y, g y) * Y⁻¹ ^ 5 :=
    integral_congr_ae (ae_of_all _ (fun Y => integral_tonKer_right g Y))
  rw [hL, integral_const_mul, hswap, hR]

/-- **G2d** under the hypotheses of `g2d_of_tonelli`, with the Tonelli input proved. Superseded by
`g2d_uncond` below, which needs neither RH nor `VonKochStatement` and holds for `X > 0`, `κ ≥ 0`. -/
theorem g2d_holds (hVK : VonKochStatement) (hRH : RiemannHypothesis) {X : ℝ} (hX : 2 ≤ X)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = 4 * X ^ 3 * ∫ Y in Ioi X, (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5 :=
  g2d_of_tonelli tonelliWeight_holds hVK hRH hX hκ0 hκ1

/-! ## Without RH: Chebyshev's bound -/

/-- `Δ(y)² ≤ ((log 4 + 5) e^{2κ} y)²` for `κ ≥ 0` and `y ≥ 0`, from `0 ≤ ψ(y) ≤ ψ(e^{2κ} y)` and
Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`. -/
theorem relDelta_sq_le {κ : ℝ} (hκ : 0 ≤ κ) {y : ℝ} (hy : 0 ≤ y) :
    relDelta κ y ^ 2 ≤ ((Real.log 4 + 5) * Real.exp (2 * κ) * y) ^ 2 := by
  have hE : 1 ≤ Real.exp (2 * κ) := by
    have := Real.add_one_le_exp (2 * κ)
    linarith
  have hEy : y ≤ Real.exp (2 * κ) * y := le_mul_of_one_le_left hy hE
  have hEy0 : 0 ≤ Real.exp (2 * κ) * y := le_trans hy hEy
  have h1 : Chebyshev.psi y ≤ Chebyshev.psi (Real.exp (2 * κ) * y) := Chebyshev.psi_mono hEy
  have h2 : Chebyshev.psi (Real.exp (2 * κ) * y) ≤ (Real.log 4 + 4) * (Real.exp (2 * κ) * y) :=
    Chebyshev.psi_le_const_mul_self hEy0
  have h3 : 0 ≤ Chebyshev.psi y := Chebyshev.psi_nonneg y
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlE : 0 ≤ Real.log 4 * (Real.exp (2 * κ) * y) := mul_nonneg hl hEy0
  unfold relDelta
  apply sq_le_sq'
  · linarith
  · linarith

theorem measurable_psWeight (X : ℝ) : Measurable (psWeight X) := by
  show Measurable (fun y : ℝ => X ^ 3 * (max X y)⁻¹ ^ 4)
  exact measurable_const.mul ((measurable_const.max measurable_id).inv.pow_const 4)

/-- **Unconditional integrability**: for `X > 0` and `κ ≥ 0`, `y ↦ Δ(y)² X³ max(X, y)⁻⁴` is integrable
on `y > 0` (it is at most `B X` on `(0, X]` and `B X³ y⁻²` on `(X, ∞)`, `B = ((log 4 + 5) e^{2κ})²`). -/
theorem integrableOn_weighted_relDelta_sq_uncond {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    IntegrableOn (fun y => relDelta κ y ^ 2 * psWeight X y) (Ioi 0) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact sq_nonneg _
  have hm : Measurable (fun y => relDelta κ y ^ 2 * psWeight X y) :=
    ((measurable_relDelta κ).pow_const 2).mul (measurable_psWeight X)
  rw [← Ioc_union_Ioi_eq_Ioi hX.le]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := B * X) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun y hy => ?_))
    have hy0 : 0 < y := hy.1
    have hyX : y ≤ X := hy.2
    have hw : psWeight X y = X⁻¹ := by
      unfold psWeight
      rw [max_eq_left hyX]
      have e : X ^ 3 * X⁻¹ ^ 4 = (X * X⁻¹) ^ 3 * X⁻¹ := by ring
      rw [e, mul_inv_cancel₀ hX.ne', one_pow, one_mul]
    have hy2 : y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hy0.le hyX 2
    have hd : relDelta κ y ^ 2 ≤ B * X ^ 2 :=
      calc relDelta κ y ^ 2 ≤ ((Real.log 4 + 5) * Real.exp (2 * κ) * y) ^ 2 :=
            relDelta_sq_le hκ hy0.le
        _ = B * y ^ 2 := by rw [hB]; ring
        _ ≤ B * X ^ 2 := mul_le_mul_of_nonneg_left hy2 hB0
    show ‖relDelta κ y ^ 2 * psWeight X y‖ ≤ B * X
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (psWeight_nonneg hX.le y)), hw]
    calc relDelta κ y ^ 2 * X⁻¹ ≤ B * X ^ 2 * X⁻¹ :=
          mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hX.le)
      _ = B * X * (X * X⁻¹) := by ring
      _ = B * X := by rw [mul_inv_cancel₀ hX.ne', mul_one]
  · have hint : IntegrableOn (fun y : ℝ => B * X ^ 3 * y ^ (-((2 : ℕ) : ℝ))) (Ioi X) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) hX) _
    refine Integrable.mono' hint hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun y hy => ?_))
    have hXy : X < y := hy
    have hy0 : 0 < y := lt_trans hX hXy
    have hw : psWeight X y = X ^ 3 * y⁻¹ ^ 4 := by
      unfold psWeight
      rw [max_eq_right hXy.le]
    have hw0 : 0 ≤ X ^ 3 * y⁻¹ ^ 4 :=
      mul_nonneg (pow_nonneg hX.le 3) (pow_nonneg (inv_nonneg.mpr hy0.le) 4)
    show ‖relDelta κ y ^ 2 * psWeight X y‖ ≤ B * X ^ 3 * y ^ (-((2 : ℕ) : ℝ))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (psWeight_nonneg hX.le y)), hw,
      ton_rpow_neg_natCast hy0.le 2]
    calc relDelta κ y ^ 2 * (X ^ 3 * y⁻¹ ^ 4)
        ≤ ((Real.log 4 + 5) * Real.exp (2 * κ) * y) ^ 2 * (X ^ 3 * y⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_right (relDelta_sq_le hκ hy0.le) hw0
      _ = B * X ^ 3 * y⁻¹ ^ 2 * (y * y⁻¹) ^ 2 := by rw [hB]; ring
      _ = B * X ^ 3 * y⁻¹ ^ 2 := by rw [mul_inv_cancel₀ hy0.ne', one_pow, mul_one]

/-- **G2d, unconditional**: for `X > 0` and `κ ≥ 0`,
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} I₀(Y) Y⁻⁵ dY` with `I₀(Y) = ∫_{(0,Y]} Δ²`. No RH. -/
theorem g2d_uncond {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = 4 * X ^ 3 * ∫ Y in Ioi X, (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5 := by
  rw [integral_weighted_windowDelta_sq hX κ]
  exact tonelliWeight_holds X hX (fun y => relDelta κ y ^ 2) ((measurable_relDelta κ).pow_const 2)
    (fun y => sq_nonneg _) (integrableOn_weighted_relDelta_sq_uncond hX hκ)

/-- The `u`-side integrand of G2d is integrable for `X > 0` and `κ ≥ 0`, without RH. -/
theorem integrable_weighted_windowDelta_sq_uncond {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun u => contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2) := by
  have h := (integrableOn_Ioi_iff_integrable_exp_mul
    (fun y => relDelta κ y ^ 2 * psWeight X y)).mp (integrableOn_weighted_relDelta_sq_uncond hX hκ)
  refine h.congr (ae_of_all _ (fun u => ?_))
  show Real.exp u * (relDelta κ (Real.exp u) ^ 2 * psWeight X (Real.exp u))
    = contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
  rw [contWeight_sq_eq_mul_psWeight hX (Real.exp_pos u), windowDelta_eq_relDelta]
  ring

/-- The right side of `TonelliWeightStatement` is a genuine integral: under its hypotheses,
`Y ↦ (∫_{(0,Y]} g) Y⁻⁵` is integrable on `(X, ∞)` (the `Y`-marginal of the kernel). -/
theorem integrableOn_tonelli_rhs {X : ℝ} (hX : 0 < X) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ y, 0 ≤ g y) (hint : IntegrableOn (fun y => g y * psWeight X y) (Ioi 0)) :
    IntegrableOn (fun Y => (∫ y in Ioc 0 Y, g y) * Y⁻¹ ^ 5) (Ioi X) := by
  refine (integrable_tonKer hX hgm hg hint).integral_prod_right.congr (ae_of_all _ (fun Y => ?_))
  show ∫ y in Ioi (0 : ℝ), tonKer g y Y = (∫ y in Ioc 0 Y, g y) * Y⁻¹ ^ 5
  exact integral_tonKer_right g Y

/-- `Y ↦ I₀(Y) Y⁻⁵` is integrable on `(X, ∞)` for `X > 0`, `κ ≥ 0`, with `I₀(Y) = ∫_{(0,Y]} Δ²`. -/
theorem integrableOn_I0_mul_inv_pow_five {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    IntegrableOn (fun Y => (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5) (Ioi X) :=
  integrableOn_tonelli_rhs (g := fun y => relDelta κ y ^ 2) hX
    ((measurable_relDelta κ).pow_const 2) (fun _ => sq_nonneg _)
    (integrableOn_weighted_relDelta_sq_uncond hX hκ)

/-! ## The bridge to `relVar` -/

/-- With `δ = e^{2κ} - 1`, Goldston's integrand `(ψ((1 + δ)y) - ψ(y) - δy)²` is `Δ(y)²`. -/
theorem relDelta_sq_eq (κ y : ℝ) :
    (Chebyshev.psi ((1 + (Real.exp (2 * κ) - 1)) * y) - Chebyshev.psi y
      - (Real.exp (2 * κ) - 1) * y) ^ 2 = relDelta κ y ^ 2 := by
  unfold relDelta
  rw [show 1 + (Real.exp (2 * κ) - 1) = Real.exp (2 * κ) by ring]
  ring

/-- `Δ²` is integrable on `(a, Y]` for `κ ≥ 0` and `a ≥ 0`. -/
theorem integrableOn_relDelta_sq_Ioc {κ : ℝ} (hκ : 0 ≤ κ) {a : ℝ} (ha : 0 ≤ a) (Y : ℝ) :
    IntegrableOn (fun y => relDelta κ y ^ 2) (Ioc a Y) := by
  refine Measure.integrableOn_of_bounded
    (M := ((Real.log 4 + 5) * Real.exp (2 * κ) * |Y|) ^ 2) measure_Ioc_lt_top.ne
    ((measurable_relDelta κ).pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun y hy => ?_))
  have hy0 : 0 < y := lt_of_le_of_lt ha hy.1
  have hyY : y ≤ Y := hy.2
  show ‖relDelta κ y ^ 2‖ ≤ ((Real.log 4 + 5) * Real.exp (2 * κ) * |Y|) ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ (Real.log 4 + 5) * Real.exp (2 * κ) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  exact (relDelta_sq_le hκ hy0.le).trans (pow_le_pow_left₀ (mul_nonneg hc hy0.le)
    (mul_le_mul_of_nonneg_left (hyY.trans (le_abs_self Y)) hc) 2)

/-- **The bridge to `relVar`**: for `κ ≥ 0` and `Y ≥ 1`, with `δ = e^{2κ} - 1`,
`∫_{(0,Y]} Δ² = relVar Y δ + ∫_{(0,1]} Δ²`. -/
theorem integral_Ioc_relDelta_sq_eq {κ : ℝ} (hκ : 0 ≤ κ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ y in Ioc 0 Y, relDelta κ y ^ 2
      = relVar Y (Real.exp (2 * κ) - 1) + ∫ y in Ioc 0 1, relDelta κ y ^ 2 := by
  have h01 : IntervalIntegrable (fun y => relDelta κ y ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_relDelta_sq_Ioc hκ le_rfl 1)
  have h1Y : IntervalIntegrable (fun y => relDelta κ y ^ 2) volume 1 Y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mpr
      (integrableOn_relDelta_sq_Ioc hκ zero_le_one Y)
  have hrel : relVar Y (Real.exp (2 * κ) - 1) = ∫ y in (1 : ℝ)..Y, relDelta κ y ^ 2 := by
    unfold relVar
    congr 1
    funext y
    exact relDelta_sq_eq κ y
  rw [hrel, ← intervalIntegral.integral_of_le (zero_le_one.trans hY),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h1Y]
  ring

/-- The unit-interval constant `c₀ = ∫_{(0,1]} Δ²` is at most `((log 4 + 5) e^{2κ})²` for `κ ≥ 0`. -/
theorem integral_Ioc_zero_one_relDelta_sq_le {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ y in Ioc 0 1, relDelta κ y ^ 2 ≤ ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 := by
  have hconst : IntegrableOn (fun _ : ℝ => ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2)
      (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  have hle : ∫ y in Ioc 0 1, relDelta κ y ^ 2
      ≤ ∫ y in Ioc (0 : ℝ) 1, ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_relDelta_sq_Ioc hκ le_rfl 1) hconst
      measurableSet_Ioc (fun y hy => ?_)
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    calc relDelta κ y ^ 2 ≤ ((Real.log 4 + 5) * Real.exp (2 * κ) * y) ^ 2 :=
          relDelta_sq_le hκ hy0.le
      _ = ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 * y ^ 2 := by ring
      _ ≤ ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
      _ = ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 := mul_one _
  have hval : ∫ y in Ioc (0 : ℝ) 1, ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2
      = ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const, sub_zero,
      one_smul]
  linarith

/-- `Y ↦ relVar(Y, δ) Y⁻⁵` is integrable on `(X, ∞)` for `X ≥ 1`, `κ ≥ 0`, `δ = e^{2κ} - 1`. -/
theorem integrableOn_relVar_mul_inv_pow_five {X : ℝ} (hX : 1 ≤ X) {κ : ℝ} (hκ : 0 ≤ κ) :
    IntegrableOn (fun Y => relVar Y (Real.exp (2 * κ) - 1) * Y⁻¹ ^ 5) (Ioi X) := by
  have hX0 : 0 < X := by linarith
  have h1 := integrableOn_I0_mul_inv_pow_five hX0 hκ
  have h2 : IntegrableOn (fun Y : ℝ => (∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5) (Ioi X) :=
    Integrable.const_mul (integrableOn_inv_pow_five hX0) _
  refine (Integrable.sub h1 h2).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hXY : X < Y := hY
  show (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5 - (∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5
    = relVar Y (Real.exp (2 * κ) - 1) * Y⁻¹ ^ 5
  rw [integral_Ioc_relDelta_sq_eq hκ (hX.trans hXY.le)]
  ring

/-- **G2d in Goldston's `relVar` form**, unconditional: for `X ≥ 1` and `κ ≥ 0`, with
`δ = e^{2κ} - 1`, `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} (relVar Y δ + ∫_{(0,1]} Δ²) Y⁻⁵ dY`. -/
theorem g2d_relVar {X : ℝ} (hX : 1 ≤ X) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = 4 * X ^ 3 * ∫ Y in Ioi X,
          (relVar Y (Real.exp (2 * κ) - 1) + ∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5 := by
  rw [g2d_uncond (X := X) (by linarith) hκ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hXY : X < Y := hY
  show (∫ y in Ioc 0 Y, relDelta κ y ^ 2) * Y⁻¹ ^ 5
    = (relVar Y (Real.exp (2 * κ) - 1) + ∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5
  rw [integral_Ioc_relDelta_sq_eq hκ (hX.trans hXY.le)]

end MPCClean

#print axioms MPCClean.ton_rpow_neg_natCast
#print axioms MPCClean.integrableOn_inv_pow_five
#print axioms MPCClean.integral_Ioi_inv_pow_five
#print axioms MPCClean.integrableOn_inv_pow_three
#print axioms MPCClean.integral_Ioi_inv_pow_three
#print axioms MPCClean.tonKer_nonneg
#print axioms MPCClean.tonKer_left
#print axioms MPCClean.tonKer_right
#print axioms MPCClean.measurable_tonKer
#print axioms MPCClean.integral_tonKer_left
#print axioms MPCClean.integral_tonKer_right
#print axioms MPCClean.integrable_tonKer_left
#print axioms MPCClean.integrable_tonKer
#print axioms MPCClean.tonelliWeight_holds
#print axioms MPCClean.g2d_holds
#print axioms MPCClean.relDelta_sq_le
#print axioms MPCClean.measurable_psWeight
#print axioms MPCClean.integrableOn_weighted_relDelta_sq_uncond
#print axioms MPCClean.g2d_uncond
#print axioms MPCClean.integrable_weighted_windowDelta_sq_uncond
#print axioms MPCClean.integrableOn_tonelli_rhs
#print axioms MPCClean.integrableOn_I0_mul_inv_pow_five
#print axioms MPCClean.relDelta_sq_eq
#print axioms MPCClean.integrableOn_relDelta_sq_Ioc
#print axioms MPCClean.integral_Ioc_relDelta_sq_eq
#print axioms MPCClean.integral_Ioc_zero_one_relDelta_sq_le
#print axioms MPCClean.integrableOn_relVar_mul_inv_pow_five
#print axioms MPCClean.g2d_relVar
