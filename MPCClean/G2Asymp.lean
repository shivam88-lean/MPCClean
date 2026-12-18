import Mathlib
import MPCClean.G2Tonelli
import MPCClean.GMSplit
import MPCClean.FejerPlancherel

/-!
# Angle 13 step 30 (run 40): G2e, the asymptotics of the weighted variance

`G2Tonelli.lean` (run 39) proved G2d unconditionally: for `X ≥ 1`, `κ ≥ 0` and `δ = e^{2κ} - 1`,
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} (relVar Y δ + ∫_{(0,1]} Δ²) Y⁻⁵ dY` (`g2d_relVar`).
This file proves G2e for the main part, the weighted variance
`V(X, δ) = 4X³ ∫_{Y>X} relVar(Y, δ) Y⁻⁵ dY` (`wVar`), and the two conversions G2's assembly needs.

* **G2e (δ-form)**, `weightedVarAsymp_of_bound`: if `RelVarAsymp A₂` holds with `A₂ ≥ 1` and
  `relVar Y δ ≤ C δ Y² log²(2/δ)` for `Y ≥ 2`, `0 < δ ≤ 1` (the shape of Saffari–Vaughan's RH bound),
  then for every `ε > 0` and all large `X`,
  `|V(X, δ) - X δ log(1/δ)| ≤ ε X δ log(1/δ)` uniformly for `(X log X)⁻¹ ≤ δ ≤ 5 X^{-1/A₂} log² X`.
  `WeightedVarAsympStatement A₂` is the same with the bound supplied by RH and
  `SaffariVaughanBoundStatement`; it holds (`weightedVarAsymp_holds`).
  The proof cuts the `Y`-integral at `T = X (log X/5)^{A₂}`. On `(X, T]` the δ-range lies inside
  `RelVarAsymp`'s window at `Y` (`g2e_window`), and `4X³ ∫_X^T ½ δ Y² L Y⁻⁵ dY = X δ L (1 - (X/T)²)`
  (`g2e_main_range`). Beyond `T` the Saffari–Vaughan shape gives at most
  `2|C| X δ log²(2/δ) (X/T)²`, which is `O(X δ L / log X)` (`g2e_tail`, `g2e_log_facts`).
* **The unit-interval term**, `g2d_wVar`: for `X ≥ 1`, `κ ≥ 0`,
  `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = V(X, e^{2κ} - 1) + (∫_{(0,1]} Δ²)/X`.
* **δ against 2κ**: `2κ ≤ e^{2κ} - 1 ≤ 2κ e^{2κ}` (`exp_two_mul_sub_one_bounds`), and for
  `0 < κ ≤ 1` with `δ = e^{2κ} - 1 ≤ 1`,
  `|δ log(1/δ) - 2κ log(1/κ)| ≤ 2κ (δ log(1/κ) + log 2 + 2κ)` (`delta_log_sub_le`).
* **G2e (κ-form)**, `g2e_kappa_of_bound`: under the same hypotheses, for every `ε > 0` and all
  large `X`, `|∫_ℝ a(e^u/X)² Δ_κ(e^u)² du - 2Xκ log(1/κ)| ≤ ε Xκ log(1/κ)` uniformly on G2's range
  `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`. It combines the δ-form at `δ = e^{2κ} - 1`, the
  unit-interval term (at most `100/X`, against `Xκ log(1/κ) ≥ 1/(2 log X)`), and `delta_log_sub_le`.
  `G2eStatement A₂` is the RH form; it holds (`g2e_holds`). With G2a–G2c (`g2a_window_of_explicitFormula`,
  `g2b_holds`, `weightRemoval_of_vonKoch`) this gives G2's main term `(π/4) · 2κ log(1/κ)`; that
  assembly into `PrimesToFejerStatement` is not done here.

Classical in substance (Goldston–Montgomery 1987; Goldston's notes, arXiv math/0412313, §9),
only formalized. `RelVarAsymp A₂` is a hypothesis here, as in `PrimesToFejerStatement`; nothing in
this file bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-- The weighted variance `V(X, δ) = 4X³ ∫_{Y>X} relVar(Y, δ) Y⁻⁵ dY` of G2d–G2e
(Goldston's notes, eq. 9.9, without the unit-interval term). -/
noncomputable def wVar (X δ : ℝ) : ℝ := 4 * X ^ 3 * ∫ Y in Ioi X, relVar Y δ * Y⁻¹ ^ 5

/-! ## Elementary facts -/

/-- `relVar Y δ ≥ 0` for `Y ≥ 1`: its integrand is a square. -/
theorem relVar_nonneg {Y : ℝ} (hY : 1 ≤ Y) (δ : ℝ) : 0 ≤ relVar Y δ := by
  unfold relVar
  exact intervalIntegral.integral_nonneg hY (fun y _ => sq_nonneg _)

/-- `Y ↦ relVar(Y, δ) Y⁻⁵` is integrable on `(X, ∞)` for `X ≥ 1` and every `δ ≥ 0` (the case
`δ = e^{2κ} - 1` with `κ = log(1 + δ)/2` of `integrableOn_relVar_mul_inv_pow_five`). -/
theorem integrableOn_relVar_mul_inv_pow_five_of_nonneg {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ) :
    IntegrableOn (fun Y => relVar Y δ * Y⁻¹ ^ 5) (Ioi X) := by
  have hκ : 0 ≤ Real.log (1 + δ) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have he : Real.exp (2 * (Real.log (1 + δ) / 2)) - 1 = δ := by
    rw [show 2 * (Real.log (1 + δ) / 2) = Real.log (1 + δ) by ring, Real.exp_log (by linarith)]
    ring
  have h := integrableOn_relVar_mul_inv_pow_five hX hκ
  rw [he] at h
  exact h

/-- `∫_{(X,T]} Y⁻³ dY = X⁻²/2 - T⁻²/2` for `0 < X ≤ T`. -/
theorem integral_Ioc_inv_pow_three {X T : ℝ} (hX : 0 < X) (hXT : X ≤ T) :
    ∫ Y in Ioc X T, Y⁻¹ ^ 3 = X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2 := by
  have hT : 0 < T := hX.trans_le hXT
  have hsplit : ∫ Y in Ioi X, Y⁻¹ ^ 3
      = (∫ Y in Ioc X T, Y⁻¹ ^ 3) + ∫ Y in Ioi T, Y⁻¹ ^ 3 := by
    rw [← Ioc_union_Ioi_eq_Ioi hXT]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi ((integrableOn_inv_pow_three hX).mono_set Ioc_subset_Ioi_self)
      (integrableOn_inv_pow_three hT)
  rw [integral_Ioi_inv_pow_three hX, integral_Ioi_inv_pow_three hT] at hsplit
  linarith

/-- For `A₂ > 0` and `η > 0`, eventually `5 X^{-1/A₂} log² X ≤ η`. -/
theorem eventually_small_range {A₂ : ℝ} (hA : 0 < A₂) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, 5 * X ^ (-(1 / A₂)) * Real.log X ^ 2 ≤ η := by
  have hs : 0 < 1 / (2 * A₂) := one_div_pos.mpr (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (η / 5) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min one_pos (by linarith)
  have hc1 : c ≤ 1 := by rw [hc]; exact min_le_left _ _
  have hc2 : c ≤ η / 5 := by rw [hc]; exact min_le_right _ _
  filter_upwards [(isLittleO_log_rpow_atTop hs).def hc0, eventually_ge_atTop (1 : ℝ)]
    with X hX hX1
  have hX0 : 0 < X := by linarith
  have hp : 0 < X ^ (1 / (2 * A₂)) := Real.rpow_pos_of_pos hX0 _
  have hq : 0 < X ^ (1 / A₂) := Real.rpow_pos_of_pos hX0 _
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hl : Real.log X ≤ c * X ^ (1 / (2 * A₂)) := by
    have h : ‖Real.log X‖ ≤ c * ‖X ^ (1 / (2 * A₂))‖ := hX
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_pos hp] at h
  have e : X ^ (1 / A₂) = X ^ (1 / (2 * A₂)) * X ^ (1 / (2 * A₂)) := by
    rw [← Real.rpow_add hX0]
    congr 1
    ring
  have hsq : Real.log X ^ 2 ≤ c ^ 2 * X ^ (1 / A₂) := by
    calc Real.log X ^ 2 ≤ (c * X ^ (1 / (2 * A₂))) ^ 2 := pow_le_pow_left₀ hl0 hl 2
      _ = c ^ 2 * X ^ (1 / A₂) := by rw [e]; ring
  have hcc : c ^ 2 ≤ η / 5 := by
    have := mul_le_mul_of_nonneg_left hc1 hc0.le
    linarith
  rw [Real.rpow_neg hX0.le]
  have hqi : 0 ≤ 5 * (X ^ (1 / A₂))⁻¹ := by
    have := inv_pos.mpr hq
    linarith
  calc 5 * (X ^ (1 / A₂))⁻¹ * Real.log X ^ 2
      ≤ 5 * (X ^ (1 / A₂))⁻¹ * (c ^ 2 * X ^ (1 / A₂)) := mul_le_mul_of_nonneg_left hsq hqi
    _ = 5 * c ^ 2 * (X ^ (1 / A₂) * (X ^ (1 / A₂))⁻¹) := by ring
    _ = 5 * c ^ 2 := by rw [mul_inv_cancel₀ hq.ne', mul_one]
    _ ≤ η := by linarith

/-- Logarithm bookkeeping on G2e's range: for `X ≥ e⁵` and `(X log X)⁻¹ ≤ δ ≤ 1/2`,
`log(1/δ) > 0`, `0 ≤ log(2/δ) ≤ 2 log(1/δ)` and `log(1/δ) ≤ 2 log X`. -/
theorem g2e_log_facts {X δ : ℝ} (hX : Real.exp 5 ≤ X) (hδ1 : (X * Real.log X)⁻¹ ≤ δ)
    (hδ2 : δ ≤ 1 / 2) :
    0 < Real.log (1 / δ) ∧ 0 ≤ Real.log (2 / δ) ∧ Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) ∧
      Real.log (1 / δ) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := (Real.exp_pos 5).trans_le hX
  have hl5 : 5 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 5) hX
    rwa [Real.log_exp] at h
  have hlX0 : 0 < Real.log X := by linarith
  have hXl : 0 < X * Real.log X := mul_pos hX0 hlX0
  have hδ0 : 0 < δ := (inv_pos.mpr hXl).trans_le hδ1
  have h2 : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2
  have h2δ : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring,
      Real.log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']
  have hinv : 1 / δ ≤ X * Real.log X := by
    have h := one_div_le_one_div_of_le (inv_pos.mpr hXl) hδ1
    rwa [one_div (X * Real.log X)⁻¹, inv_inv] at h
  have hlog : Real.log (1 / δ) ≤ Real.log (X * Real.log X) :=
    Real.log_le_log (one_div_pos.mpr hδ0) hinv
  have hll : Real.log (X * Real.log X) = Real.log X + Real.log (Real.log X) :=
    Real.log_mul hX0.ne' hlX0.ne'
  have hlll : Real.log (Real.log X) ≤ Real.log X - 1 := Real.log_le_sub_one_of_pos hlX0
  refine ⟨by linarith, by rw [h2δ]; linarith, by rw [h2δ]; linarith, by linarith⟩

/-! ## The window -/

/-- **The window check**: for `X ≥ e⁵`, `X ≤ Y ≤ X (log X/5)^{A₂}` with `A₂ ≥ 1`, and
`(X log X)⁻¹ ≤ δ ≤ 5 X^{-1/A₂} log² X`, the pair `(Y, δ)` lies in `RelVarAsymp A₂`'s window
`Y⁻¹ (log Y)⁻³ ≤ δ ≤ Y^{-1/A₂} log³ Y`. -/
theorem g2e_window {A₂ : ℝ} (hA : 1 ≤ A₂) {X Y δ : ℝ} (hX : Real.exp 5 ≤ X) (hXY : X ≤ Y)
    (hYT : Y ≤ X * (Real.log X / 5) ^ A₂)
    (hδ1 : (X * Real.log X)⁻¹ ≤ δ) (hδ2 : δ ≤ 5 * X ^ (-(1 / A₂)) * Real.log X ^ 2) :
    Y⁻¹ * (Real.log Y)⁻¹ ^ 3 ≤ δ ∧ δ ≤ Y ^ (-(1 / A₂)) * Real.log Y ^ 3 := by
  have hX0 : 0 < X := (Real.exp_pos 5).trans_le hX
  have hY0 : 0 < Y := hX0.trans_le hXY
  have hl5 : 5 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 5) hX
    rwa [Real.log_exp] at h
  have hlXY : Real.log X ≤ Real.log Y := Real.log_le_log hX0 hXY
  have hlX0 : 0 < Real.log X := by linarith
  have hlY0 : 0 < Real.log Y := by linarith
  constructor
  · have h1 : Y⁻¹ ≤ X⁻¹ := inv_anti₀ hX0 hXY
    have h2 : (Real.log Y)⁻¹ ≤ (Real.log X)⁻¹ := inv_anti₀ hlX0 hlXY
    have h3 : (Real.log X)⁻¹ ≤ 1 := by
      have h := inv_anti₀ one_pos (show (1 : ℝ) ≤ Real.log X by linarith)
      rwa [inv_one] at h
    have hi0 : 0 ≤ (Real.log X)⁻¹ := inv_nonneg.mpr hlX0.le
    have h4 : (Real.log Y)⁻¹ ^ 3 ≤ (Real.log X)⁻¹ := by
      have h5 : (Real.log Y)⁻¹ ^ 3 ≤ (Real.log X)⁻¹ ^ 3 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hlY0.le) h2 3
      have h6 : (Real.log X)⁻¹ ^ 3 ≤ (Real.log X)⁻¹ := by
        have h7 := mul_nonneg hi0 (sub_nonneg.mpr h3)
        have h8 := mul_nonneg (mul_nonneg hi0 hi0) (sub_nonneg.mpr h3)
        linarith
      exact h5.trans h6
    calc Y⁻¹ * (Real.log Y)⁻¹ ^ 3 ≤ X⁻¹ * (Real.log X)⁻¹ :=
          mul_le_mul h1 h4 (pow_nonneg (inv_nonneg.mpr hlY0.le) 3) (inv_nonneg.mpr hX0.le)
      _ = (X * Real.log X)⁻¹ := (mul_inv X (Real.log X)).symm
      _ ≤ δ := hδ1
  · have hb0 : 0 < Real.log X / 5 := by linarith
    have hA0 : 0 < A₂ := by linarith
    have hr0 : 0 < (Real.log X / 5) ^ A₂ := Real.rpow_pos_of_pos hb0 _
    have hs0 : 0 ≤ 1 / A₂ := (one_div_pos.mpr hA0).le
    have hq : Y ^ (1 / A₂) ≤ X ^ (1 / A₂) * (Real.log X / 5) := by
      calc Y ^ (1 / A₂) ≤ (X * (Real.log X / 5) ^ A₂) ^ (1 / A₂) :=
            Real.rpow_le_rpow hY0.le hYT hs0
        _ = X ^ (1 / A₂) * ((Real.log X / 5) ^ A₂) ^ (1 / A₂) :=
            Real.mul_rpow hX0.le hr0.le
        _ = X ^ (1 / A₂) * (Real.log X / 5) := by
            rw [← Real.rpow_mul hb0.le, mul_one_div_cancel hA0.ne', Real.rpow_one]
    have hq0 : 0 < Y ^ (1 / A₂) := Real.rpow_pos_of_pos hY0 _
    rw [Real.rpow_neg hY0.le]
    rw [Real.rpow_neg hX0.le] at hδ2
    calc δ ≤ 5 * (X ^ (1 / A₂))⁻¹ * Real.log X ^ 2 := hδ2
      _ = (X ^ (1 / A₂) * (Real.log X / 5))⁻¹ * Real.log X ^ 3 := by
          rw [mul_inv, inv_div,
            show (X ^ (1 / A₂))⁻¹ * (5 / Real.log X) * Real.log X ^ 3
              = 5 * (X ^ (1 / A₂))⁻¹ * Real.log X ^ 2 * (Real.log X * (Real.log X)⁻¹) by ring,
            mul_inv_cancel₀ hlX0.ne', mul_one]
      _ ≤ (Y ^ (1 / A₂))⁻¹ * Real.log X ^ 3 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hq0 hq) (pow_nonneg hlX0.le 3)
      _ ≤ (Y ^ (1 / A₂))⁻¹ * Real.log Y ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlX0.le hlXY 3) (inv_nonneg.mpr hq0.le)

/-! ## The main range and the tail -/

/-- **The main range**: if `|relVar Y δ - ½ δ Y² L| ≤ ε' δ Y² L` on `(X, T]`, then
`|4X³ ∫_{(X,T]} relVar(Y, δ) Y⁻⁵ dY - X δ L (1 - X² T⁻²)| ≤ 2ε' X δ L`. -/
theorem g2e_main_range {X T δ ε' L : ℝ} (hX : 0 < X) (hXT : X ≤ T) (hδ : 0 ≤ δ) (hX1 : 1 ≤ X)
    (hε' : 0 ≤ ε') (hL : 0 ≤ L)
    (hb : ∀ Y ∈ Ioc X T, |relVar Y δ - 1 / 2 * δ * Y ^ 2 * L| ≤ ε' * δ * Y ^ 2 * L) :
    |4 * X ^ 3 * (∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5) - X * δ * L * (1 - X ^ 2 * T⁻¹ ^ 2)|
      ≤ 2 * ε' * X * δ * L := by
  have hf : IntegrableOn (fun Y => relVar Y δ * Y⁻¹ ^ 5) (Ioc X T) :=
    (integrableOn_relVar_mul_inv_pow_five_of_nonneg hX1 hδ).mono_set Ioc_subset_Ioi_self
  have h3 : IntegrableOn (fun Y : ℝ => Y⁻¹ ^ 3) (Ioc X T) :=
    (integrableOn_inv_pow_three hX).mono_set Ioc_subset_Ioi_self
  have hg : IntegrableOn (fun Y : ℝ => 1 / 2 * δ * L * Y⁻¹ ^ 3) (Ioc X T) :=
    Integrable.const_mul h3 _
  have hk : IntegrableOn (fun Y : ℝ => ε' * δ * L * Y⁻¹ ^ 3) (Ioc X T) :=
    Integrable.const_mul h3 _
  have hint3 := integral_Ioc_inv_pow_three hX hXT
  have hG : ∫ Y in Ioc X T, 1 / 2 * δ * L * Y⁻¹ ^ 3
      = 1 / 2 * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2) := by
    rw [integral_const_mul, hint3]
  have hK : ∫ Y in Ioc X T, ε' * δ * L * Y⁻¹ ^ 3
      = ε' * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2) := by
    rw [integral_const_mul, hint3]
  have hpt : ∀ᵐ Y ∂(volume.restrict (Ioc X T)),
      ‖relVar Y δ * Y⁻¹ ^ 5 - 1 / 2 * δ * L * Y⁻¹ ^ 3‖ ≤ ε' * δ * L * Y⁻¹ ^ 3 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun Y hY => ?_))
    have hY0 : 0 < Y := hX.trans hY.1
    have hY3 : Y⁻¹ ^ 3 = Y ^ 2 * Y⁻¹ ^ 5 := by
      rw [show Y ^ 2 * Y⁻¹ ^ 5 = (Y * Y⁻¹) ^ 2 * Y⁻¹ ^ 3 by ring, mul_inv_cancel₀ hY0.ne',
        one_pow, one_mul]
    have hY5 : 0 ≤ Y⁻¹ ^ 5 := pow_nonneg (inv_nonneg.mpr hY0.le) 5
    rw [Real.norm_eq_abs, hY3]
    have e1 : relVar Y δ * Y⁻¹ ^ 5 - 1 / 2 * δ * L * (Y ^ 2 * Y⁻¹ ^ 5)
        = (relVar Y δ - 1 / 2 * δ * Y ^ 2 * L) * Y⁻¹ ^ 5 := by ring
    rw [e1, abs_mul, abs_of_nonneg hY5]
    calc |relVar Y δ - 1 / 2 * δ * Y ^ 2 * L| * Y⁻¹ ^ 5 ≤ ε' * δ * Y ^ 2 * L * Y⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right (hb Y hY) hY5
      _ = ε' * δ * L * (Y ^ 2 * Y⁻¹ ^ 5) := by ring
  have hdiff : |(∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5) - ∫ Y in Ioc X T, 1 / 2 * δ * L * Y⁻¹ ^ 3|
      ≤ ε' * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2) := by
    rw [← integral_sub hf hg, ← hK]
    have h := norm_integral_le_of_norm_le hk hpt
    rwa [Real.norm_eq_abs] at h
  have hXi : X ^ 3 * X⁻¹ ^ 2 = X := by
    rw [show X ^ 3 * X⁻¹ ^ 2 = X * (X * X⁻¹) ^ 2 by ring, mul_inv_cancel₀ hX.ne', one_pow,
      mul_one]
  have hT2 : 0 ≤ T⁻¹ ^ 2 / 2 := by
    have := sq_nonneg T⁻¹
    linarith
  have hX3 : 0 ≤ 4 * X ^ 3 := by
    have := pow_pos hX 3
    linarith
  have hkey : 4 * X ^ 3 * (∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5)
        - X * δ * L * (1 - X ^ 2 * T⁻¹ ^ 2)
      = 4 * X ^ 3 * ((∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5)
        - ∫ Y in Ioc X T, 1 / 2 * δ * L * Y⁻¹ ^ 3) := by
    rw [hG]
    have e : X * δ * L * (1 - X ^ 2 * T⁻¹ ^ 2)
        = 4 * X ^ 3 * (1 / 2 * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2)) := by
      have e' : 4 * X ^ 3 * (1 / 2 * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2))
          = δ * L * (X ^ 3 * X⁻¹ ^ 2) - X ^ 3 * δ * L * T⁻¹ ^ 2 := by ring
      rw [e', hXi]
      ring
    rw [e]
    ring
  rw [hkey, abs_mul, abs_of_nonneg hX3]
  have hεδL : 0 ≤ ε' * δ * L := mul_nonneg (mul_nonneg hε' hδ) hL
  calc 4 * X ^ 3 * |(∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5)
        - ∫ Y in Ioc X T, 1 / 2 * δ * L * Y⁻¹ ^ 3|
      ≤ 4 * X ^ 3 * (ε' * δ * L * (X⁻¹ ^ 2 / 2 - T⁻¹ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hdiff hX3
    _ ≤ 4 * X ^ 3 * (ε' * δ * L * (X⁻¹ ^ 2 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hX3
        apply mul_le_mul_of_nonneg_left _ hεδL
        linarith
    _ = 2 * ε' * δ * L * (X ^ 3 * X⁻¹ ^ 2) := by ring
    _ = 2 * ε' * X * δ * L := by rw [hXi]; ring

/-- **The tail**: if `relVar Y δ ≤ C δ Y² log²(2/δ)` for `Y ≥ 2`, then for `T ≥ 2`,
`0 ≤ ∫_{Y>T} relVar(Y, δ) Y⁻⁵ dY ≤ C δ log²(2/δ) T⁻²/2`. -/
theorem g2e_tail {T δ C : ℝ} (hT : 2 ≤ T) (hδ0 : 0 < δ)
    (hC : ∀ Y : ℝ, 2 ≤ Y → relVar Y δ ≤ C * δ * Y ^ 2 * Real.log (2 / δ) ^ 2) :
    0 ≤ (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5) ∧
      (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5) ≤ C * δ * Real.log (2 / δ) ^ 2 * (T⁻¹ ^ 2 / 2) := by
  have hT0 : 0 < T := by linarith
  have hI := integrableOn_relVar_mul_inv_pow_five_of_nonneg (by linarith : (1 : ℝ) ≤ T) hδ0.le
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi (fun Y hY => ?_)
    have hTY : T < Y := hY
    exact mul_nonneg (relVar_nonneg (by linarith) δ) (pow_nonneg (inv_nonneg.mpr (by linarith)) 5)
  · have hmaj : IntegrableOn (fun Y : ℝ => C * δ * Real.log (2 / δ) ^ 2 * Y⁻¹ ^ 3) (Ioi T) :=
      Integrable.const_mul (integrableOn_inv_pow_three hT0) _
    have hval : ∫ Y in Ioi T, C * δ * Real.log (2 / δ) ^ 2 * Y⁻¹ ^ 3
        = C * δ * Real.log (2 / δ) ^ 2 * (T⁻¹ ^ 2 / 2) := by
      rw [integral_const_mul, integral_Ioi_inv_pow_three hT0]
    rw [← hval]
    refine setIntegral_mono_on hI hmaj measurableSet_Ioi (fun Y hY => ?_)
    have hTY : T < Y := hY
    have hY0 : 0 < Y := by linarith
    show relVar Y δ * Y⁻¹ ^ 5 ≤ C * δ * Real.log (2 / δ) ^ 2 * Y⁻¹ ^ 3
    have hY3 : Y⁻¹ ^ 3 = Y ^ 2 * Y⁻¹ ^ 5 := by
      rw [show Y ^ 2 * Y⁻¹ ^ 5 = (Y * Y⁻¹) ^ 2 * Y⁻¹ ^ 3 by ring, mul_inv_cancel₀ hY0.ne',
        one_pow, one_mul]
    rw [hY3]
    have h := mul_le_mul_of_nonneg_right (hC Y (by linarith))
      (pow_nonneg (inv_nonneg.mpr hY0.le) 5)
    calc relVar Y δ * Y⁻¹ ^ 5 ≤ C * δ * Y ^ 2 * Real.log (2 / δ) ^ 2 * Y⁻¹ ^ 5 := h
      _ = C * δ * Real.log (2 / δ) ^ 2 * (Y ^ 2 * Y⁻¹ ^ 5) := by ring

/-! ## G2e in δ-form -/

/-- **G2e (δ-form)**: if `RelVarAsymp A₂` holds with `A₂ ≥ 1` and
`relVar Y δ ≤ C δ Y² log²(2/δ)` for `Y ≥ 2`, `0 < δ ≤ 1`, then for every `ε > 0` and all
large `X`, `|V(X, δ) - X δ log(1/δ)| ≤ ε X δ log(1/δ)` uniformly for
`(X log X)⁻¹ ≤ δ ≤ 5 X^{-1/A₂} log² X`, where `V = wVar`. -/
theorem weightedVarAsymp_of_bound {A₂ : ℝ} (hA : 1 ≤ A₂) (hRV : RelVarAsymp A₂) {C : ℝ}
    (hC : ∀ Y : ℝ, 2 ≤ Y → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar Y δ ≤ C * δ * Y ^ 2 * Real.log (2 / δ) ^ 2) :
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ δ : ℝ, (X * Real.log X)⁻¹ ≤ δ →
      δ ≤ 5 * X ^ (-(1 / A₂)) * Real.log X ^ 2 →
      |wVar X δ - X * δ * Real.log (1 / δ)| ≤ ε * X * δ * Real.log (1 / δ) := by
  intro ε hε
  have hA0 : 0 < A₂ := by linarith
  obtain ⟨X₁, hX₁⟩ := hRV (ε / 4) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (5 + 400 * |C|) / ε := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop X₁).and (eventually_ge_atTop (Real.exp 5))).and
      (eventually_small_range hA0 (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop M)))
  refine ⟨X₀, fun X hX δ hδ1 hδ2 => ?_⟩
  obtain ⟨⟨⟨hXX₁, hXe⟩, hsmall⟩, hlogM⟩ := hX₀ X hX
  -- basic facts
  have hX0 : 0 < X := (Real.exp_pos 5).trans_le hXe
  have hl5 : 5 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 5) hXe
    rwa [Real.log_exp] at h
  have hX2 : 2 ≤ X := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have hX1 : 1 ≤ X := by linarith
  have hlX0 : 0 < Real.log X := by linarith
  have hδ0 : 0 < δ := (inv_pos.mpr (mul_pos hX0 hlX0)).trans_le hδ1
  have hδhalf : δ ≤ 1 / 2 := hδ2.trans hsmall
  obtain ⟨hL0, hlg0, hlg2, hL2⟩ := g2e_log_facts hXe hδ1 hδhalf
  -- the cut point `T = X (log X/5)^{A₂}`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.log X / 5) ^ A₂ := ⟨_, rfl⟩
  have hb1 : 1 ≤ Real.log X / 5 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hbr : Real.log X / 5 ≤ r := by
    rw [hr]
    calc Real.log X / 5 = (Real.log X / 5) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log X / 5) ^ A₂ := Real.rpow_le_rpow_of_exponent_le hb1 hA
  have hr1 : 1 ≤ r := hb1.trans hbr
  have hr0 : 0 < r := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = X * r := ⟨_, rfl⟩
  have hXT : X ≤ T := by
    rw [hT]
    exact le_mul_of_one_le_right hX0.le hr1
  have hT2 : 2 ≤ T := hX2.trans hXT
  -- split the `Y`-integral at `T`
  have hI := integrableOn_relVar_mul_inv_pow_five_of_nonneg hX1 hδ0.le
  have hsplit : ∫ Y in Ioi X, relVar Y δ * Y⁻¹ ^ 5
      = (∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5) + ∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5 := by
    rw [← Ioc_union_Ioi_eq_Ioi hXT]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hXT))
  -- the main range, from `RelVarAsymp A₂`
  have hwin : ∀ Y ∈ Ioc X T, |relVar Y δ - 1 / 2 * δ * Y ^ 2 * Real.log (1 / δ)|
      ≤ ε / 4 * δ * Y ^ 2 * Real.log (1 / δ) := by
    intro Y hY
    have hXY : X ≤ Y := hY.1.le
    have hYT : Y ≤ X * (Real.log X / 5) ^ A₂ := by
      rw [← hr, ← hT]
      exact hY.2
    obtain ⟨w1, w2⟩ := g2e_window hA hXe hXY hYT hδ1 hδ2
    exact hX₁ Y (hXX₁.trans hXY) δ w1 w2
  have hP := g2e_main_range hX0 hXT hδ0.le hX1 (by linarith : (0 : ℝ) ≤ ε / 4) hL0.le hwin
  -- the tail, from the Saffari–Vaughan shape
  have hC' : ∀ Y : ℝ, 2 ≤ Y → relVar Y δ ≤ |C| * δ * Y ^ 2 * Real.log (2 / δ) ^ 2 := by
    intro Y hY
    refine (hC Y hY δ hδ0 (by linarith)).trans ?_
    have h0 : 0 ≤ δ * Y ^ 2 * Real.log (2 / δ) ^ 2 :=
      mul_nonneg (mul_nonneg hδ0.le (sq_nonneg Y)) (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    linarith
  obtain ⟨hQ0, hQ1⟩ := g2e_tail hT2 hδ0 hC'
  -- algebra of the cut
  have hs : X ^ 2 * T⁻¹ ^ 2 = r⁻¹ ^ 2 := by
    rw [hT, mul_inv, show X ^ 2 * (X⁻¹ * r⁻¹) ^ 2 = (X * X⁻¹) ^ 2 * r⁻¹ ^ 2 by ring,
      mul_inv_cancel₀ hX0.ne', one_pow, one_mul]
  rw [hs] at hP
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (Real.log X)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact inv_nonneg.mpr hlX0.le
  have hlu : Real.log X * u = 1 := by
    rw [hu]
    exact mul_inv_cancel₀ hlX0.ne'
  have hu5 : 5 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hl5 hu0
    linarith
  have hri : r⁻¹ ≤ 5 * u := by
    have h := inv_anti₀ (by linarith : (0 : ℝ) < Real.log X / 5) hbr
    rw [inv_div, div_eq_mul_inv, ← hu] at h
    exact h
  have hs0 : 0 ≤ r⁻¹ ^ 2 := sq_nonneg _
  have hs25 : r⁻¹ ^ 2 ≤ 25 * u ^ 2 := by
    calc r⁻¹ ^ 2 ≤ (5 * u) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hri 2
      _ = 25 * u ^ 2 := by ring
  have hs5 : r⁻¹ ^ 2 ≤ 5 * u := by
    have := mul_le_mul_of_nonneg_left hu5 (by linarith : (0 : ℝ) ≤ 5 * u)
    linarith
  -- the tail is `O(X δ L / log X)`
  have hX3 : 0 ≤ 4 * X ^ 3 := by
    have := pow_pos hX0 3
    linarith
  have hQ : 4 * X ^ 3 * (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5)
      ≤ 400 * |C| * (X * δ * Real.log (1 / δ)) * u := by
    have h1 : 4 * X ^ 3 * (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5)
        ≤ 4 * X ^ 3 * (|C| * δ * Real.log (2 / δ) ^ 2 * (T⁻¹ ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hQ1 hX3
    have h2 : 4 * X ^ 3 * (|C| * δ * Real.log (2 / δ) ^ 2 * (T⁻¹ ^ 2 / 2))
        = 2 * |C| * δ * X * (Real.log (2 / δ) ^ 2 * (X ^ 2 * T⁻¹ ^ 2)) := by ring
    have h3 : Real.log (2 / δ) ^ 2 ≤ 8 * Real.log (1 / δ) * Real.log X := by
      have h4 := pow_le_pow_left₀ hlg0 hlg2 2
      have h5 := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 4 * Real.log (1 / δ) by linarith)
      linarith
    have h8 : 0 ≤ 8 * Real.log (1 / δ) * Real.log X := by
      have := mul_nonneg hL0.le hlX0.le
      linarith
    have h5 : Real.log (2 / δ) ^ 2 * (X ^ 2 * T⁻¹ ^ 2)
        ≤ (8 * Real.log (1 / δ) * Real.log X) * (25 * u ^ 2) := by
      rw [hs]
      exact mul_le_mul h3 hs25 hs0 h8
    have h6 : (8 * Real.log (1 / δ) * Real.log X) * (25 * u ^ 2)
        = 200 * Real.log (1 / δ) * u := by
      rw [show (8 * Real.log (1 / δ) * Real.log X) * (25 * u ^ 2)
          = 200 * Real.log (1 / δ) * u * (Real.log X * u) by ring, hlu, mul_one]
    have h7 : 0 ≤ 2 * |C| * δ * X :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) hδ0.le) hX0.le
    calc 4 * X ^ 3 * (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5)
        ≤ 2 * |C| * δ * X * (Real.log (2 / δ) ^ 2 * (X ^ 2 * T⁻¹ ^ 2)) := h1.trans_eq h2
      _ ≤ 2 * |C| * δ * X * (200 * Real.log (1 / δ) * u) := by
          rw [← h6]
          exact mul_le_mul_of_nonneg_left h5 h7
      _ = 400 * |C| * (X * δ * Real.log (1 / δ)) * u := by ring
  have hQ0' : 0 ≤ 4 * X ^ 3 * (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5) := mul_nonneg hX3 hQ0
  -- the choice of `M`
  have hεu : (5 + 400 * |C|) * u ≤ ε / 2 := by
    have hMl : M ≤ Real.log X := hlogM
    rw [hM, div_le_iff₀ hε] at hMl
    have h := mul_le_mul_of_nonneg_right hMl hu0
    have e : Real.log X * ε * u = ε := by
      rw [show Real.log X * ε * u = ε * (Real.log X * u) by ring, hlu, mul_one]
    linarith
  -- assemble
  have hK0 : 0 ≤ X * δ * Real.log (1 / δ) := (mul_pos (mul_pos hX0 hδ0) hL0).le
  have hKs : (X * δ * Real.log (1 / δ)) * r⁻¹ ^ 2 ≤ (X * δ * Real.log (1 / δ)) * (5 * u) :=
    mul_le_mul_of_nonneg_left hs5 hK0
  have hKs0 : 0 ≤ (X * δ * Real.log (1 / δ)) * r⁻¹ ^ 2 := mul_nonneg hK0 hs0
  have hKe : (X * δ * Real.log (1 / δ)) * ((5 + 400 * |C|) * u)
      ≤ (X * δ * Real.log (1 / δ)) * (ε / 2) := mul_le_mul_of_nonneg_left hεu hK0
  have hKu : 0 ≤ (X * δ * Real.log (1 / δ)) * u := mul_nonneg hK0 hu0
  have hCKu : 0 ≤ |C| * (X * δ * Real.log (1 / δ)) * u :=
    mul_nonneg (mul_nonneg (abs_nonneg C) hK0) hu0
  have hW : wVar X δ = 4 * X ^ 3 * (∫ Y in Ioc X T, relVar Y δ * Y⁻¹ ^ 5)
      + 4 * X ^ 3 * (∫ Y in Ioi T, relVar Y δ * Y⁻¹ ^ 5) := by
    unfold wVar
    rw [hsplit]
    ring
  rw [hW, abs_le]
  rw [abs_le] at hP
  obtain ⟨hP1, hP2⟩ := hP
  constructor
  · linarith
  · linarith

/-- STATEMENT of G2e in δ-form: under RH, `SaffariVaughanBoundStatement` and `RelVarAsymp A₂`, for
every `ε > 0` and all large `X`, `|V(X, δ) - X δ log(1/δ)| ≤ ε X δ log(1/δ)` uniformly for
`(X log X)⁻¹ ≤ δ ≤ 5 X^{-1/A₂} log² X`. Proved below (`weightedVarAsymp_holds`). -/
def WeightedVarAsympStatement (A₂ : ℝ) : Prop :=
  RiemannHypothesis → SaffariVaughanBoundStatement → RelVarAsymp A₂ →
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ δ : ℝ, (X * Real.log X)⁻¹ ≤ δ →
      δ ≤ 5 * X ^ (-(1 / A₂)) * Real.log X ^ 2 →
      |wVar X δ - X * δ * Real.log (1 / δ)| ≤ ε * X * δ * Real.log (1 / δ)

/-- **G2e (δ-form) holds** for every `A₂ ≥ 1`. -/
theorem weightedVarAsymp_holds {A₂ : ℝ} (hA : 1 ≤ A₂) : WeightedVarAsympStatement A₂ := by
  intro hRH hSV hRV
  obtain ⟨C, hC⟩ := hSV hRH
  exact weightedVarAsymp_of_bound hA hRV hC

/-! ## Conversions for G2's assembly -/

/-- **The unit-interval term**: for `X ≥ 1` and `κ ≥ 0`, with `δ = e^{2κ} - 1`,
`∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = V(X, δ) + (∫_{(0,1]} Δ²)/X`. -/
theorem g2d_wVar {X : ℝ} (hX : 1 ≤ X) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = wVar X (Real.exp (2 * κ) - 1) + (∫ y in Ioc 0 1, relDelta κ y ^ 2) * X⁻¹ := by
  have hX0 : 0 < X := by linarith
  rw [g2d_relVar hX hκ]
  have h1 := integrableOn_relVar_mul_inv_pow_five hX hκ
  have h2 : IntegrableOn (fun Y : ℝ => (∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5) (Ioi X) :=
    Integrable.const_mul (integrableOn_inv_pow_five hX0) _
  have e : ∫ Y in Ioi X,
        (relVar Y (Real.exp (2 * κ) - 1) + ∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5
      = (∫ Y in Ioi X, relVar Y (Real.exp (2 * κ) - 1) * Y⁻¹ ^ 5)
        + ∫ Y in Ioi X, (∫ y in Ioc 0 1, relDelta κ y ^ 2) * Y⁻¹ ^ 5 := by
    rw [← integral_add h1 h2]
    congr 1
    funext Y
    ring
  rw [e, integral_const_mul, integral_Ioi_inv_pow_five hX0]
  unfold wVar
  have hXi : X ^ 3 * X⁻¹ ^ 4 = X⁻¹ := by
    rw [show X ^ 3 * X⁻¹ ^ 4 = (X * X⁻¹) ^ 3 * X⁻¹ by ring, mul_inv_cancel₀ hX0.ne', one_pow,
      one_mul]
  generalize (∫ Y in Ioi X, relVar Y (Real.exp (2 * κ) - 1) * Y⁻¹ ^ 5) = A
  generalize (∫ y in Ioc 0 1, relDelta κ y ^ 2) = c
  rw [show 4 * X ^ 3 * (A + c * (X⁻¹ ^ 4 / 4)) = 4 * X ^ 3 * A + c * (X ^ 3 * X⁻¹ ^ 4) by ring,
    hXi]

/-- `2κ ≤ e^{2κ} - 1 ≤ 2κ e^{2κ}` for every real `κ`. -/
theorem exp_two_mul_sub_one_bounds (κ : ℝ) :
    2 * κ ≤ Real.exp (2 * κ) - 1 ∧ Real.exp (2 * κ) - 1 ≤ 2 * κ * Real.exp (2 * κ) := by
  constructor
  · linarith [Real.add_one_le_exp (2 * κ)]
  · have h := Real.add_one_le_exp (-(2 * κ))
    have hpos := Real.exp_pos (2 * κ)
    have he : Real.exp (-(2 * κ)) * Real.exp (2 * κ) = 1 := by
      rw [← Real.exp_add]
      simp
    have h2 := mul_le_mul_of_nonneg_right h hpos.le
    linarith

/-- **δ against 2κ**: for `0 < κ ≤ 1` with `δ = e^{2κ} - 1 ≤ 1`,
`|δ log(1/δ) - 2κ log(1/κ)| ≤ 2κ (δ log(1/κ) + log 2 + 2κ)`. -/
theorem delta_log_sub_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ1 : Real.exp (2 * κ) - 1 ≤ 1) :
    |(Real.exp (2 * κ) - 1) * Real.log (1 / (Real.exp (2 * κ) - 1))
        - 2 * κ * Real.log (1 / κ)|
      ≤ 2 * κ * ((Real.exp (2 * κ) - 1) * Real.log (1 / κ) + Real.log 2 + 2 * κ) := by
  obtain ⟨hlo, hhi⟩ := exp_two_mul_sub_one_bounds κ
  have hE : 0 < Real.exp (2 * κ) := Real.exp_pos _
  have hlogE : Real.log (Real.exp (2 * κ)) = 2 * κ := Real.log_exp _
  generalize hd : Real.exp (2 * κ) - 1 = δ at hlo hhi hδ1 ⊢
  have hδ0 : 0 < δ := by linarith
  have hLκ : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (one_le_one_div hκ0 hκ1)
  have hLδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have hLδκ : Real.log (1 / δ) ≤ Real.log (1 / κ) :=
    Real.log_le_log (one_div_pos.mpr hδ0) (one_div_le_one_div_of_le hκ0 (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLδge : Real.log (1 / κ) - Real.log 2 - 2 * κ ≤ Real.log (1 / δ) := by
    have h1 : Real.log δ ≤ Real.log (2 * κ * Real.exp (2 * κ)) := Real.log_le_log hδ0 hhi
    rw [Real.log_mul (mul_pos two_pos hκ0).ne' hE.ne', Real.log_mul (by norm_num) hκ0.ne',
      hlogE] at h1
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    linarith
  have f1 : δ * Real.log (1 / δ) ≤ 2 * κ * Real.exp (2 * κ) * Real.log (1 / κ) :=
    mul_le_mul hhi hLδκ hLδ (mul_pos (mul_pos two_pos hκ0) hE).le
  have f2 : 2 * κ * Real.log (1 / δ) ≤ δ * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hlo hLδ
  have f3 : 2 * κ * (Real.log (1 / κ) - Real.log 2 - 2 * κ) ≤ 2 * κ * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_left hLδge (by linarith)
  have f4 : 2 * κ * Real.exp (2 * κ) * Real.log (1 / κ)
      = 2 * κ * δ * Real.log (1 / κ) + 2 * κ * Real.log (1 / κ) := by
    rw [← hd]
    ring
  have f5 : 0 ≤ 2 * κ * (Real.log 2 + 2 * κ) := mul_nonneg (by linarith) (by linarith)
  have f6 : 0 ≤ 2 * κ * δ * Real.log (1 / κ) := mul_nonneg (mul_nonneg (by linarith) hδ0.le) hLκ
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-! ## G2e in κ-form -/

/-- `e^{2κ} ≤ 25/24` for `0 ≤ κ ≤ 1/50`. -/
theorem exp_two_mul_le_of_small {κ : ℝ} (hκ : κ ≤ 1 / 50) : Real.exp (2 * κ) ≤ 25 / 24 := by
  have h := Real.add_one_le_exp (-(2 * κ))
  have hpos := Real.exp_pos (2 * κ)
  have he : Real.exp (-(2 * κ)) * Real.exp (2 * κ) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 := mul_le_mul_of_nonneg_right h hpos.le
  have h3 : 24 / 25 * Real.exp (2 * κ) ≤ (-(2 * κ) + 1) * Real.exp (2 * κ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

/-- **G2e (κ-form)**: under the hypotheses of `weightedVarAsymp_of_bound`, for every `ε > 0` and
all large `X`, `|∫_ℝ a(e^u/X)² Δ_κ(e^u)² du - 2Xκ log(1/κ)| ≤ ε Xκ log(1/κ)` uniformly on G2's
range `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`. With G2a–G2c this is G2's main term
`(π/4) · 2κ log(1/κ) = (π/2) κ log(1/κ)`. -/
theorem g2e_kappa_of_bound {A₂ : ℝ} (hA : 1 ≤ A₂) (hRV : RelVarAsymp A₂) {C : ℝ}
    (hC : ∀ Y : ℝ, 2 ≤ Y → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar Y δ ≤ C * δ * Y ^ 2 * Real.log (2 / δ) ^ 2) :
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ κ : ℝ, (2 * X * Real.log X)⁻¹ ≤ κ →
      κ ≤ 2 * X ^ (-(1 / A₂)) * Real.log X ^ 2 →
      |(∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2)
          - 2 * X * κ * Real.log (1 / κ)| ≤ ε * X * κ * Real.log (1 / κ) := by
  intro ε hε
  have hA0 : 0 < A₂ := by linarith
  obtain ⟨X₁, hX₁⟩ := weightedVarAsymp_of_bound hA hRV hC (ε / 12) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 16 / ε + 1 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 20) (min (ε / 8) (Real.exp (-N))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (lt_min (by linarith) (Real.exp_pos _))
  have hη1 : η ≤ 1 / 20 := by
    rw [hη]
    exact min_le_left _ _
  have hη2 : η ≤ ε / 8 := by
    rw [hη]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ Real.exp (-N) := by
    rw [hη]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop X₁).and (eventually_ge_atTop (Real.exp 5))).and
      (eventually_small_range hA0 hη0)).and
      (Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < ε / 800 by linarith)))
  refine ⟨X₀, fun X hX κ hκ1 hκ2 => ?_⟩
  obtain ⟨⟨⟨hXX₁, hXe⟩, hsmall⟩, hlogX⟩ := hX₀ X hX
  have hX0 : 0 < X := (Real.exp_pos 5).trans_le hXe
  have hl5 : 5 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 5) hXe
    rwa [Real.log_exp] at h
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have hlX0 : 0 < Real.log X := by linarith
  have hXl2 : 0 < 2 * X * Real.log X := mul_pos (mul_pos two_pos hX0) hlX0
  have hκ0 : 0 < κ := (inv_pos.mpr hXl2).trans_le hκ1
  have hm0 : 0 ≤ X ^ (-(1 / A₂)) * Real.log X ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hX0.le _) (sq_nonneg _)
  -- κ is small
  have hκη : κ ≤ 2 / 5 * η := by linarith
  have hκs : κ ≤ 1 / 50 := by linarith
  have hE := exp_two_mul_le_of_small hκs
  have hEpos := Real.exp_pos (2 * κ)
  obtain ⟨hlo, hhi⟩ := exp_two_mul_sub_one_bounds κ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.exp (2 * κ) - 1 := ⟨_, rfl⟩
  rw [← hδ] at hlo hhi
  have hδ0 : 0 < δ := by linarith
  have hδκ : δ ≤ 25 / 12 * κ := by
    have := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * κ)
    linarith
  -- δ lies in the δ-form range
  have hδr1 : (X * Real.log X)⁻¹ ≤ δ := by
    have e : (X * Real.log X)⁻¹ = 2 * (2 * X * Real.log X)⁻¹ := by
      rw [show 2 * X * Real.log X = 2 * (X * Real.log X) by ring, mul_inv (2 : ℝ) (X * Real.log X),
        ← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
    rw [e]
    linarith
  have hδr2 : δ ≤ 5 * X ^ (-(1 / A₂)) * Real.log X ^ 2 := by linarith
  have hδη : δ ≤ η := hδr2.trans hsmall
  have hδ1 : δ ≤ 1 := by linarith
  have hδε : δ ≤ ε / 8 := hδη.trans hη2
  -- the δ-form
  have hW := hX₁ X hXX₁ δ hδr1 hδr2
  -- the unit-interval term
  have hG := g2d_wVar hX1 hκ0.le
  rw [← hδ] at hG
  have hc0 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc (fun y _ => sq_nonneg _)
  have hc1 := integral_Ioc_zero_one_relDelta_sq_le hκ0.le
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB : ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 ≤ 100 := by
    have h1 : (Real.log 4 + 5) * Real.exp (2 * κ) ≤ 8 * (25 / 24) :=
      mul_le_mul (by linarith) hE hEpos.le (by norm_num)
    have h2 : 0 ≤ (Real.log 4 + 5) * Real.exp (2 * κ) := mul_nonneg (by linarith) hEpos.le
    have h3 := mul_le_mul h1 h1 h2 (by norm_num : (0 : ℝ) ≤ 8 * (25 / 24))
    linarith
  -- `log(1/κ)` is large
  have hκN : κ ≤ Real.exp (-N) := by linarith
  have hLN : N ≤ Real.log (1 / κ) := by
    have h1 := one_div_le_one_div_of_le hκ0 hκN
    rw [Real.exp_neg, one_div (Real.exp N)⁻¹, inv_inv] at h1
    have h2 := Real.log_le_log (Real.exp_pos N) h1
    rwa [Real.log_exp] at h2
  have h16 : 16 / ε ≤ N := by
    rw [hN]
    linarith
  rw [div_le_iff₀ hε] at h16
  have hL1 : 1 ≤ Real.log (1 / κ) := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hε.le
    linarith
  have hεL : 16 ≤ ε * Real.log (1 / κ) := by
    have := mul_le_mul_of_nonneg_left hLN hε.le
    linarith
  -- the unit-interval term is small
  have hlogXle : Real.log X ≤ ε / 800 * X := by
    have h : ‖Real.log X‖ ≤ ε / 800 * ‖X‖ := hlogX
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlX0, abs_of_pos hX0] at h
  have hk1 : 1 ≤ 2 * X * Real.log X * κ := by
    have h := mul_le_mul_of_nonneg_left hκ1 hXl2.le
    rwa [mul_inv_cancel₀ hXl2.ne'] at h
  have hk2 : 1 ≤ ε / 400 * X * (X * κ) := by
    have h := mul_le_mul_of_nonneg_left hlogXle (mul_pos (mul_pos two_pos hX0) hκ0).le
    linarith
  have hXi0 : 0 ≤ X⁻¹ := inv_nonneg.mpr hX0.le
  have hterm2 : (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹
      ≤ ε / 4 * (X * κ * Real.log (1 / κ)) := by
    calc (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹ ≤ 100 * X⁻¹ :=
          mul_le_mul_of_nonneg_right (hc1.trans hB) hXi0
      _ ≤ 100 * X⁻¹ * (ε / 400 * X * (X * κ)) :=
          le_mul_of_one_le_right (by linarith) hk2
      _ = ε / 4 * (X * κ) * (X * X⁻¹) := by ring
      _ = ε / 4 * (X * κ) := by rw [mul_inv_cancel₀ hX0.ne', mul_one]
      _ ≤ ε / 4 * (X * κ * Real.log (1 / κ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_pos hX0 hκ0).le hL1)
            (by linarith)
  have hterm2' : 0 ≤ (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹ := mul_nonneg hc0 hXi0
  -- δ against 2κ
  have hconv := delta_log_sub_le hκ0 (by linarith) (by rw [← hδ]; exact hδ1)
  rw [← hδ] at hconv
  rw [abs_le] at hconv
  obtain ⟨hcv1, hcv2⟩ := hconv
  have hLκ0 : 0 ≤ Real.log (1 / κ) := by linarith
  have hLδ0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have hLδκ : Real.log (1 / δ) ≤ Real.log (1 / κ) :=
    Real.log_le_log (one_div_pos.mpr hδ0) (one_div_le_one_div_of_le hκ0 (by linarith))
  have hdl : δ * Real.log (1 / δ) ≤ 25 / 12 * κ * Real.log (1 / κ) :=
    mul_le_mul hδκ hLδκ hLδ0 (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- products for the final count
  have hXε : 0 ≤ ε / 12 * X := mul_nonneg (by linarith) hX0.le
  have P1 : ε / 12 * X * (δ * Real.log (1 / δ)) ≤ ε / 12 * X * (25 / 12 * κ * Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_left hdl hXε
  have P2a := mul_le_mul_of_nonneg_left hcv1 hX0.le
  have P2b := mul_le_mul_of_nonneg_left hcv2 hX0.le
  have hXκL : 0 ≤ 2 * X * κ * Real.log (1 / κ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hX0.le) hκ0.le) hLκ0
  have P3 := mul_le_mul_of_nonneg_left hδε hXκL
  have h24 : 2 * Real.log 2 + 4 * κ ≤ ε / 4 * Real.log (1 / κ) := by linarith
  have P4 := mul_le_mul_of_nonneg_left h24 (mul_pos hX0 hκ0).le
  have P5 : 0 ≤ ε * (X * κ * Real.log (1 / κ)) :=
    mul_nonneg hε.le (mul_nonneg (mul_pos hX0 hκ0).le hLκ0)
  have hWa := abs_le.mp hW
  obtain ⟨hW1, hW2⟩ := hWa
  rw [hG, abs_le]
  constructor
  · linarith
  · linarith

/-- STATEMENT of G2e in κ-form, on G2's range: under RH, `SaffariVaughanBoundStatement` and
`RelVarAsymp A₂`, for every `ε > 0` and all large `X`,
`|∫_ℝ a(e^u/X)² Δ_κ(e^u)² du - 2Xκ log(1/κ)| ≤ ε Xκ log(1/κ)` uniformly for
`(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`. Proved below (`g2e_holds`). -/
def G2eStatement (A₂ : ℝ) : Prop :=
  RiemannHypothesis → SaffariVaughanBoundStatement → RelVarAsymp A₂ →
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ κ : ℝ, (2 * X * Real.log X)⁻¹ ≤ κ →
      κ ≤ 2 * X ^ (-(1 / A₂)) * Real.log X ^ 2 →
      |(∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2)
          - 2 * X * κ * Real.log (1 / κ)| ≤ ε * X * κ * Real.log (1 / κ)

/-- **G2e (κ-form) holds** for every `A₂ ≥ 1`. -/
theorem g2e_holds {A₂ : ℝ} (hA : 1 ≤ A₂) : G2eStatement A₂ := by
  intro hRH hSV hRV
  obtain ⟨C, hC⟩ := hSV hRH
  exact g2e_kappa_of_bound hA hRV hC

end MPCClean

#print axioms MPCClean.relVar_nonneg
#print axioms MPCClean.integrableOn_relVar_mul_inv_pow_five_of_nonneg
#print axioms MPCClean.integral_Ioc_inv_pow_three
#print axioms MPCClean.eventually_small_range
#print axioms MPCClean.g2e_log_facts
#print axioms MPCClean.g2e_window
#print axioms MPCClean.g2e_main_range
#print axioms MPCClean.g2e_tail
#print axioms MPCClean.weightedVarAsymp_of_bound
#print axioms MPCClean.weightedVarAsymp_holds
#print axioms MPCClean.g2d_wVar
#print axioms MPCClean.exp_two_mul_sub_one_bounds
#print axioms MPCClean.delta_log_sub_le
#print axioms MPCClean.exp_two_mul_le_of_small
#print axioms MPCClean.g2e_kappa_of_bound
#print axioms MPCClean.g2e_holds
