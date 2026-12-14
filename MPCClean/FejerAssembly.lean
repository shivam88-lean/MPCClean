import Mathlib
import MPCClean.FejerMixture

/-!
# Angle 13 step 17 (run 28): the mass of `φ_{N,a}`, the main term L5–L6 and G3

Run 24's route to G3 (`FejerTauberStatement`) sandwiches the indicator of `(0, 1]` between
band-limited Fejér mixtures. Runs 25–26 proved every named input up to the mixture identity L4.
This file proves the three remaining pieces and assembles them.

* `convCutMass_holds` (`ConvCutMassStatement`): `∫_{u>0} φ_{N,a}(u) du = a` for `N, a > 0`.
  With `P(x) = ∫₀ˣ (sin Nv/v)² dv` and `Q(y) = ∫₀ʸ P`, the function
  `G(R) = (Q(R + a) - Q(R - a))/(πN)` has derivative `φ_{N,a}(R)` (`hasDerivAt_massG`),
  `G(0) = 0` because `P` is odd (`massG_zero`), and `a - 2a/(πN(R - a)) ≤ G(R) ≤ a` for `R > a`
  (`massG_ge`, `massG_le`, from `πN/2 - 1/x ≤ P(x) ≤ πN/2` for `x > 0`), so `G(R) → a`. Since
  `φ_{N,a} ≥ 0`, `integral_Ioi_of_hasDerivAt_of_nonneg` gives the mass.
* `mixture_asymp_bound`, the explicit form of run 24's L5–L6: for a Fejér mixture
  `φ = β K(Λ, ·) + ∫₀^Λ w(λ) K(λ, ·) dλ` with `|w| ≤ W` on `[0, Λ]`, `0 ≤ ε ≤ 1`, `log T ≥ 1`,
  `(2 log T)⁻¹ ≤ Λ ≤ 2 log² T` and G3's window hypothesis with error `ε`,
  `|∫_{t>0} f(t) φ(t/T) dt - c T log T| ≤ ε (|β|Λ + WΛ²) T log T
     + ((|β| + WΛ) · 3 (1 + Λ²) + W (21 C₀ + 1)) T`,
  where `c = (π/2)(βΛ + ∫₀^Λ w(λ) λ dλ)`. By L4 the integral is
  `β T² I_f(Λ/T) + T² ∫₀^Λ w(λ) I_f(λ/T) dλ`. Above `λ₀ = (2 log T)⁻¹` the window gives
  `|T² I_f(λ/T) - (π/2) T λ log T| ≤ ε T Λ log T + 3 T (1 + Λ²)` (`window_point_bound`, using
  `λ|log λ| ≤ 1 + Λ²`). Below `λ₀` the crude bound gives `T² I_f(λ/T) ≤ 42 C₀ T log T`
  (`crude_point_bound`, using `λ log(1/λ) ≤ 1` and `λ log²(1/λ) ≤ 4` on `(0, 1]`), and the
  interval has length `λ₀`. `mixtureAsymp_holds` (`MixtureAsympStatement`) follows.
* `fejerTauber_holds` (`FejerTauberStatement`, **G3**), the assembly L7. With
  `δ = min(ε', 1)/8`, `N = 8/(3δ³)`, `τ = 2/(πNδ)` and `c = 8/(3πNδ²)`:
  `(1 - τ) 1_{(0,T]}(t) ≤ φ_{N,1+δ}(t/T)` (L1, `upper_pointwise`) and
  `φ_{N,1-δ}(t/T) - c ∫₀² K(λ, t/T) dλ ≤ 1_{(0,T]}(t)` (L2 and `φ ≤ 1`, `lower_pointwise`) for
  `t > 0`. The three mixtures have main terms `(1 + δ)`, `(1 - δ)` and `π` times `T log T`
  (`convCut_asymp`, through `convCut_coef_of_mass`; `fejerG_asymp`). Since `τ ≤ δ` and
  `cπ = δ`, `(1 - 4δ) T log T ≤ ∫₀ᵀ f ≤ (1 + 5δ) T log T` for large `T`.

Known mathematics: G3 is a leading-order form of Goldston–Montgomery's Lemma 4 (Chan,
arXiv math/0206292, Lemma 3.5, has secondary terms); the band-limited sandwich is in the spirit
of Beurling–Selberg. Nothing here bears on `AvgPairHyp η` (the core barrier). G1 and G2, the
other two parts of `GMConverseStatement`, still need Montgomery's explicit formula.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The mass of `φ_{N,a}` -/

/-- `P(x) = ∫₀ˣ (sin Nv/v)² dv`. -/
noncomputable def massPrim (N x : ℝ) : ℝ := ∫ v in (0 : ℝ)..x, fejerKer N v

/-- `Q(y) = ∫₀ʸ P(x) dx`. -/
noncomputable def massPrim2 (N y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, massPrim N x

/-- `G(R) = (Q(R + a) - Q(R - a))/(πN)`, an antiderivative of `φ_{N,a}`. -/
noncomputable def massG (N a R : ℝ) : ℝ := (massPrim2 N (R + a) - massPrim2 N (R - a)) / (π * N)

theorem continuous_massPrim (N : ℝ) : Continuous (massPrim N) := by
  show Continuous fun x => ∫ v in (0 : ℝ)..x, fejerKer N v
  exact intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_fejerKer N a b) 0

theorem hasDerivAt_massPrim2 (N y : ℝ) : HasDerivAt (massPrim2 N) (massPrim N y) y := by
  first
  | exact ((continuous_massPrim N).integral_hasStrictDerivAt 0 y).hasDerivAt
  | exact intervalIntegral.integral_hasDerivAt_right
      ((continuous_massPrim N).intervalIntegrable 0 y)
      ((continuous_massPrim N).stronglyMeasurableAtFilter _ _) (continuous_massPrim N).continuousAt

/-- `P` is odd. -/
theorem massPrim_neg (N x : ℝ) : massPrim N (-x) = -massPrim N x := by
  unfold massPrim
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (f := fun v => fejerKer N v)
  simp only [fejerKer_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm (a := -x) (b := 0)]

theorem integral_massPrim_sym (N a : ℝ) : ∫ x in (-a)..a, massPrim N x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (f := massPrim N)
  simp only [massPrim_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- `φ_{N,a}(u) = (P(u + a) - P(u - a))/(πN)`. -/
theorem convCut_eq_massPrim (N a u : ℝ) :
    convCut N a u = (massPrim N (u + a) - massPrim N (u - a)) / (π * N) := by
  have hsplit : ∫ v in (u - a)..(u + a), fejerKer N v
      = (∫ v in (0 : ℝ)..(u + a), fejerKer N v) - ∫ v in (0 : ℝ)..(u - a), fejerKer N v :=
    (intervalIntegral.integral_interval_sub_left (intervalIntegrable_fejerKer N 0 (u + a))
      (intervalIntegrable_fejerKer N 0 (u - a))).symm
  unfold convCut massPrim
  rw [intervalIntegral.integral_div, hsplit]

theorem hasDerivAt_massG (N a R : ℝ) : HasDerivAt (massG N a) (convCut N a R) R := by
  have h1 : HasDerivAt (fun x => massPrim2 N (x + a)) (massPrim N (R + a)) R := by
    have h := (hasDerivAt_massPrim2 N (R + a)).comp R ((hasDerivAt_id' R).add_const a)
    simpa only [mul_one] using h
  have h2 : HasDerivAt (fun x => massPrim2 N (x - a)) (massPrim N (R - a)) R := by
    have h := (hasDerivAt_massPrim2 N (R - a)).comp R ((hasDerivAt_id' R).sub_const a)
    simpa only [mul_one] using h
  have h3 := (h1.sub h2).div_const (π * N)
  rw [convCut_eq_massPrim]
  exact h3

theorem massG_zero (N a : ℝ) : massG N a 0 = 0 := by
  have h := intervalIntegral.integral_interval_sub_left
    ((continuous_massPrim N).intervalIntegrable 0 a)
    ((continuous_massPrim N).intervalIntegrable 0 (-a))
  unfold massG massPrim2
  rw [zero_add, zero_sub, h, integral_massPrim_sym, zero_div]

theorem massG_eq_integral (N a R : ℝ) :
    massG N a R = (∫ x in (R - a)..(R + a), massPrim N x) / (π * N) := by
  have h := intervalIntegral.integral_interval_sub_left
    ((continuous_massPrim N).intervalIntegrable 0 (R + a))
    ((continuous_massPrim N).intervalIntegrable 0 (R - a))
  unfold massG massPrim2
  rw [h]

theorem massPrim_le {N : ℝ} (hN : 0 < N) (x : ℝ) : massPrim N x ≤ π / 2 * N :=
  fejer_integral_zero_le hN x

theorem massPrim_ge {N x : ℝ} (hN : 0 < N) (hx : 0 < x) : π / 2 * N - 1 / x ≤ massPrim N x := by
  unfold massPrim
  rw [intervalIntegral.integral_of_le hx.le]
  exact integral_Ioc_fejerKer_ge hN hx

/-- `G(R) ≤ a`. -/
theorem massG_le {N a R : ℝ} (hN : 0 < N) (ha : 0 ≤ a) : massG N a R ≤ a := by
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  rw [massG_eq_integral, div_le_iff₀ hπN]
  have hab : R - a ≤ R + a := by linarith
  have h := intervalIntegral.integral_mono_on hab ((continuous_massPrim N).intervalIntegrable _ _)
    intervalIntegrable_const (fun x _ => massPrim_le hN x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : (R + a - (R - a)) * (π / 2 * N) = a * (π * N) := by ring
  linarith

/-- `G(R) ≥ a - 2a/(πN(R - a))` for `R > a`. -/
theorem massG_ge {N a R : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hR : a < R) :
    a - 2 * a * (R - a)⁻¹ / (π * N) ≤ massG N a R := by
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  have hRa : 0 < R - a := by linarith
  rw [massG_eq_integral, le_div_iff₀ hπN, sub_mul, div_mul_cancel₀ _ hπN.ne']
  have hab : R - a ≤ R + a := by linarith
  have hpt : ∀ x ∈ Icc (R - a) (R + a), π / 2 * N - (R - a)⁻¹ ≤ massPrim N x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hRa hx.1
    have h1 := massPrim_ge hN hx0
    have h2 : 1 / x ≤ (R - a)⁻¹ := by
      rw [one_div]
      first
      | exact inv_anti₀ hRa hx.1
      | exact inv_le_inv_of_le hRa hx.1
      | exact (inv_le_inv₀ hx0 hRa).mpr hx.1
    linarith
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((continuous_massPrim N).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : (R + a - (R - a)) * (π / 2 * N - (R - a)⁻¹) = a * (π * N) - 2 * a * (R - a)⁻¹ := by
    ring
  linarith

theorem tendsto_massG {N a : ℝ} (hN : 0 < N) (ha : 0 ≤ a) :
    Tendsto (massG N a) atTop (𝓝 a) := by
  have h1 : Tendsto (fun R : ℝ => R - a) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b + a, fun x hx => by show b ≤ x - a; linarith⟩)
  have h2 : Tendsto (fun R : ℝ => (R - a)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun R : ℝ => a - 2 * a * (R - a)⁻¹ / (π * N)) atTop
      (𝓝 (a - 2 * a * 0 / (π * N))) :=
    tendsto_const_nhds.sub ((h2.const_mul (2 * a)).div_const (π * N))
  rw [mul_zero, zero_div, sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop a] with R hR
    exact massG_ge hN ha hR
  · exact Filter.Eventually.of_forall (fun R => massG_le hN ha)

/-- **The mass of `φ_{N,a}`** (`ConvCutMassStatement`): `∫_{u>0} φ_{N,a}(u) du = a`. -/
theorem convCutMass_holds : ConvCutMassStatement := by
  intro N a hN ha
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hasDerivAt_massG N a 0).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_massG N a x) (fun x _ => convCut_nonneg hN ha.le x)
    (tendsto_massG hN ha.le), massG_zero, sub_zero]

/-! ## Pointwise bounds for the main term -/

/-- `λ|log λ| ≤ 1 + Λ²` for `0 < λ ≤ Λ`. -/
theorem fa_mul_abs_log_le {l Λ : ℝ} (hl : 0 < l) (hlΛ : l ≤ Λ) : l * |Real.log l| ≤ 1 + Λ ^ 2 := by
  rcases le_or_gt l 1 with h1 | h1
  · have hlog0 : Real.log l ≤ 0 := Real.log_nonpos hl.le h1
    rw [abs_of_nonpos hlog0]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
    rw [Real.log_inv] at h
    have h2 : l * (-Real.log l) ≤ l * (l⁻¹ - 1) := mul_le_mul_of_nonneg_left h hl.le
    rw [mul_sub, mul_inv_cancel₀ hl.ne', mul_one] at h2
    have h3 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
    linarith
  · have hlog0 : 0 ≤ Real.log l := Real.log_nonneg h1.le
    have hlog : Real.log l ≤ l - 1 := Real.log_le_sub_one_of_pos hl
    rw [abs_of_nonneg hlog0]
    have h2 : l * Real.log l ≤ l * (l - 1) := mul_le_mul_of_nonneg_left hlog hl.le
    have h3 : l * l ≤ Λ * Λ := mul_le_mul hlΛ hlΛ hl.le (hl.le.trans hlΛ)
    linarith

/-- `λ log(1/λ) ≤ 1` for every `λ > 0` (from `log(1/λ) ≤ 1/λ - 1`). -/
theorem fa_mul_neg_log_le_one {l : ℝ} (hl : 0 < l) : l * (-Real.log l) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [Real.log_inv] at h
  have h2 : l * (-Real.log l) ≤ l * (l⁻¹ - 1) := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_sub, mul_inv_cancel₀ hl.ne', mul_one] at h2
  linarith

/-- `λ log²(1/λ) ≤ 4` for `0 < λ ≤ 1` (put `λ = y²`). -/
theorem fa_mul_neg_log_sq_le_four {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    l * (-Real.log l) ^ 2 ≤ 4 := by
  obtain ⟨y, hy0, hy1, rfl⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ y ^ 2 = l :=
    ⟨Real.sqrt l, Real.sqrt_pos.mpr hl, (Real.sqrt_le_sqrt hl1).trans_eq Real.sqrt_one,
      Real.sq_sqrt hl.le⟩
  have hlog : Real.log (y ^ 2) = 2 * Real.log y := by exact_mod_cast Real.log_pow 2 y
  have h1 := fa_mul_neg_log_le_one hy0
  have h0 : 0 ≤ y * (-Real.log y) :=
    mul_nonneg hy0.le (neg_nonneg.mpr (Real.log_nonpos hy0.le hy1))
  have h2 := mul_le_mul h1 h1 h0 zero_le_one
  rw [hlog]
  linarith

/-- The polynomial step of the crude bound: with `L ≤ 2 + ℓ + μ`, `λ(2L² + 2L + 2) ≤ 42ℓ`. -/
theorem crude_poly_le {l ℓ μ L : ℝ} (hl : 0 < l) (hℓ : 1 ≤ ℓ) (hl2 : l * (2 * ℓ) ≤ 1)
    (hμ : 0 ≤ μ) (hlμ : l * μ ≤ 1) (hlμ2 : l * μ ^ 2 ≤ 4) (hL0 : 0 ≤ L) (hL : L ≤ 2 + ℓ + μ) :
    l * (2 * L ^ 2 + 2 * L + 2) ≤ 42 * ℓ := by
  have hlℓ : l * ℓ ≤ 1 / 2 := by linarith
  have hl1 : l ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hℓ hl.le
    linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hL2 : L ^ 2 ≤ (2 + ℓ + μ) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hpoly : 2 * L ^ 2 + 2 * L + 2 ≤ 2 * (2 + ℓ + μ) ^ 2 + 2 * (2 + ℓ + μ) + 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpoly hl.le
  have e1 : l * ℓ ^ 2 ≤ ℓ / 2 := by
    have h := mul_le_mul_of_nonneg_right hlℓ hℓ0
    calc l * ℓ ^ 2 = l * ℓ * ℓ := by ring
      _ ≤ 1 / 2 * ℓ := h
      _ = ℓ / 2 := by ring
  have e2 : l * ℓ * μ ≤ ℓ := by
    have h := mul_le_mul_of_nonneg_right hlμ hℓ0
    calc l * ℓ * μ = l * μ * ℓ := by ring
      _ ≤ 1 * ℓ := h
      _ = ℓ := one_mul ℓ
  have hexp : l * (2 * (2 + ℓ + μ) ^ 2 + 2 * (2 + ℓ + μ) + 2)
      = 14 * l + 2 * (l * ℓ ^ 2) + 2 * (l * μ ^ 2) + 10 * (l * ℓ) + 10 * (l * μ)
        + 4 * (l * ℓ * μ) := by ring
  linarith

/-- **Below the window**: for `log T ≥ 1` and `0 < λ ≤ (2 log T)⁻¹`,
`T² I_f(λ/T) ≤ 42 C₀ T log T` (from `fejerCrudeBound_holds`). -/
theorem crude_point_bound {C₀ T l : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (hT : 0 < T)
    (hℓ : 1 ≤ Real.log T) (hl : 0 < l) (hlb : l ≤ (2 * Real.log T)⁻¹) :
    T ^ 2 * fejerInt f (l / T) ≤ 42 * C₀ * T * Real.log T := by
  have hC := logSqBounded_C_nonneg hf
  have h2ℓ : 0 < 2 * Real.log T := by linarith
  have hl2 : l * (2 * Real.log T) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hlb h2ℓ.le
    rwa [inv_mul_cancel₀ h2ℓ.ne'] at h
  have hl1 : l ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hℓ hl.le
    linarith
  have hT2 : 2 ≤ T := by
    have h := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT] at h
    linarith
  have hκ : 0 < l / T := div_pos hl hT
  have hcr := fejerCrudeBound_holds C₀ f hf (l / T) hκ
  rw [one_div_div] at hcr
  have hTl1 : 1 ≤ T / l := by
    rw [le_div_iff₀ hl, one_mul]
    linarith
  have hL0 : 0 ≤ Real.log (T / l + 2) := Real.log_nonneg (by linarith)
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hL : Real.log (T / l + 2) ≤ 2 + Real.log T + -Real.log l := by
    have h1 : Real.log (T / l + 2) ≤ Real.log (3 * (T / l)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hT.ne' hl.ne'] at h1
    linarith
  have hμ0 : 0 ≤ -Real.log l := neg_nonneg.mpr (Real.log_nonpos hl.le hl1)
  have hpoly := crude_poly_le hl hℓ hl2 hμ0 (fa_mul_neg_log_le_one hl)
    (fa_mul_neg_log_sq_le_four hl hl1) hL0 hL
  have hTl : T ^ 2 * (l / T) = T * l := by
    have h := div_mul_cancel₀ l hT.ne'
    calc T ^ 2 * (l / T) = T * (l / T * T) := by ring
      _ = T * l := by rw [h]
  calc T ^ 2 * fejerInt f (l / T)
      ≤ T ^ 2 * (C₀ * (l / T * Real.log (T / l + 2) ^ 2
          + l / T * (Real.log (T / l + 2) ^ 2 + 2 * Real.log (T / l + 2) + 2))) :=
        mul_le_mul_of_nonneg_left hcr (sq_nonneg T)
    _ = C₀ * (T ^ 2 * (l / T))
          * (2 * Real.log (T / l + 2) ^ 2 + 2 * Real.log (T / l + 2) + 2) := by ring
    _ = C₀ * T * (l * (2 * Real.log (T / l + 2) ^ 2 + 2 * Real.log (T / l + 2) + 2)) := by
        rw [hTl]; ring
    _ ≤ C₀ * T * (42 * Real.log T) := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC hT.le)
    _ = 42 * C₀ * T * Real.log T := by ring

/-- **Inside the window**: for `(2 log T)⁻¹ ≤ λ ≤ Λ ≤ 2 log² T` and `0 ≤ ε ≤ 1`,
`|T² I_f(λ/T) - (π/2) T λ log T| ≤ ε T Λ log T + 3 T (1 + Λ²)`. -/
theorem window_point_bound {Λ ε T l : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hℓ : 0 ≤ Real.log T) (hl : 0 < l) (hl0 : (2 * Real.log T)⁻¹ ≤ l) (hlΛ : l ≤ Λ)
    (hΛℓ : Λ ≤ 2 * Real.log T ^ 2)
    (hwin : ∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
      |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) :
    |T ^ 2 * fejerInt f (l / T) - π / 2 * T * Real.log T * l|
      ≤ ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2) := by
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hκ1 : (2 * T * Real.log T)⁻¹ ≤ l / T := by
    have e : (2 * T * Real.log T)⁻¹ = (2 * Real.log T)⁻¹ * T⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hl0 hTi
  have hκ2 : l / T ≤ 2 * T⁻¹ * Real.log T ^ 2 := by
    rw [show 2 * T⁻¹ * Real.log T ^ 2 = 2 * Real.log T ^ 2 * T⁻¹ by ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hlΛ.trans hΛℓ) hTi
  have hw := hwin (l / T) hκ1 hκ2
  rw [one_div_div, Real.log_div hT.ne' hl.ne'] at hw
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  have hTl : T ^ 2 * (l / T) = T * l := by
    have h := div_mul_cancel₀ l hT.ne'
    calc T ^ 2 * (l / T) = T * (l / T * T) := by ring
      _ = T * l := by rw [h]
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have key1 : T ^ 2 * fejerInt f (l / T) - π / 2 * (T * l) * (Real.log T - Real.log l)
      ≤ ε * (T * l) * (Real.log T - Real.log l) := by
    have h := mul_le_mul_of_nonneg_left hw2 hT2
    calc T ^ 2 * fejerInt f (l / T) - π / 2 * (T * l) * (Real.log T - Real.log l)
        = T ^ 2 * (fejerInt f (l / T) - π / 2 * (l / T) * (Real.log T - Real.log l)) := by
          rw [← hTl]; ring
      _ ≤ T ^ 2 * (ε * (l / T) * (Real.log T - Real.log l)) := h
      _ = ε * (T * l) * (Real.log T - Real.log l) := by rw [← hTl]; ring
  have key2 : -(ε * (T * l) * (Real.log T - Real.log l))
      ≤ T ^ 2 * fejerInt f (l / T) - π / 2 * (T * l) * (Real.log T - Real.log l) := by
    have h := mul_le_mul_of_nonneg_left hw1 hT2
    calc -(ε * (T * l) * (Real.log T - Real.log l))
        = T ^ 2 * -(ε * (l / T) * (Real.log T - Real.log l)) := by rw [← hTl]; ring
      _ ≤ T ^ 2 * (fejerInt f (l / T) - π / 2 * (l / T) * (Real.log T - Real.log l)) := h
      _ = T ^ 2 * fejerInt f (l / T) - π / 2 * (T * l) * (Real.log T - Real.log l) := by
          rw [← hTl]; ring
  have hA := fa_mul_abs_log_le hl hlΛ
  have hneg : -Real.log l ≤ |Real.log l| := by
    first
    | exact neg_le_abs (Real.log l)
    | exact neg_le_abs_self (Real.log l)
    | (rw [← abs_neg]; exact le_abs_self _)
  have hlg1 : -(l * Real.log l) ≤ 1 + Λ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hneg hl.le
    linarith
  have hlg2 : l * Real.log l ≤ 1 + Λ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self (Real.log l)) hl.le
    linarith
  have hεT : 0 ≤ ε * T := mul_nonneg hε hT.le
  have p1 : ε * T * (l * Real.log T) ≤ ε * T * (Λ * Real.log T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlΛ hℓ) hεT
  have p2 : ε * T * (-(l * Real.log l)) ≤ ε * T * (1 + Λ ^ 2) :=
    mul_le_mul_of_nonneg_left hlg1 hεT
  have hπ2 : (0 : ℝ) ≤ π / 2 := by positivity
  have q1 : π / 2 * (T * (-(l * Real.log l))) ≤ π / 2 * (T * (1 + Λ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlg1 hT.le) hπ2
  have q2 : π / 2 * (T * (l * Real.log l)) ≤ π / 2 * (T * (1 + Λ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlg2 hT.le) hπ2
  have hTΛ : 0 ≤ T * (1 + Λ ^ 2) := by positivity
  have p6 : (ε + π / 2) * (T * (1 + Λ ^ 2)) ≤ 3 * (T * (1 + Λ ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hTΛ
  rw [abs_le]
  constructor <;> linarith

/-! ## The main term L5–L6 -/

/-- The inner integral of L4: `∫_{t>0} f(t) w(λ) K(λ, t/T) dt = T² w(λ) I_f(λ/T)`. -/
theorem mixture_inner_eq {f w : ℝ → ℝ} (T l : ℝ) :
    ∫ t in Ioi (0 : ℝ), f t * (w l * fejerKer l (t / T)) = T ^ 2 * (w l * fejerInt f (l / T)) := by
  have e : (fun t => f t * (w l * fejerKer l (t / T)))
      = fun t => T ^ 2 * w l * (fejerKer (l / T) t * f t) := by
    funext t
    rw [fejerKer_div_scale T l t]
    ring
  unfold fejerInt
  rw [e, integral_const_mul]
  ring

/-- `λ ↦ T² w(λ) I_f(λ/T)` is interval integrable on `[0, Λ]` (Fubini, from L4's majorant). -/
theorem intervalIntegrable_mixture_fejerInt {C₀ Λ T W : ℝ} {f w : ℝ → ℝ}
    (hf : LogSqBounded C₀ f) (hΛ : 0 ≤ Λ) (hw : Measurable w) (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W) :
    IntervalIntegrable (fun l => T ^ 2 * (w l * fejerInt f (l / T))) volume 0 Λ := by
  have hFi := mixture_prod_integrable (T := T) hf hΛ hw hwb
  have hR := hFi.integral_prod_right
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ]
  refine hR.congr (ae_of_all _ (fun l => ?_))
  exact mixture_inner_eq (f := f) (w := w) T l

theorem intervalIntegrable_w_mul_id {Λ W : ℝ} {w : ℝ → ℝ} (hΛ : 0 ≤ Λ) (hw : Measurable w)
    (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W) :
    IntervalIntegrable (fun l => w l * l) volume 0 Λ := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0 ⟨le_rfl, hΛ⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ]
  refine Measure.integrableOn_of_bounded (M := W * Λ) measure_Ioc_lt_top.ne
    (hw.mul measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun l hl => ?_))
  show ‖w l * l‖ ≤ W * Λ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl.1]
  exact mul_le_mul (hwb l ⟨hl.1.le, hl.2⟩) hl.2 hl.1.le hW

theorem fa_abs_add (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  first
  | exact abs_add a b
  | exact abs_add_le a b
  | (rw [abs_le]; constructor <;> linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b])

/-- **L5–L6 with explicit errors.** For a Fejér mixture with main-term coefficient
`c = (π/2)(βΛ + ∫₀^Λ w(λ) λ dλ)`, `0 ≤ ε ≤ 1`, `log T ≥ 1`, `(2 log T)⁻¹ ≤ Λ ≤ 2 log² T` and the
window hypothesis with error `ε`:
`|∫_{t>0} f(t) φ(t/T) dt - c T log T|
  ≤ ε (|β|Λ + WΛ²) T log T + ((|β| + WΛ) · 3 (1 + Λ²) + W (21 C₀ + 1)) T`. -/
theorem mixture_asymp_bound {C₀ Λ β W ε T c : ℝ} {f w : ℝ → ℝ} (hf : LogSqBounded C₀ f)
    (hΛ : 0 < Λ) (hw : Measurable w) (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W)
    (hc : π / 2 * (β * Λ + ∫ l in (0 : ℝ)..Λ, w l * l) = c) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hT : 0 < T) (hℓ : 1 ≤ Real.log T) (hl0Λ : (2 * Real.log T)⁻¹ ≤ Λ)
    (hΛℓ : Λ ≤ 2 * Real.log T ^ 2)
    (hwin : ∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
      |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) :
    |(∫ t in Ioi (0 : ℝ), f t * (β * fejerKer Λ (t / T)
        + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))) - c * (T * Real.log T)|
      ≤ ε * (|β| * Λ + W * Λ ^ 2) * (T * Real.log T)
        + ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) * T := by
  subst hc
  have hC := logSqBounded_C_nonneg hf
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0 ⟨le_rfl, hΛ.le⟩)
  have hℓ0 : 0 ≤ Real.log T := by linarith
  have h2ℓ : 0 < 2 * Real.log T := by linarith
  have hl₀pos : 0 < (2 * Real.log T)⁻¹ := inv_pos.mpr h2ℓ
  rw [mixture_holds C₀ f hf Λ T β W hΛ.le hT w hw hwb]
  have hI1 := intervalIntegrable_mixture_fejerInt (T := T) hf hΛ.le hw hwb
  have hI2 := intervalIntegrable_w_mul_id hΛ.le hw hwb
  have hI2' : IntervalIntegrable (fun l => π / 2 * T * Real.log T * (w l * l)) volume 0 Λ :=
    hI2.const_mul _
  have hg : IntervalIntegrable (fun l => T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)) volume 0 Λ := hI1.sub hI2'
  have hsplitJ : T ^ 2 * (∫ l in (0 : ℝ)..Λ, w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (∫ l in (0 : ℝ)..Λ, w l * l)
      = ∫ l in (0 : ℝ)..Λ, (T ^ 2 * (w l * fejerInt f (l / T))
          - π / 2 * T * Real.log T * (w l * l)) := by
    rw [intervalIntegral.integral_sub hI1 hI2', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hg1 : IntervalIntegrable (fun l => T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)) volume 0 (2 * Real.log T)⁻¹ :=
    hg.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hl₀pos.le hl0Λ))
  have hg2 : IntervalIntegrable (fun l => T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)) volume (2 * Real.log T)⁻¹ Λ :=
    hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hl₀pos.le hl0Λ) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2] at hsplitJ
  -- below the window
  have hbd1 : ‖∫ l in (0 : ℝ)..(2 * Real.log T)⁻¹, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l))‖
      ≤ W * (42 * C₀ * T * Real.log T + T) * |(2 * Real.log T)⁻¹ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro l hl
    rw [Set.uIoc_of_le hl₀pos.le] at hl
    have hl0 : 0 < l := hl.1
    have hlΛ : l ≤ Λ := hl.2.trans hl0Λ
    have hwl : |w l| ≤ W := hwb l ⟨hl0.le, hlΛ⟩
    have hcr := crude_point_bound hf hT hℓ hl0 hl.2
    have hI0 : 0 ≤ fejerInt f (l / T) := fejerInt_nonneg hf _
    have hlℓ : l * (2 * Real.log T) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hl.2 h2ℓ.le
      rwa [inv_mul_cancel₀ h2ℓ.ne'] at h
    have hsm : π / 2 * T * Real.log T * l ≤ T := by
      have h6 : T * (l * (2 * Real.log T)) ≤ T * 1 := mul_le_mul_of_nonneg_left hlℓ hT.le
      have h7 : π / 2 * (T * (l * (2 * Real.log T))) ≤ π / 2 * (T * 1) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h8 : π * T ≤ 4 * T := mul_le_mul_of_nonneg_right Real.pi_le_four hT.le
      linarith
    have hA0 : 0 ≤ 42 * C₀ * T * Real.log T :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hT.le) hℓ0
    have hpos1 : 0 ≤ T ^ 2 * fejerInt f (l / T) := mul_nonneg (sq_nonneg T) hI0
    have hpos2 : 0 ≤ π / 2 * T * Real.log T * l :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hT.le) hℓ0) hl0.le
    have hin : |T ^ 2 * fejerInt f (l / T) - π / 2 * T * Real.log T * l|
        ≤ 42 * C₀ * T * Real.log T + T := by
      rw [abs_le]
      constructor <;> linarith
    calc ‖T ^ 2 * (w l * fejerInt f (l / T)) - π / 2 * T * Real.log T * (w l * l)‖
        = |w l| * |T ^ 2 * fejerInt f (l / T) - π / 2 * T * Real.log T * l| := by
          rw [Real.norm_eq_abs, ← abs_mul]
          congr 1
          ring
      _ ≤ W * (42 * C₀ * T * Real.log T + T) := mul_le_mul hwl hin (abs_nonneg _) hW
  -- inside the window
  have hbd2 : ‖∫ l in (2 * Real.log T)⁻¹..Λ, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l))‖
      ≤ W * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) * |Λ - (2 * Real.log T)⁻¹| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro l hl
    rw [Set.uIoc_of_le hl0Λ] at hl
    have hl0 : 0 < l := hl₀pos.trans hl.1
    have hwl : |w l| ≤ W := hwb l ⟨hl0.le, hl.2⟩
    have hin := window_point_bound hT hε hε1 hℓ0 hl0 hl.1.le hl.2 hΛℓ hwin
    calc ‖T ^ 2 * (w l * fejerInt f (l / T)) - π / 2 * T * Real.log T * (w l * l)‖
        = |w l| * |T ^ 2 * fejerInt f (l / T) - π / 2 * T * Real.log T * l| := by
          rw [Real.norm_eq_abs, ← abs_mul]
          congr 1
          ring
      _ ≤ W * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) :=
          mul_le_mul hwl hin (abs_nonneg _) hW
  -- the atom
  have hat := window_point_bound hT hε hε1 hℓ0 hΛ hl0Λ le_rfl hΛℓ hwin
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hl₀pos] at hbd1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl0Λ)] at hbd2
  have hexpr : β * T ^ 2 * fejerInt f (Λ / T)
      + T ^ 2 * (∫ l in (0 : ℝ)..Λ, w l * fejerInt f (l / T))
      - π / 2 * (β * Λ + ∫ l in (0 : ℝ)..Λ, w l * l) * (T * Real.log T)
      = β * (T ^ 2 * fejerInt f (Λ / T) - π / 2 * T * Real.log T * Λ)
        + (T ^ 2 * (∫ l in (0 : ℝ)..Λ, w l * fejerInt f (l / T))
          - π / 2 * T * Real.log T * (∫ l in (0 : ℝ)..Λ, w l * l)) := by ring
  rw [hexpr, hsplitJ]
  have t1 : |β * (T ^ 2 * fejerInt f (Λ / T) - π / 2 * T * Real.log T * Λ)|
      ≤ |β| * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hat (abs_nonneg β)
  have hX0 : 0 ≤ ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2) := by
    have : 0 ≤ ε * T * Λ * Real.log T :=
      mul_nonneg (mul_nonneg (mul_nonneg hε hT.le) hΛ.le) hℓ0
    have : 0 ≤ 3 * T * (1 + Λ ^ 2) := by positivity
    linarith
  have hl₀ℓ : Real.log T * (2 * Real.log T)⁻¹ = 1 / 2 := by
    have h := mul_inv_cancel₀ h2ℓ.ne'
    calc Real.log T * (2 * Real.log T)⁻¹ = 1 / 2 * ((2 * Real.log T) * (2 * Real.log T)⁻¹) := by
          ring
      _ = 1 / 2 := by rw [h, mul_one]
  have hl₀1 : (2 * Real.log T)⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hℓ (le_of_lt hl₀pos)
    rw [one_mul, hl₀ℓ] at h
    linarith
  have hW1 : W * (42 * C₀ * T * Real.log T + T) * (2 * Real.log T)⁻¹
      ≤ W * (21 * C₀ + 1) * T := by
    have e : W * (42 * C₀ * T * Real.log T + T) * (2 * Real.log T)⁻¹
        = W * (42 * C₀ * T) * (Real.log T * (2 * Real.log T)⁻¹)
          + W * T * (2 * Real.log T)⁻¹ := by ring
    rw [e, hl₀ℓ]
    have h := mul_le_mul_of_nonneg_left hl₀1 (mul_nonneg hW hT.le)
    linarith
  have hW2 : W * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) * (Λ - (2 * Real.log T)⁻¹)
      ≤ W * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) * Λ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hW hX0)
  have habs := fa_abs_add (β * (T ^ 2 * fejerInt f (Λ / T) - π / 2 * T * Real.log T * Λ))
    ((∫ l in (0 : ℝ)..(2 * Real.log T)⁻¹, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)))
    + ∫ l in (2 * Real.log T)⁻¹..Λ, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)))
  have habs2 := fa_abs_add (∫ l in (0 : ℝ)..(2 * Real.log T)⁻¹, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)))
    (∫ l in (2 * Real.log T)⁻¹..Λ, (T ^ 2 * (w l * fejerInt f (l / T))
      - π / 2 * T * Real.log T * (w l * l)))
  have hfin : |β| * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2))
      + W * (ε * T * Λ * Real.log T + 3 * T * (1 + Λ ^ 2)) * Λ + W * (21 * C₀ + 1) * T
      = ε * (|β| * Λ + W * Λ ^ 2) * (T * Real.log T)
        + ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) * T := by ring
  linarith

/-- `(2 log T)⁻¹ ≤ 1/2` when `log T ≥ 1`. -/
theorem inv_two_log_le {T : ℝ} (hℓ : 1 ≤ Real.log T) : (2 * Real.log T)⁻¹ ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h : (2 : ℝ) ≤ 2 * Real.log T := by linarith
  rw [one_div]
  first
  | exact inv_anti₀ h2 h
  | exact inv_le_inv_of_le h2 h
  | exact (inv_le_inv₀ (by linarith) h2).mpr h

/-- **L5–L6** (`MixtureAsympStatement`). -/
theorem mixtureAsymp_holds : MixtureAsympStatement := by
  intro C₀ hC₀ Λ β W hΛ w hw hwb ε₁ hε₁
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0 ⟨le_rfl, hΛ.le⟩)
  have hM0 : 0 ≤ |β| * Λ + W * Λ ^ 2 := by positivity
  have hK0 : 0 ≤ (|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1) := by positivity
  have hM1 : 0 < |β| * Λ + W * Λ ^ 2 + 1 := by linarith
  refine ⟨min 1 (ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1))),
    lt_min one_pos (div_pos hε₁ (by positivity)), ?_⟩
  refine ⟨Real.exp (max (max 1 Λ)
    (max Λ⁻¹ (2 * ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) / ε₁))), ?_⟩
  intro T hT f hf hwin
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hℓ : max (max 1 Λ)
      (max Λ⁻¹ (2 * ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) / ε₁))
      ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at h
  have hℓ1 : 1 ≤ Real.log T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hℓΛ : Λ ≤ Real.log T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  have hℓΛi : Λ⁻¹ ≤ Real.log T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓK : 2 * ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) / ε₁ ≤ Real.log T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  have h2ℓ : 0 < 2 * Real.log T := by linarith
  have hl0Λ : (2 * Real.log T)⁻¹ ≤ Λ := by
    have h1 : Λ * Λ⁻¹ ≤ Λ * Real.log T := mul_le_mul_of_nonneg_left hℓΛi hΛ.le
    rw [mul_inv_cancel₀ hΛ.ne'] at h1
    have h2 : 1 ≤ Λ * (2 * Real.log T) := by linarith
    calc (2 * Real.log T)⁻¹ = (2 * Real.log T)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (2 * Real.log T)⁻¹ * (Λ * (2 * Real.log T)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2ℓ.le)
      _ = Λ := by
          rw [mul_comm Λ, ← mul_assoc, inv_mul_cancel₀ h2ℓ.ne', one_mul]
  have hΛℓ : Λ ≤ 2 * Real.log T ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hℓ1 (by linarith : (0 : ℝ) ≤ Real.log T)
    have h' : Real.log T * Real.log T = Real.log T ^ 2 := by ring
    linarith
  have hε0 : 0 ≤ min 1 (ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1))) :=
    le_min zero_le_one (div_pos hε₁ (by positivity)).le
  have hε1 : min 1 (ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1))) ≤ 1 := min_le_left _ _
  have hb := mixture_asymp_bound (β := β) (c := π / 2 * (β * Λ + ∫ l in (0 : ℝ)..Λ, w l * l))
    hf hΛ hw hwb rfl hε0 hε1 hTpos hℓ1 hl0Λ hΛℓ hwin
  have hεM : min 1 (ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1))) * (|β| * Λ + W * Λ ^ 2) ≤ ε₁ / 2 := by
    have hx : ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1)) * (|β| * Λ + W * Λ ^ 2 + 1) = ε₁ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM1.ne']
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1))))
      hM0
    have h2 : ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1)) * (|β| * Λ + W * Λ ^ 2)
        ≤ ε₁ / (2 * (|β| * Λ + W * Λ ^ 2 + 1)) * (|β| * Λ + W * Λ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos hε₁ (by positivity)).le
    linarith
  have hX : 0 ≤ T * Real.log T := mul_nonneg hTpos.le (by linarith)
  have hεMT := mul_le_mul_of_nonneg_right hεM hX
  have hKT : ((|β| + W * Λ) * 3 * (1 + Λ ^ 2) + W * (21 * C₀ + 1)) * T
      ≤ ε₁ / 2 * (T * Real.log T) := by
    rw [div_le_iff₀ hε₁] at hℓK
    have h := mul_le_mul_of_nonneg_left hℓK hTpos.le
    linarith
  linarith

/-! ## The assembly L7: G3 -/

/-- The two families of mixtures used by the sandwich: for `N, a > 0` the main term of
`∫ f φ_{N,a}(t/T)` is `a T log T`, with errors of the shape of `mixture_asymp_bound`. -/
theorem convCut_asymp {C₀ N a : ℝ} (hC₀ : 0 ≤ C₀) (hN : 0 < N) (ha : 0 < a) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ ε T : ℝ, 0 ≤ ε → ε ≤ 1 → 0 < T → 1 ≤ Real.log T →
      (2 * Real.log T)⁻¹ ≤ N → N ≤ 2 * Real.log T ^ 2 → ∀ f : ℝ → ℝ, LogSqBounded C₀ f →
      (∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
        |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) →
      |(∫ t in Ioi (0 : ℝ), f t * convCut N a (t / T)) - a * (T * Real.log T)|
        ≤ ε * M * (T * Real.log T) + K * T := by
  refine ⟨|Real.sin (2 * (N * a)) / (π * N ^ 2)| * N
      + 4 / (π * N) * ((a + a ^ 2 * N) * (2 * a)) * N ^ 2,
    (|Real.sin (2 * (N * a)) / (π * N ^ 2)| + 4 / (π * N) * ((a + a ^ 2 * N) * (2 * a)) * N)
      * 3 * (1 + N ^ 2) + 4 / (π * N) * ((a + a ^ 2 * N) * (2 * a)) * (21 * C₀ + 1),
    by positivity, by positivity, ?_⟩
  intro ε T hε hε1 hT hℓ hl0Λ hNℓ f hf hwin
  rw [convCut_integral_eq hN ha hT]
  have hb := mixture_asymp_bound (β := Real.sin (2 * (N * a)) / (π * N ^ 2))
    (c := a) hf hN (measurable_convDensity N ha.le) (fun l hl => abs_convDensity_le hN ha.le hl)
    (convCut_coef_of_mass convCutMass_holds hN ha) hε hε1 hT hℓ hl0Λ hNℓ hwin
  linarith

/-- The third mixture, `∫₀² K(λ, ·) dλ` (`β = 0`, `Λ = 2`, `w ≡ 1`), has main term `π T log T`. -/
theorem fejerG_asymp {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ ε T : ℝ, 0 ≤ ε → ε ≤ 1 → 0 < T → 1 ≤ Real.log T →
      ∀ f : ℝ → ℝ, LogSqBounded C₀ f →
      (∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
        |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) →
      |(∫ t in Ioi (0 : ℝ), f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T)) - π * (T * Real.log T)|
        ≤ ε * M * (T * Real.log T) + K * T := by
  refine ⟨|(0 : ℝ)| * 2 + 1 * 2 ^ 2, (|(0 : ℝ)| + 1 * 2) * 3 * (1 + 2 ^ 2) + 1 * (21 * C₀ + 1),
    by positivity, by positivity, ?_⟩
  intro ε T hε hε1 hT hℓ f hf hwin
  have hl0Λ : (2 * Real.log T)⁻¹ ≤ 2 := by linarith [inv_two_log_le hℓ]
  have hΛℓ : (2 : ℝ) ≤ 2 * Real.log T ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ Real.log T)
    have h' : Real.log T * Real.log T = Real.log T ^ 2 := by ring
    linarith
  have hint : ∫ l in (0 : ℝ)..2, (1 : ℝ) * l = 2 := by
    first
    | (simp only [one_mul, integral_id]; norm_num)
    | norm_num [integral_id]
    | simp
  have hc : π / 2 * ((0 : ℝ) * 2 + ∫ l in (0 : ℝ)..2, (1 : ℝ) * l) = π := by
    rw [hint]; ring
  have hb : |(∫ t in Ioi (0 : ℝ), f t * ((0 : ℝ) * fejerKer 2 (t / T)
        + ∫ l in (0 : ℝ)..2, (1 : ℝ) * fejerKer l (t / T))) - π * (T * Real.log T)|
      ≤ ε * (|(0 : ℝ)| * 2 + 1 * 2 ^ 2) * (T * Real.log T)
        + ((|(0 : ℝ)| + 1 * 2) * 3 * (1 + 2 ^ 2) + 1 * (21 * C₀ + 1)) * T :=
    mixture_asymp_bound (w := fun _ => (1 : ℝ)) hf (by norm_num) measurable_const
      (fun l _ => by simp) hc hε hε1 hT hℓ hl0Λ hΛℓ hwin
  have hfun : (∫ t in Ioi (0 : ℝ), f t * ((0 : ℝ) * fejerKer 2 (t / T)
        + ∫ l in (0 : ℝ)..2, (1 : ℝ) * fejerKer l (t / T)))
      = ∫ t in Ioi (0 : ℝ), f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T) := by
    simp
  rw [hfun] at hb
  exact hb

/-- `∫₀ᵀ f = ∫_{t>0} 1_{(0,T]}(t) f(t) dt` for `T ≥ 0`. -/
theorem integral_eq_indicator {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, f t = ∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t := by
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Ioc_subset_Ioi_self]

theorem logSq_integrableOn_Ioc {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (T : ℝ) :
    IntegrableOn f (Ioc 0 T) := by
  have hC := logSqBounded_C_nonneg hf
  obtain ⟨hfm, hfb⟩ := hf
  refine Measure.integrableOn_of_bounded (M := C₀ * Real.log (|T| + 2) ^ 2)
    measure_Ioc_lt_top.ne hfm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => ?_))
  obtain ⟨h0, h1⟩ := hfb t ht.1.le
  show ‖f t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [ht.1])
  have hl : Real.log (t + 2) ≤ Real.log (|T| + 2) :=
    Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2, le_abs_self T])
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2) hC)

theorem indicator_Ioc_of_gt {f : ℝ → ℝ} {T t : ℝ} (h : T < t) : (Ioc 0 T).indicator f t = 0 := by
  have hn : t ∉ Ioc (0 : ℝ) T := fun hm => absurd hm.2 (not_le.mpr h)
  first
  | exact Set.indicator_of_notMem hn f
  | exact Set.indicator_of_not_mem hn f
  | (classical; rw [Set.indicator_apply, if_neg hn])

/-- The upper sandwich (L1): `(1 - 2/(πNδ)) 1_{(0,T]}(t) ≤ f(t) φ_{N,1+δ}(t/T)` for `t > 0`. -/
theorem upper_pointwise {C₀ N δ T t : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (hN : 0 < N)
    (hδ : 0 < δ) (hT : 0 < T) (ht : 0 < t) :
    (1 - 2 / (π * N * δ)) * (Ioc 0 T).indicator f t ≤ f t * convCut N (1 + δ) (t / T) := by
  have hf0 : 0 ≤ f t := (hf.2 t ht.le).1
  by_cases htT : t ≤ T
  · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) T from ⟨ht, htT⟩)]
    have hu1 : t / T ≤ 1 := by
      rw [div_le_iff₀ hT, one_mul]
      exact htT
    have hL1 := convCut_majorant hN hδ (div_pos ht hT) hu1
    rw [mul_comm (f t)]
    exact mul_le_mul_of_nonneg_right hL1 hf0
  · rw [indicator_Ioc_of_gt (not_le.mp htT), mul_zero]
    exact mul_nonneg hf0 (convCut_nonneg hN (by linarith) _)

/-- The lower sandwich (L2 and `φ ≤ 1`): for `t > 0` and `0 < δ < 1`,
`f(t) φ_{N,1-δ}(t/T) - c f(t) ∫₀² K(λ, t/T) dλ ≤ 1_{(0,T]}(t) f(t)` with `c = 8/(3πNδ²)`. -/
theorem lower_pointwise {C₀ N δ T t : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (hN : 0 < N)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) (ht : 0 < t) :
    f t * convCut N (1 - δ) (t / T)
      - 8 / (3 * π * N * δ ^ 2) * (f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T))
      ≤ (Ioc 0 T).indicator f t := by
  have hf0 : 0 ≤ f t := (hf.2 t ht.le).1
  have hc : 0 ≤ 8 / (3 * π * N * δ ^ 2) := by positivity
  have hg : 0 ≤ ∫ l in (0 : ℝ)..2, fejerKer l (t / T) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun l _ => fejerKer_nonneg l _)
  have hcg : 0 ≤ 8 / (3 * π * N * δ ^ 2) * (f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T)) :=
    mul_nonneg hc (mul_nonneg hf0 hg)
  by_cases htT : t ≤ T
  · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) T from ⟨ht, htT⟩)]
    have h1 := convCutLeOne_holds N (1 - δ) (t / T) hN (by linarith)
    have h2 : f t * convCut N (1 - δ) (t / T) ≤ f t * 1 := mul_le_mul_of_nonneg_left h1 hf0
    linarith
  · have hu : 1 < t / T := by
      rw [lt_div_iff₀ hT, one_mul]
      linarith
    have h2 := minorant_holds N δ hN hδ0 hδ1 (t / T) hu
    have h3 := mul_le_mul_of_nonneg_left h2 hf0
    rw [indicator_Ioc_of_gt (not_le.mp htT)]
    linarith

/-- **G3** (`FejerTauberStatement`), the leading-order Tauberian step (Goldston–Montgomery 1987,
Lemma 4; Chan, arXiv math/0206292, Lemma 3.5). -/
theorem fejerTauber_holds : FejerTauberStatement := by
  intro C₀ hC₀ ε' hε'
  obtain ⟨δ, hδ0, hδ8, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 8 * δ ≤ ε' :=
    ⟨min ε' 1 / 8, by positivity, by linarith [min_le_right ε' 1],
      by linarith [min_le_left ε' 1]⟩
  have hδ1 : δ < 1 := by linarith
  obtain ⟨N, hN0, hNδ⟩ : ∃ N : ℝ, 0 < N ∧ N * δ ^ 3 = 8 / 3 :=
    ⟨8 / 3 / δ ^ 3, by positivity, div_mul_cancel₀ _ (pow_ne_zero 3 hδ0.ne')⟩
  obtain ⟨M₁, K₁, hM₁, hK₁, h₁⟩ := convCut_asymp hC₀ hN0 (by linarith : (0 : ℝ) < 1 + δ)
  obtain ⟨M₂, K₂, hM₂, hK₂, h₂⟩ := convCut_asymp hC₀ hN0 (by linarith : (0 : ℝ) < 1 - δ)
  obtain ⟨M₃, K₃, hM₃, hK₃, h₃⟩ := fejerG_asymp hC₀
  have hS : 0 ≤ M₁ + M₂ + M₃ := by linarith
  obtain ⟨ε, hεpos, hε1, hεM⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (M₁ + M₂ + M₃) ≤ δ / 2 := by
    have hS1 : 0 < M₁ + M₂ + M₃ + 1 := by linarith
    have hx0 : 0 < δ / (2 * (M₁ + M₂ + M₃ + 1)) := by positivity
    refine ⟨min 1 (δ / (2 * (M₁ + M₂ + M₃ + 1))), lt_min one_pos hx0, min_le_left _ _, ?_⟩
    have hx : δ / (2 * (M₁ + M₂ + M₃ + 1)) * (M₁ + M₂ + M₃ + 1) = δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hS1.ne']
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (2 * (M₁ + M₂ + M₃ + 1)))) hS
    have h2 : δ / (2 * (M₁ + M₂ + M₃ + 1)) * (M₁ + M₂ + M₃)
        ≤ δ / (2 * (M₁ + M₂ + M₃ + 1)) * (M₁ + M₂ + M₃ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    linarith
  refine ⟨ε, hεpos, Real.exp (max (max 1 N) (2 * (K₁ + K₂ + K₃) / δ)), ?_⟩
  intro T hT f hf hwin
  -- sizes
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hℓ : max (max 1 N) (2 * (K₁ + K₂ + K₃) / δ) ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at h
  have hℓ1 : 1 ≤ Real.log T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hℓN : N ≤ Real.log T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  have hℓK : 2 * (K₁ + K₂ + K₃) / δ ≤ Real.log T := le_trans (le_max_right _ _) hℓ
  have hKℓ : K₁ + K₂ + K₃ ≤ δ / 2 * Real.log T := by
    rw [div_le_iff₀ hδ0] at hℓK
    linarith
  have hδ3 : δ ^ 3 ≤ 1 := by
    have h := pow_le_pow_left₀ hδ0.le (by linarith : δ ≤ 1) 3
    rwa [one_pow] at h
  have hN83 : 8 / 3 ≤ N := by
    have h := mul_le_mul_of_nonneg_left hδ3 hN0.le
    linarith
  have hl0N : (2 * Real.log T)⁻¹ ≤ N := by linarith [inv_two_log_le hℓ1]
  have hNℓ : N ≤ 2 * Real.log T ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hℓ1 (by linarith : (0 : ℝ) ≤ Real.log T)
    have h' : Real.log T * Real.log T = Real.log T ^ 2 := by ring
    linarith
  have hε0 : 0 ≤ ε := hεpos.le
  have hX : 0 ≤ T * Real.log T := mul_nonneg hTpos.le (by linarith)
  have hA₁ := h₁ ε T hε0 hε1 hTpos hℓ1 hl0N hNℓ f hf hwin
  have hA₂ := h₂ ε T hε0 hε1 hTpos hℓ1 hl0N hNℓ f hf hwin
  have hA₃ := h₃ ε T hε0 hε1 hTpos hℓ1 f hf hwin
  -- the errors are at most δ T log T
  have hE : ∀ M K : ℝ, 0 ≤ M → 0 ≤ K → M ≤ M₁ + M₂ + M₃ → K ≤ K₁ + K₂ + K₃ →
      ε * M * (T * Real.log T) + K * T ≤ δ * (T * Real.log T) := by
    intro M K hM hK hMS hKS
    have e1 : ε * M ≤ δ / 2 := le_trans (mul_le_mul_of_nonneg_left hMS hε0) hεM
    have e2 := mul_le_mul_of_nonneg_right e1 hX
    have e3 : K ≤ δ / 2 * Real.log T := le_trans hKS hKℓ
    have e4 := mul_le_mul_of_nonneg_right e3 hTpos.le
    linarith
  have hE₁ := hE M₁ K₁ hM₁ hK₁ (by linarith) (by linarith)
  have hE₂ := hE M₂ K₂ hM₂ hK₂ (by linarith) (by linarith)
  have hE₃ := hE M₃ K₃ hM₃ hK₃ (by linarith) (by linarith)
  have hA₁up := (abs_le.mp hA₁).2
  have hA₂lo := (abs_le.mp hA₂).1
  have hA₃up := (abs_le.mp hA₃).2
  -- the sandwich
  have hind : Integrable ((Ioc 0 T).indicator f) :=
    (logSq_integrableOn_Ioc hf T).integrable_indicator measurableSet_Ioc
  have hgint : Integrable (fun t => f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h := mixture_integrable (T := T) (β := 0) (W := 1) (w := fun _ => (1 : ℝ)) hf
      (by norm_num : (0 : ℝ) ≤ 2) measurable_const (fun l _ => by simp)
    refine h.congr (ae_of_all _ (fun t => ?_))
    simp
  have hφ₁ := convCut_integrable hf hN0 (by linarith : (0 : ℝ) < 1 + δ) hTpos
  have hφ₂ := convCut_integrable hf hN0 (by linarith : (0 : ℝ) < 1 - δ) hTpos
  have hU : ∫ t in Ioi (0 : ℝ), (1 - 2 / (π * N * δ)) * (Ioc 0 T).indicator f t
      ≤ ∫ t in Ioi (0 : ℝ), f t * convCut N (1 + δ) (t / T) :=
    setIntegral_mono_on ((hind.restrict (s := Ioi (0 : ℝ))).const_mul _) hφ₁ measurableSet_Ioi
      (fun t ht => upper_pointwise hf hN0 hδ0 hTpos ht)
  rw [integral_const_mul] at hU
  have hL : ∫ t in Ioi (0 : ℝ), (f t * convCut N (1 - δ) (t / T)
        - 8 / (3 * π * N * δ ^ 2) * (f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T)))
      ≤ ∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t :=
    setIntegral_mono_on (hφ₂.sub (hgint.const_mul _)) hind.integrableOn measurableSet_Ioi
      (fun t ht => lower_pointwise hf hN0 hδ0 hδ1 hTpos ht)
  rw [integral_sub hφ₂ (hgint.const_mul _), integral_const_mul] at hL
  have hJ0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t :=
    setIntegral_nonneg measurableSet_Ioi
      (fun t _ => Set.indicator_nonneg (fun s hs => (hf.2 s hs.1.le).1) t)
  -- the constants
  have hτ : 2 / (π * N * δ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have hNδ2 : 64 / 3 ≤ N * δ ^ 2 := by
      have h := mul_nonneg (mul_nonneg hN0.le (sq_nonneg δ)) (by linarith : (0 : ℝ) ≤ 1 - 8 * δ)
      have e : N * δ ^ 2 * (1 - 8 * δ) = N * δ ^ 2 - 8 * (N * δ ^ 3) := by ring
      linarith
    have hπ3 : 3 * (N * δ ^ 2) ≤ π * (N * δ ^ 2) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
    have e2 : δ * (π * N * δ) = π * (N * δ ^ 2) := by ring
    linarith
  have hcπ : 8 / (3 * π * N * δ ^ 2) * π = δ := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (-3 * π) * hNδ
  have hc0 : 0 ≤ 8 / (3 * π * N * δ ^ 2) := by positivity
  have hc1 : 8 / (3 * π * N * δ ^ 2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hc0
    linarith
  -- the final inequalities
  rw [integral_eq_indicator hTpos.le]
  have p1 := mul_le_mul_of_nonneg_left hτ hJ0
  have hq : (1 + 2 * δ) * (T * Real.log T) ≤ (1 + 5 * δ) * (T * Real.log T) * (1 - δ) := by
    have h := mul_nonneg (mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 2 - 5 * δ)) hX
    have e : (1 + 5 * δ) * (T * Real.log T) * (1 - δ) - (1 + 2 * δ) * (T * Real.log T)
        = δ * (2 - 5 * δ) * (T * Real.log T) := by ring
    linarith
  have hJ1 : (∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t) * (1 - δ)
      ≤ (1 + 5 * δ) * (T * Real.log T) * (1 - δ) := by
    have e : (∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t) * (1 - δ)
        = (1 - 2 / (π * N * δ)) * (∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t)
          + ((∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t) * (2 / (π * N * δ))
            - (∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t) * δ) := by ring
    linarith
  have hJup : (∫ t in Ioi (0 : ℝ), (Ioc 0 T).indicator f t) ≤ (1 + 5 * δ) * (T * Real.log T) := by
    first
    | exact le_of_mul_le_mul_right hJ1 (by linarith)
    | exact (mul_le_mul_right (by linarith : (0 : ℝ) < 1 - δ)).mp hJ1
    | exact (mul_le_mul_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - δ)).mp hJ1
  have hA₃' : (∫ t in Ioi (0 : ℝ), f t * ∫ l in (0 : ℝ)..2, fejerKer l (t / T))
      ≤ (π + δ) * (T * Real.log T) := by linarith
  have p2 := mul_le_mul_of_nonneg_left hA₃' hc0
  have e2 : 8 / (3 * π * N * δ ^ 2) * ((π + δ) * (T * Real.log T))
      = 8 / (3 * π * N * δ ^ 2) * π * (T * Real.log T)
        + 8 / (3 * π * N * δ ^ 2) * δ * (T * Real.log T) := by ring
  have p3 : 8 / (3 * π * N * δ ^ 2) * π * (T * Real.log T) = δ * (T * Real.log T) := by
    rw [hcπ]
  have p4 : 8 / (3 * π * N * δ ^ 2) * δ * (T * Real.log T) ≤ δ * (T * Real.log T) := by
    have h : 8 / (3 * π * N * δ ^ 2) * δ ≤ δ := mul_le_of_le_one_left hδ0.le hc1
    exact mul_le_mul_of_nonneg_right h hX
  have p5 : 0 ≤ (ε' - 5 * δ) * (T * Real.log T) :=
    mul_nonneg (by linarith) hX
  have hδX : 0 ≤ δ * (T * Real.log T) := mul_nonneg hδ0.le hX
  have e3 : ε' * T * Real.log T = ε' * (T * Real.log T) := by ring
  rw [abs_le]
  constructor <;> linarith

end MPCClean

#print axioms MPCClean.continuous_massPrim
#print axioms MPCClean.hasDerivAt_massPrim2
#print axioms MPCClean.massPrim_neg
#print axioms MPCClean.integral_massPrim_sym
#print axioms MPCClean.convCut_eq_massPrim
#print axioms MPCClean.hasDerivAt_massG
#print axioms MPCClean.massG_zero
#print axioms MPCClean.massG_eq_integral
#print axioms MPCClean.massPrim_ge
#print axioms MPCClean.massG_le
#print axioms MPCClean.massG_ge
#print axioms MPCClean.tendsto_massG
#print axioms MPCClean.convCutMass_holds
#print axioms MPCClean.fa_mul_abs_log_le
#print axioms MPCClean.fa_mul_neg_log_le_one
#print axioms MPCClean.fa_mul_neg_log_sq_le_four
#print axioms MPCClean.crude_poly_le
#print axioms MPCClean.crude_point_bound
#print axioms MPCClean.window_point_bound
#print axioms MPCClean.mixture_inner_eq
#print axioms MPCClean.intervalIntegrable_mixture_fejerInt
#print axioms MPCClean.intervalIntegrable_w_mul_id
#print axioms MPCClean.mixture_asymp_bound
#print axioms MPCClean.inv_two_log_le
#print axioms MPCClean.mixtureAsymp_holds
#print axioms MPCClean.convCut_asymp
#print axioms MPCClean.fejerG_asymp
#print axioms MPCClean.integral_eq_indicator
#print axioms MPCClean.logSq_integrableOn_Ioc
#print axioms MPCClean.indicator_Ioc_of_gt
#print axioms MPCClean.upper_pointwise
#print axioms MPCClean.lower_pointwise
#print axioms MPCClean.fejerTauber_holds
