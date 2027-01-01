import Mathlib
import MPCClean.SVWindow
import MPCClean.G2Asymp
import MPCClean.GMConverseSplit

/-!
# Angle 16 step 7 (run 70): `GMThm7DirectStatement` split into T1–T4

`GMThm7DirectStatement` (`GMDirect.lean`) is Goldston's notes (arXiv math/0412313), Theorem 7
part 1 (Goldston–Montgomery 1987): under RH, for `0 < B₁ ≤ B₂ ≤ 1`, `Thm7Hyp B₁ B₂` (pair
correlation `F(X, T) ~ (T/2π) log T` for `X^(B₁) (log X)^(-3) ≤ T ≤ X^(B₂) (log X)^3`) gives
`RelVarAsympOn B₁ B₂` (`I(X, δ) ~ ½ δX² log(1/δ)` for `X^(-B₂) ≤ δ ≤ X^(-B₁)`). With
`MontgomerySmallAlphaStatement` it is one of the two stated inputs of the converse of the backbone
(`gmDirect_of_known`, `SVWindow.lean`). Run 70 splits it along the forward G2 chain read backwards:

* **T1, the Abelian step** (`GMAbelianStatement`, STATED here; PROVED in run 74 as
  `gmAbelian_holds`, `GMAbelian.lean`): `Thm7Hyp B₁ B₂` gives the
  Fejér-integral asymptotic `FejerAsympOn B₁ B₂`:
  `I_{f_X}(κ) = (π/2) κ log(1/κ) (1 + o(1))` uniformly for `X^(-B₂) (log X)⁻¹ ≤ κ ≤ X^(-B₁)`,
  with `f_X = 4|Z(X, ·)|²` for the full zero sum `Z` (`IsZeroSum`). Route as formalized in run 74:
  G1 (`truncation_holds`) turns `Thm7Hyp` into `∫₀ᵗ f_X = t log t (1 + o(1))` on the `T`-range;
  the kernel `(sin κt/t)²` is cut at `A = (log X)^(-2)/κ` and `B = N/κ` with `N` fixed; the head
  uses `(sin κt/t)² ≤ κ²` with `G(A) ≤ 2A log A`, the middle an integration by parts on `[A, B]`,
  and the tail the positive majorant `t⁻²`, with the crude bound from `zeroSumBound_holds` only
  beyond `Q = X^(B₂) (log X)^3`.
* **T2–T3, G2a–G2d read backwards** (`GMFejerToVarStatement`, STATED here; PROVED in run 73 as
  `gmFejerToVar_holds`, `GMFejerToVar.lean`):
  `FejerAsympOn B₁ B₂` gives `WVarAsympOn B₁ B₂`, the asymptotic
  `wVar(X, δ) = X δ log(1/δ) (1 + o(1))` uniformly for `3 X^(-B₂) (log X)⁻¹ ≤ δ ≤ (3/2) X^(-B₁)`.
  G2a (`g2a_of_explicitFormula` with `explicitFormulaLemma_holds`, and G2b) and G2c
  (`abs_sqrt_integral_sq_sub_le`, `weightRemoval_of_vonKoch` with `vonKoch_holds`) are square-root
  triangle inequalities, so they read backwards with
  no a priori bound; G2d (`g2d_wVar`) is an identity, and `delta_log_sub_le` converts
  `2κ log(1/κ)` into `δ log(1/δ)` with `δ = e^(2κ) - 1`.
* **T4, unweighting** (`relVarAsympOn_of_wVar`, PROVED here, no hypothesis about `ζ`):
  `WVarAsympOn B₁ B₂ → RelVarAsympOn B₁ B₂` for `0 < B₁ ≤ B₂ ≤ 1`. With
  `G(X) = ∫_{Y>X} I(Y, δ) Y⁻⁵ dY`, so `wVar = 4X³ G`, and `I(·, δ)` nondecreasing
  (`relVar_mono`), the blocks `[X, X/r]` and `[rX, X]`, `r = 1 - d`, give
  `I(A, δ) (A⁻⁴ - B⁻⁴)/4 ≤ G(A) - G(B) ≤ I(B, δ) (A⁻⁴ - B⁻⁴)/4` (`t4_block`). With the
  asymptotic for `G` at the three points `rX, X, X/r` (error `d²`) and `d = min(ε, 1)/8`, the two
  brackets are `1/2 ± ε` (`t4_alg_upper`, `t4_alg_lower`). No Saffari–Vaughan differencing is
  needed: `δ` is fixed and only `X` moves.

`gmThm7Direct_of_steps` (PROVED): T1 and T2–T3 give `GMThm7DirectStatement`. So the converse of
the backbone, under RH `FNearOne 1 (1 + η) → AvgPairHyp η'` for `η' < η`, rests on
`GMAbelianStatement`, `GMFejerToVarStatement` and `MontgomerySmallAlphaStatement`
(`avgPairHyp_of_fNearOne_steps`). Since run 73 `GMFejerToVarStatement` is a theorem
(`gmFejerToVar_holds`), so it rests on `GMAbelianStatement` and `MontgomerySmallAlphaStatement`
(`avgPairHyp_of_fNearOne_abelian`, `GMFejerToVar.lean`).

Run 70's review: T1–T3 check on paper (up to harmless slips in the route's error bounds), and T4
is proved here; the two stated Props are plausibly true as written (T1 quantifies only genuine
zero sums `Z`; with an arbitrary `Z`, e.g. `Z = 0`, it would be false). All of it is the classical
Goldston–Montgomery (1987) argument, sketched in Goldston's notes around eq. (9.9),
`L(x, T) = 4x³ ∫_x^∞ I(y, δ) y⁻⁵ dy + O(…)`, with kernel `(sin(κt/2)/(κt/2))²` and `e^κ = 1 + δ`;
here `κ` is half of Goldston's, so `δ = e^(2κ) - 1`. The notes call this direction the one that
uses an Abelian theorem. T1 and T4 are standard lemmas not stated in this form in the sources.
`MontgomerySmallAlphaStatement` (uniform up to `α = 1`) is the Goldston–Montgomery form, which
rests on a sieve bound for prime twins (Goldston's notes, after Theorem 1, eq. (4.11)); it stays a
stated input. Nothing
here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter
open scoped Real

namespace MPCClean

/-! ## The intermediate statements -/

/-- T1's conclusion: for zero data `Γ`, the Fejér integral of `f_X = 4|Z(X, ·)|²` satisfies
`|I_{f_X}(κ) - (π/2) κ log(1/κ)| ≤ ε κ log(1/κ)` for all large `X`, every full zero sum `Z` at `X`
and `X^(-B₂) (log X)⁻¹ ≤ κ ≤ X^(-B₁)`. -/
def FejerAsympOn (B₁ B₂ : ℝ) : Prop :=
  ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z →
      ∀ κ : ℝ, X ^ (-B₂) * (Real.log X)⁻¹ ≤ κ → κ ≤ X ^ (-B₁) →
        |fejerInt (montF Z) κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)

/-- T2–T3's conclusion: `wVar(X, δ) = X δ log(1/δ) + o(X δ log(1/δ))` uniformly for
`3 X^(-B₂) (log X)⁻¹ ≤ δ ≤ (3/2) X^(-B₁)`. -/
def WVarAsympOn (B₁ B₂ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ δ : ℝ,
    3 * X ^ (-B₂) * (Real.log X)⁻¹ ≤ δ → δ ≤ 3 / 2 * X ^ (-B₁) →
      |wVar X δ - X * δ * Real.log (1 / δ)| ≤ ε * X * δ * Real.log (1 / δ)

/-- STATEMENT, T1 (the Abelian step), not proved in this file: under RH, for `0 < B₁ ≤ B₂ ≤ 1`,
`Thm7Hyp B₁ B₂` gives `FejerAsympOn B₁ B₂`. Its inputs are theorems in this repository
(`truncation_holds`, `zeroSumBound_holds`). Proved in run 74: `gmAbelian_holds` (`GMAbelian.lean`);
the Abelian lemma is in substance Goldston–Montgomery 1987, Lemma 2 (Chan, math/0206292,
Lemma 3.2). -/
def GMAbelianStatement : Prop :=
  ∀ B₁ B₂ : ℝ, 0 < B₁ → B₁ ≤ B₂ → B₂ ≤ 1 → RiemannHypothesis → Thm7Hyp B₁ B₂ →
    FejerAsympOn B₁ B₂

/-- STATEMENT, T2–T3 (G2a–G2d read backwards): under RH, for `0 < B₁ ≤ B₂ ≤ 1`,
`FejerAsympOn B₁ B₂` gives `WVarAsympOn B₁ B₂`. Its inputs are theorems in this repository
(`g2a_of_explicitFormula` with `explicitFormulaLemma_holds`, `g2b_holds`,
`weightRemoval_of_vonKoch` with `vonKoch_holds`, `g2d_wVar`, `delta_log_sub_le`,
`zeroSumConverges_holds` for the existence of `Z`). Proved in run 73: `gmFejerToVar_holds`
(`GMFejerToVar.lean`). -/
def GMFejerToVarStatement : Prop :=
  ∀ B₁ B₂ : ℝ, 0 < B₁ → B₁ ≤ B₂ → B₂ ≤ 1 → RiemannHypothesis → FejerAsympOn B₁ B₂ →
    WVarAsympOn B₁ B₂

/-! ## T4: elementary facts -/

/-- `I(·, δ)` is nondecreasing on `[1, ∞)` for `δ ≥ 0`: its integrand is a square. -/
theorem relVar_mono {Y' Y δ : ℝ} (h1 : 1 ≤ Y') (hYY : Y' ≤ Y) (hδ : 0 ≤ δ) :
    relVar Y' δ ≤ relVar Y δ := by
  have h := relVar_sub_eq h1 hYY hδ
  have h2 : 0 ≤ ∫ y in Y'..Y, relSq δ y :=
    intervalIntegral.integral_nonneg hYY (fun y _ => relSq_nonneg δ y)
  linarith

/-- `∫_{(X,T]} Y⁻⁵ dY = X⁻⁴/4 - T⁻⁴/4` for `0 < X ≤ T`. -/
theorem integral_Ioc_inv_pow_five {X T : ℝ} (hX : 0 < X) (hXT : X ≤ T) :
    ∫ Y in Ioc X T, Y⁻¹ ^ 5 = X⁻¹ ^ 4 / 4 - T⁻¹ ^ 4 / 4 := by
  have hT : 0 < T := hX.trans_le hXT
  have hsplit : ∫ Y in Ioi X, Y⁻¹ ^ 5
      = (∫ Y in Ioc X T, Y⁻¹ ^ 5) + ∫ Y in Ioi T, Y⁻¹ ^ 5 := by
    rw [← Ioc_union_Ioi_eq_Ioi hXT]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi ((integrableOn_inv_pow_five hX).mono_set Ioc_subset_Ioi_self)
      (integrableOn_inv_pow_five hT)
  rw [integral_Ioi_inv_pow_five hX, integral_Ioi_inv_pow_five hT] at hsplit
  linarith

/-- **The block inequality**: for `1 ≤ A ≤ B` and `δ ≥ 0`, with `G(X) = ∫_{Y>X} I(Y, δ) Y⁻⁵ dY`,
`I(A) (A⁻⁴ - B⁻⁴)/4 ≤ G(A) - G(B) ≤ I(B) (A⁻⁴ - B⁻⁴)/4`. -/
theorem t4_block {A B δ : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (hδ : 0 ≤ δ) :
    relVar A δ * (A⁻¹ ^ 4 / 4 - B⁻¹ ^ 4 / 4)
        ≤ (∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5) - ∫ Y in Ioi B, relVar Y δ * Y⁻¹ ^ 5 ∧
      (∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5) - (∫ Y in Ioi B, relVar Y δ * Y⁻¹ ^ 5)
        ≤ relVar B δ * (A⁻¹ ^ 4 / 4 - B⁻¹ ^ 4 / 4) := by
  have hA0 : 0 < A := by linarith
  have hB1 : 1 ≤ B := le_trans hA hAB
  have hintA := integrableOn_relVar_mul_inv_pow_five_of_nonneg hA hδ
  have hintB := integrableOn_relVar_mul_inv_pow_five_of_nonneg hB1 hδ
  have hsplit : ∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5
      = (∫ Y in Ioc A B, relVar Y δ * Y⁻¹ ^ 5) + ∫ Y in Ioi B, relVar Y δ * Y⁻¹ ^ 5 := by
    rw [← Ioc_union_Ioi_eq_Ioi hAB]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi (hintA.mono_set Ioc_subset_Ioi_self) hintB
  have hint5 : IntegrableOn (fun Y : ℝ => Y⁻¹ ^ 5) (Ioc A B) :=
    (integrableOn_inv_pow_five hA0).mono_set Ioc_subset_Ioi_self
  have hIoc := integral_Ioc_inv_pow_five hA0 hAB
  have hmid : IntegrableOn (fun Y => relVar Y δ * Y⁻¹ ^ 5) (Ioc A B) :=
    hintA.mono_set Ioc_subset_Ioi_self
  have hlo : ∫ Y in Ioc A B, relVar A δ * Y⁻¹ ^ 5 ≤ ∫ Y in Ioc A B, relVar Y δ * Y⁻¹ ^ 5 := by
    refine setIntegral_mono_on (Integrable.const_mul hint5 (relVar A δ)) hmid measurableSet_Ioc ?_
    intro Y hY
    have hY0 : 0 < Y := lt_trans hA0 hY.1
    exact mul_le_mul_of_nonneg_right (relVar_mono hA hY.1.le hδ)
      (pow_nonneg (inv_nonneg.mpr hY0.le) 5)
  have hhi : ∫ Y in Ioc A B, relVar Y δ * Y⁻¹ ^ 5 ≤ ∫ Y in Ioc A B, relVar B δ * Y⁻¹ ^ 5 := by
    refine setIntegral_mono_on hmid (Integrable.const_mul hint5 (relVar B δ)) measurableSet_Ioc ?_
    intro Y hY
    have hY0 : 0 < Y := lt_trans hA0 hY.1
    have hY1 : 1 ≤ Y := le_trans hA hY.1.le
    exact mul_le_mul_of_nonneg_right (relVar_mono hY1 hY.2 hδ)
      (pow_nonneg (inv_nonneg.mpr hY0.le) 5)
  rw [integral_const_mul, hIoc] at hlo hhi
  constructor <;> linarith

/-- `(r Y)^(-B) ≤ r⁻¹ Y^(-B)` for `0 < r ≤ 1`, `Y > 0` and `0 ≤ B ≤ 1`. -/
theorem t4_rpow_mul_le {r Y B : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hY : 0 < Y) (hB1 : B ≤ 1) :
    (r * Y) ^ (-B) ≤ r⁻¹ * Y ^ (-B) := by
  rw [Real.mul_rpow hr0.le hY.le]
  have h : r ^ (-B) ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  rw [Real.rpow_neg_one] at h
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hY.le _)

/-- **The ranges at the three points**: if `X^(-B₂) ≤ δ ≤ X^(-B₁)`, `rX ≤ X'`, `rX' ≤ X`,
`r ≥ 7/8` and `log X' ≥ 5`, then `δ` lies in `WVarAsympOn`'s range at `X'`. -/
theorem t4_range {B₁ B₂ r X X' δ : ℝ} (hB₁ : 0 < B₁) (hB₁₂ : B₁ ≤ B₂) (hB₂ : B₂ ≤ 1)
    (hr0 : 0 < r) (hr : 7 / 8 ≤ r) (hr1 : r ≤ 1) (hX : 0 < X) (hlo : r * X ≤ X')
    (hhi : r * X' ≤ X) (hlog : 5 ≤ Real.log X') (hδ1 : X ^ (-B₂) ≤ δ) (hδ2 : δ ≤ X ^ (-B₁)) :
    3 * X' ^ (-B₂) * (Real.log X')⁻¹ ≤ δ ∧ δ ≤ 3 / 2 * X' ^ (-B₁) := by
  have hrX : 0 < r * X := mul_pos hr0 hX
  have hX' : 0 < X' := lt_of_lt_of_le hrX hlo
  have hrinv : r⁻¹ ≤ 8 / 7 := by
    rw [inv_eq_one_div, div_le_iff₀ hr0]
    linarith
  constructor
  · have h1 : X' ^ (-B₂) ≤ (r * X) ^ (-B₂) :=
      Real.rpow_le_rpow_of_nonpos hrX hlo (by linarith)
    have h2 := t4_rpow_mul_le hr0 hr1 hX hB₂
    have hXB : 0 < X ^ (-B₂) := Real.rpow_pos_of_pos hX _
    have h3 : r⁻¹ * X ^ (-B₂) ≤ 8 / 7 * X ^ (-B₂) := mul_le_mul_of_nonneg_right hrinv hXB.le
    have h4 : X' ^ (-B₂) ≤ 8 / 7 * X ^ (-B₂) := le_trans h1 (le_trans h2 h3)
    have hli : (Real.log X')⁻¹ ≤ 1 / 5 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hlog
    have hli0 : 0 ≤ (Real.log X')⁻¹ := inv_nonneg.mpr (by linarith)
    calc 3 * X' ^ (-B₂) * (Real.log X')⁻¹ ≤ 3 * (8 / 7 * X ^ (-B₂)) * (1 / 5) :=
          mul_le_mul (by linarith) hli hli0 (by linarith)
      _ ≤ X ^ (-B₂) := by linarith
      _ ≤ δ := hδ1
  · have h1 : X ^ (-B₁) ≤ (r * X') ^ (-B₁) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hr0 hX') hhi (by linarith)
    have h2 := t4_rpow_mul_le hr0 hr1 hX' (le_trans hB₁₂ hB₂)
    have hXB : 0 < X' ^ (-B₁) := Real.rpow_pos_of_pos hX' _
    have h3 : r⁻¹ * X' ^ (-B₁) ≤ 8 / 7 * X' ^ (-B₁) := mul_le_mul_of_nonneg_right hrinv hXB.le
    linarith

/-- From the asymptotic for `wVar` at `A > 0` with relative error `e`, two-sided bounds for
`G(A) = ∫_{Y>A} I(Y, δ) Y⁻⁵ dY`: with `c = δ log(1/δ)`,
`(1 - e) c A⁻²/4 ≤ G(A) ≤ (1 + e) c A⁻²/4`. -/
theorem t4_G_bounds {A δ e : ℝ} (hA : 0 < A)
    (h : |wVar A δ - A * δ * Real.log (1 / δ)| ≤ e * A * δ * Real.log (1 / δ)) :
    (∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5) ≤ (1 + e) * (δ * Real.log (1 / δ)) * A⁻¹ ^ 2 / 4 ∧
      (1 - e) * (δ * Real.log (1 / δ)) * A⁻¹ ^ 2 / 4 ≤ ∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∫ Y in Ioi A, relVar Y δ * Y⁻¹ ^ 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ * Real.log (1 / δ) := ⟨_, rfl⟩
  have hw : wVar A δ = 4 * A ^ 3 * G := by rw [hG]; rfl
  have e1 : A * δ * Real.log (1 / δ) = A * c := by rw [hc]; ring
  have e2 : e * A * δ * Real.log (1 / δ) = e * (A * c) := by rw [hc]; ring
  rw [hw, e1, e2] at h
  rw [← hG, ← hc]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hAne : A ≠ 0 := hA.ne'
  have hpos : 0 < A⁻¹ ^ 3 / 4 := div_pos (pow_pos (inv_pos.mpr hA) 3) (by norm_num)
  have k1 : (1 + e) * c * A⁻¹ ^ 2 / 4 - G = ((1 + e) * (A * c) - 4 * A ^ 3 * G) * (A⁻¹ ^ 3 / 4) := by
    field_simp
  have k2 : G - (1 - e) * c * A⁻¹ ^ 2 / 4 = (4 * A ^ 3 * G - (1 - e) * (A * c)) * (A⁻¹ ^ 3 / 4) := by
    field_simp
  have m1 : 0 ≤ ((1 + e) * (A * c) - 4 * A ^ 3 * G) * (A⁻¹ ^ 3 / 4) :=
    mul_nonneg (by linarith) hpos.le
  have m2 : 0 ≤ (4 * A ^ 3 * G - (1 - e) * (A * c)) * (A⁻¹ ^ 3 / 4) :=
    mul_nonneg (by linarith) hpos.le
  constructor <;> linarith

/-- The upper bracket: for `0 < d ≤ 1/8`, `8d ≤ ε` and `r = 1 - d`,
`(1 + d²) - (1 - d²) r² ≤ (1/2 + ε)(1 - r⁴)`. -/
theorem t4_alg_upper {d ε : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 8) (hdε : 8 * d ≤ ε) :
    (1 + d ^ 2) - (1 - d ^ 2) * (1 - d) ^ 2 ≤ (1 / 2 + ε) * (1 - (1 - d) ^ 4) := by
  have key : (1 / 2 + ε) * (1 - (1 - d) ^ 4) - ((1 + d ^ 2) - (1 - d ^ 2) * (1 - d) ^ 2)
      = (ε - 8 * d) * (1 - (1 - d) ^ 4) + d ^ 2 * (28 - 44 * d + 61 / 2 * d ^ 2 - 8 * d ^ 3) := by
    ring
  have h1 : 0 ≤ 1 - (1 - d) ^ 4 := by
    have : (1 - d) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hdd : d * d ≤ 1 := by nlinarith
  have hd3 : d ^ 3 ≤ d := by
    have e : d ^ 3 = d * (d * d) := by ring
    rw [e]
    nlinarith
  have h2 : 0 ≤ 28 - 44 * d + 61 / 2 * d ^ 2 - 8 * d ^ 3 := by nlinarith [sq_nonneg d]
  have m1 := mul_nonneg (sub_nonneg.mpr hdε) h1
  have m2 := mul_nonneg (sq_nonneg d) h2
  linarith

/-- The lower bracket: for `0 < d ≤ 1/8`, `8d ≤ ε` and `r = 1 - d`,
`(1/2 - ε)(1 - r⁴) ≤ r² ((1 - d²) - (1 + d²) r²)`. -/
theorem t4_alg_lower {d ε : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 8) (hdε : 8 * d ≤ ε) :
    (1 / 2 - ε) * (1 - (1 - d) ^ 4) ≤ (1 - d) ^ 2 * ((1 - d ^ 2) - (1 + d ^ 2) * (1 - d) ^ 2) := by
  have key : (1 - d) ^ 2 * ((1 - d ^ 2) - (1 + d ^ 2) * (1 - d) ^ 2) - (1 / 2 - ε) * (1 - (1 - d) ^ 4)
      = (ε - 8 * d) * (1 - (1 - d) ^ 4)
        + d ^ 2 * (28 - 40 * d + 49 / 2 * d ^ 2 - 4 * d ^ 3 - d ^ 4) := by
    ring
  have h1 : 0 ≤ 1 - (1 - d) ^ 4 := by
    have : (1 - d) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hdd : d * d ≤ 1 := by nlinarith
  have hd3 : d ^ 3 ≤ d := by
    have e : d ^ 3 = d * (d * d) := by ring
    rw [e]
    nlinarith
  have hd4 : d ^ 4 ≤ d := by
    have e : d ^ 4 = d * (d * d * d) := by ring
    have hddd : d * d * d ≤ 1 := by nlinarith
    rw [e]
    nlinarith
  have h2 : 0 ≤ 28 - 40 * d + 49 / 2 * d ^ 2 - 4 * d ^ 3 - d ^ 4 := by nlinarith [sq_nonneg d]
  have m1 := mul_nonneg (sub_nonneg.mpr hdε) h1
  have m2 := mul_nonneg (sq_nonneg d) h2
  linarith

/-- The upper core: with `a > 0`, `0 < r < 1` and the block, `G`-upper and `G`-lower bounds,
`R a² (1 - r⁴) ≤ c ((1 + e) - (1 - e) r²)`. -/
theorem t4_upper_core {R c a r e GA GB : ℝ} (ha : 0 < a)
    (hblk : R * (a ^ 4 / 4 - (r * a) ^ 4 / 4) ≤ GA - GB)
    (hGA : GA ≤ (1 + e) * c * a ^ 2 / 4) (hGB : (1 - e) * c * (r * a) ^ 2 / 4 ≤ GB) :
    R * a ^ 2 * (1 - r ^ 4) ≤ c * ((1 + e) - (1 - e) * r ^ 2) := by
  have h : R * (a ^ 4 / 4 - (r * a) ^ 4 / 4) ≤ (1 + e) * c * a ^ 2 / 4 - (1 - e) * c * (r * a) ^ 2 / 4 := by
    linarith
  have e1 : R * (a ^ 4 / 4 - (r * a) ^ 4 / 4) = a ^ 2 / 4 * (R * a ^ 2 * (1 - r ^ 4)) := by ring
  have e2 : (1 + e) * c * a ^ 2 / 4 - (1 - e) * c * (r * a) ^ 2 / 4
      = a ^ 2 / 4 * (c * ((1 + e) - (1 - e) * r ^ 2)) := by ring
  rw [e1, e2] at h
  exact le_of_mul_le_mul_left h (by have := pow_pos ha 2; linarith)

/-- The lower core: with `a > 0` and the block, `G`-lower and `G`-upper bounds,
`c ((1 - e) - (1 + e) r²) ≤ R a² (1 - r⁴)`. -/
theorem t4_lower_core {R c a r e GA GB : ℝ} (ha : 0 < a)
    (hblk : GA - GB ≤ R * (a ^ 4 / 4 - (r * a) ^ 4 / 4))
    (hGA : (1 - e) * c * a ^ 2 / 4 ≤ GA) (hGB : GB ≤ (1 + e) * c * (r * a) ^ 2 / 4) :
    c * ((1 - e) - (1 + e) * r ^ 2) ≤ R * a ^ 2 * (1 - r ^ 4) := by
  have h : (1 - e) * c * a ^ 2 / 4 - (1 + e) * c * (r * a) ^ 2 / 4 ≤ R * (a ^ 4 / 4 - (r * a) ^ 4 / 4) := by
    linarith
  have e1 : R * (a ^ 4 / 4 - (r * a) ^ 4 / 4) = a ^ 2 / 4 * (R * a ^ 2 * (1 - r ^ 4)) := by ring
  have e2 : (1 - e) * c * a ^ 2 / 4 - (1 + e) * c * (r * a) ^ 2 / 4
      = a ^ 2 / 4 * (c * ((1 - e) - (1 + e) * r ^ 2)) := by ring
  rw [e1, e2] at h
  exact le_of_mul_le_mul_left h (by have := pow_pos ha 2; linarith)

/-! ## T4 -/

/-- **T4, unweighting**: for `0 < B₁ ≤ B₂ ≤ 1`, `WVarAsympOn B₁ B₂ → RelVarAsympOn B₁ B₂`, with no
hypothesis about `ζ`. -/
theorem relVarAsympOn_of_wVar {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₁₂ : B₁ ≤ B₂) (hB₂ : B₂ ≤ 1)
    (hW : WVarAsympOn B₁ B₂) : RelVarAsympOn B₁ B₂ := by
  intro ε hε
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min ε 1 / 8 := ⟨_, rfl⟩
  have hmin0 : 0 < min ε 1 := lt_min hε one_pos
  have hd0 : 0 < d := by rw [hd]; exact div_pos hmin0 (by norm_num)
  have hd1 : d ≤ 1 / 8 := by rw [hd]; have := min_le_right ε 1; linarith
  have hdε : 8 * d ≤ ε := by rw [hd]; have := min_le_left ε 1; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - d := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr78 : 7 / 8 ≤ r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  obtain ⟨X₀, hX₀⟩ := hW (d ^ 2) (pow_pos hd0 2)
  refine ⟨2 * max (max X₀ 1) (Real.exp 5), fun X hX δ hδ1 hδ2 => ?_⟩
  have hM1 : max X₀ 1 ≤ max (max X₀ 1) (Real.exp 5) := le_max_left _ _
  have hM2 : Real.exp 5 ≤ max (max X₀ 1) (Real.exp 5) := le_max_right _ _
  have hX0' : X₀ ≤ max X₀ 1 := le_max_left _ _
  have h1' : (1 : ℝ) ≤ max X₀ 1 := le_max_right _ _
  have hX2' : 2 * max (max X₀ 1) (Real.exp 5) ≤ X := hX
  have hX0 : 0 < X := by linarith
  -- the three points `rX ≤ X ≤ X/r`
  have h78X : 7 / 8 * X ≤ r * X := mul_le_mul_of_nonneg_right hr78 hX0.le
  have hrX : max (max X₀ 1) (Real.exp 5) ≤ r * X := by linarith
  have hrXX : r * X ≤ X := mul_le_of_le_one_left hX0.le hr1.le
  have hrXr : r * (X / r) = X := by rw [mul_comm]; exact div_mul_cancel₀ X hr0.ne'
  have hXXr : X ≤ X / r := by
    rw [le_div_iff₀ hr0]
    exact mul_le_of_le_one_right hX0.le hr1.le
  have hrX1 : 1 ≤ r * X := by linarith
  have hX1 : 1 ≤ X := le_trans hrX1 hrXX
  have hrrX : r * (r * X) ≤ X := le_trans (mul_le_of_le_one_left (by linarith) hr1.le) hrXX
  have hlog5 : ∀ X' : ℝ, r * X ≤ X' → 5 ≤ Real.log X' := by
    intro X' hX'
    have hpos : 0 < Real.exp 5 := Real.exp_pos 5
    have h := Real.log_le_log hpos (le_trans hM2 (le_trans hrX hX'))
    rwa [Real.log_exp] at h
  -- `δ`
  have hδ0 : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hδ1
  have hX1' : 1 < X := by linarith
  have hδlt : δ < 1 :=
    lt_of_le_of_lt hδ2 (Real.rpow_lt_one_of_one_lt_of_neg hX1' (by linarith))
  have hL : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδlt)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ * Real.log (1 / δ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hδ0 hL
  -- the asymptotic for `G` at the three points
  have hpt : ∀ X' : ℝ, r * X ≤ X' → r * X' ≤ X →
      (∫ Y in Ioi X', relVar Y δ * Y⁻¹ ^ 5) ≤ (1 + d ^ 2) * c * X'⁻¹ ^ 2 / 4 ∧
        (1 - d ^ 2) * c * X'⁻¹ ^ 2 / 4 ≤ ∫ Y in Ioi X', relVar Y δ * Y⁻¹ ^ 5 := by
    intro X' hlo hhi
    have hX'0 : 0 < X' := lt_of_lt_of_le (by linarith) hlo
    obtain ⟨hr1', hr2'⟩ :=
      t4_range hB₁ hB₁₂ hB₂ hr0 hr78 hr1.le hX0 hlo hhi (hlog5 X' hlo) hδ1 hδ2
    have hX₀X' : X₀ ≤ X' := le_trans hX0' (le_trans hM1 (le_trans hrX hlo))
    have h := hX₀ X' hX₀X' δ hr1' hr2'
    rw [hc]
    exact t4_G_bounds hX'0 h
  obtain ⟨hGXu, -⟩ := hpt X hrXX hrXX
  obtain ⟨hGXu', -⟩ := hpt X hrXX hrXX
  obtain ⟨-, hGrl⟩ := hpt (r * X) le_rfl hrrX
  obtain ⟨-, hGql⟩ := hpt (X / r) (le_trans hrXX hXXr) (le_of_eq hrXr)
  -- the blocks
  obtain ⟨hbU, -⟩ := t4_block hX1 hXXr hδ0.le
  obtain ⟨-, hbL⟩ := t4_block hrX1 hrXX hδ0.le
  -- inverses
  have hXinv : 0 < X⁻¹ := inv_pos.mpr hX0
  have hinvXr : (X / r)⁻¹ = r * X⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hinvrX : X⁻¹ = r * (r * X)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
  have hrXinv : 0 < (r * X)⁻¹ := inv_pos.mpr (by linarith)
  rw [hinvXr] at hbU hGql
  rw [hinvrX] at hbL hGXu'
  have h1r4 : 0 < 1 - r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
    linarith
  -- upper bound for `I(X, δ)`
  have cU := t4_upper_core hXinv hbU hGXu hGql
  have aU := t4_alg_upper hd0 hd1 hdε
  rw [← hr] at aU
  have hU : relVar X δ * X⁻¹ ^ 2 ≤ (1 / 2 + ε) * c := by
    have h3 := mul_le_mul_of_nonneg_left aU hc0.le
    have h2 : relVar X δ * X⁻¹ ^ 2 * (1 - r ^ 4) ≤ ((1 / 2 + ε) * c) * (1 - r ^ 4) := by
      linarith
    exact le_of_mul_le_mul_right h2 h1r4
  -- lower bound for `I(X, δ)`
  have cL := t4_lower_core hrXinv hbL hGrl hGXu'
  have aL := t4_alg_lower hd0 hd1 hdε
  rw [← hr] at aL
  have hL' : (1 / 2 - ε) * c ≤ relVar X δ * (r * (r * X)⁻¹) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left aL hc0.le
    have h4 := mul_le_mul_of_nonneg_left cL (sq_nonneg r)
    have h2 : ((1 / 2 - ε) * c) * (1 - r ^ 4)
        ≤ (relVar X δ * (r * (r * X)⁻¹) ^ 2) * (1 - r ^ 4) := by
      linarith
    exact le_of_mul_le_mul_right h2 h1r4
  rw [← hinvrX] at hL'
  -- back to `I(X, δ)` itself
  have hXX : X⁻¹ ^ 2 * X ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hX0.ne', one_pow]
  have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
  have hUb : relVar X δ ≤ (1 / 2 + ε) * c * X ^ 2 := by
    have := mul_le_mul_of_nonneg_right hU hX2
    calc relVar X δ = relVar X δ * X⁻¹ ^ 2 * X ^ 2 := by rw [mul_assoc, hXX, mul_one]
      _ ≤ (1 / 2 + ε) * c * X ^ 2 := this
  have hLb : (1 / 2 - ε) * c * X ^ 2 ≤ relVar X δ := by
    have := mul_le_mul_of_nonneg_right hL' hX2
    calc (1 / 2 - ε) * c * X ^ 2 ≤ relVar X δ * X⁻¹ ^ 2 * X ^ 2 := this
      _ = relVar X δ := by rw [mul_assoc, hXX, mul_one]
  have e5 : 1 / 2 * δ * X ^ 2 * Real.log (1 / δ) = 1 / 2 * c * X ^ 2 := by rw [hc]; ring
  have e6 : ε * δ * X ^ 2 * Real.log (1 / δ) = ε * c * X ^ 2 := by rw [hc]; ring
  rw [e5, e6, abs_le]
  constructor <;> linarith

/-! ## The composition -/

/-- **`GMThm7DirectStatement` from T1 and T2–T3** (T4 is `relVarAsympOn_of_wVar`). -/
theorem gmThm7Direct_of_steps (hA : GMAbelianStatement) (hFV : GMFejerToVarStatement) :
    GMThm7DirectStatement := by
  intro B₁ B₂ h0 h12 h2 hRH hH
  exact relVarAsympOn_of_wVar h0 h12 h2 (hFV B₁ B₂ h0 h12 h2 hRH (hA B₁ B₂ h0 h12 h2 hRH hH))

/-- `GMDirectStatement` from T1, T2–T3 and Montgomery's theorem up to `α = 1`. -/
theorem gmDirect_of_steps (hA : GMAbelianStatement) (hFV : GMFejerToVarStatement)
    (hM : MontgomerySmallAlphaStatement) : GMDirectStatement :=
  gmDirect_of_known (gmThm7Direct_of_steps hA hFV) hM

/-- **The converse of the backbone on three stated inputs**: given `GMAbelianStatement`,
`GMFejerToVarStatement` and `MontgomerySmallAlphaStatement`, for `0 < η < 1`, under RH,
`FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_steps (hA : GMAbelianStatement) (hFV : GMFejerToVarStatement)
    (hM : MontgomerySmallAlphaStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne_known (gmThm7Direct_of_steps hA hFV) hM hη0 hη1 hRH hF

end MPCClean

#print axioms MPCClean.relVar_mono
#print axioms MPCClean.integral_Ioc_inv_pow_five
#print axioms MPCClean.t4_block
#print axioms MPCClean.t4_rpow_mul_le
#print axioms MPCClean.t4_range
#print axioms MPCClean.t4_G_bounds
#print axioms MPCClean.t4_alg_upper
#print axioms MPCClean.t4_alg_lower
#print axioms MPCClean.t4_upper_core
#print axioms MPCClean.t4_lower_core
#print axioms MPCClean.relVarAsympOn_of_wVar
#print axioms MPCClean.gmThm7Direct_of_steps
#print axioms MPCClean.gmDirect_of_steps
#print axioms MPCClean.avgPairHyp_of_fNearOne_steps
