import Mathlib
import MPCClean.GMThm7
import MPCClean.G2Assembly
import MPCClean.DigammaLog
import MPCClean.LandauLemma

/-!
# Angle 16 step 8 (run 73): T2–T3, `GMFejerToVarStatement` proved under RH

`GMFejerToVarStatement` (`GMThm7.lean`, run 70) is T2–T3 of the split of
`GMThm7DirectStatement`: under RH, for `0 < B₁ ≤ B₂ ≤ 1`, the Fejér-integral asymptotic
`FejerAsympOn B₁ B₂` gives the weighted-variance asymptotic `WVarAsympOn B₁ B₂`. This file proves it
(`gmFejerToVar_holds`), by running G2a–G2d of runs 35–41 backwards. Every input is a theorem in this
repository: `g2a_window_of_explicitFormula` with `explicitFormulaLemma_holds`,
`windowSq_sub_main_le` with `vonKoch_holds`, `g2d_wVar`, `delta_log_sub_le`,
`zeroSumConverges_holds` (the zero sum `Z` exists) and `zeroDataExists`.

Fix `δ` in `WVarAsympOn`'s range `3X^(-B₂)(log X)⁻¹ ≤ δ ≤ (3/2)X^(-B₁)`, put
`κ = log(1 + δ)/2` (so `δ = e^(2κ) - 1`) and `K = Xκ log(1/κ)`.

1. **Range** (`fv_kappa_range`): `δ/3 ≤ κ ≤ δ/2` for `δ ≤ 1/2`, from
   `δ/(1 + δ) ≤ log(1 + δ) ≤ δ`; so `κ` lies in `FejerAsympOn`'s range
   `X^(-B₂)(log X)⁻¹ ≤ κ ≤ X^(-B₁)`. The factors `3` and `3/2` of `WVarAsympOn` were chosen in
   run 70 for this.
2. **The square-root reversal** (`abs_sub_le_of_sqrt_tri`): if `|P - Q| ≤ E + 2√(QE)` with
   `Q, E ≥ 0`, `P ≤ 3K` and `E ≤ η²K`, `0 ≤ η ≤ 1`, then `Q ≤ 12K` and `|P - Q| ≤ 9ηK`. It uses
   `2√(QE) ≤ Q/2 + 2E`, so no a priori bound on the unknown side `Q` is needed.
3. **G2a backwards**: with `P = X I_{f_X}(κ)` (`≈ (π/2)K` by `FejerAsympOn`), `Q = (π/4) ∫ W_X²`
   and `E = C₁ crudeMaj(κ)/X ≤ η²K` (`E/K ≪ log X/X`), step 2 gives `|∫ W_X² - 2K| ≤ 2(9η + η₁)K`.
4. **G2c backwards**: with `P = ∫ W_X²`, `Q = S = ∫ a(e^u/X)² Δ_κ(e^u)²` and
   `E = R ≤ C₂κ²X log⁴ X ≤ η²K` (`R/K ≪ X^(-B₁) log⁴ X`), step 2 gives `|∫ W_X² - S| ≤ 9ηK`.
5. **G2d** (`g2d_wVar`): `S = wVar(X, δ) + t` with `0 ≤ t ≤ 100/X ≤ ηK`, since
   `K ≥ Xκ ≥ (log X)⁻¹`.
6. **δ against 2κ** (`delta_log_sub_le`): `|Xδ log(1/δ) - 2K| ≤ 2δK + 4Xκ ≤ 3ηK`, since
   `δ ≤ η` and `log(1/κ) ≥ 4/η`.
7. So `|wVar(X, δ) - Xδ log(1/δ)| ≤ (31η + 2η₁)K ≤ εK ≤ ε Xδ log(1/δ)`, with
   `η = min(1/100, ε/100)` and `η₁ = min(1/4, ε/4)`.

All the errors are relative to `K`, so the bottom of the range, where `Xδ log(1/δ)` is about `3`
(and `K` about `3/2`) at `B₂ = 1`, needs nothing extra: `E`, `R` and `t` shrink with `X` there too.

With this, `GMThm7DirectStatement` rests on `GMAbelianStatement` (T1) alone
(`gmThm7Direct_of_abelian`), and the converse of the backbone on `GMAbelianStatement` and
`MontgomerySmallAlphaStatement` (`avgPairHyp_of_fNearOne_abelian`). All of it is the classical
Goldston–Montgomery (1987) argument, only formalized: the two-sided identity between the Fejér-kernel
zero-sum integral and the weighted prime variance is in Goldston's notes (arXiv math/0412313, §9,
eqs. (9.7)–(9.9)), which describe the direct direction as an Abelian step, this identity, then
differencing (T1, T2–T3, T4 here); Chan (arXiv math/0206292, §4) has a quantitative version. The
square-root reversal is standard bookkeeping. Nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The square-root reversal -/

/-- `√(Q E) ≤ Q/4 + E` for `Q, E ≥ 0`. -/
theorem sqrt_mul_le_quarter_add {Q E : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    Real.sqrt (Q * E) ≤ Q / 4 + E := by
  rw [Real.sqrt_mul hQ E]
  have hq := Real.sq_sqrt hQ
  have he := Real.sq_sqrt hE
  have h := sq_nonneg (Real.sqrt Q / 2 - Real.sqrt E)
  have e : (Real.sqrt Q / 2 - Real.sqrt E) ^ 2
      = Real.sqrt Q ^ 2 / 4 - Real.sqrt Q * Real.sqrt E + Real.sqrt E ^ 2 := by ring
  rw [e, hq, he] at h
  linarith

/-- **The square-root reversal.** If `|P - Q| ≤ E + 2√(Q E)` with `Q, E ≥ 0`, `P ≤ 3K`,
`E ≤ η² K` and `0 ≤ η ≤ 1`, then `Q ≤ 12 K` and `|P - Q| ≤ 9 η K`. -/
theorem abs_sub_le_of_sqrt_tri {P Q E K η : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : |P - Q| ≤ E + 2 * Real.sqrt (Q * E))
    (hP : P ≤ 3 * K) (hEK : E ≤ η ^ 2 * K) :
    Q ≤ 12 * K ∧ |P - Q| ≤ 9 * η * K := by
  have hs := sqrt_mul_le_quarter_add hQ hE
  have hη2 : η ^ 2 ≤ η := by
    rw [sq]
    exact mul_le_of_le_one_left hη0 hη1
  have hη2K : η ^ 2 * K ≤ η * K := mul_le_mul_of_nonneg_right hη2 hK
  have hηK : η * K ≤ K := mul_le_of_le_one_left hK hη1
  obtain ⟨h1, -⟩ := abs_le.mp h
  have hQ12 : Q ≤ 12 * K := by linarith
  have hQE : Q * E ≤ (4 * η * K) ^ 2 := by
    have h2 : Q * E ≤ (12 * K) * (η ^ 2 * K) := mul_le_mul hQ12 hEK hE (by linarith)
    have hm : 0 ≤ (η ^ 2 * K) * K := mul_nonneg (mul_nonneg (sq_nonneg η) hK) hK
    have e : (4 * η * K) ^ 2 = 16 * ((η ^ 2 * K) * K) := by ring
    have e2 : (12 * K) * (η ^ 2 * K) = 12 * ((η ^ 2 * K) * K) := by ring
    rw [e]
    rw [e2] at h2
    linarith
  have hsq : Real.sqrt (Q * E) ≤ 4 * η * K := by
    calc Real.sqrt (Q * E) ≤ Real.sqrt ((4 * η * K) ^ 2) := Real.sqrt_le_sqrt hQE
      _ = 4 * η * K := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hη0) hK)
  refine ⟨hQ12, ?_⟩
  linarith

/-! ## The range -/

/-- **The `κ`-range.** For `X > 1`, `κ = log(1 + δ)/2` and `δ` with
`3 X^(-B₂) (log X)⁻¹ ≤ δ ≤ (3/2) X^(-B₁)` and `δ ≤ 1/2`: `δ > 0`, `δ/3 ≤ κ ≤ δ/2`,
`X^(-B₂) (log X)⁻¹ ≤ κ ≤ X^(-B₁)` and `e^(2κ) - 1 = δ`. -/
theorem fv_kappa_range {B₁ B₂ X δ κ : ℝ} (hκ : κ = Real.log (1 + δ) / 2) (hX : 1 < X)
    (hδ1 : 3 * X ^ (-B₂) * (Real.log X)⁻¹ ≤ δ) (hδ2 : δ ≤ 3 / 2 * X ^ (-B₁))
    (hδs : δ ≤ 1 / 2) :
    0 < δ ∧ δ / 3 ≤ κ ∧ κ ≤ δ / 2 ∧ X ^ (-B₂) * (Real.log X)⁻¹ ≤ κ ∧ κ ≤ X ^ (-B₁) ∧
      Real.exp (2 * κ) - 1 = δ := by
  subst hκ
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos hX
  have ha : 0 < X ^ (-B₂) * (Real.log X)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hX0 _) (inv_pos.mpr hlX)
  have hδ0 : 0 < δ := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have hup : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos h1δ
    linarith
  have hinv : (1 + δ)⁻¹ ≤ 1 - 2 * δ / 3 := by
    rw [inv_eq_one_div, div_le_iff₀ h1δ]
    have key : (1 - 2 * δ / 3) * (1 + δ) = 1 + δ * (1 - 2 * δ) / 3 := by ring
    rw [key]
    have := mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)
    linarith
  have hlo : 2 * δ / 3 ≤ Real.log (1 + δ) := by
    have := Real.one_sub_inv_le_log_of_pos h1δ
    linarith
  have hB1 : 0 ≤ X ^ (-B₁) := (Real.rpow_pos_of_pos hX0 _).le
  have he : Real.exp (2 * (Real.log (1 + δ) / 2)) - 1 = δ := by
    rw [show 2 * (Real.log (1 + δ) / 2) = Real.log (1 + δ) by ring, Real.exp_log h1δ]
    ring
  exact ⟨hδ0, by linarith, by linarith, by linarith, by linarith, he⟩

/-! ## Eventual bounds -/

/-- For `B > 0` and `c > 0`, eventually `X^(-B) < c`. -/
theorem eventually_rpow_neg_lt {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ X in atTop, X ^ (-B) < c :=
  (tendsto_order.1 (tendsto_rpow_neg_atTop hB)).2 c hc

/-- For `B > 0`, `D ≥ 0` and `η > 0`, eventually `D X^(-B) log⁴ X ≤ η`. -/
theorem eventually_rpow_neg_log_four {B : ℝ} (hB : 0 < B) {D : ℝ} (hD : 0 ≤ D) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ X in atTop, D * X ^ (-B) * Real.log X ^ 4 ≤ η := by
  have h := eventually_rpow_log_six (one_div_pos.mpr hB) hD hη
  simp only [one_div_one_div] at h
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with X hX hXe
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hl1 : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at h1
  have hp : Real.log X ^ 4 ≤ Real.log X ^ 6 := pow_le_pow_right₀ hl1 (by norm_num)
  have hm : 0 ≤ D * X ^ (-B) := mul_nonneg hD (Real.rpow_pos_of_pos hX0 _).le
  have h2 : D * X ^ (-B) * Real.log X ^ 4 ≤ D * X ^ (-B) * Real.log X ^ 6 :=
    mul_le_mul_of_nonneg_left hp hm
  linarith

/-! ## T2–T3 -/

set_option maxHeartbeats 1600000 in
/-- **T2–T3, `GMFejerToVarStatement`**: under RH, for `0 < B₁ ≤ B₂ ≤ 1`, `FejerAsympOn B₁ B₂`
gives `WVarAsympOn B₁ B₂`. G2a (with the explicit-formula lemma), G2c (with von Koch's bound) and
G2d read backwards; see the file header. -/
theorem gmFejerToVar_holds : GMFejerToVarStatement := by
  intro B₁ B₂ hB₁ _hB₁₂ hB₂ hRH hF ε hε
  choose Γ hΓ using (zeroDataExists : ∀ T : ℝ, ∃ Γ : Multiset ℝ, IsCriticalOrdinates T Γ)
  -- the constants
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 100) (ε / 100) := ⟨_, rfl⟩
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = min (1 / 4) (ε / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (by linarith)
  have hηa : η ≤ 1 / 100 := by
    rw [hη]
    exact min_le_left _ _
  have hηb : η ≤ ε / 100 := by
    rw [hη]
    exact min_le_right _ _
  have hη₁0 : 0 < η₁ := by
    rw [hη₁]
    exact lt_min (by norm_num) (by linarith)
  have hη₁a : η₁ ≤ 1 / 4 := by
    rw [hη₁]
    exact min_le_left _ _
  have hη₁b : η₁ ≤ ε / 4 := by
    rw [hη₁]
    exact min_le_right _ _
  have hηsq : 0 < η ^ 2 := pow_pos hη0 2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min (η / 2) (min (1 / 50) (Real.exp (-(4 / η)))) :=
    ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact lt_min (by linarith) (lt_min (by norm_num) (Real.exp_pos _))
  have hc₀a : c₀ ≤ η / 2 := by
    rw [hc₀]
    exact min_le_left _ _
  have hc₀b : c₀ ≤ 1 / 50 := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₀c : c₀ ≤ Real.exp (-(4 / η)) := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- the inputs
  obtain ⟨X₁, hX₁⟩ := hF Γ hΓ η₁ hη₁0
  obtain ⟨C₁, hC₁, hG2a⟩ := g2a_window_of_explicitFormula explicitFormulaLemma_holds hRH Γ hΓ
  obtain ⟨C₂, hG2c⟩ := windowSq_sub_main_le vonKoch_holds hRH
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((((((eventually_ge_atTop X₁).and (eventually_ge_atTop (Real.exp 1))).and
      (eventually_ge_atTop (3 : ℝ))).and (eventually_rpow_neg_lt hB₁ hc₀0)).and
      (eventually_rpow_neg_log_four hB₁ (abs_nonneg C₂) hηsq)).and
      ((eventually_const_mul_log_le hηsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hC₁)).and
        (eventually_const_mul_log_le hη0 (by norm_num : (0 : ℝ) ≤ 100))))
  refine ⟨X₀, fun X hX δ hδ1 hδ2 => ?_⟩
  obtain ⟨⟨⟨⟨⟨hXX₁, hXe⟩, hX3⟩, hXc⟩, hR4⟩, hCl, hHl⟩ := hX₀ X hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX2 : 2 ≤ X := by linarith
  have hX1' : 1 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos hX1'
  have hq0 : 0 < X ^ (-B₁) := Real.rpow_pos_of_pos hX0 _
  -- `δ` and `κ = log(1 + δ)/2`
  have hδs : δ ≤ 1 / 2 := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.log (1 + δ) / 2 := ⟨_, rfl⟩
  obtain ⟨hδ0, hκδ1, hκδ2, hκr1, hκr2, hexp⟩ := fv_kappa_range hκ hX1' hδ1 hδ2 hδs
  have hκ0 : 0 < κ := by linarith
  have hκc : κ ≤ c₀ := by linarith
  have hκ1 : κ ≤ 1 := by linarith
  have hδη : δ ≤ η := by linarith
  -- `log(1/κ)` is large
  have hLbig : 4 / η ≤ Real.log (1 / κ) := by
    have hκe : κ ≤ Real.exp (-(4 / η)) := le_trans hκc hc₀c
    have h1 := one_div_le_one_div_of_le hκ0 hκe
    rw [Real.exp_neg, one_div (Real.exp (4 / η))⁻¹, inv_inv] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have h4η : 400 ≤ 4 / η := by
    rw [le_div_iff₀ hη0]
    linarith
  have hL1 : 1 ≤ Real.log (1 / κ) := by linarith
  have hL0 : 0 ≤ Real.log (1 / κ) := by linarith
  have hηL : 4 ≤ Real.log (1 / κ) * η := by
    have h := mul_le_mul_of_nonneg_right hLbig hη0.le
    rwa [div_mul_cancel₀ (4 : ℝ) hη0.ne'] at h
  -- `κ` from below: `1/κ ≤ X log X`
  have hXlX : 0 < X * Real.log X := mul_pos hX0 hlX
  have hκlow : (X * Real.log X)⁻¹ ≤ κ := by
    have h1 : X ^ (-(1 : ℝ)) ≤ X ^ (-B₂) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : X⁻¹ * (Real.log X)⁻¹ ≤ X ^ (-B₂) * (Real.log X)⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlX.le)
    rw [mul_inv]
    linarith
  have hk1 : 1 ≤ X * Real.log X * κ := by
    have h := mul_le_mul_of_nonneg_left hκlow hXlX.le
    rwa [mul_inv_cancel₀ hXlX.ne'] at h
  have hℓX : Real.log (1 / κ) ≤ X * Real.log X := by
    have h1 : 1 / κ ≤ X * Real.log X := by
      rw [div_le_iff₀ hκ0]
      exact hk1
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hκ0)
    linarith
  -- `K = X κ log(1/κ)`
  have hK0 : 0 < X * κ * Real.log (1 / κ) := mul_pos (mul_pos hX0 hκ0) (by linarith)
  have hXκ : 0 ≤ X * κ := (mul_pos hX0 hκ0).le
  -- the zero sum and T1's conclusion at `κ`, times `X`
  obtain ⟨Z, hZ⟩ := zeroSumConverges_holds hRH Γ hΓ X hX1
  have hFe := hX₁ X hXX₁ Z hZ κ hκr1 hκr2
  have hP : |X * fejerInt (montF Z) κ - π / 2 * (X * κ * Real.log (1 / κ))|
      ≤ η₁ * (X * κ * Real.log (1 / κ)) := by
    have e1 : X * fejerInt (montF Z) κ - π / 2 * (X * κ * Real.log (1 / κ))
        = X * (fejerInt (montF Z) κ - π / 2 * κ * Real.log (1 / κ)) := by ring
    have e2 : η₁ * (X * κ * Real.log (1 / κ)) = X * (η₁ * κ * Real.log (1 / κ)) := by ring
    rw [e1, e2, abs_mul, abs_of_pos hX0]
    exact mul_le_mul_of_nonneg_left hFe hX0.le
  -- the explicit-formula error: `E ≤ η² K`
  have hE0 : 0 ≤ C₁ * crudeMaj κ / X :=
    div_nonneg (mul_nonneg hC₁ (crudeMaj_nonneg hκ0)) hX0.le
  have hEK : C₁ * crudeMaj κ / X ≤ η ^ 2 * (X * κ * Real.log (1 / κ)) := by
    rw [div_le_iff₀ hX0]
    have h1 : C₁ * crudeMaj κ ≤ C₁ * (26 * κ * Real.log (1 / κ) ^ 2) :=
      mul_le_mul_of_nonneg_left (crudeMaj_le_of_small hκ0 hκ1 hL1) hC₁
    have h2 : κ * Real.log (1 / κ) * Real.log (1 / κ)
        ≤ κ * Real.log (1 / κ) * (X * Real.log X) :=
      mul_le_mul_of_nonneg_left hℓX (mul_nonneg hκ0.le hL0)
    have h3 : 26 * C₁ * (κ * Real.log (1 / κ) * Real.log (1 / κ))
        ≤ 26 * C₁ * (κ * Real.log (1 / κ) * (X * Real.log X)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hC₁)
    have h4 : 26 * C₁ * Real.log X * (X * κ * Real.log (1 / κ))
        ≤ η ^ 2 * X * (X * κ * Real.log (1 / κ)) := mul_le_mul_of_nonneg_right hCl hK0.le
    linarith
  -- the weight-removal error: `R ≤ η² K`
  obtain ⟨hR0, hRle, hL2⟩ := hG2c X hX2 κ hκ0 hκ1
  have hRK : (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
      ≤ η ^ 2 * (X * κ * Real.log (1 / κ)) := by
    have hm : 0 ≤ κ ^ 2 * X * Real.log X ^ 4 :=
      mul_nonneg (mul_nonneg (sq_nonneg κ) hX0.le) (pow_nonneg hlX.le 4)
    have h1 : C₂ * (κ ^ 2 * X * Real.log X ^ 4) ≤ |C₂| * (κ ^ 2 * X * Real.log X ^ 4) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₂) hm
    have hc4 : 0 ≤ |C₂| * Real.log X ^ 4 := mul_nonneg (abs_nonneg _) (pow_nonneg hlX.le 4)
    have h2 : |C₂| * Real.log X ^ 4 * κ ≤ |C₂| * Real.log X ^ 4 * X ^ (-B₁) :=
      mul_le_mul_of_nonneg_left hκr2 hc4
    have h3 : |C₂| * Real.log X ^ 4 * κ ≤ η ^ 2 := by linarith
    have h4 : |C₂| * Real.log X ^ 4 * κ * (X * κ) ≤ η ^ 2 * (X * κ) :=
      mul_le_mul_of_nonneg_right h3 hXκ
    have h5 : η ^ 2 * (X * κ) * 1 ≤ η ^ 2 * (X * κ) * Real.log (1 / κ) :=
      mul_le_mul_of_nonneg_left hL1 (mul_nonneg hηsq.le hXκ)
    linarith
  -- G2a backwards: `∫ W_X² ≈ 2K`
  have hG2a' := hG2a X hX1 Z hZ κ hκ0
  have hW0 : 0 ≤ ∫ u, windowMass X κ u ^ 2 := integral_nonneg (fun u => sq_nonneg _)
  have hπ3 : 3 < π := Real.pi_gt_three
  have hπ4 : π ≤ 4 := Real.pi_le_four
  have hπ0 : 0 < π / 4 := by positivity
  have hQ0 : 0 ≤ π / 4 * ∫ u, windowMass X κ u ^ 2 := mul_nonneg hπ0.le hW0
  have hP3 : X * fejerInt (montF Z) κ ≤ 3 * (X * κ * Real.log (1 / κ)) := by
    have h := (abs_le.mp hP).2
    have hη₁K : η₁ * (X * κ * Real.log (1 / κ)) ≤ 1 / 4 * (X * κ * Real.log (1 / κ)) :=
      mul_le_mul_of_nonneg_right hη₁a hK0.le
    have hπK : π / 2 * (X * κ * Real.log (1 / κ)) ≤ 2 * (X * κ * Real.log (1 / κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    linarith
  obtain ⟨-, hA⟩ :=
    abs_sub_le_of_sqrt_tri hQ0 hE0 hK0.le hη0.le (by linarith) hG2a' hP3 hEK
  have hW2K : |(∫ u, windowMass X κ u ^ 2) - 2 * (X * κ * Real.log (1 / κ))|
      ≤ 2 * (9 * η + η₁) * (X * κ * Real.log (1 / κ)) := by
    have hA' : |π / 4 * (∫ u, windowMass X κ u ^ 2) - X * fejerInt (montF Z) κ|
        ≤ 9 * η * (X * κ * Real.log (1 / κ)) := by
      rw [abs_sub_comm]
      exact hA
    have h1 : |π / 4 * (∫ u, windowMass X κ u ^ 2) - π / 2 * (X * κ * Real.log (1 / κ))|
        ≤ (9 * η + η₁) * (X * κ * Real.log (1 / κ)) := by
      have h := abs_sub_le (π / 4 * (∫ u, windowMass X κ u ^ 2)) (X * fejerInt (montF Z) κ)
        (π / 2 * (X * κ * Real.log (1 / κ)))
      linarith
    have e : π / 4 * (∫ u, windowMass X κ u ^ 2) - π / 2 * (X * κ * Real.log (1 / κ))
        = π / 4 * ((∫ u, windowMass X κ u ^ 2) - 2 * (X * κ * Real.log (1 / κ))) := by ring
    rw [e, abs_mul, abs_of_pos hπ0] at h1
    have h2 : 1 / 2 * |(∫ u, windowMass X κ u ^ 2) - 2 * (X * κ * Real.log (1 / κ))|
        ≤ π / 4 * |(∫ u, windowMass X κ u ^ 2) - 2 * (X * κ * Real.log (1 / κ))| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hW3 : (∫ u, windowMass X κ u ^ 2) ≤ 3 * (X * κ * Real.log (1 / κ)) := by
    have h := (abs_le.mp hW2K).2
    have h9K : 2 * (9 * η + η₁) * (X * κ * Real.log (1 / κ))
        ≤ 1 * (X * κ * Real.log (1 / κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    linarith
  -- G2c backwards: `S ≈ ∫ W_X²`
  have hS0 : 0 ≤ ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2 :=
    integral_nonneg (fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨-, hB⟩ := abs_sub_le_of_sqrt_tri hS0 hR0 hK0.le hη0.le (by linarith) hL2 hW3 hRK
  -- G2d: `S = wVar(X, δ) + t` with `0 ≤ t ≤ ηK`
  have hG := g2d_wVar hX1 hκ0.le
  rw [hexp] at hG
  have hc0 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc (fun y _ => sq_nonneg _)
  have hc1 := integral_Ioc_zero_one_relDelta_sq_le hκ0.le
  have hE := exp_two_mul_le_of_small (show κ ≤ 1 / 50 by linarith)
  have hEpos := Real.exp_pos (2 * κ)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB100 : ((Real.log 4 + 5) * Real.exp (2 * κ)) ^ 2 ≤ 100 := by
    have h1 : (Real.log 4 + 5) * Real.exp (2 * κ) ≤ 8 * (25 / 24) :=
      mul_le_mul (by linarith) hE hEpos.le (by norm_num)
    have h2 : 0 ≤ (Real.log 4 + 5) * Real.exp (2 * κ) := mul_nonneg (by linarith) hEpos.le
    have h3 := mul_le_mul h1 h1 h2 (by norm_num : (0 : ℝ) ≤ 8 * (25 / 24))
    linarith
  have hXi0 : 0 ≤ X⁻¹ := inv_nonneg.mpr hX0.le
  have hterm0 : 0 ≤ (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹ := mul_nonneg hc0 hXi0
  have hterm : (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹
      ≤ η * (X * κ * Real.log (1 / κ)) := by
    calc (∫ y in Ioc (0 : ℝ) 1, relDelta κ y ^ 2) * X⁻¹ ≤ 100 * X⁻¹ :=
          mul_le_mul_of_nonneg_right (hc1.trans hB100) hXi0
      _ ≤ 100 * X⁻¹ * (X * Real.log X * κ) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) hXi0) hk1
      _ = 100 * Real.log X * κ * (X * X⁻¹) := by ring
      _ = 100 * Real.log X * κ := by rw [mul_inv_cancel₀ hX0.ne', mul_one]
      _ ≤ η * X * κ := mul_le_mul_of_nonneg_right hHl hκ0.le
      _ ≤ η * (X * κ * Real.log (1 / κ)) := by
          have h := mul_le_mul_of_nonneg_left hL1 (mul_nonneg (mul_nonneg hη0.le hX0.le) hκ0.le)
          linarith
  -- δ against 2κ: `|Xδ log(1/δ) - 2K| ≤ 3ηK`
  have hconv := delta_log_sub_le hκ0 hκ1 (by rw [hexp]; linarith)
  rw [hexp] at hconv
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD : |X * δ * Real.log (1 / δ) - 2 * (X * κ * Real.log (1 / κ))|
      ≤ 3 * η * (X * κ * Real.log (1 / κ)) := by
    have e : X * δ * Real.log (1 / δ) - 2 * (X * κ * Real.log (1 / κ))
        = X * (δ * Real.log (1 / δ) - 2 * κ * Real.log (1 / κ)) := by ring
    rw [e, abs_mul, abs_of_pos hX0]
    have h1 := mul_le_mul_of_nonneg_left hconv hX0.le
    have h3 : 2 * δ * (X * κ * Real.log (1 / κ)) ≤ 2 * η * (X * κ * Real.log (1 / κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    have h4 : 2 * (X * κ) * (Real.log 2 + 2 * κ) ≤ 2 * (X * κ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (X * κ) * 4 ≤ (X * κ) * (Real.log (1 / κ) * η) :=
      mul_le_mul_of_nonneg_left hηL hXκ
    linarith
  -- the count
  have hK_le : X * κ * Real.log (1 / κ) ≤ X * δ * Real.log (1 / δ) := by
    have h := (abs_le.mp hD).1
    have h3 : 3 * η * (X * κ * Real.log (1 / κ)) ≤ 1 * (X * κ * Real.log (1 / κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    linarith
  have hεK : (31 * η + 2 * η₁) * (X * κ * Real.log (1 / κ))
      ≤ ε * (X * δ * Real.log (1 / δ)) :=
    mul_le_mul (by linarith) hK_le hK0.le hε.le
  have hηK0 : 0 ≤ η * (X * κ * Real.log (1 / κ)) := mul_nonneg hη0.le hK0.le
  obtain ⟨b1, b2⟩ := abs_le.mp hB
  obtain ⟨w1, w2⟩ := abs_le.mp hW2K
  obtain ⟨d1, d2⟩ := abs_le.mp hD
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-! ## The compositions -/

/-- **`GMThm7DirectStatement` from T1 alone** (T2–T3 is `gmFejerToVar_holds`, T4 is
`relVarAsympOn_of_wVar`). -/
theorem gmThm7Direct_of_abelian (hA : GMAbelianStatement) : GMThm7DirectStatement :=
  gmThm7Direct_of_steps hA gmFejerToVar_holds

/-- `GMDirectStatement` from T1 and Montgomery's theorem up to `α = 1`. -/
theorem gmDirect_of_abelian (hA : GMAbelianStatement) (hM : MontgomerySmallAlphaStatement) :
    GMDirectStatement :=
  gmDirect_of_steps hA gmFejerToVar_holds hM

/-- **The converse of the backbone on two stated inputs**: given `GMAbelianStatement` and
`MontgomerySmallAlphaStatement`, for `0 < η < 1`, under RH, `FNearOne 1 (1 + η)` gives
`AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_abelian (hA : GMAbelianStatement)
    (hM : MontgomerySmallAlphaStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne_steps hA gmFejerToVar_holds hM hη0 hη1 hRH hF

end MPCClean

#print axioms MPCClean.sqrt_mul_le_quarter_add
#print axioms MPCClean.abs_sub_le_of_sqrt_tri
#print axioms MPCClean.fv_kappa_range
#print axioms MPCClean.eventually_rpow_neg_lt
#print axioms MPCClean.eventually_rpow_neg_log_four
#print axioms MPCClean.gmFejerToVar_holds
#print axioms MPCClean.gmThm7Direct_of_abelian
#print axioms MPCClean.gmDirect_of_abelian
#print axioms MPCClean.avgPairHyp_of_fNearOne_abelian
