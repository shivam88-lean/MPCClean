import Mathlib
import MPCClean.G2Asymp
import MPCClean.ZetaGrowth

/-!
# Angle 13 step 31 (run 41): G2's assembly, `PrimesToFejerStatement` from three RH inputs

G2 (`PrimesToFejerStatement`, `GMConverseSplit.lean`) is the one named input left in the backbone
`fNearOne_of_avgPair_g2` (`ZetaGrowth.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Runs 34–40 proved its steps one at a time:

* G2a with G2b (`g2a_window_of_explicitFormula`, `G2Explicit.lean`; under RH and
  `ExplicitFormulaLemmaStatement`): for `X ≥ 1`, `κ > 0`, with `P = X I_{f_X}(κ)`,
  `W₂ = ∫ W_X²` and `E = C₁ crudeMaj(κ)/X`, `|P - (π/4) W₂| ≤ E + 2√((π/4) W₂ E)`.
* G2c (`weightRemoval_of_vonKoch`, `G2WeightIntegral.lean`; under RH and `VonKochStatement`):
  `R = ∫ (W_X - a(e^u/X) Δ_κ(e^u))² ≤ C₂ κ² X log⁴ X` for `X ≥ 2`, `0 < κ ≤ 1`, with integrability.
* G2d–G2e (`g2e_holds`, `G2Asymp.lean`; under RH, `SaffariVaughanBoundStatement` and
  `RelVarAsymp A₂`): `S = ∫ a(e^u/X)² Δ_κ(e^u)²` satisfies `|S - 2Xκ log(1/κ)| ≤ ε' Xκ log(1/κ)`
  for large `X`, uniformly on G2's range.

This file joins them.

1. The `L²` triangle inequality on `ℝ` (`abs_sqrt_integral_sq_sub_le`): if `f²`, `g²` and
   `(f - g)²` are integrable, `|√∫f² - √∫g²| ≤ √∫(f - g)²`. Proof: pointwise
   `(u + v)² ≤ (1 + l)v² + (1 + 1/l)u²` (`sq_add_le_weighted`), integrated, then run 36's scalar step
   (`abs_sqrt_sub_le_of_forall_weighted`). Squared form `abs_integral_sq_sub_le`:
   `|∫f² - ∫g²| ≤ R + 2√(∫g² · R)`, `R = ∫(f - g)²`.
2. Weight removal into the main term (`windowSq_sub_main_le`): with `f = W_X` and
   `g = a(e^u/X)Δ_κ(e^u)`, under RH and `VonKochStatement`, `|W₂ - S| ≤ R + 2√(SR)`.
3. Size of the errors on G2's range `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`, with
   `K = Xκ log(1/κ)`: for large `X`, `κ ≤ e⁻¹`, so `log(1/κ) ≥ 1`; `crudeMaj κ ≤ 26 κ log²(1/κ)`
   (`crudeMaj_le_of_small`) and `log(1/κ) ≤ 1/κ ≤ 2X log X`, so `E ≤ 52 C₁ (log X/X) K ≤ η² K`
   (`eventually_const_mul_log_le`); `R ≤ |C₂| κ log⁴ X · Xκ ≤ 2|C₂| X^{-1/A₂} log⁶ X · Xκ ≤ η² K`
   (`eventually_rpow_log_six`).
4. The count (`primesToFejer_of_inputs`): `S ≤ 3K`, so `√(SR) ≤ 2ηK`, `W₂ ≤ 8K` and
   `√((π/4) W₂ E) ≤ 3ηK`; then
   `|P - (π/2)K| ≤ |P - (π/4)W₂| + (π/4)|W₂ - S| + (π/4)|S - 2K| ≤ 12ηK + ε'K ≤ εK`
   with `η = min(1, ε/24)` and `ε' = min(1, ε/2)`. Dividing by `X` gives
   `|I_{f_X}(κ) - (π/2)κ log(1/κ)| ≤ ε κ log(1/κ)`, which is `PrimesToFejerStatement`.
5. The backbone with G2 replaced by its three inputs (`fNearOne_of_avgPair_rhInputs`): RH (inside
   `FNearOne`), `ExplicitFormulaLemmaStatement`, `VonKochStatement`, `SaffariVaughanBoundStatement`
   and `AvgPairHyp η` give `F ≈ 1` on `[1, 1 + η']` for every `0 < η' < η`.

So `PrimesToFejerStatement` is now a theorem conditional on three classical RH inputs, which are
stated, not proved, in this repository (`ExplicitFormulaLemmaStatement`, `MontgomeryInputs.lean`;
`VonKochStatement` and `SaffariVaughanBoundStatement`, `FejerPlancherel.lean`). `RelVarAsymp A₂`
is a hypothesis of `PrimesToFejerStatement` itself, as before. Everything here is classical
(Goldston–Montgomery 1987, Progr. Math. 70; Goldston's notes, arXiv math/0412313, §9; Chan,
arXiv math/0206292, §4), only formalized. Nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The `L²` triangle inequality on `ℝ` -/

/-- **`L²` triangle inequality.** If `f²`, `g²` and `(f - g)²` are integrable on `ℝ`, then
`|√∫f² - √∫g²| ≤ √∫(f - g)²`. -/
theorem abs_sqrt_integral_sq_sub_le {f g : ℝ → ℝ} (hf : Integrable (fun u => f u ^ 2))
    (hg : Integrable (fun u => g u ^ 2)) (hfg : Integrable (fun u => (f u - g u) ^ 2)) :
    |Real.sqrt (∫ u, f u ^ 2) - Real.sqrt (∫ u, g u ^ 2)|
      ≤ Real.sqrt (∫ u, (f u - g u) ^ 2) := by
  have hP : 0 ≤ ∫ u, f u ^ 2 := integral_nonneg (fun u => sq_nonneg _)
  have hQ : 0 ≤ ∫ u, g u ^ 2 := integral_nonneg (fun u => sq_nonneg _)
  have hS : 0 ≤ ∫ u, (f u - g u) ^ 2 := integral_nonneg (fun u => sq_nonneg _)
  refine abs_sqrt_sub_le_of_forall_weighted hP hQ hS (fun l hl => ?_) (fun l hl => ?_)
  · have hint : Integrable (fun u => (1 + l) * g u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2) :=
      (hg.const_mul (1 + l)).add (hfg.const_mul (1 + 1 / l))
    have hpt : ∀ u, f u ^ 2 ≤ (1 + l) * g u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2 := by
      intro u
      have h := sq_add_le_weighted (f u - g u) (g u) hl
      rwa [sub_add_cancel] at h
    calc ∫ u, f u ^ 2 ≤ ∫ u, ((1 + l) * g u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2) :=
          integral_mono hf hint hpt
      _ = (1 + l) * (∫ u, g u ^ 2) + (1 + 1 / l) * ∫ u, (f u - g u) ^ 2 := by
          rw [integral_add (hg.const_mul _) (hfg.const_mul _), integral_const_mul,
            integral_const_mul]
  · have hint : Integrable (fun u => (1 + l) * f u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2) :=
      (hf.const_mul (1 + l)).add (hfg.const_mul (1 + 1 / l))
    have hpt : ∀ u, g u ^ 2 ≤ (1 + l) * f u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2 := by
      intro u
      have h := sq_add_le_weighted (g u - f u) (f u) hl
      have e : (g u - f u) ^ 2 = (f u - g u) ^ 2 := by ring
      rw [sub_add_cancel, e] at h
      exact h
    calc ∫ u, g u ^ 2 ≤ ∫ u, ((1 + l) * f u ^ 2 + (1 + 1 / l) * (f u - g u) ^ 2) :=
          integral_mono hg hint hpt
      _ = (1 + l) * (∫ u, f u ^ 2) + (1 + 1 / l) * ∫ u, (f u - g u) ^ 2 := by
          rw [integral_add (hf.const_mul _) (hfg.const_mul _), integral_const_mul,
            integral_const_mul]

/-- **`L²` triangle inequality, squared form.** Under the same hypotheses, with
`R = ∫(f - g)²`: `|∫f² - ∫g²| ≤ R + 2√(∫g² · R)`. -/
theorem abs_integral_sq_sub_le {f g : ℝ → ℝ} (hf : Integrable (fun u => f u ^ 2))
    (hg : Integrable (fun u => g u ^ 2)) (hfg : Integrable (fun u => (f u - g u) ^ 2)) :
    |(∫ u, f u ^ 2) - ∫ u, g u ^ 2|
      ≤ (∫ u, (f u - g u) ^ 2) + 2 * Real.sqrt ((∫ u, g u ^ 2) * ∫ u, (f u - g u) ^ 2) :=
  abs_sub_le_of_abs_sqrt_sub_le (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
    (abs_sqrt_integral_sq_sub_le hf hg hfg)

/-! ## Weight removal into the main term -/

/-- **Weight removal into the main term.** Under RH and `VonKochStatement` there is `C₂` such that
for `X ≥ 2` and `0 < κ ≤ 1`, with `W₂ = ∫ W_X²`, `S = ∫ a(e^u/X)² Δ_κ(e^u)²` and
`R = ∫ (W_X - a(e^u/X) Δ_κ(e^u))²`: `0 ≤ R ≤ C₂ κ² X log⁴ X` and `|W₂ - S| ≤ R + 2√(SR)`. -/
theorem windowSq_sub_main_le (hVK : VonKochStatement) (hRH : RiemannHypothesis) :
    ∃ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      0 ≤ (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) ∧
      (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
        ≤ C₂ * κ ^ 2 * X * Real.log X ^ 4 ∧
      |(∫ u, windowMass X κ u ^ 2) - ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2|
        ≤ (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
          + 2 * Real.sqrt ((∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2)
            * ∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) := by
  obtain ⟨C₂, hC₂⟩ := weightRemoval_of_vonKoch hVK hRH
  refine ⟨C₂, fun X hX κ hκ0 hκ1 => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨hint, hbd⟩ := hC₂ X hX κ hκ0 hκ1
  have hf := integrable_windowMass_sq hX0 hκ0.le
  have hg0 := integrable_weighted_windowDelta_sq hVK hRH X hX κ hκ0 hκ1
  have hg : Integrable (fun u => (contWeight X (Real.exp u) * windowDelta κ u) ^ 2) := by
    refine hg0.congr (ae_of_all _ (fun u => ?_))
    show contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
      = (contWeight X (Real.exp u) * windowDelta κ u) ^ 2
    ring
  have key : |(∫ u, windowMass X κ u ^ 2)
        - ∫ u, (contWeight X (Real.exp u) * windowDelta κ u) ^ 2|
      ≤ (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
        + 2 * Real.sqrt ((∫ u, (contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
          * ∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) :=
    abs_integral_sq_sub_le (f := windowMass X κ)
      (g := fun u => contWeight X (Real.exp u) * windowDelta κ u) hf hg hint
  have eS : (∫ u, (contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
      = ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2 := by
    refine integral_congr_ae (ae_of_all _ (fun u => ?_))
    show (contWeight X (Real.exp u) * windowDelta κ u) ^ 2
      = contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2
    ring
  rw [eS] at key
  exact ⟨integral_nonneg (fun u => sq_nonneg _), hbd, key⟩

/-! ## Sizes on G2's range -/

/-- For `0 < κ ≤ 1` with `log(1/κ) ≥ 1`: `crudeMaj κ ≤ 26 κ log²(1/κ)`. -/
theorem crudeMaj_le_of_small {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hℓ : 1 ≤ Real.log (1 / κ)) :
    crudeMaj κ ≤ 26 * κ * Real.log (1 / κ) ^ 2 := by
  unfold crudeMaj
  have hpos : 0 < 1 / κ := one_div_pos.mpr hκ0
  have hone : 1 ≤ 1 / κ := one_le_one_div hκ0 hκ1
  have hL0 : 0 ≤ Real.log (1 / κ + 2) := Real.log_nonneg (by linarith)
  have h3 : 1 / κ + 2 ≤ 3 * (1 / κ) := by linarith
  have hLle : Real.log (1 / κ + 2) ≤ Real.log 3 + Real.log (1 / κ) := by
    have h := Real.log_le_log (by linarith) h3
    rwa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hpos.ne'] at h
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hL3 : Real.log (1 / κ + 2) ≤ 3 * Real.log (1 / κ) := by linarith
  have hsq : Real.log (1 / κ + 2) ^ 2 ≤ 9 * Real.log (1 / κ) ^ 2 :=
    calc Real.log (1 / κ + 2) ^ 2 ≤ (3 * Real.log (1 / κ)) ^ 2 := pow_le_pow_left₀ hL0 hL3 2
      _ = 9 * Real.log (1 / κ) ^ 2 := by ring
  have hℓsq : Real.log (1 / κ) ≤ Real.log (1 / κ) ^ 2 := by nlinarith
  have h1sq : 1 ≤ Real.log (1 / κ) ^ 2 := by nlinarith
  have hin : 2 * Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2
      ≤ 26 * Real.log (1 / κ) ^ 2 := by linarith
  have h := mul_le_mul_of_nonneg_left hin hκ0.le
  linarith

/-- For `c > 0` and `D ≥ 0`, eventually `D log X ≤ c X`. -/
theorem eventually_const_mul_log_le {c : ℝ} (hc : 0 < c) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ X in atTop, D * Real.log X ≤ c * X := by
  have hD1 : 0 < D + 1 := by linarith
  have hc' : 0 < c / (D + 1) := div_pos hc hD1
  filter_upwards [Real.isLittleO_log_id_atTop.def hc', eventually_ge_atTop (1 : ℝ)]
    with X hX hX1
  have hX0 : 0 < X := by linarith
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hl : Real.log X ≤ c / (D + 1) * X := by
    have h : ‖Real.log X‖ ≤ c / (D + 1) * ‖X‖ := hX
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_pos hX0] at h
  have h2 : D * Real.log X ≤ D * (c / (D + 1) * X) := mul_le_mul_of_nonneg_left hl hD
  have h3 : D * (c / (D + 1) * X) ≤ c * X := by
    have e : D * (c / (D + 1) * X) = D / (D + 1) * (c * X) := by ring
    have hfrac : D / (D + 1) ≤ 1 := by
      rw [div_le_one hD1]
      linarith
    rw [e]
    exact mul_le_of_le_one_left (mul_pos hc hX0).le hfrac
  linarith

/-- For `A > 0`, `D ≥ 0` and `η > 0`, eventually `D X^{-1/A} log⁶ X ≤ η`. -/
theorem eventually_rpow_log_six {A : ℝ} (hA : 0 < A) {D : ℝ} (hD : 0 ≤ D) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ X in atTop, D * X ^ (-(1 / A)) * Real.log X ^ 6 ≤ η := by
  have hs : 0 < 1 / (6 * A) := one_div_pos.mpr (by linarith)
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (η / (D + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min one_pos (div_pos hη hD1)
  have hc1 : c ≤ 1 := by
    rw [hc]
    exact min_le_left _ _
  have hc2 : c ≤ η / (D + 1) := by
    rw [hc]
    exact min_le_right _ _
  filter_upwards [(isLittleO_log_rpow_atTop hs).def hc0, eventually_ge_atTop (1 : ℝ)]
    with X hX hX1
  have hX0 : 0 < X := by linarith
  have hp : 0 < X ^ (1 / (6 * A)) := Real.rpow_pos_of_pos hX0 _
  have hq : 0 < X ^ (1 / A) := Real.rpow_pos_of_pos hX0 _
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hl : Real.log X ≤ c * X ^ (1 / (6 * A)) := by
    have h : ‖Real.log X‖ ≤ c * ‖X ^ (1 / (6 * A))‖ := hX
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_pos hp] at h
  have e : (X ^ (1 / (6 * A))) ^ 6 = X ^ (1 / A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have h6 : Real.log X ^ 6 ≤ c ^ 6 * X ^ (1 / A) :=
    calc Real.log X ^ 6 ≤ (c * X ^ (1 / (6 * A))) ^ 6 := pow_le_pow_left₀ hl0 hl 6
      _ = c ^ 6 * X ^ (1 / A) := by rw [mul_pow, e]
  have hc6 : c ^ 6 ≤ c := pow_le_of_le_one hc0.le hc1 (by norm_num)
  have hinv : X ^ (-(1 / A)) * X ^ (1 / A) = 1 := by
    rw [Real.rpow_neg hX0.le]
    exact inv_mul_cancel₀ hq.ne'
  have hni : 0 ≤ X ^ (-(1 / A)) := (Real.rpow_pos_of_pos hX0 _).le
  have hfin : D * (η / (D + 1)) ≤ η := by
    have e2 : D * (η / (D + 1)) = D / (D + 1) * η := by ring
    have hfrac : D / (D + 1) ≤ 1 := by
      rw [div_le_one hD1]
      linarith
    rw [e2]
    exact mul_le_of_le_one_left hη.le hfrac
  calc D * X ^ (-(1 / A)) * Real.log X ^ 6
      ≤ D * X ^ (-(1 / A)) * (c ^ 6 * X ^ (1 / A)) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg hD hni)
    _ = D * c ^ 6 * (X ^ (-(1 / A)) * X ^ (1 / A)) := by ring
    _ = D * c ^ 6 := by rw [hinv, mul_one]
    _ ≤ D * (η / (D + 1)) := mul_le_mul_of_nonneg_left (hc6.trans hc2) hD
    _ ≤ η := hfin

/-! ## G2's assembly -/

set_option maxHeartbeats 1600000 in
/-- **G2, `PrimesToFejerStatement`, from three classical RH inputs.**
`ExplicitFormulaLemmaStatement`, `VonKochStatement` and `SaffariVaughanBoundStatement` give
`PrimesToFejerStatement`: under RH, for zero data `Γ`, `A₂ ≥ 1` with `RelVarAsymp A₂` and `ε > 0`,
for all large `X`, every full zero sum `Z = Z(X, ·)` and `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`,
`|∫_{t>0} (sin κt/t)² 4|Z(t)|² dt - (π/2) κ log(1/κ)| ≤ ε κ log(1/κ)`. -/
theorem primesToFejer_of_inputs (hEF : ExplicitFormulaLemmaStatement) (hVK : VonKochStatement)
    (hSV : SaffariVaughanBoundStatement) : PrimesToFejerStatement := by
  intro hRH Γ hΓ A₂ hA hRV ε hε
  have hA0 : 0 < A₂ := by linarith
  obtain ⟨C₁, hC₁, hG2a⟩ := g2a_window_of_explicitFormula hEF hRH Γ hΓ
  obtain ⟨C₂, hG2c⟩ := windowSq_sub_main_le hVK hRH
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min 1 (ε / 2) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (ε / 24) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by
    rw [hε']
    exact lt_min one_pos (by linarith)
  have hε'1 : ε' ≤ 1 := by
    rw [hε']
    exact min_le_left _ _
  have hε'2 : ε' ≤ ε / 2 := by
    rw [hε']
    exact min_le_right _ _
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact min_le_left _ _
  have hη2 : η ≤ ε / 24 := by
    rw [hη]
    exact min_le_right _ _
  have hηsq : 0 < η ^ 2 := pow_pos hη0 2
  obtain ⟨X₁, hX₁⟩ := g2e_holds hA hRH hSV hRV ε' hε'0
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (((((eventually_ge_atTop X₁).and (eventually_ge_atTop (3 : ℝ))).and
      (eventually_small_range hA0 (Real.exp_pos (-1)))).and
      (eventually_rpow_log_six hA0 (mul_nonneg two_pos.le (abs_nonneg C₂)) hηsq)).and
      (eventually_const_mul_log_le hηsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 52) hC₁)))
  refine ⟨X₀, fun X hX Z hZ κ hκ1 hκ2 => ?_⟩
  obtain ⟨⟨⟨⟨hXX₁, hX3⟩, hsmall⟩, hrl⟩, hcl⟩ := hX₀ X hX
  -- the range
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX2 : 2 ≤ X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hXl : 0 < 2 * X * Real.log X := mul_pos (mul_pos two_pos hX0) hlX
  have hκ0 : 0 < κ := lt_of_lt_of_le (inv_pos.mpr hXl) hκ1
  have hq0 : 0 ≤ X ^ (-(1 / A₂)) := (Real.rpow_pos_of_pos hX0 _).le
  have hκe : κ ≤ Real.exp (-1) := by
    have h0 : 0 ≤ X ^ (-(1 / A₂)) * Real.log X ^ 2 := mul_nonneg hq0 (sq_nonneg _)
    linarith
  have he1 : Real.exp (-1) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    rwa [Real.exp_zero] at h
  have hκ1' : κ ≤ 1 := hκe.trans he1
  have hℓ1 : 1 ≤ Real.log (1 / κ) := by
    have he : Real.exp 1 ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h := mul_le_mul_of_nonneg_left hκe (Real.exp_pos 1).le
      rw [← Real.exp_add, show (1 : ℝ) + -1 = 0 by norm_num, Real.exp_zero] at h
      exact h
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hℓ0 : 0 ≤ Real.log (1 / κ) := by linarith
  have hiκ : 1 / κ ≤ 2 * X * Real.log X := by
    rw [div_le_iff₀ hκ0]
    have h := mul_le_mul_of_nonneg_left hκ1 hXl.le
    rw [mul_inv_cancel₀ hXl.ne'] at h
    linarith
  have hℓX : Real.log (1 / κ) ≤ 2 * X * Real.log X := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hκ0)
    linarith
  have hK0 : 0 < X * κ * Real.log (1 / κ) := mul_pos (mul_pos hX0 hκ0) (by linarith)
  -- the three inputs on this range
  have hG2e := hX₁ X hXX₁ κ hκ1 hκ2
  obtain ⟨hR0, hRle, hL2⟩ := hG2c X hX2 κ hκ0 hκ1'
  have hG2a' := hG2a X hX1 Z hZ κ hκ0
  have hW0 : 0 ≤ ∫ u, windowMass X κ u ^ 2 := integral_nonneg (fun u => sq_nonneg _)
  have hS0 : 0 ≤ ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2 :=
    integral_nonneg (fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hE0 : 0 ≤ C₁ * crudeMaj κ / X :=
    div_nonneg (mul_nonneg hC₁ (crudeMaj_nonneg hκ0)) hX0.le
  -- the explicit-formula error is small: E ≤ η² K
  have hEK : C₁ * crudeMaj κ / X ≤ η ^ 2 * (X * κ * Real.log (1 / κ)) := by
    rw [div_le_iff₀ hX0]
    have h1 : C₁ * crudeMaj κ ≤ C₁ * (26 * κ * Real.log (1 / κ) ^ 2) :=
      mul_le_mul_of_nonneg_left (crudeMaj_le_of_small hκ0 hκ1' hℓ1) hC₁
    have h2 : κ * Real.log (1 / κ) * Real.log (1 / κ)
        ≤ κ * Real.log (1 / κ) * (2 * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hℓX (mul_nonneg hκ0.le hℓ0)
    have h3 : 26 * C₁ * (κ * Real.log (1 / κ) * Real.log (1 / κ))
        ≤ 26 * C₁ * (κ * Real.log (1 / κ) * (2 * X * Real.log X)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hC₁)
    have h4 : 52 * C₁ * Real.log X * (X * κ * Real.log (1 / κ))
        ≤ η ^ 2 * X * (X * κ * Real.log (1 / κ)) := mul_le_mul_of_nonneg_right hcl hK0.le
    linarith
  -- weight removal is small: R ≤ η² K
  have hRK : (∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2)
      ≤ η ^ 2 * (X * κ * Real.log (1 / κ)) := by
    have hm : 0 ≤ κ ^ 2 * X * Real.log X ^ 4 :=
      mul_nonneg (mul_nonneg (sq_nonneg κ) hX0.le) (pow_nonneg hlX.le 4)
    have h1 : C₂ * (κ ^ 2 * X * Real.log X ^ 4) ≤ |C₂| * (κ ^ 2 * X * Real.log X ^ 4) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₂) hm
    have hc4 : 0 ≤ |C₂| * Real.log X ^ 4 := mul_nonneg (abs_nonneg _) (pow_nonneg hlX.le 4)
    have h2 : |C₂| * Real.log X ^ 4 * κ
        ≤ |C₂| * Real.log X ^ 4 * (2 * X ^ (-(1 / A₂)) * Real.log X ^ 2) :=
      mul_le_mul_of_nonneg_left hκ2 hc4
    have h3 : |C₂| * Real.log X ^ 4 * κ ≤ η ^ 2 := by linarith
    have hXκ : 0 ≤ X * κ := (mul_pos hX0 hκ0).le
    have h4 : |C₂| * Real.log X ^ 4 * κ * (X * κ) ≤ η ^ 2 * (X * κ) :=
      mul_le_mul_of_nonneg_right h3 hXκ
    have h5 : η ^ 2 * (X * κ) * 1 ≤ η ^ 2 * (X * κ) * Real.log (1 / κ) :=
      mul_le_mul_of_nonneg_left hℓ1 (mul_nonneg hηsq.le hXκ)
    linarith
  -- abbreviations
  set S := ∫ u, contWeight X (Real.exp u) ^ 2 * windowDelta κ u ^ 2 with hSdef
  set R := ∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2
    with hRdef
  set W2 := ∫ u, windowMass X κ u ^ 2 with hW2def
  set E := C₁ * crudeMaj κ / X with hEdef
  -- products used in the count
  have hε'K : ε' * (X * κ * Real.log (1 / κ)) ≤ ε / 2 * (X * κ * Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_right hε'2 hK0.le
  have hε'K1 : ε' * (X * κ * Real.log (1 / κ)) ≤ 1 * (X * κ * Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_right hε'1 hK0.le
  have hηK : η * (X * κ * Real.log (1 / κ)) ≤ ε / 24 * (X * κ * Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_right hη2 hK0.le
  have hη2K : η ^ 2 * (X * κ * Real.log (1 / κ)) ≤ η * (X * κ * Real.log (1 / κ)) := by
    have h : η ^ 2 ≤ η := by
      rw [sq]
      exact mul_le_of_le_one_left hη0.le hη1
    exact mul_le_mul_of_nonneg_right h hK0.le
  have hηK1 : η * (X * κ * Real.log (1 / κ)) ≤ 1 * (X * κ * Real.log (1 / κ)) :=
    mul_le_mul_of_nonneg_right hη1 hK0.le
  have hηK0 : 0 ≤ η * (X * κ * Real.log (1 / κ)) := mul_nonneg hη0.le hK0.le
  obtain ⟨hG2e1, hG2e2⟩ := abs_le.mp hG2e
  have hS3 : S ≤ 3 * (X * κ * Real.log (1 / κ)) := by linarith
  -- √(S R) ≤ 2ηK
  have hSR : Real.sqrt (S * R) ≤ 2 * η * (X * κ * Real.log (1 / κ)) := by
    have h1 : S * R ≤ (3 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ))) :=
      mul_le_mul hS3 hRK hR0 (by linarith)
    have h2 : (3 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ)))
        ≤ (2 * η * (X * κ * Real.log (1 / κ))) ^ 2 := by
      have e : (2 * η * (X * κ * Real.log (1 / κ))) ^ 2
          = (3 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ)))
            + (η * (X * κ * Real.log (1 / κ))) ^ 2 := by ring
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc Real.sqrt (S * R) ≤ Real.sqrt ((2 * η * (X * κ * Real.log (1 / κ))) ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans h2)
      _ = 2 * η * (X * κ * Real.log (1 / κ)) := Real.sqrt_sq (by linarith)
  have hW8 : W2 ≤ 8 * (X * κ * Real.log (1 / κ)) := by
    have h := (abs_le.mp hL2).2
    linarith
  have hπ0 : 0 < π / 4 := by positivity
  have hπ1 : π / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have hQ8 : π / 4 * W2 ≤ 8 * (X * κ * Real.log (1 / κ)) := by
    have h : π / 4 * W2 ≤ W2 := mul_le_of_le_one_left hW0 hπ1
    linarith
  -- √((π/4) W₂ E) ≤ 3ηK
  have hQE : Real.sqrt (π / 4 * W2 * E) ≤ 3 * η * (X * κ * Real.log (1 / κ)) := by
    have h1 : π / 4 * W2 * E
        ≤ (8 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ))) :=
      mul_le_mul hQ8 hEK hE0 (by linarith)
    have h2 : (8 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ)))
        ≤ (3 * η * (X * κ * Real.log (1 / κ))) ^ 2 := by
      have e : (3 * η * (X * κ * Real.log (1 / κ))) ^ 2
          = (8 * (X * κ * Real.log (1 / κ))) * (η ^ 2 * (X * κ * Real.log (1 / κ)))
            + (η * (X * κ * Real.log (1 / κ))) ^ 2 := by ring
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc Real.sqrt (π / 4 * W2 * E) ≤ Real.sqrt ((3 * η * (X * κ * Real.log (1 / κ))) ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans h2)
      _ = 3 * η * (X * κ * Real.log (1 / κ)) := Real.sqrt_sq (by linarith)
  -- the triangle inequalities
  have hT1 : |π / 4 * W2 - π / 4 * S| ≤ |W2 - S| := by
    rw [← mul_sub, abs_mul, abs_of_pos hπ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hπ1
  have hT2 : |π / 4 * S - π / 2 * (X * κ * Real.log (1 / κ))|
      ≤ |S - 2 * X * κ * Real.log (1 / κ)| := by
    have e : π / 4 * S - π / 2 * (X * κ * Real.log (1 / κ))
        = π / 4 * (S - 2 * X * κ * Real.log (1 / κ)) := by ring
    rw [e, abs_mul, abs_of_pos hπ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hπ1
  have hT := abs_sub_le (X * fejerInt (montF Z) κ) (π / 4 * W2)
    (π / 2 * (X * κ * Real.log (1 / κ)))
  have hT' := abs_sub_le (π / 4 * W2) (π / 4 * S) (π / 2 * (X * κ * Real.log (1 / κ)))
  have hfin : |X * fejerInt (montF Z) κ - π / 2 * (X * κ * Real.log (1 / κ))|
      ≤ ε * (X * κ * Real.log (1 / κ)) := by
    linarith
  have e1 : X * fejerInt (montF Z) κ - π / 2 * (X * κ * Real.log (1 / κ))
      = X * (fejerInt (montF Z) κ - π / 2 * κ * Real.log (1 / κ)) := by ring
  have e2 : ε * (X * κ * Real.log (1 / κ)) = X * (ε * κ * Real.log (1 / κ)) := by ring
  rw [e1, e2, abs_mul, abs_of_pos hX0] at hfin
  exact le_of_mul_le_mul_left hfin hX0

/-! ## The backbone with G2 replaced by its three inputs -/

/-- **The backbone from RH inputs.** For `0 < η < 1`, `ExplicitFormulaLemmaStatement`,
`VonKochStatement`, `SaffariVaughanBoundStatement` and the open hypothesis `AvgPairHyp η` give
`F ≈ 1` on `[1, 1 + η']` (RH is a hypothesis inside `FNearOne`) for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_rhInputs (hEF : ExplicitFormulaLemmaStatement)
    (hVK : VonKochStatement) (hSV : SaffariVaughanBoundStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_g2 (primesToFejer_of_inputs hEF hVK hSV) hη0 hη1 hP

end MPCClean

#print axioms MPCClean.abs_sqrt_integral_sq_sub_le
#print axioms MPCClean.abs_integral_sq_sub_le
#print axioms MPCClean.windowSq_sub_main_le
#print axioms MPCClean.crudeMaj_le_of_small
#print axioms MPCClean.eventually_const_mul_log_le
#print axioms MPCClean.eventually_rpow_log_six
#print axioms MPCClean.primesToFejer_of_inputs
#print axioms MPCClean.fNearOne_of_avgPair_rhInputs
