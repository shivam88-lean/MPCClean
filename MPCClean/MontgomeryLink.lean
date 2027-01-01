import Mathlib
import MPCClean.GMAbelian
import MPCClean.TailAsymptotic
import MPCClean.CMRLower

/-!
# Montgomery's theorem on `[δ, 1]` from its `[0, 1]` form (run 75, angle 16 step 10)

The repository states Montgomery's theorem twice:

* `MontgomeryFullStatement` (`TailAsymptotic.lean`): under RH,
  `F(α) = α + T^{-2α} log T (1 + o(1)) + o(1)` uniformly for `0 ≤ α ≤ 1`, in the form
  `|F - (α + E)| ≤ ε (1 + E)` with `E = exp(-2α log T) log T`. Angle 4's long-average bounds
  (`CMRBound.lean`, `CMRLower.lean`) take it as their input.
* `MontgomerySmallAlphaStatement` (`PCCStatement.lean`): under RH, `F(α) = α + o(1)` uniformly on
  `[δ, 1]` for each `δ > 0`. Since run 74 it is the one stated input of the converse of the
  backbone (`avgPairHyp_of_fNearOne_small`, `GMAbelian.lean`).

This file derives the second from the first: for `α ≥ δ`, `0 ≤ E ≤ T^{-2δ} log T → 0`, and
`|F - α| ≤ ε(1 + E) + E` (`montgomerySmallAlpha_of_full`). So the converse of the backbone and the
equivalence with the forward backbone rest on the one stated input `MontgomeryFullStatement`, and
angle 4's window on it and `ZeroCountAsymptoticStatement` (Riemann–von Mangoldt, not proved here).

Both statements are the Goldston–Montgomery 1987 form of Montgomery's 1973 theorem, uniform up to
`α = 1`: Goldston's notes (arXiv math/0412313) state Theorem 1 for `0 ≤ α ≤ 1 - ε` (eq. 4.10) and
reach `[0, 1]` (eq. 4.11) by one remark, that a sieve bound for prime twins (Goldston–Montgomery
1987) improves the error `O(x log x)` in eq. 4.7 to `O(x)`. `EndpointGap.lean` starts on that
endpoint. The step here is elementary; it bears on nothing past `α = 1`.
-/

open Filter

namespace MPCClean

/-- For `δ > 0` and `η > 0`, for all large `T`, every `α ≥ δ` has
`0 ≤ exp(-2α log T) · log T ≤ η`. -/
theorem eventually_tail_term_small {δ : ℝ} (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ∀ α : ℝ, δ ≤ α →
      0 ≤ Real.exp (-(2 * α * Real.log T)) * Real.log T ∧
        Real.exp (-(2 * α * Real.log T)) * Real.log T ≤ η := by
  have h := eventually_rpow_neg_log_four (show (0 : ℝ) < 2 * δ by linarith) zero_le_one hη
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with T hT hTe α hα
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hl1 : 1 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hTe
    rwa [Real.log_exp] at h1
  have hl0 : 0 ≤ Real.log T := by linarith
  have hexp : Real.exp (-(2 * α * Real.log T)) ≤ T ^ (-(2 * δ)) := by
    rw [Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr
    have hm : δ * Real.log T ≤ α * Real.log T := mul_le_mul_of_nonneg_right hα hl0
    linarith
  have hp : Real.log T ≤ Real.log T ^ 4 := by
    calc Real.log T = Real.log T ^ 1 := (pow_one _).symm
      _ ≤ Real.log T ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  have hq : 0 ≤ T ^ (-(2 * δ)) := (Real.rpow_pos_of_pos hT0 _).le
  refine ⟨mul_nonneg (Real.exp_pos _).le hl0, ?_⟩
  calc Real.exp (-(2 * α * Real.log T)) * Real.log T
      ≤ T ^ (-(2 * δ)) * Real.log T := mul_le_mul_of_nonneg_right hexp hl0
    _ ≤ T ^ (-(2 * δ)) * Real.log T ^ 4 := mul_le_mul_of_nonneg_left hp hq
    _ = 1 * T ^ (-(2 * δ)) * Real.log T ^ 4 := by ring
    _ ≤ η := hT

/-- **Montgomery's theorem on `[δ, 1]` from its `[0, 1]` form**:
`MontgomeryFullStatement → MontgomerySmallAlphaStatement`. -/
theorem montgomerySmallAlpha_of_full (hM : MontgomeryFullStatement) :
    MontgomerySmallAlphaStatement := by
  intro δ hδ hRH Γ hΓ ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨T₀, hT₀⟩ := hM hRH Γ hΓ (min 1 (ε / 3)) (lt_min one_pos hε3)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (eventually_tail_term_small hδ hε3)
  refine ⟨max T₀ T₁, fun T hT α hα => ?_⟩
  obtain ⟨hE0, hEle⟩ := hT₁ T (le_trans (le_max_right _ _) hT) α hα.1
  have hF := hT₀ T (le_trans (le_max_left _ _) hT) α ⟨le_trans hδ.le hα.1, hα.2⟩
  have hm1 : min 1 (ε / 3) ≤ 1 := min_le_left _ _
  have hm3 : min 1 (ε / 3) ≤ ε / 3 := min_le_right _ _
  have hmE : min 1 (ε / 3) * (Real.exp (-(2 * α * Real.log T)) * Real.log T)
      ≤ Real.exp (-(2 * α * Real.log T)) * Real.log T := mul_le_of_le_one_left hE0 hm1
  have hsplit : montgomeryF (Γ T) T α - α
      = (montgomeryF (Γ T) T α - (α + Real.exp (-(2 * α * Real.log T)) * Real.log T))
        + Real.exp (-(2 * α * Real.log T)) * Real.log T := by ring
  have htri := abs_add_le
    (montgomeryF (Γ T) T α - (α + Real.exp (-(2 * α * Real.log T)) * Real.log T))
    (Real.exp (-(2 * α * Real.log T)) * Real.log T)
  rw [abs_of_nonneg hE0] at htri
  rw [hsplit]
  linarith

/-- The interior form too, as a consistency check: `MontgomeryFullStatement` gives Montgomery's
theorem on `[δ, 1 - η]`. -/
theorem montgomeryInterior_of_full (hM : MontgomeryFullStatement) :
    MontgomeryInteriorStatement :=
  montgomeryInterior_of_smallAlpha (montgomerySmallAlpha_of_full hM)

/-- `GMDirectStatement` from `MontgomeryFullStatement` alone. -/
theorem gmDirect_of_full (hM : MontgomeryFullStatement) : GMDirectStatement :=
  gmDirect_of_small (montgomerySmallAlpha_of_full hM)

/-- **The converse of the backbone on `MontgomeryFullStatement`**: for `0 < η < 1`, under RH,
`FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_full (hM : MontgomeryFullStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne_small (montgomerySmallAlpha_of_full hM) hη0 hη1 hRH hF

/-- **The two directions together, on one stated input**: given `MontgomeryFullStatement`, under
RH, `AvgPairHyp η` holds for some `η ∈ (0, 1)` if and only if `F ≈ 1` holds on `[1, 1 + η]` for
some `η ∈ (0, 1)`. The forward direction (`fNearOne_of_avgPairHyp`) needs no stated input. -/
theorem exists_avgPairHyp_iff_exists_fNearOne_full (hM : MontgomeryFullStatement)
    (hRH : RiemannHypothesis) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, AvgPairHyp η) ↔ (∃ η ∈ Set.Ioo (0 : ℝ) 1, FNearOne 1 (1 + η)) :=
  exists_avgPairHyp_iff_exists_fNearOne (gmDirect_of_full hM) hRH

/-- Angle 4's window and the converse from the same two stated inputs: `ZeroCountAsymptoticStatement`
and `MontgomeryFullStatement` give `AvgLowerBound (11/12)`, `AvgUpperBound (4/3)` and
`GMDirectStatement`. -/
theorem window_and_converse_of_full (hN : ZeroCountAsymptoticStatement)
    (hM : MontgomeryFullStatement) :
    (AvgLowerBound (11 / 12) ∧ AvgUpperBound (4 / 3)) ∧ GMDirectStatement :=
  ⟨avgWindow_two_sided hN hM, gmDirect_of_full hM⟩

end MPCClean

#print axioms MPCClean.eventually_tail_term_small
#print axioms MPCClean.montgomerySmallAlpha_of_full
#print axioms MPCClean.montgomeryInterior_of_full
#print axioms MPCClean.gmDirect_of_full
#print axioms MPCClean.avgPairHyp_of_fNearOne_full
#print axioms MPCClean.exists_avgPairHyp_iff_exists_fNearOne_full
#print axioms MPCClean.window_and_converse_of_full
