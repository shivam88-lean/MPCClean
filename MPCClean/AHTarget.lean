import MPCClean.PCCStatement

/-!
# Sanity check on angle 8's target: PCC implies it

`AHRefutationTarget c` (in `PCCStatement.lean`) asks for `∫₁² (2 - α) F(α, T) dα ≥ 1/3 + c`
for all large `T`. This file proves that the strong form of the pair correlation conjecture
implies the target for every `c < 1/6`, since `F → 1` uniformly on `[1, 2]` and
`∫₁² (2 - α) dα = 1/2`. It checks that the Lean statement of the target points the right way;
it is not evidence for PCC.
-/

namespace MPCClean

/-- `F(α, T)` is continuous in `α` (a finite sum of cosines). -/
theorem montgomeryF_continuous (Γ : Multiset ℝ) (T : ℝ) :
    Continuous (fun α => montgomeryF Γ T α) := by
  unfold montgomeryF
  apply Continuous.mul continuous_const
  apply continuous_multiset_sum
  intro p _
  fun_prop

/-- `∫₁² (2 - α) dα = 1/2`, the PCC value of the target integral. -/
theorem integral_two_sub : ∫ α in (1 : ℝ)..2, (2 - α) = 1 / 2 := by
  have h : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun α : ℝ => 2 * α - α ^ 2 / 2) (2 - x) x := by
    intro x _
    have h1 : HasDerivAt (fun α : ℝ => 2 * α - α ^ 2 / 2)
        (2 * 1 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert h1 using 1
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => 2 - α).intervalIntegrable 1 2)]
  norm_num

/-- SPC (Montgomery's conjecture in its strong form) implies angle 8's target for every
`c < 1/6`. -/
theorem spc_implies_AHRefutationTarget (hSPC : SPC) {c : ℝ} (hc : c < 1 / 6) :
    AHRefutationTarget c := by
  intro hRH Γ hΓ
  have hε : (0 : ℝ) < 1 / 3 - 2 * c := by linarith
  obtain ⟨T₀, hT₀⟩ := hSPC.2 2 hRH Γ hΓ (1 / 3 - 2 * c) hε
  refine ⟨T₀, fun T hT => ?_⟩
  have hcont := montgomeryF_continuous (Γ T) T
  have hmono : ∫ α in (1 : ℝ)..2, (1 - (1 / 3 - 2 * c)) * (2 - α)
      ≤ ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF (Γ T) T α := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun α : ℝ => (1 - (1 / 3 - 2 * c)) * (2 - α)).intervalIntegrable 1 2
    · exact (Continuous.mul (by fun_prop : Continuous fun α : ℝ => 2 - α) hcont).intervalIntegrable 1 2
    · intro α hα
      have h1 := hT₀ T hT α hα
      have h2 : 0 ≤ 2 - α := by linarith [hα.2]
      have h3 : 1 - (1 / 3 - 2 * c) ≤ montgomeryF (Γ T) T α := by
        linarith [(abs_le.mp h1).1]
      calc (1 - (1 / 3 - 2 * c)) * (2 - α) = (2 - α) * (1 - (1 / 3 - 2 * c)) := by ring
        _ ≤ (2 - α) * montgomeryF (Γ T) T α := mul_le_mul_of_nonneg_left h3 h2
  rw [intervalIntegral.integral_const_mul, integral_two_sub] at hmono
  linarith

end MPCClean

#print axioms MPCClean.montgomeryF_continuous
#print axioms MPCClean.integral_two_sub
#print axioms MPCClean.spc_implies_AHRefutationTarget
