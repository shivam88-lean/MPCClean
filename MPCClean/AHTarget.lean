import MPCClean.PCCStatement
import MPCClean.AHWitness

/-!
# Sanity check on angle 8's target: PCC implies it

`AHRefutationTarget c` (in `PCCStatement.lean`) asks for `∫₁² (2 - α) F(α, T) dα ≥ 1/3 + c`
for all large `T`. This file proves that the strong form of the pair correlation conjecture
implies the target for every `c < 1/6`, since `F → 1` uniformly on `[1, 2]` and
`∫₁² (2 - α) dα = 1/2`. It checks that the Lean statement of the target points the right way;
it is not evidence for PCC.

It also states the multiplicity-proof form of the test, `AHOffDiagTarget`: the normalized
`K₂` pair sum over pairs at normalized distance at least `η`. On RH and Montgomery's theorem,
with `η → 0` after `T → ∞`, this is `∫₁² (2 - α) F dα - 1/3 - 2(P₀ - 1)`, where `P₀` counts
coincident and nearly coincident pairs. For each fixed `η > 0` it tends to `0` under AH-Pairs,
multiple and nearly coincident zeros allowed (Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh,
arXiv 2508.10857, Thm 3 and Remark 1), and to `1/6 - O(η³)` under PCC. Those facts are not
formalized here.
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
    norm_num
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

/-- The normalized `K₂` pair sum over pairs at normalized distance at least `η`,
`(T/2π · log T)⁻¹ ∑_{|γ - γ'| log T / 2π ≥ η} K₂((γ - γ') log T / 2π) w(γ - γ')`. -/
noncomputable def offDiagK2 (η : ℝ) (Γ : Multiset ℝ) (T : ℝ) : ℝ :=
  (T / (2 * Real.pi) * Real.log T)⁻¹ *
    (((Γ ×ˢ Γ).filter (fun p : ℝ × ℝ => η ≤ |p.1 - p.2| * Real.log T / (2 * Real.pi))).map
      (fun p : ℝ × ℝ => K2 ((p.1 - p.2) * Real.log T / (2 * Real.pi)) * mWeight (p.1 - p.2))).sum

/-- The gapped off-diagonal sum is nonnegative (each term is), for `T ≥ 1`. -/
theorem offDiagK2_nonneg (η : ℝ) (Γ : Multiset ℝ) {T : ℝ} (hT : 1 ≤ T) :
    0 ≤ offDiagK2 η Γ T := by
  unfold offDiagK2
  apply mul_nonneg
  · have h1 : 0 ≤ Real.log T := Real.log_nonneg hT
    have h2 : 0 ≤ T / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
    exact inv_nonneg.mpr (mul_nonneg h2 h1)
  · apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hy
    exact mul_nonneg (K2_nonneg _) (by unfold mWeight; positivity)

/-- Angle 8's target in multiplicity-proof form (run 5): under RH, for some gap `η > 0`, the
gapped off-diagonal `K₂` sum is at least `c` for arbitrarily large `T`. For fixed `c > 0` this
refutes AH-Pairs, multiple and nearly coincident zeros allowed. Statement only. -/
def AHOffDiagTarget (c : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ η > 0, Filter.Frequently (fun T => c ≤ offDiagK2 η (Γ T) T) Filter.atTop

/-- The weakest form of angle 8's one-number test that still refutes AH (simple-zero form): the
bound `∫₁² (2 - α) F ≥ 1/3 + c` for arbitrarily large `T`, rather than for all large `T`.
Statement only. Run 7's review: the "for all large `T`" form, with RH for `ζ` as the only
hypothesis, would also rule out a sequence of Landau–Siegel zeros (Heath-Brown; Walker,
arXiv 2101.04418, §5), so this is the form to aim at. -/
def AHRefutationTargetFreq (c : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      Filter.Frequently
        (fun T => 1 / 3 + c ≤ ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF (Γ T) T α) Filter.atTop

/-- The eventual target implies the frequent one. -/
theorem AHRefutationTarget.freq {c : ℝ} (h : AHRefutationTarget c) : AHRefutationTargetFreq c := by
  intro hRH Γ hΓ
  obtain ⟨T₀, hT₀⟩ := h hRH Γ hΓ
  exact (Filter.eventually_atTop.mpr ⟨T₀, hT₀⟩).frequently

end MPCClean

#print axioms MPCClean.AHRefutationTarget.freq
#print axioms MPCClean.offDiagK2_nonneg
#print axioms MPCClean.montgomeryF_continuous
#print axioms MPCClean.integral_two_sub
#print axioms MPCClean.spc_implies_AHRefutationTarget
