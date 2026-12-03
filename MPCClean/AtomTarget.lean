import MPCClean.PCCStatement
import MPCClean.AHTarget

/-!
# Angle 9: the atom of `F` at `α = 2`

Under RH and AH-Pairs (multiple zeros allowed), Montgomery's `F` has mass `1` at `α = 2`:
`∫_{2-λ}^{2+λ} F = 1 + O(λ²) + error terms` (Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh,
arXiv 2508.10857, Lemma 6(i) and Thm 3; Baluyot, J. Number Theory 2016, Cor. 1.1, under RH, his
form of AH and `N*(T) ~ 1`). So for a fixed bump `0 ≤ φ ≤ 1` supported in `[2 - ε, 2 + ε]` with
`φ 2 = 1`, AH-Pairs gives `liminf ∫ φ F ≥ 1` (from `F ≥ 0` and Lemma 6(i)); for Lipschitz `φ`
and `ε < 1` the limit is `1 + ∫ |α - 2| φ` (Thm 3, eq. (2.12)). PCC gives at most `2ε`.
Angle 9's target is `∫ φ F ≤ 1 - c` for arbitrarily large `T`, with `c > 0`; the bundled
form is `AtomTargetHolds`. Those AH facts are not formalized here.

This file proves:

* `critOrder_ne_zero_iff`: the zero data count exactly the zeros `1/2 + iγ` with `0 < γ ≤ T`
  (the converse direction needs that `ζ` is not locally zero, from the identity theorem on the
  connected set `ℂ \ {1}`);
* `spc_implies_AtomTarget`: SPC implies angle 9's target for every bump and every `c < 1 - 2ε`,
  and `spc_implies_AtomTargetHolds`: SPC implies the bundled target with `c > 0` (sanity checks
  that the target points the right way; not evidence for PCC);
* `triBump_isAtomBump`: the triangle bump satisfies the bump conditions;
* `montgomeryF_add_two_of_halfInt`, `atomWindow_eq_of_halfInt`: an exact-lattice toy model.
  For a finite multiset whose normalized differences `(γ - γ') log T / 2π` all lie in `½ℤ`,
  `F(α + 2, T) = F(α, T)` for every `α`, weight included, so a window at `α = 2` sees what the
  window at `α = 0` sees. This is only the 2π-periodicity of `cos`. The actual zero data satisfy
  the hypothesis for at most countably many `T`, so it never applies to the target; under AH only
  window masses, not pointwise values, are periodic in the limit.
-/

namespace MPCClean

open Real

/-- `1/2 + iγ` is never the pole `s = 1`. -/
theorem critPt_ne_one (γ : ℝ) : critPt γ ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [critPt, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h'

/-- `ζ` is analytic on a neighbourhood of every point of `ℂ \ {1}`. -/
theorem riemannZeta_analyticOnNhd : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs)).differentiableWithinAt

/-- `ζ` is not locally zero at any `s ≠ 1`: its order of vanishing there is finite. Identity
theorem on the connected set `ℂ \ {1}`, using `ζ(0) = -1/2 ≠ 0`. -/
theorem riemannZeta_analyticOrderAt_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have hU : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 1
  have h0 : analyticOrderAt riemannZeta (0 : ℂ) ≠ ⊤ := by
    have h00 : analyticOrderAt riemannZeta (0 : ℂ) = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (by rw [riemannZeta_zero]; norm_num))
    rw [h00]
    simp
  have key := (riemannZeta_analyticOnNhd.exists_analyticOrderAt_ne_top_iff_forall hU).mp
    ⟨⟨0, by simp⟩, h0⟩
  exact key ⟨s, Set.mem_compl_singleton_iff.mpr hs⟩

/-- The zero data count exactly the critical-line zeros with ordinate in `(0, T]`:
`critOrder T γ ≠ 0` iff `0 < γ ≤ T` and `ζ(1/2 + iγ) = 0`. -/
theorem critOrder_ne_zero_iff (T γ : ℝ) :
    critOrder T γ ≠ 0 ↔ 0 < γ ∧ γ ≤ T ∧ riemannZeta (critPt γ) = 0 := by
  constructor
  · intro h
    unfold critOrder at h
    by_cases hγ : 0 < γ ∧ γ ≤ T
    · rw [if_pos hγ] at h
      exact ⟨hγ.1, hγ.2, apply_eq_zero_of_analyticOrderNatAt_ne_zero h⟩
    · rw [if_neg hγ] at h
      exact absurd rfl h
  · rintro ⟨h0, hT, hz⟩
    unfold critOrder
    rw [if_pos ⟨h0, hT⟩]
    have hne1 : critPt γ ≠ 1 := critPt_ne_one γ
    have han : AnalyticAt ℂ riemannZeta (critPt γ) :=
      riemannZeta_analyticOnNhd _ (Set.mem_compl_singleton_iff.mpr hne1)
    have htop : analyticOrderAt riemannZeta (critPt γ) ≠ ⊤ :=
      riemannZeta_analyticOrderAt_ne_top hne1
    have hord : analyticOrderAt riemannZeta (critPt γ) ≠ 0 :=
      han.analyticOrderAt_ne_zero.mpr hz
    intro hnat
    apply hord
    rw [← Nat.cast_analyticOrderNatAt htop, hnat, Nat.cast_zero]

/-- A bump at `α = 2` of half-width `ε`: continuous, `0 ≤ φ ≤ 1`, `φ 2 = 1`, and `φ = 0` off
`[2 - ε, 2 + ε]`. -/
def IsAtomBump (ε : ℝ) (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ (∀ α, 0 ≤ φ α ∧ φ α ≤ 1) ∧ φ 2 = 1 ∧ ∀ α, φ α ≠ 0 → |α - 2| ≤ ε

/-- The triangle bump `max 0 (1 - |α - 2| / ε)`. -/
noncomputable def triBump (ε : ℝ) (α : ℝ) : ℝ := max 0 (1 - |α - 2| / ε)

/-- The triangle bump is a bump at `α = 2`, so `IsAtomBump ε` is satisfiable for `ε > 0`. -/
theorem triBump_isAtomBump {ε : ℝ} (hε : 0 < ε) : IsAtomBump ε (triBump ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold triBump
    exact Continuous.max continuous_const
      (Continuous.sub continuous_const
        (Continuous.div_const (Continuous.abs (Continuous.sub continuous_id continuous_const)) ε))
  · intro α
    unfold triBump
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have : 0 ≤ |α - 2| / ε := div_nonneg (abs_nonneg _) hε.le
    linarith
  · unfold triBump
    simp only [sub_self, abs_zero, zero_div, sub_zero]
    exact max_eq_right zero_le_one
  · intro α hα
    unfold triBump at hα
    by_contra h
    push_neg at h
    apply hα
    apply max_eq_left
    have h1 : 1 < |α - 2| / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith

/-- Angle 9's target (run 6) for given `ε`, `c`, `φ`: under RH,
`∫_{2-ε}^{2+ε} φ(α) F(α, T) dα ≤ 1 - c` for arbitrarily large `T`. On its own this is trivial
for `φ = 0` or `ε < 0`; it means something only with `0 < c` and `IsAtomBump ε φ`, as bundled in
`AtomTargetHolds`. Statement only. -/
def AtomTarget (ε c : ℝ) (φ : ℝ → ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ᶠ T in Filter.atTop,
        ∫ α in (2 - ε)..(2 + ε), φ α * montgomeryF (Γ T) T α ≤ 1 - c

/-- SPC implies angle 9's target for every bump of half-width `ε ∈ (0, 1]` and every
`c < 1 - 2ε`: under SPC, `F ≤ 1 + δ` on `[1, 2 + ε]` for large `T`, so `∫ φ F ≤ 2ε(1 + δ)`. -/
theorem spc_implies_AtomTarget (hSPC : SPC) {ε c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : c < 1 - 2 * ε) {φ : ℝ → ℝ} (hφ : IsAtomBump ε φ) : AtomTarget ε c φ := by
  intro hRH Γ hΓ
  have hε0 : ε ≠ 0 := hε.ne'
  set δ : ℝ := (1 - c - 2 * ε) / (2 * ε) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
  have h2δ : 2 * ε * δ = 1 - c - 2 * ε := by
    rw [hδ]
    field_simp
  obtain ⟨T₀, hT₀⟩ := hSPC.2 (2 + ε) hRH Γ hΓ δ hδpos
  apply Filter.Eventually.frequently
  rw [Filter.eventually_atTop]
  refine ⟨T₀, fun T hT => ?_⟩
  have hcont := montgomeryF_continuous (Γ T) T
  have hle : ∫ α in (2 - ε)..(2 + ε), φ α * montgomeryF (Γ T) T α
      ≤ ∫ α in (2 - ε)..(2 + ε), (1 + δ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Continuous.mul hφ.1 hcont).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    · intro α hα
      have h1 := hT₀ T hT α ⟨by linarith [hα.1], hα.2⟩
      have hF : montgomeryF (Γ T) T α ≤ 1 + δ := by linarith [(abs_le.mp h1).2]
      have hφ0 := (hφ.2.1 α).1
      have hφ1 := (hφ.2.1 α).2
      calc φ α * montgomeryF (Γ T) T α ≤ φ α * (1 + δ) := mul_le_mul_of_nonneg_left hF hφ0
        _ ≤ 1 * (1 + δ) := mul_le_mul_of_nonneg_right hφ1 (by linarith)
        _ = 1 + δ := one_mul _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hlen : (2 + ε - (2 - ε)) * (1 + δ) = 2 * ε + 2 * ε * δ := by ring
  linarith

/-- Angle 9's target, bundled: some bump `φ` at `α = 2` and some `c > 0` with
`∫ φ F ≤ 1 - c` for arbitrarily large `T`, under RH. With AH-Pairs (multiple zeros allowed),
`liminf ∫ φ F ≥ 1` for every such bump (BGST Lemma 6(i) and `F ≥ 0`), so this refutes AH.
Statement only. -/
def AtomTargetHolds : Prop :=
  ∃ ε c : ℝ, ∃ φ : ℝ → ℝ, 0 < c ∧ IsAtomBump ε φ ∧ AtomTarget ε c φ

/-- SPC implies the bundled target, with the triangle bump of half-width `1/4` and `c = 1/4`. -/
theorem spc_implies_AtomTargetHolds (hSPC : SPC) : AtomTargetHolds :=
  ⟨1 / 4, 1 / 4, triBump (1 / 4), by norm_num, triBump_isAtomBump (by norm_num),
    spc_implies_AtomTarget hSPC (by norm_num) (by norm_num) (by norm_num)
      (triBump_isAtomBump (by norm_num))⟩

/-- Exact-lattice toy model: if every normalized difference `(γ - γ') log T / 2π` of the
multiset lies in `½ℤ`, then `F(α + 2, T) = F(α, T)` for all `α`, Montgomery's weight included.
(Only the 2π-periodicity of `cos`; the real zero data satisfy the hypothesis for at most
countably many `T`.) -/
theorem montgomeryF_add_two_of_halfInt (Γ : Multiset ℝ) (T : ℝ)
    (hhalf : ∀ p ∈ Γ ×ˢ Γ, ∃ k : ℤ, (p.1 - p.2) * Real.log T / (2 * π) = (k : ℝ) / 2)
    (α : ℝ) : montgomeryF Γ T (α + 2) = montgomeryF Γ T α := by
  have hmap : (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos ((α + 2) * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
      = (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)) := by
    apply Multiset.map_congr rfl
    intro p hp
    obtain ⟨k, hk⟩ := hhalf p hp
    have h2π : (2 * π) ≠ 0 := by positivity
    have hk' : (p.1 - p.2) * Real.log T = (k : ℝ) / 2 * (2 * π) := (div_eq_iff h2π).mp hk
    have key : (α + 2) * (p.1 - p.2) * Real.log T
        = α * (p.1 - p.2) * Real.log T + (k : ℝ) * (2 * π) := by
      have e : (α + 2) * (p.1 - p.2) * Real.log T
          = α * (p.1 - p.2) * Real.log T + 2 * ((p.1 - p.2) * Real.log T) := by ring
      rw [e, hk']
      ring
    rw [key, Real.cos_add_int_mul_two_pi]
  unfold montgomeryF
  rw [hmap]

/-- Exact-lattice toy model: a window at `α = 2` sees the same `F` as the window at `0`:
`∫_{2-ε}^{2+ε} φ(α) F(α) dα = ∫_{-ε}^{ε} φ(α + 2) F(α) dα`. -/
theorem atomWindow_eq_of_halfInt (Γ : Multiset ℝ) (T : ℝ)
    (hhalf : ∀ p ∈ Γ ×ˢ Γ, ∃ k : ℤ, (p.1 - p.2) * Real.log T / (2 * π) = (k : ℝ) / 2)
    (φ : ℝ → ℝ) (ε : ℝ) :
    ∫ α in (2 - ε)..(2 + ε), φ α * montgomeryF Γ T α
      = ∫ α in (-ε)..ε, φ (α + 2) * montgomeryF Γ T α := by
  have h : (∫ α in (-ε)..ε, φ (α + 2) * montgomeryF Γ T (α + 2))
      = ∫ α in (-ε + 2)..(ε + 2), φ α * montgomeryF Γ T α :=
    intervalIntegral.integral_comp_add_right (fun α => φ α * montgomeryF Γ T α) 2
  simp only [montgomeryF_add_two_of_halfInt Γ T hhalf] at h
  rw [show (2 : ℝ) - ε = -ε + 2 by ring, show (2 : ℝ) + ε = ε + 2 by ring]
  exact h.symm

/-- The half-integer hypothesis is satisfiable by configurations with distinct points: two zeros
at normalized distance `1/2`. -/
theorem halfInt_pair (T γ : ℝ) (hT : 1 < T) :
    ∀ p ∈ (({γ, γ + π / Real.log T} : Multiset ℝ) ×ˢ ({γ, γ + π / Real.log T} : Multiset ℝ)),
      ∃ k : ℤ, (p.1 - p.2) * Real.log T / (2 * π) = (k : ℝ) / 2 := by
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  intro p hp
  simp only [Multiset.mem_product, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hp
  obtain ⟨h1 | h1, h2 | h2⟩ := hp
  · exact ⟨0, by rw [h1, h2]; simp⟩
  · refine ⟨-1, ?_⟩
    rw [h1, h2]
    push_cast
    field_simp
    ring
  · refine ⟨1, ?_⟩
    rw [h1, h2]
    push_cast
    field_simp
    ring
  · exact ⟨0, by rw [h1, h2]; simp⟩

end MPCClean

#print axioms MPCClean.critPt_ne_one
#print axioms MPCClean.riemannZeta_analyticOrderAt_ne_top
#print axioms MPCClean.critOrder_ne_zero_iff
#print axioms MPCClean.triBump_isAtomBump
#print axioms MPCClean.spc_implies_AtomTarget
#print axioms MPCClean.spc_implies_AtomTargetHolds
#print axioms MPCClean.montgomeryF_add_two_of_halfInt
#print axioms MPCClean.atomWindow_eq_of_halfInt
#print axioms MPCClean.halfInt_pair
