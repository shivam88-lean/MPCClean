import Mathlib

/-!
# Montgomery's `F(α, T)`, the zero data, and statements of PCC

Ported from run 2 of the checkpoint log (written there against Mathlib v4.34.0 and never
compiled) to Mathlib v4.36.0 in run 5.

* `montgomeryF Γ T α` is Montgomery's `F(α, T)` (Goldston's notes, eq. 4.9) for a finite
  multiset `Γ` of ordinates, in cosine form.
* `IsCriticalOrdinates T Γ` says `Γ` lists the ordinates `γ ∈ (0, T]` of zeros `1/2 + iγ` of
  `riemannZeta`, each repeated by its multiplicity.
* `zeroDataExists` (a theorem, no hypotheses): such a `Γ` exists for every `T`.
* `SPC`, `PCCcounting`: the strong and counting forms of the pair correlation conjecture.
* `AHRefutationTarget c` (run 5, angle 8): `∫₁² (2 - α) F(α, T) dα ≥ 1/3 + c` for large `T`.

Known results and derived steps appear only as `Prop`-valued *statements* (names ending in
`Statement`); none of them is asserted as a theorem here.
-/

namespace MPCClean

/-- The point `1/2 + iγ` on the critical line. -/
noncomputable def critPt (γ : ℝ) : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I

/-- Multiplicity of `1/2 + iγ` as a zero of `ζ` when `γ ∈ (0, T]`, and `0` otherwise.
(`analyticOrderNatAt` is `0` at a point where `ζ` does not vanish.) -/
noncomputable def critOrder (T γ : ℝ) : ℕ :=
  if 0 < γ ∧ γ ≤ T then analyticOrderNatAt riemannZeta (critPt γ) else 0

/-- `Γ` lists the ordinates `γ ∈ (0, T]` of zeros `1/2 + iγ` of `riemannZeta`, each repeated by
its order. Under `RiemannHypothesis` these are all the zeros with `0 < Im s ≤ T`. -/
def IsCriticalOrdinates (T : ℝ) (Γ : Multiset ℝ) : Prop :=
  ∀ γ : ℝ, Γ.count γ = critOrder T γ

/-- Zero data exist at every height. Proved below as `zeroDataExists`. -/
def ZeroDataExists : Prop :=
  ∀ T : ℝ, ∃ Γ : Multiset ℝ, IsCriticalOrdinates T Γ

theorem critPt_injective : Function.Injective critPt := by
  intro a b h
  unfold critPt at h
  have h1 : (a : ℂ) * Complex.I = (b : ℂ) * Complex.I := add_left_cancel h
  have h2 : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ Complex.I_ne_zero h1
  exact_mod_cast h2

theorem continuous_critPt : Continuous critPt := by
  unfold critPt
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Only finitely many `γ ∈ [0, T]` have `ζ(1/2 + iγ) = 0`. -/
theorem finite_critZeros (T : ℝ) :
    {γ : ℝ | γ ∈ Set.Icc 0 T ∧ critPt γ ∈ riemannZetaZeros}.Finite := by
  have hK : IsCompact (critPt '' Set.Icc 0 T) := isCompact_Icc.image continuous_critPt
  have hfin := hK.inter_riemannZetaZeros_finite
  refine (hfin.preimage critPt_injective.injOn).subset ?_
  intro γ hγ
  exact ⟨⟨γ, hγ.1, rfl⟩, hγ.2⟩

/-- The zero data exist at every height: for each `T` there is a finite multiset listing the
critical-line ordinates in `(0, T]` with multiplicity. -/
theorem zeroDataExists : ZeroDataExists := by
  intro T
  have hS := finite_critZeros T
  have hsupp : ∀ γ, critOrder T γ ≠ 0 → γ ∈ hS.toFinset := by
    intro γ hγ
    unfold critOrder at hγ
    by_cases h : 0 < γ ∧ γ ≤ T
    · rw [if_pos h] at hγ
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨h.1.le, h.2⟩,
        mem_riemannZetaZeros.mpr (apply_eq_zero_of_analyticOrderNatAt_ne_zero hγ)⟩
    · rw [if_neg h] at hγ
      exact absurd rfl hγ
  refine ⟨Finsupp.toMultiset (Finsupp.onFinset hS.toFinset (critOrder T) hsupp), ?_⟩
  intro γ
  rw [Finsupp.count_toMultiset, Finsupp.onFinset_apply]

/-- Montgomery's weight `w(u) = 4 / (4 + u²)`. -/
noncomputable def mWeight (u : ℝ) : ℝ := 4 / (4 + u ^ 2)

/-- Montgomery's `F(α, T)` (Goldston's notes, eq. 4.9) for a finite multiset `Γ` of
ordinates, counted with multiplicity. Real form: the pair multiset `Γ ×ˢ Γ` is symmetric
and `mWeight` is even, so `T^{iα(γ-γ')}` may be replaced by `cos(α (γ-γ') log T)`. -/
noncomputable def montgomeryF (Γ : Multiset ℝ) (T α : ℝ) : ℝ :=
  (T / (2 * Real.pi) * Real.log T)⁻¹ *
    ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
      Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))).sum

/-- Under RH, `F(α, T) = 1 + o(1)` uniformly for `α ∈ [a, b]`. -/
def FNearOne (a b : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Set.Icc a b,
        |montgomeryF (Γ T) T α - 1| ≤ ε

/-- SPC, Montgomery's conjecture (Goldston's notes, eq. 6.6): under RH,
`F(α) = 1 + o(1)` for `1 ≤ α ≤ M`, for every fixed `M`. -/
def SPC : Prop :=
  ZeroDataExists ∧ ∀ M : ℝ, FNearOne 1 M

/-- PCC in counting form (Goldston's notes, eq. 6.7): under RH, for fixed `β > 0`,
`(T/2π · log T)⁻¹ · #{γ, γ' ≤ T : 0 < γ' - γ ≤ 2πβ / log T} → ∫₀^β (1 - (sin πu / πu)²) du`.
At `u = 0` the integrand's junk value is irrelevant to the integral. -/
def PCCcounting : Prop :=
  ZeroDataExists ∧
  (RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ β > 0, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        |(T / (2 * Real.pi) * Real.log T)⁻¹ *
            (((Γ T ×ˢ Γ T).filter (fun p : ℝ × ℝ =>
              0 < p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * Real.pi * β / Real.log T)).card : ℝ)
          - intervalIntegral
              (fun u => 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2) 0 β
              MeasureTheory.volume| ≤ ε)

/-- STATEMENT of a known theorem (Montgomery 1973; Goldston's notes, Theorem 4): SPC implies
the counting form. Not proved here. -/
def SPCImpliesPCCStatement : Prop := SPC → PCCcounting

/-- STATEMENT of a known theorem (Goldston's notes, eq. 4.10–4.11; Montgomery 1973): under RH,
`F(α) = α + o(1)` uniformly on `[δ, 1]` for each fixed `δ > 0`. Not proved here. -/
def MontgomerySmallAlphaStatement : Prop :=
  ∀ δ > 0, RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Set.Icc δ 1,
        |montgomeryF (Γ T) T α - α| ≤ ε

/-- Angle 8's one-number test (runs 4–5): under RH, `∫₁² (2 - α) F(α, T) dα ≥ 1/3 + c` for all
large `T`. Positivity plus Montgomery's theorem gives `1/3 - o(1)`; PCC gives `1/2`. AH gives
`1/3 + 2(P₀ - 1)`, where `P₀ ≥ 1` measures coincident and nearly coincident zeros, so for fixed
`c > 0` this refutes AH only when `P₀ = 1`: the simple-zero (Lagarias–Rodgers) form, or Strong
AH-Pairs (which forces `P₀ = 1`, arXiv 2508.10857, Thm 2). The multiplicity-proof version is
`AHOffDiagTarget` in `AHTarget.lean`. Statement only. -/
def AHRefutationTarget (c : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        1 / 3 + c ≤ ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF (Γ T) T α

end MPCClean

#print axioms MPCClean.zeroDataExists
#print axioms MPCClean.finite_critZeros
