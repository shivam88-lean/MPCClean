import MPCClean.PCCStatement
import MPCClean.AHTarget
import MPCClean.FejerWidth

/-!
# The asymptotic width-`L` tail bound from two stated inputs (run 9)

`FejerWidth.lean` proves, at every finite `T > 1` and width `L ≥ 1`,

  `2 ∫₁ᴸ (1 - α/L) F ≥ L · #Γ · (T/2π · log T)⁻¹ - 2 ∫₀¹ (1 - α/L) F`.

This file adds two known theorems as `Prop`-valued statements (not proved here):

* `ZeroCountAsymptoticStatement`: under RH, `#Γ(T) = (T/2π) log T · (1 + o(1))`
  (Riemann–von Mangoldt; under RH every zero with `0 < γ ≤ T` is on the critical line);
* `MontgomeryFullStatement`: Montgomery's theorem on all of `[0, 1]`, with the term
  `T^{-2α} log T = exp(-2α log T) · log T` that carries the mass at `α = 0`:
  `F(α) = (1 + o(1)) T^{-2α} log T + α + o(1)` uniformly for `0 ≤ α ≤ 1`.

and proves from them (`tailL_asymptotic`) that for every `L ≥ 1`,

  `2 ∫₁ᴸ (1 - α/L) F(α, T) dα ≥ L - 2 + 2/(3L) - ε` for all large `T`.

At `L = 2` this is run 4's bound `∫₁² (2 - α) F ≥ 1/3 - ε` (`run4_bound`). The proof uses only the
upper bounds `1 - α/L ≤ 1` and `∫₀¹ T^{-2α} log T dα = (1 - T^{-2})/2 ≤ 1/2` on the first interval,
so no limit of the `T^{-2α}` term is needed. This is Montgomery's classical positivity argument,
formalized here as a conditional theorem. PCC gives `(L - 1)²/L`, which is `1/(3L)` more
(`pcc_minus_positivity` in `MollifierCheck.lean`). For comparison only: exact `½ℤ` point sets
(the AH model, with the kernel `K_L` and without Montgomery's weight or the `log(γ/2π)` versus
`log T` normalization) attain the kernel positivity bound at even `L`
(`KL_pair_sum_halfInt_even` in `FejerWidth.lean`); that is not a statement about `ζ`'s `F`.
-/

namespace MPCClean

open Real

/-- STATEMENT of a known theorem (Riemann–von Mangoldt, with RH so that every zero with
`0 < γ ≤ T` lies on the critical line): `#Γ(T) · (T/2π · log T)⁻¹ → 1`. Not proved here. -/
def ZeroCountAsymptoticStatement : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        |((Γ T).card : ℝ) * (T / (2 * π) * Real.log T)⁻¹ - 1| ≤ ε

/-- STATEMENT of a known theorem (Montgomery 1973, usually quoted uniformly for
`0 ≤ α ≤ 1 - ε`; the closed interval `[0, 1]` is the Goldston–Montgomery 1987 form, cf.
Korevaar, arXiv 0806.0934, §9): under RH,
`F(α) = (1 + o(1)) T^{-2α} log T + α + o(1)` uniformly for `0 ≤ α ≤ 1`, with
`T^{-2α} = exp(-2α log T)`. Not proved here. -/
def MontgomeryFullStatement : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        |montgomeryF (Γ T) T α - (α + Real.exp (-(2 * α * Real.log T)) * Real.log T)|
          ≤ ε * (1 + Real.exp (-(2 * α * Real.log T)) * Real.log T)

/-- `∫₀¹ ((1 - α/L) α + (1 + δ) e^{-2α log T} log T + δ) dα
  = 1/2 - 1/(3L) + (1 + δ)(1 - e^{-2 log T})/2 + δ`. -/
theorem integral_tail_majorant {L : ℝ} (hL : L ≠ 0) (δ T : ℝ) :
    ∫ α in (0 : ℝ)..1,
        ((1 - α / L) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ))
      = 1 / 2 - 1 / (3 * L) + ((1 + δ) * ((1 - Real.exp (-(2 * Real.log T))) / 2) + δ) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun α : ℝ => α * α / 2 - α * α * α / (3 * L)
          - (1 + δ) * (Real.exp (-(2 * α * Real.log T)) / 2) + δ * α)
        ((1 - x / L) * x + ((1 + δ) * (Real.exp (-(2 * x * Real.log T)) * Real.log T) + δ)) x := by
    intro x _
    have hin : HasDerivAt (fun α : ℝ => -(2 * α * Real.log T)) (-(2 * 1 * Real.log T)) x :=
      (((hasDerivAt_id' x).const_mul 2).mul_const (Real.log T)).neg
    have h1 := ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub
      ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul (hasDerivAt_id' x)).div_const
        (3 * L))).sub ((hin.exp.div_const 2).const_mul (1 + δ))
    have h2 := h1.add ((hasDerivAt_id' x).const_mul δ)
    convert h2 using 1
    try simp only [Pi.mul_apply]
    first
      | ring
      | (field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ =>
      (1 - α / L) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ)
      ).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, zero_mul, neg_zero, Real.exp_zero]
  ring

/-- From the two stated inputs, for every width `L ≥ 1`:
`2 ∫₁ᴸ (1 - α/L) F(α, T) dα ≥ L - 2 + 2/(3L) - ε` for all large `T`. -/
theorem tailL_asymptotic (hN : ZeroCountAsymptoticStatement) (hM : MontgomeryFullStatement)
    (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {L : ℝ} (hL : 1 ≤ L) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      L - 2 + 2 / (3 * L) - ε
        ≤ 2 * ∫ α in (1 : ℝ)..L, (1 - α / L) * montgomeryF (Γ T) T α := by
  intro ε hε
  have hL0 : (0 : ℝ) < L := by linarith
  have hL3 : L + 3 ≠ 0 := (by linarith : (0 : ℝ) < L + 3).ne'
  set δ : ℝ := ε / (L + 3) with hδ
  have hδpos : 0 < δ := div_pos hε (by linarith)
  have hδε : (L + 3) * δ = ε := by
    rw [hδ]
    first
      | (field_simp; done)
      | (field_simp; ring)
  obtain ⟨T₁, hT₁⟩ := hN hRH Γ hΓ δ hδpos
  obtain ⟨T₂, hT₂⟩ := hM hRH Γ hΓ δ hδpos
  refine ⟨max (max T₁ T₂) 2, fun T hT => ?_⟩
  have hm1 := le_max_left T₁ T₂
  have hm2 := le_max_right T₁ T₂
  have hm3 := le_max_left (max T₁ T₂) 2
  have hm4 := le_max_right (max T₁ T₂) 2
  have hT1 : T₁ ≤ T := by linarith
  have hT2 : T₂ ≤ T := by linarith
  have hT3 : (1 : ℝ) < T := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos hT3
  -- the zero count
  have hcount : 1 - δ ≤ ((Γ T).card : ℝ) * (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 := hT₁ T hT1
    linarith [(abs_le.mp h1).1]
  have hfirst : L * (1 - δ) ≤ L * ((Γ T).card : ℝ) * (T / (2 * π) * Real.log T)⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcount hL0.le
  -- the finite-`T` tail bound
  have htail := integral_tailL_ge hL (Γ T) hT3
  -- the first interval, from Montgomery's theorem
  have hint : ∫ α in (0 : ℝ)..1, (1 - α / L) * montgomeryF (Γ T) T α
      ≤ ∫ α in (0 : ℝ)..1,
          ((1 - α / L) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (Continuous.mul (by fun_prop : Continuous fun α : ℝ => 1 - α / L)
        (montgomeryF_continuous (Γ T) T)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun α : ℝ =>
        (1 - α / L) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ)
        ).intervalIntegrable 0 1
    · intro α hα
      have h1 := hT₂ T hT2 α hα
      have hF : montgomeryF (Γ T) T α
          ≤ α + Real.exp (-(2 * α * Real.log T)) * Real.log T
            + δ * (1 + Real.exp (-(2 * α * Real.log T)) * Real.log T) := by
        linarith [(abs_le.mp h1).2]
      have hE : 0 ≤ Real.exp (-(2 * α * Real.log T)) * Real.log T :=
        mul_nonneg (Real.exp_pos _).le hlogpos.le
      have hαle : α ≤ L := by linarith [hα.2]
      have hαL : α / L ≤ 1 := by
        first
          | exact (div_le_one hL0).mpr hαle
          | exact (div_le_one₀ hL0).mpr hαle
          | (rw [div_le_iff₀ hL0]; linarith)
      have hαL0 : 0 ≤ α / L := div_nonneg hα.1 hL0.le
      have hw0 : 0 ≤ 1 - α / L := by linarith
      have k1 := mul_le_mul_of_nonneg_left hF hw0
      have k2 : 0 ≤ (α / L) * ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T)) :=
        mul_nonneg hαL0 (mul_nonneg (by linarith) hE)
      have k3 : 0 ≤ (α / L) * δ := mul_nonneg hαL0 hδpos.le
      nlinarith [k1, k2, k3]
  have hval := integral_tail_majorant hL0.ne' δ T
  have hexp : 0 ≤ (1 + δ) * Real.exp (-(2 * Real.log T)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hupper : (1 + δ) * ((1 - Real.exp (-(2 * Real.log T))) / 2) ≤ (1 + δ) / 2 := by
    nlinarith [hexp]
  have h23 : 2 / (3 * L) = 2 * (1 / (3 * L)) := by ring
  have hLd : L * (1 - δ) = L - L * δ := by ring
  have hδε' : L * δ + 3 * δ = ε := by
    rw [← hδε]
    ring
  linarith [htail, hfirst, hint, hval, hupper, h23, hLd, hδε']

/-- The case `L = 2`: run 4's bound `∫₁² (2 - α) F(α, T) dα ≥ 1/3 - ε` for all large `T`,
from the same two stated inputs. -/
theorem run4_bound (hN : ZeroCountAsymptoticStatement) (hM : MontgomeryFullStatement)
    (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      1 / 3 - ε ≤ ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF (Γ T) T α := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := tailL_asymptotic hN hM hRH Γ hΓ (by norm_num : (1 : ℝ) ≤ 2) ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have h := hT₀ T hT
  have heq : 2 * ∫ α in (1 : ℝ)..2, (1 - α / 2) * montgomeryF (Γ T) T α
      = ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF (Γ T) T α := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    show 2 * ((1 - α / 2) * montgomeryF (Γ T) T α) = (2 - α) * montgomeryF (Γ T) T α
    ring
  have h2 : (2 : ℝ) - 2 + 2 / (3 * 2) = 1 / 3 := by norm_num
  linarith [h, heq, h2]

end MPCClean

#print axioms MPCClean.integral_tail_majorant
#print axioms MPCClean.tailL_asymptotic
#print axioms MPCClean.run4_bound
