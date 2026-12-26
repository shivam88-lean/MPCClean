import MPCClean.CauchyKernel

/-!
# Montgomery's theorem for `α ≤ 1`: the inputs as statements (run 12, angle 13 step 2)

Montgomery's proof of `F(α) = α + o(1)` (Goldston's notes, arXiv math/0412313, §§3–4) runs:

1. eq. 4.2, the Cauchy-kernel identity: `F(x, T) = (2/π) ∫_ℝ |∑_{0<γ≤T} x^{iγ}/(1 + (t-γ)²)|² dt`.
   **Lean-checked** in `CauchyKernel.lean` (`integral_cauchy_sq_eq`, `montgomeryF_eq_integral`);
2. eq. 4.4, truncation: the `t`-integral may be cut to `[0, T]` (and the zero sum extended to all
   zeros) at a cost `O(log³ T)` (`TruncationStatement`; proved in run 31 from
   `LocalZeroCountStatement`, `truncation_of_localCount` in `TruncationProof.lean`);
3. eq. 3.11, Montgomery's explicit-formula lemma, turning the zero sum into a prime sum
   (`ExplicitFormulaLemmaStatement`);
4. eq. 4.6, the Montgomery–Vaughan mean value theorem (`MontgomeryVaughanStatement`; run 13 reduces
   it to Hilbert's inequality, `HilbertMVStatement`, itself unproved: `montgomeryVaughan_of_hilbert`
   in `MeanValue.lean`);
5. the prime number theorem, in the form `∑_{m≤n} Λ(m)² ~ n log n` (`VonMangoldtSqStatement`).

Steps 2–5 are stated here as `Prop`s, with exact hypotheses. Steps 3–4 are not proved (step 4 holds
conditionally on `HilbertMVStatement`); step 2 follows from `LocalZeroCountStatement`
(`truncation_of_localCount`, run 31); step 5 is proved in `Diagonal.lean` (see below). The assembly
(eqs. 4.5–4.7: squaring the explicit formula, integrating, the diagonal from step 4 evaluated with
step 5, Cauchy–Schwarz for the cross terms) is the named statement `MontgomeryAssemblyStatement`,
also unproved.

Range. The standard argument from steps 1–5 gives `F(α) = α + o(1)` uniformly on `[δ, 1 - η]`
(`MontgomeryInteriorStatement`): the mean value theorem leaves an error `O(x log x)` in `F(x, T)`,
which is `o(T log T)` for `x = T^α` only when `α < 1`. Reaching `α = 1`
(`MontgomerySmallAlphaStatement`, on `[δ, 1]`) needs the sharper `O(x)`, which uses a sieve upper
bound for prime pairs (Goldston's notes, the remark at eq. 4.11, after Goldston–Montgomery 1987).
That sixth input is not stated here.

Step 5 is no longer an assumption: `Diagonal.lean` proves `VonMangoldtSqStatement` from Mathlib's
prime number theorem (`Chebyshev.tendsto_psi_div_atTop`). `normSq_xPowI_sum` and
`pairSumW_eq_integral_normSq` write the right side of eq. 4.2 in complex form,
`|∑ x^{iγ}/(1 + (t-γ)²)|²`; the left side stays in the real form `pairSumW` (the sine terms of the
complex double sum cancel because `Γ ×ˢ Γ` is symmetric and `w` is even; that step is not in Lean).

Conventions: `x^{iγ}` is `exp(iγ log x)`; the explicit-formula lemma sums over all ordinates `γ`
of zeros (under RH, `±γ` for each `γ` in the zero data, which list `0 < γ ≤ T`; `ζ(1/2) ≠ 0`, so
`γ = 0` never occurs), as the limit `T → ∞` of the symmetric truncations `zeroCauchySum`.
-/

open Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- `x^{iγ} = exp(iγ log x)`. -/
noncomputable def xPowI (x γ : ℝ) : ℂ :=
  Complex.exp (((γ * Real.log x : ℝ) : ℂ) * Complex.I)

/-- The zero sum of Goldston's Prop. 1 over `±γ`, `γ ∈ Γ`:
`∑_{γ∈Γ} (x^{iγ}/(1 + (t - γ)²) + x^{-iγ}/(1 + (t + γ)²))`. -/
noncomputable def zeroCauchySum (Γ : Multiset ℝ) (x t : ℝ) : ℂ :=
  (Γ.map (fun γ => xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ)
    + xPowI x (-γ) / (((1 + (t + γ) ^ 2 : ℝ)) : ℂ))).sum

/-- Montgomery's weights `a_n(x) = min((n/x)^{1/2}, (x/n)^{3/2})` (Goldston's notes, eq. 3.12). -/
noncomputable def montWeight (x : ℝ) (n : ℕ) : ℝ :=
  min (Real.sqrt ((n : ℝ) / x)) (((x / n : ℝ)) ^ ((3 : ℝ) / 2))

/-- STATEMENT of a known theorem (Montgomery 1973; Goldston's notes, Prop. 1, eq. 3.11): under RH,
there is an absolute `C` such that for `x ≥ 1` and real `t`, the full zero sum
`Z = ∑_γ x^{iγ}/(1 + (t - γ)²)` (all ordinates, the limit of the symmetric truncations) satisfies
`|2 x^{1/2 - it} Z + ∑_n Λ(n) a_n(x) n^{-it} - 2 x^{1-it}/((1/2 + it)(3/2 - it))
  - x^{-1/2} log(|t| + 2)| ≤ C (x^{-1/2} + x^{-2}/(|t| + 2))`.
Not proved here; since run 57 it is a theorem (`explicitFormulaLemma_holds`, `DigammaLog.lean`,
from `explicitFormulaLemma_of_digammaLog` in `MontExplicit.lean`). -/
def ExplicitFormulaLemmaStatement : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ, ∃ Z : ℂ,
        Tendsto (fun T : ℝ => zeroCauchySum (Γ T) x t) atTop (𝓝 Z) ∧
        ‖2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * Z
            + (∑' n : ℕ, (((Λ n : ℝ) * montWeight x n : ℝ) : ℂ)
                * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))
            - 2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I)
                / (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) - (t : ℂ) * Complex.I))
            - (((x ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ)‖
          ≤ C * (x ^ (-(1 / 2 : ℝ)) + x ^ (-(2 : ℝ)) / (|t| + 2))

/-- STATEMENT, known in substance (Goldston's notes, eq. 4.4, together with the passage from the
zeros in `(0, T]` to all zeros that eq. 4.5 uses): under RH, uniformly for `x ≥ 1` and `T ≥ 2`,
`F(x, T) = (2/π) ∫₀ᵀ |Z(x, t)|² dt + O(log³ T)`, where `F(x, T) = pairSumW (Γ T) (log x)` and
`Z(x, t)` is the full zero sum. The source states the restricted-sum form; this form was checked
in run 12's review (the zeros outside `(0, T]` cost `O(log³ T)` uniformly in `x`). Not proved
here; `truncation_of_localCount` (`TruncationProof.lean`, run 31) proves it from
`LocalZeroCountStatement`, and since run 33 it is a theorem (`truncation_holds`, `ZetaGrowth.lean`).
The `RiemannHypothesis →` hypothesis is not used there: the zero data list critical-line zeros, so
`|x^{iγ}| = 1` by definition. -/
def TruncationStatement : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ x : ℝ, 1 ≤ x → ∀ Z : ℝ → ℂ,
        (∀ t, Tendsto (fun T' : ℝ => zeroCauchySum (Γ T') x t) atTop (𝓝 (Z t))) →
        |pairSumW (Γ T) (Real.log x)
            - 2 / Real.pi * ∫ t in (0 : ℝ)..T, Complex.normSq (Z t)|
          ≤ C * Real.log T ^ 3

/-- STATEMENT of a known theorem (Montgomery–Vaughan 1974; Goldston's notes, eq. 4.6), finite form:
for an absolute `C`, every finite set `s` of positive integers, every `a : ℕ → ℂ` and `T ≥ 0`,
`|∫₀ᵀ |∑_{n∈s} a(n) n^{-it}|² dt - T ∑_{n∈s} |a(n)|²| ≤ C ∑_{n∈s} n |a(n)|²`. Not proved here. -/
def MontgomeryVaughanStatement : Prop :=
  ∃ C : ℝ, ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → ∀ (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
    |(∫ t in (0 : ℝ)..T,
        Complex.normSq (∑ n ∈ s, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))))
        - T * ∑ n ∈ s, Complex.normSq (a n)|
      ≤ C * ∑ n ∈ s, (n : ℝ) * Complex.normSq (a n)

/-- A consequence of the prime number theorem: `∑_{m=1}^{n} Λ(m)² = n log n + o(n log n)`.
Proved from Mathlib's prime number theorem in `Diagonal.lean` (`vonMangoldtSqStatement_holds`). -/
def VonMangoldtSqStatement : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |∑ m ∈ Icc 1 n, (Λ m : ℝ) ^ 2 - n * Real.log n| ≤ ε * n * Real.log n

/-- Montgomery's theorem on the interior range: under RH, `F(α) = α + o(1)` uniformly on
`[δ, 1 - η]`, for each fixed `δ, η > 0`. -/
def MontgomeryInteriorStatement : Prop :=
  ∀ δ > 0, ∀ η > 0, RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Set.Icc δ (1 - η),
        |montgomeryF (Γ T) T α - α| ≤ ε

/-- STATEMENT of the assembly (Goldston's notes, eqs. 4.5–4.7; Montgomery 1973): the four analytic
inputs give Montgomery's theorem on `[δ, 1 - η]`. Not proved here. -/
def MontgomeryAssemblyStatement : Prop :=
  ExplicitFormulaLemmaStatement → TruncationStatement → MontgomeryVaughanStatement →
    VonMangoldtSqStatement → MontgomeryInteriorStatement

/-- `x^{iγ} = exp(i (log x) γ)`, the order used by `cauchyCos` and `cauchySin`. -/
theorem xPowI_eq (x γ : ℝ) :
    xPowI x γ = Complex.exp (((Real.log x * γ : ℝ) : ℂ) * Complex.I) := by
  unfold xPowI
  rw [mul_comm γ]

/-- The complex Cauchy sum in real form: `∑ e^{iyγ}/(1 + (t-γ)²) = C(t) + i S(t)`. -/
theorem cauchy_exp_sum_eq (s : Multiset ℝ) (y t : ℝ) :
    (s.map (fun γ => Complex.exp (((y * γ : ℝ) : ℂ) * Complex.I)
        / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ))).sum
      = ((cauchyCos s y t : ℝ) : ℂ) + ((cauchySin s y t : ℝ) : ℂ) * Complex.I := by
  unfold cauchyCos cauchySin
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    rw [Complex.exp_mul_I]
    push_cast
    ring

/-- `|∑_{γ∈Γ} x^{iγ}/(1 + (t-γ)²)|² = C(t)² + S(t)²` with `y = log x`. -/
theorem normSq_xPowI_sum (Γ : Multiset ℝ) (x t : ℝ) :
    Complex.normSq ((Γ.map (fun γ => xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ))).sum)
      = cauchyCos Γ (Real.log x) t ^ 2 + cauchySin Γ (Real.log x) t ^ 2 := by
  simp only [xPowI_eq]
  rw [cauchy_exp_sum_eq, Complex.normSq_add_mul_I]

/-- **Goldston's eq. 4.2, right side in complex form** (for `x > 0`; for `x ≤ 0` it still holds as
an identity in `Real.log x`):
`∑_{γ,γ'∈Γ} x^{i(γ-γ')} w(γ - γ') = (2/π) ∫_ℝ |∑_{γ∈Γ} x^{iγ}/(1 + (t-γ)²)|² dt`, the left side in
real form `pairSumW Γ (log x)`. -/
theorem pairSumW_eq_integral_normSq (Γ : Multiset ℝ) (x : ℝ) :
    pairSumW Γ (Real.log x) = 2 / Real.pi *
      ∫ t : ℝ, Complex.normSq ((Γ.map (fun γ => xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ))).sum) := by
  have hc : (2 : ℝ) / Real.pi * (Real.pi / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 Real.pi,
      div_self (show (Real.pi * 2 : ℝ) ≠ 0 by positivity)]
  simp only [normSq_xPowI_sum]
  rw [integral_cauchy_sq_eq, ← mul_assoc, hc, one_mul]

/-- The full-range statement implies the interior one (a consistency check on the two
definitions). -/
theorem montgomeryInterior_of_smallAlpha (h : MontgomerySmallAlphaStatement) :
    MontgomeryInteriorStatement := by
  intro δ hδ η hη hRH Γ hΓ ε hε
  obtain ⟨T₀, hT₀⟩ := h δ hδ hRH Γ hΓ ε hε
  refine ⟨T₀, fun T hT α hα => hT₀ T hT α ⟨hα.1, ?_⟩⟩
  linarith [hα.2, hη]

end MPCClean

#print axioms MPCClean.cauchy_exp_sum_eq
#print axioms MPCClean.normSq_xPowI_sum
#print axioms MPCClean.pairSumW_eq_integral_normSq
#print axioms MPCClean.montgomeryInterior_of_smallAlpha
