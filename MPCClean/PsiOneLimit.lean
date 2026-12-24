import Mathlib
import MPCClean.PsiOneHorizontal
import MPCClean.PsiOneZeros
import MPCClean.VonKoch

/-!
# Angle 13 step 40 (run 50): M6, the limit `T → ∞`, and Ingham's formula from Landau's lemma

`PsiOneZeros.lean` (run 46) proves the explicit formula for `ψ₁` at height `T` under RH with the
edges of `[-1/2, 2] × [-T, T]` kept exactly (`psiOne_explicit_trunc`), and `PsiOneHorizontal.lean`
(run 49) bounds those edges at good heights under RH and `LandauLemmaStatement`
(`perronEdges_good_height`). This file lets `T → ∞` along good heights and closes the chain.

* **M6b, one height** (`psiOne_abs_le_of_trunc`, under RH). If `ζ(1/2 + iT) ≠ 0`, `Γ` is zero data
  at height `T` and `‖(x/2π) perronEdges x (-1/2) T‖ ≤ B`, then
  `|ψ₁(x) - x²/2 + psiOneZeroSum Γ x| ≤ ‖ζ'(0)/ζ(0)‖ x + B + x³ perronSum/(πT)`. The left side is
  real; it is the norm of the complex number that `psiOne_explicit_trunc` bounds, plus
  `x ζ'(0)/ζ(0)` and the edges.
* **The edge error, explicit** (`edgeErr_le`, `edgeErr_div_le`). For `N ≥ 4`, `c > 0`,
  `(1 + log(N + 3)/c) log(N + 3) ≤ (3 + 9/c) N`, from `log y ≤ y - 1` and `log y ≤ 2√y`
  (`log_le_two_sqrt`), so the edge term of `perronEdges_good_height` at `T₀ = N` is at most
  `K₂ (3 + 9/c) x³/N`.
* **M6a, M6c, the limit** (`psiOneExplicit_of_landau`). Fix `x ≥ 2` and zero data `Γ`. For each
  `n : ℕ`, `perronEdges_good_height` at `T₀ = n + 4` gives `T_n ∈ [n + 4, n + 5]` (chosen with
  `choose`), so `T_n → ∞`, and M6b gives
  `|ψ₁(x) - x²/2 + psiOneZeroSum (Γ T_n) x| ≤ (‖ζ'(0)/ζ(0)‖ + K₁) x + D/(n + 1)` with `D`
  depending on `x` only. The truncations converge to `Z` along `atTop` (`psiOneZeroSum_converges`),
  hence along `T_n`, and `le_of_tendsto_of_tendsto'` gives `|ψ₁(x) - x²/2 + Z| ≤ (‖ζ'(0)/ζ(0)‖ + K₁) x`.
  With `psiOneExplicit_of_bound` this is `LandauLemmaStatement → PsiOneExplicitStatement`.
  (`ζ'(0)/ζ(0) = log 2π` classically; only its norm enters, as a constant.)
* **Consequences.** `vonKoch_of_landau : LandauLemmaStatement → VonKochStatement` (run 42's
  `vonKoch_of_psiOne`), and the backbone `fNearOne_of_avgPair_landau`, which needs
  `ExplicitFormulaLemmaStatement`, `LandauLemmaStatement`, `SaffariVaughanBoundStatement` and the open
  hypothesis `AvgPairHyp η` besides RH (RH enters through the Statements).

Everything here is classical (Ingham, *The Distribution of Prime Numbers*, ch. IV, Thm 28;
Davenport, *Multiplicative Number Theory*, ch. 17), only formalized. The one stated input left in
Ingham's formula is Landau's lemma (Montgomery–Vaughan Lemma 6.3). Nothing here bears on
`AvgPairHyp η`.
-/

open Filter Topology
open Complex (I)
open scoped Real

namespace MPCClean

/-- `log y ≤ 2√y` for `y > 0`, from `log √y ≤ √y - 1`. -/
theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  linarith

/-- **The edge error, explicit**: for `N ≥ 4` and `c > 0`,
`(1 + log(N + 3)/c) log(N + 3) ≤ (3 + 9/c) N`. -/
theorem edgeErr_le {N c : ℝ} (hN : 4 ≤ N) (hc : 0 < c) :
    (1 + Real.log (N + 3) / c) * Real.log (N + 3) ≤ (3 + 9 / c) * N := by
  have hy : 0 < N + 3 := by linarith
  have hL0 : 0 ≤ Real.log (N + 3) := Real.log_nonneg (by linarith)
  have hL1 : Real.log (N + 3) ≤ N + 3 - 1 := Real.log_le_sub_one_of_pos hy
  have hL2 : Real.log (N + 3) ≤ 2 * Real.sqrt (N + 3) := log_le_two_sqrt hy
  have hsq : Real.log (N + 3) ^ 2 ≤ 4 * (N + 3) := by
    calc Real.log (N + 3) ^ 2 ≤ (2 * Real.sqrt (N + 3)) ^ 2 := pow_le_pow_left₀ hL0 hL2 2
      _ = 4 * (N + 3) := by rw [mul_pow, Real.sq_sqrt hy.le]; ring
  have hdiv : Real.log (N + 3) ^ 2 / c ≤ 9 * N / c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  have heq : (1 + Real.log (N + 3) / c) * Real.log (N + 3) =
      Real.log (N + 3) + Real.log (N + 3) ^ 2 / c := by ring
  have heq2 : (3 + 9 / c) * N = 3 * N + 9 * N / c := by ring
  rw [heq, heq2]
  linarith

/-- The edge term of `perronEdges_good_height` at `T₀ = N ≥ 4`:
`K (1 + log(N + 3)/c) log(N + 3) x³/N² ≤ K (3 + 9/c) x³/N` for `K, x ≥ 0`, `c > 0`. -/
theorem edgeErr_div_le {N c K x : ℝ} (hN : 4 ≤ N) (hc : 0 < c) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    K * (1 + Real.log (N + 3) / c) * Real.log (N + 3) * x ^ 3 / N ^ 2 ≤
      K * (3 + 9 / c) * x ^ 3 / N := by
  have hN0 : 0 < N := by linarith
  have h := edgeErr_le hN hc
  have hKx : 0 ≤ K * x ^ 3 := mul_nonneg hK (pow_nonneg hx 3)
  have h1 : K * (1 + Real.log (N + 3) / c) * Real.log (N + 3) * x ^ 3 =
      K * x ^ 3 * ((1 + Real.log (N + 3) / c) * Real.log (N + 3)) := by ring
  have h2 : K * x ^ 3 * ((1 + Real.log (N + 3) / c) * Real.log (N + 3)) ≤
      K * x ^ 3 * ((3 + 9 / c) * N) := mul_le_mul_of_nonneg_left h hKx
  have h3 : K * (3 + 9 / c) * x ^ 3 / N = K * x ^ 3 * ((3 + 9 / c) * N) / N ^ 2 := by
    rw [div_eq_div_iff hN0.ne' (pow_pos hN0 2).ne']
    ring
  rw [h1, h3]
  exact div_le_div_of_nonneg_right h2 (sq_nonneg N)

/-- **M6b, the explicit formula at one height as a real inequality**, under RH: if
`ζ(1/2 + iT) ≠ 0`, `Γ` is zero data at height `T` and the scaled edges are at most `B`, then
`|ψ₁(x) - x²/2 + psiOneZeroSum Γ x| ≤ ‖ζ'(0)/ζ(0)‖ x + B + x³ perronSum/(πT)`. -/
theorem psiOne_abs_le_of_trunc (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x T B : ℝ}
    (hx : 0 < x) (hT : 0 < T) (hΓ : IsCriticalOrdinates T Γ)
    (hTz : riemannZeta (critPt T) ≠ 0)
    (hE : ‖(x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T‖ ≤ B) :
    |psiOne x - x ^ 2 / 2 + psiOneZeroSum Γ x| ≤
      ‖deriv riemannZeta 0 / riemannZeta 0‖ * x + B + x ^ 3 * perronSum / (π * T) := by
  have h := psiOne_explicit_trunc hRH hx hT hΓ hTz
  set D : ℂ := deriv riemannZeta 0 / riemannZeta 0 with hD
  set E : ℂ := (x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T with hEdef
  set P : ℂ := (psiOne x : ℂ) - ((x : ℂ) ^ 2 / 2 - x * D - (psiOneZeroSum Γ x : ℂ) + E) with hP
  have h' : ‖P‖ ≤ x ^ 3 * perronSum / (π * T) := h
  have hE' : ‖E‖ ≤ B := hE
  have key : ((psiOne x - x ^ 2 / 2 + psiOneZeroSum Γ x : ℝ) : ℂ) = P - x * D + E := by
    rw [hP]
    push_cast
    ring
  have hxD : ‖(x : ℂ) * D‖ = ‖D‖ * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, mul_comm]
  have habs : |psiOne x - x ^ 2 / 2 + psiOneZeroSum Γ x| =
      ‖((psiOne x - x ^ 2 / 2 + psiOneZeroSum Γ x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, key]
  have h1 := norm_add_le (P - (x : ℂ) * D) E
  have h2 := norm_sub_le P ((x : ℂ) * D)
  rw [hxD] at h2
  linarith

/-- **M6, the limit `T → ∞`: Ingham's explicit formula for `ψ₁` from Landau's lemma.** Under RH,
for zero data `Γ` and `x ≥ 2`, every limit `Z` of the truncations `psiOneZeroSum (Γ T) x` satisfies
`|ψ₁(x) - x²/2 + Z| ≤ (‖ζ'(0)/ζ(0)‖ + K₁) x`, with `K₁` the left-edge constant of
`perronEdges_good_height`; the truncations converge (`psiOneZeroSum_converges`), so
`PsiOneExplicitStatement` holds. -/
theorem psiOneExplicit_of_landau (hL : LandauLemmaStatement) : PsiOneExplicitStatement := by
  apply psiOneExplicit_of_bound
  intro hRH Γ hΓ
  obtain ⟨K₁, K₂, c, hK₂, hc, hE⟩ := perronEdges_good_height hL hRH
  refine ⟨‖deriv riemannZeta 0 / riemannZeta 0‖ + K₁, fun x hx Z hZ => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hgood : ∀ n : ℕ, ∃ T ∈ Set.Icc ((n : ℝ) + 4) ((n : ℝ) + 4 + 1),
      riemannZeta (critPt T) ≠ 0 ∧
      ‖(x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T‖ ≤
        K₁ * x + K₂ * (1 + Real.log ((n : ℝ) + 4 + 3) / c) * Real.log ((n : ℝ) + 4 + 3) *
          x ^ 3 / ((n : ℝ) + 4) ^ 2 := fun n =>
    hE x ((n : ℝ) + 4) hx1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  choose T hTI hTz hTE using hgood
  have hTtend : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [(hTI n).1]) tendsto_natCast_atTop_atTop
  have h39 : 0 ≤ 3 + 9 / c := by
    have := div_pos (by norm_num : (0 : ℝ) < 9) hc
    linarith
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  set D' : ℝ := K₂ * (3 + 9 / c) * x ^ 3 + x ^ 3 * perronSum / π with hD'
  have hD'0 : 0 ≤ D' :=
    add_nonneg (mul_nonneg (mul_nonneg hK₂ h39) hx3)
      (div_nonneg (mul_nonneg hx3 perronSum_nonneg) Real.pi_pos.le)
  have hbound : ∀ n : ℕ, |psiOne x - x ^ 2 / 2 + psiOneZeroSum (Γ (T n)) x| ≤
      (‖deriv riemannZeta 0 / riemannZeta 0‖ + K₁) * x + D' * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith
    have hTn : (n : ℝ) + 4 ≤ T n := (hTI n).1
    have hT0 : 0 < T n := by linarith
    have h1 := psiOne_abs_le_of_trunc hRH hx0 hT0 (hΓ (T n)) (hTz n) (hTE n)
    have h2 := edgeErr_div_le hN hc hK₂ hx0.le
    have h3 : x ^ 3 * perronSum / (π * T n) ≤ x ^ 3 * perronSum / π / ((n : ℝ) + 4) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hx3 perronSum_nonneg)
        (mul_pos Real.pi_pos (by linarith)) (mul_le_mul_of_nonneg_left hTn Real.pi_pos.le)
    have h4 : D' / ((n : ℝ) + 4) ≤ D' / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left hD'0 (by linarith) (by linarith)
    have h5 : D' / ((n : ℝ) + 4) = K₂ * (3 + 9 / c) * x ^ 3 / ((n : ℝ) + 4) +
        x ^ 3 * perronSum / π / ((n : ℝ) + 4) := by
      rw [hD', add_div]
    rw [mul_one_div, add_mul]
    linarith
  have hlhs : Tendsto (fun n : ℕ => |psiOne x - x ^ 2 / 2 + psiOneZeroSum (Γ (T n)) x|) atTop
      (𝓝 |psiOne x - x ^ 2 / 2 + Z|) :=
    ((hZ.comp hTtend).const_add (psiOne x - x ^ 2 / 2)).abs
  have hrhs : Tendsto (fun n : ℕ => (‖deriv riemannZeta 0 / riemannZeta 0‖ + K₁) * x +
      D' * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 ((‖deriv riemannZeta 0 / riemannZeta 0‖ + K₁) * x + D' * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D').const_add _
  have hlim := le_of_tendsto_of_tendsto' hlhs hrhs hbound
  rw [mul_zero, add_zero] at hlim
  exact hlim

/-- **`VonKochStatement` from Landau's lemma**: `psiOneExplicit_of_landau` with run 42's
`vonKoch_of_psiOne`. -/
theorem vonKoch_of_landau (hL : LandauLemmaStatement) : VonKochStatement :=
  vonKoch_of_psiOne (psiOneExplicit_of_landau hL)

/-- **The backbone with Ingham's formula replaced by Landau's lemma.** For `0 < η < 1`,
`ExplicitFormulaLemmaStatement`, `LandauLemmaStatement`, `SaffariVaughanBoundStatement` and the
open hypothesis `AvgPairHyp η` give `F ≈ 1` on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_landau (hEF : ExplicitFormulaLemmaStatement)
    (hL : LandauLemmaStatement) (hSV : SaffariVaughanBoundStatement) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_psiOne hEF (psiOneExplicit_of_landau hL) hSV hη0 hη1 hP

end MPCClean

#print axioms MPCClean.log_le_two_sqrt
#print axioms MPCClean.edgeErr_le
#print axioms MPCClean.edgeErr_div_le
#print axioms MPCClean.psiOne_abs_le_of_trunc
#print axioms MPCClean.psiOneExplicit_of_landau
#print axioms MPCClean.vonKoch_of_landau
#print axioms MPCClean.fNearOne_of_avgPair_landau
