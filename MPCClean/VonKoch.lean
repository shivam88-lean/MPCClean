import Mathlib
import MPCClean.G2Assembly

/-!
# Angle 13 step 32 (run 42): von Koch's bound from Ingham's explicit formula for `ψ₁`

`VonKochStatement` (`FejerPlancherel.lean`), `|ψ(x) - x| ≤ C √x log² x` under RH, is one of the
three stated RH inputs of G2 (`primesToFejer_of_inputs`, `G2Assembly.lean`). This file derives it
from a more basic stated input, Ingham's explicit formula for `ψ₁(x) = ∫₀ˣ ψ`
(Ingham, *The Distribution of Prime Numbers*, ch. IV, Thm 28):

`ψ₁(x) = x²/2 - ∑_ρ x^{ρ+1}/(ρ(ρ+1)) - x ζ'(0)/ζ(0) + ζ'(-1)/ζ(-1) - ∑_{r≥1} x^{1-2r}/(2r(2r-1))`,

so that `|ψ₁(x) - x²/2 + ∑_ρ x^{ρ+1}/(ρ(ρ+1))| ≤ C x` for `x ≥ 2` (`PsiOneExplicitStatement`, stated
on the zero data, not proved here). The route:

1. `psiOne x = ∑_{n ≤ x} Λ(n)(x - n)₊`, and `ψ` is nondecreasing, so for `x, h ≥ 0`
   `h ψ(x) ≤ ψ₁(x + h) - ψ₁(x) ≤ h ψ(x + h)` (`psiOne_sub_ge`, `psiOne_sub_le`; elementary).
2. The zero sum, pair by pair: with `ρ = 1/2 + iγ`, `q_γ(y) = y^{ρ+1}/(ρ(ρ+1))` and the pair term
   `2 Re q_γ(y)`, for `0 < x`, `0 ≤ h ≤ x`:
   `|Δ_h (2 Re q_γ)(x)| ≤ 12 h √x/(1 + |γ|)` (from `∫ₓ^{x+h} t^ρ dt`, `integral_cpow`) and
   `≤ 40 x √x/(1 + γ²)` (from `|y^{ρ+1}| = y^{3/2}`) (`vk_term_sub_le_A`, `vk_term_sub_le_B`).
3. Summed with the block counts of `LocalZeroCountStatement` (a theorem since run 33), splitting
   at `|γ| = x` (`sum_inv_one_add_abs_le`, `cauchySum_le_of_blockCount_dist`):
   `|Δ_h Z(x)| ≤ 24576 C (h √x log² x + √x log x)` for `2 ≤ x`, `0 ≤ h ≤ x`, uniformly in the
   truncation height (`psiOneZeroSum_sub_le`). RH is not used here: the zero data list
   critical-line ordinates by definition.
4. Unsmoothing (`vonKoch_of_smoothed`, any function `Z`): from `|ψ₁ - x²/2 + Z| ≤ C₁ x` and the
   increment bound of step 3, take `h = √x`; then `ψ(x) - x` and `x - ψ(x)` are at most
   `√x/2 + C₂(√x log² x + log x) + C₁(2√x + 1)` for `x ≥ 4`, and `|ψ(x) - x| ≤ 28` for `x < 4`.
5. `vonKoch_of_psiOne`: `PsiOneExplicitStatement → VonKochStatement`, and the backbone corollary
   `fNearOne_of_avgPair_psiOne`.

6. Side results: under RH the truncated zero sums converge (`psiOneZeroSum_converges`, via Chan's
   majorant at `t = 0`; RH enters only because `ChanLemma37Statement` carries it), so only the bound
   in `PsiOneExplicitStatement` is an input (`psiOneExplicit_of_bound`). `vonKoch_of_psiOne` does not
   use them.

This trades one stated classical input (von Koch's bound) for a more basic one (Ingham's
explicit formula with an `O(x)` error); the derivation is Ingham's own differencing of `ψ₁`
(ch. IV). The two inputs are logically incomparable, and `PsiOneExplicitStatement` still carries
the hard analytic content: bounds for `ζ'/ζ` on horizontal lines and to the left of the critical
strip, and the residues at `1`, `0` and the zeros. Its first step, the Perron identity on
`Re s = 2` (Mellin inversion with the kernel `1/(s(s+1))`), is proved in `PsiOnePerron.lean`
(run 43). This file formalizes the elementary half. Classical and only formalized here; nothing in
this file bears on `AvgPairHyp η`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## `ψ₁` and unsmoothing -/

/-- Ingham's `ψ₁(x) = ∫₀ˣ ψ(t) dt = ∑_{n ≤ x} Λ(n)(x - n)`, written with `(x - n)₊`, so that any
range `0 ≤ n ≤ N` with `N ≥ ⌊x⌋₊` gives the same sum (`psiOne_eq_sum_of_le`). -/
noncomputable def psiOne (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, (Λ n : ℝ) * max (x - n) 0

/-- `ψ₁(x) = ∑_{0 ≤ n ≤ N} Λ(n)(x - n)₊` for every `N ≥ ⌊x⌋₊`. -/
theorem psiOne_eq_sum_of_le {x : ℝ} {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    psiOne x = ∑ n ∈ Icc 0 N, (Λ n : ℝ) * max (x - n) 0 := by
  unfold psiOne
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) (fun n _ hn' => ?_)
  have hlt : ⌊x⌋₊ < n := by
    by_contra hle
    exact hn' (Finset.mem_Icc.mpr ⟨Nat.zero_le n, not_lt.mp hle⟩)
  have hxn : x < (n : ℝ) := by
    rcases lt_or_ge x 0 with hx | hx
    · exact lt_of_lt_of_le hx (Nat.cast_nonneg n)
    · exact (Nat.floor_lt hx).mp hlt
  rw [max_eq_right (show x - (n : ℝ) ≤ 0 by linarith), mul_zero]

/-- **Lower unsmoothing.** `h ψ(x) ≤ ψ₁(x + h) - ψ₁(x)` for `x, h ≥ 0`. -/
theorem psiOne_sub_ge {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * Chebyshev.psi x ≤ psiOne (x + h) - psiOne x := by
  have hN : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  rw [psiOne_eq_sum_of_le (le_refl ⌊x + h⌋₊), psiOne_eq_sum_of_le hN, ← Finset.sum_sub_distrib,
    Chebyshev.psi_eq_sum_Icc, Finset.mul_sum]
  calc ∑ n ∈ Icc 0 ⌊x⌋₊, h * (Λ n : ℝ)
      = ∑ n ∈ Icc 0 ⌊x⌋₊, ((Λ n : ℝ) * max (x + h - n) 0 - (Λ n : ℝ) * max (x - n) 0) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn2 : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn2).trans (Nat.floor_le hx)
        rw [max_eq_left (show (0 : ℝ) ≤ x + h - n by linarith),
          max_eq_left (show (0 : ℝ) ≤ x - n by linarith)]
        ring
    _ ≤ ∑ n ∈ Icc 0 ⌊x + h⌋₊,
          ((Λ n : ℝ) * max (x + h - n) 0 - (Λ n : ℝ) * max (x - n) 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hN)
          (fun n _ _ => ?_)
        have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have hm : max (x - n) 0 ≤ max (x + h - n) 0 :=
          max_le (le_trans (by linarith) (le_max_left (x + h - n) 0)) (le_max_right _ _)
        have := mul_le_mul_of_nonneg_left hm hΛ
        linarith

/-- **Upper unsmoothing.** `ψ₁(x + h) - ψ₁(x) ≤ h ψ(x + h)` for `h ≥ 0`. -/
theorem psiOne_sub_le {x h : ℝ} (hh : 0 ≤ h) :
    psiOne (x + h) - psiOne x ≤ h * Chebyshev.psi (x + h) := by
  have hN : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  rw [psiOne_eq_sum_of_le (le_refl ⌊x + h⌋₊), psiOne_eq_sum_of_le hN, ← Finset.sum_sub_distrib,
    Chebyshev.psi_eq_sum_Icc, Finset.mul_sum]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hm : max (x + h - n) 0 ≤ max (x - n) 0 + h :=
    max_le (by linarith [le_max_left (x - (n : ℝ)) 0]) (by linarith [le_max_right (x - (n : ℝ)) 0])
  have := mul_le_mul_of_nonneg_left hm hΛ
  linarith

/-! ## Unsmoothing algebra -/

/-- The algebra of the upper bound: from `s ψ(x) ≤ ψ₁(x + s) - ψ₁(x)`, the explicit formula at
`x` and `x + s`, and the increment bound, with `x = s²`. -/
theorem vk_upper_alg {s x p P0 P1 Z0 Z1 c₁ c₂ L : ℝ} (hs : 0 < s) (hx : x = s ^ 2)
    (h1 : s * p ≤ P1 - P0)
    (hE1 : |P1 - (x + s) ^ 2 / 2 + Z1| ≤ c₁ * (x + s))
    (hE0 : |P0 - x ^ 2 / 2 + Z0| ≤ c₁ * x)
    (hV : |Z1 - Z0| ≤ c₂ * (s * s * L ^ 2 + s * L)) :
    p - x ≤ s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s + 1) := by
  rw [abs_le] at hE1 hE0 hV
  obtain ⟨a1, a2⟩ := hE1
  obtain ⟨b1, b2⟩ := hE0
  obtain ⟨v1, v2⟩ := hV
  have e1 : (x + s) ^ 2 / 2 - x ^ 2 / 2 = s * x + s ^ 2 / 2 := by ring
  have e2 : c₁ * (x + s) + c₁ * x = c₁ * (2 * s ^ 2 + s) := by rw [hx]; ring
  have key : s * (p - x) ≤ s * (s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s + 1)) := by
    have e3 : s * (s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s + 1))
        = s ^ 2 / 2 + c₂ * (s * s * L ^ 2 + s * L) + c₁ * (2 * s ^ 2 + s) := by ring
    rw [e3]
    linarith
  exact le_of_mul_le_mul_left key hs

/-- The algebra of the lower bound: from `ψ₁(x) - ψ₁(x - s) ≤ s ψ(x)`, the explicit formula at
`x` and `y = x - s`, and the increment bound, with `x = s²`. -/
theorem vk_lower_alg {s x y p Px Py Zx Zy c₁ c₂ L : ℝ} (hs : 0 < s) (hx : x = s ^ 2)
    (hy : y = x - s) (h1 : Px - Py ≤ s * p)
    (hEx : |Px - x ^ 2 / 2 + Zx| ≤ c₁ * x) (hEy : |Py - y ^ 2 / 2 + Zy| ≤ c₁ * y)
    (hV : |Zx - Zy| ≤ c₂ * (s * s * L ^ 2 + s * L)) :
    x - p ≤ s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s - 1) := by
  rw [abs_le] at hEx hEy hV
  obtain ⟨a1, a2⟩ := hEx
  obtain ⟨b1, b2⟩ := hEy
  obtain ⟨v1, v2⟩ := hV
  have e1 : x ^ 2 / 2 - y ^ 2 / 2 = s * x - s ^ 2 / 2 := by rw [hy]; ring
  have e2 : c₁ * x + c₁ * y = c₁ * (2 * s ^ 2 - s) := by rw [hy, hx]; ring
  have key : s * (x - p) ≤ s * (s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s - 1)) := by
    have e3 : s * (s / 2 + c₂ * (s * L ^ 2 + L) + c₁ * (2 * s - 1))
        = s ^ 2 / 2 + c₂ * (s * s * L ^ 2 + s * L) + c₁ * (2 * s ^ 2 - s) := by ring
    rw [e3]
    linarith
  exact le_of_mul_le_mul_left key hs

/-- `y ↦ b(h √y log² y + √y log y)` is nondecreasing on `[1, ∞)` for `b, h ≥ 0`. -/
theorem vk_mono_bound {b h y x : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hy : 1 ≤ y) (hyx : y ≤ x) :
    b * (h * Real.sqrt y * Real.log y ^ 2 + Real.sqrt y * Real.log y)
      ≤ b * (h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x) := by
  have hs : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hl : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hl2 : Real.log y ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have h1 : h * Real.sqrt y ≤ h * Real.sqrt x := mul_le_mul_of_nonneg_left hs hh
  have h2 : h * Real.sqrt y * Real.log y ^ 2 ≤ h * Real.sqrt x * Real.log x ^ 2 :=
    mul_le_mul h1 hl2 (sq_nonneg _) (mul_nonneg hh (Real.sqrt_nonneg x))
  have h3 : Real.sqrt y * Real.log y ≤ Real.sqrt x * Real.log x :=
    mul_le_mul hs hl hl0 (Real.sqrt_nonneg x)
  exact mul_le_mul_of_nonneg_left (by linarith) hb

/-- **Small `x`.** For `2 ≤ x ≤ 4` and `C ≥ 129`, `|ψ(x) - x| ≤ 28 ≤ C √x log² x`. -/
theorem vk_small_case {x C : ℝ} (hx : 2 ≤ x) (hx4 : x ≤ 4) (hC : 129 ≤ C) :
    |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hψ0 : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
  have hψ1 : Chebyshev.psi x ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx0
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hψ2 : Chebyshev.psi x ≤ 28 := by
    have := mul_le_mul_of_nonneg_right (show Real.log 4 + 4 ≤ 7 by linarith) hx0
    linarith
  have habs : |Chebyshev.psi x - x| ≤ 28 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs1 : 1 ≤ Real.sqrt x := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hl : 1 / 2 ≤ Real.log x := by
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hl2 : 1 / 4 ≤ Real.log x ^ 2 := by
    have := mul_le_mul hl hl (by norm_num) (by linarith)
    nlinarith
  have hq : 1 / 4 ≤ Real.sqrt x * Real.log x ^ 2 := by
    have := mul_le_mul hs1 hl2 (by norm_num) (by linarith)
    linarith
  have hC0 : 0 ≤ C := by linarith
  calc |Chebyshev.psi x - x| ≤ 28 := habs
    _ ≤ C * (1 / 4) := by linarith
    _ ≤ C * (Real.sqrt x * Real.log x ^ 2) := mul_le_mul_of_nonneg_left hq hC0
    _ = C * Real.sqrt x * Real.log x ^ 2 := by ring

/-- For `s, L ≥ 1`: `1 ≤ L²`, `s ≤ s L²` and `L ≤ s L²`. -/
theorem vk_log_facts {s L : ℝ} (hs : 1 ≤ s) (hL : 1 ≤ L) :
    1 ≤ L ^ 2 ∧ s ≤ s * L ^ 2 ∧ L ≤ s * L ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 := mul_le_mul hL hL zero_le_one hL0
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hL2 hs0
  have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg L)
  refine ⟨hL2, by nlinarith, by nlinarith⟩

/-- **Large `x`.** For `x ≥ 4`, `a, b ≥ 0`, the explicit formula with error `a x` and the
increment bound with constant `b` give `|ψ(x) - x| ≤ (129 + 2b + 3a) √x log² x` (`h = √x`). -/
theorem vk_large_case (Z : ℝ → ℝ) {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx4 : 4 ≤ x)
    (hE : ∀ x : ℝ, 2 ≤ x → |psiOne x - x ^ 2 / 2 + Z x| ≤ a * x)
    (hV : ∀ x : ℝ, 2 ≤ x → ∀ h : ℝ, 1 ≤ h → h ≤ x →
      |Z (x + h) - Z x| ≤ b * (h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x)) :
    |Chebyshev.psi x - x| ≤ (129 + 2 * b + 3 * a) * Real.sqrt x * Real.log x ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2 : 2 ≤ Real.sqrt x := by nlinarith [hss, hs0, hx4]
  have hspos : 0 < Real.sqrt x := by linarith
  have hsx2 : 2 * Real.sqrt x ≤ x := by
    have h := mul_le_mul_of_nonneg_right hs2 hs0
    linarith
  have hL1 : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hL0 : 0 ≤ Real.log x := by linarith
  -- upper bound, `h = √x` at `x`
  have hup : Chebyshev.psi x - x
      ≤ Real.sqrt x / 2 + b * (Real.sqrt x * Real.log x ^ 2 + Real.log x)
        + a * (2 * Real.sqrt x + 1) :=
    vk_upper_alg hspos hsx.symm (psiOne_sub_ge hx0 hs0) (hE (x + Real.sqrt x) (by linarith))
      (hE x (by linarith)) (hV x (by linarith) (Real.sqrt x) (by linarith) (by linarith))
  -- lower bound, `h = √x` at `y = x - √x`
  have hy2 : 2 ≤ x - Real.sqrt x := by linarith
  have hlow0 := psiOne_sub_le (x := x - Real.sqrt x) hs0
  rw [show x - Real.sqrt x + Real.sqrt x = x by ring] at hlow0
  have hVy := hV (x - Real.sqrt x) hy2 (Real.sqrt x) (by linarith) (by linarith)
  rw [show x - Real.sqrt x + Real.sqrt x = x by ring] at hVy
  have hVy' : |Z x - Z (x - Real.sqrt x)|
      ≤ b * (Real.sqrt x * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x) :=
    hVy.trans (vk_mono_bound hb hs0 (by linarith) (by linarith))
  have hdown : x - Chebyshev.psi x
      ≤ Real.sqrt x / 2 + b * (Real.sqrt x * Real.log x ^ 2 + Real.log x)
        + a * (2 * Real.sqrt x - 1) :=
    vk_lower_alg hspos hsx.symm rfl hlow0 (hE x (by linarith)) (hE (x - Real.sqrt x) hy2) hVy'
  -- the common bound
  obtain ⟨hL2, f1, f2⟩ := vk_log_facts (show (1 : ℝ) ≤ Real.sqrt x by linarith) hL1
  have f3 : b * Real.log x ≤ b * (Real.sqrt x * Real.log x ^ 2) := mul_le_mul_of_nonneg_left f2 hb
  have f4 : a * 1 ≤ a * Real.sqrt x := mul_le_mul_of_nonneg_left (by linarith) ha
  have f5 : a * Real.sqrt x ≤ a * (Real.sqrt x * Real.log x ^ 2) := mul_le_mul_of_nonneg_left f1 ha
  have f6 : 0 ≤ Real.sqrt x * Real.log x ^ 2 := mul_nonneg hs0 (sq_nonneg _)
  have hU : Real.sqrt x / 2 + b * (Real.sqrt x * Real.log x ^ 2 + Real.log x)
        + a * (2 * Real.sqrt x + 1)
      ≤ (129 + 2 * b + 3 * a) * Real.sqrt x * Real.log x ^ 2 := by
    have e : (129 + 2 * b + 3 * a) * Real.sqrt x * Real.log x ^ 2
        = 129 * (Real.sqrt x * Real.log x ^ 2) + 2 * (b * (Real.sqrt x * Real.log x ^ 2))
          + 3 * (a * (Real.sqrt x * Real.log x ^ 2)) := by ring
    rw [e]
    linarith
  have hfa : a * (2 * Real.sqrt x - 1) ≤ a * (2 * Real.sqrt x + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  rw [abs_le]
  constructor <;> linarith

/-- **Unsmoothing.** If a function `Z` satisfies the `ψ₁` explicit formula with error `C₁ x` for
`x ≥ 2` and the increment bound `|Z(x + h) - Z(x)| ≤ C₂(h √x log² x + √x log x)` for
`2 ≤ x`, `1 ≤ h ≤ x`, then `|ψ(x) - x| ≤ C √x log² x` for `x ≥ 2`. -/
theorem vonKoch_of_smoothed (Z : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hE : ∀ x : ℝ, 2 ≤ x → |psiOne x - x ^ 2 / 2 + Z x| ≤ C₁ * x)
    (hV : ∀ x : ℝ, 2 ≤ x → ∀ h : ℝ, 1 ≤ h → h ≤ x →
      |Z (x + h) - Z x| ≤ C₂ * (h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x)) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  have ha : 0 ≤ |C₁| := abs_nonneg C₁
  have hb : 0 ≤ |C₂| := abs_nonneg C₂
  have hE' : ∀ x : ℝ, 2 ≤ x → |psiOne x - x ^ 2 / 2 + Z x| ≤ |C₁| * x := fun x hx =>
    (hE x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith))
  have hV' : ∀ x : ℝ, 2 ≤ x → ∀ h : ℝ, 1 ≤ h → h ≤ x →
      |Z (x + h) - Z x|
        ≤ |C₂| * (h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x) := by
    intro x hx h h1 hhx
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h0 : 0 ≤ h := by linarith
    have hnn : 0 ≤ h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x :=
      add_nonneg (mul_nonneg (mul_nonneg h0 hs) (sq_nonneg _)) (mul_nonneg hs hl)
    exact (hV x hx h h1 hhx).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hnn)
  refine ⟨129 + 2 * |C₂| + 3 * |C₁|, fun x hx => ?_⟩
  have hC : 129 ≤ 129 + 2 * |C₂| + 3 * |C₁| := by linarith
  rcases lt_or_ge x 4 with hx4 | hx4
  · exact vk_small_case hx hx4.le hC
  · exact vk_large_case Z ha hb hx4 hE' hV'

/-! ## The zero sum of Ingham's formula, pair by pair -/

/-- `q_γ(y) = y^{ρ+1}/(ρ(ρ + 1))` for `ρ = 1/2 + iγ`. -/
noncomputable def vkQuot (y γ : ℝ) : ℂ :=
  (y : ℂ) ^ (critPt γ + 1) / (critPt γ * (critPt γ + 1))

/-- `2 Re q_γ(y)`: the contribution of the pair `ρ = 1/2 + iγ`, `ρ̄ = 1/2 - iγ` to
`∑_ρ y^{ρ+1}/(ρ(ρ+1))` (for `y > 0`, `y^{ρ̄+1} = conj(y^{ρ+1})`). -/
noncomputable def psiOneZeroTerm (y γ : ℝ) : ℝ := 2 * (vkQuot y γ).re

/-- The truncated zero sum `∑_{γ∈s} 2 Re(y^{ρ+1}/(ρ(ρ+1)))` over a multiset of ordinates. -/
noncomputable def psiOneZeroSum (s : Multiset ℝ) (y : ℝ) : ℝ := (s.map (psiOneZeroTerm y)).sum

/-- STATEMENT of a known theorem (Ingham, *The Distribution of Prime Numbers*, ch. IV, Thm 28):
`ψ₁(x) = x²/2 - ∑_ρ x^{ρ+1}/(ρ(ρ+1)) - x ζ'(0)/ζ(0) + ζ'(-1)/ζ(-1) - ∑_{r≥1} x^{1-2r}/(2r(2r-1))`
for `x ≥ 1`, the sum over the nontrivial zeros with multiplicity (absolutely convergent). The last
three terms are `-x log 2π + O(1)`, so `O(x)` for `x ≥ 2`. Under RH every nontrivial zero is
`1/2 ± iγ` with `γ ≠ 0` (`ζ(1/2) ≠ 0`), conjugate zeros have equal multiplicity, and the zero data
list the `γ > 0` with multiplicity, so the zero sum is the limit of the truncations
`psiOneZeroSum (Γ T) x` (the pair term is `2 Re`). Here:
under RH, for zero data `Γ`, there is `C` such that for every `x ≥ 2` the truncations converge to
some `Z` with `|ψ₁(x) - x²/2 + Z| ≤ C x`. Not proved here: Mathlib v4.36.0 has no explicit
formula. -/
def PsiOneExplicitStatement : Prop :=
  RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∃ Z : ℝ,
      Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 Z) ∧
      |psiOne x - x ^ 2 / 2 + Z| ≤ C * x

theorem vk_critPt_ne_zero (γ : ℝ) : critPt γ ≠ 0 := by
  intro h0
  have h := congrArg Complex.re h0
  rw [Complex.zero_re, critPt_re] at h
  norm_num at h

theorem vk_critPt_add_one_ne_zero (γ : ℝ) : critPt γ + 1 ≠ 0 := by
  intro h0
  have h := congrArg Complex.re h0
  rw [Complex.add_re, Complex.one_re, Complex.zero_re, critPt_re] at h
  norm_num at h

/-- `1 + |γ| ≤ 3‖ρ‖`, from `‖ρ‖ ≥ Re ρ = 1/2` and `‖ρ‖ ≥ |Im ρ| = |γ|`. -/
theorem vk_norm_critPt_ge (γ : ℝ) : 1 + |γ| ≤ 3 * ‖critPt γ‖ := by
  have h1 := Complex.abs_re_le_norm (critPt γ)
  have h2 := Complex.abs_im_le_norm (critPt γ)
  rw [critPt_re, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [critPt_im] at h2
  linarith

/-- `(1 + γ²)/4 ≤ ‖ρ(ρ + 1)‖`, from `‖ρ‖‖ρ + 1‖ ≥ γ²` and `≥ (1/2)(3/2)`. -/
theorem vk_norm_mul_ge (γ : ℝ) : (1 + γ ^ 2) / 4 ≤ ‖critPt γ * (critPt γ + 1)‖ := by
  have h1 := Complex.abs_re_le_norm (critPt γ)
  have h2 := Complex.abs_im_le_norm (critPt γ)
  have h3 := Complex.abs_re_le_norm (critPt γ + 1)
  have h4 := Complex.abs_im_le_norm (critPt γ + 1)
  rw [critPt_re, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [critPt_im] at h2
  rw [Complex.add_re, Complex.one_re, critPt_re,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1)] at h3
  rw [Complex.add_im, Complex.one_im, critPt_im, add_zero] at h4
  rw [norm_mul]
  have p1 : |γ| * |γ| ≤ ‖critPt γ‖ * ‖critPt γ + 1‖ :=
    mul_le_mul h2 h4 (abs_nonneg γ) (norm_nonneg _)
  have p2 : 1 / 2 * (1 / 2 + 1) ≤ ‖critPt γ‖ * ‖critPt γ + 1‖ :=
    mul_le_mul h1 h3 (by norm_num) (norm_nonneg _)
  have p3 : |γ| * |γ| = γ ^ 2 := by rw [← sq, sq_abs]
  have p4 := sq_nonneg γ
  linarith

/-- `√(x + h) ≤ 2√x` for `0 ≤ h ≤ x`. -/
theorem vk_sqrt_add_le {x h : ℝ} (hx : 0 ≤ x) (hhx : h ≤ x) :
    Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
  have e : (2 * Real.sqrt x) * (2 * Real.sqrt x) = 4 * x := by
    rw [show (2 * Real.sqrt x) * (2 * Real.sqrt x) = 4 * (Real.sqrt x * Real.sqrt x) by ring,
      Real.mul_self_sqrt hx]
  calc Real.sqrt (x + h) ≤ Real.sqrt ((2 * Real.sqrt x) * (2 * Real.sqrt x)) :=
        Real.sqrt_le_sqrt (by rw [e]; linarith)
    _ = 2 * Real.sqrt x := Real.sqrt_mul_self (by positivity)

theorem vk_div_le_div {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)

/-- `|y^{ρ+1}| = y^{3/2} = y √y` for `y > 0`. -/
theorem vk_norm_cpow_succ {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    ‖(y : ℂ) ^ (critPt γ + 1)‖ = y * Real.sqrt y := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.add_re, Complex.one_re, critPt_re,
    Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

/-- **First increment bound.** `‖q_γ(x + h) - q_γ(x)‖ ≤ h √(x + h)/‖ρ‖` for `x > 0`, `h ≥ 0`,
since `(x + h)^{ρ+1} - x^{ρ+1} = (ρ + 1)∫ₓ^{x+h} t^ρ dt` and `|t^ρ| = √t`. -/
theorem vk_norm_quot_sub_le_A (γ : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ‖vkQuot (x + h) γ - vkQuot x γ‖ ≤ h * Real.sqrt (x + h) / ‖critPt γ‖ := by
  have hre : -1 < (critPt γ).re := by rw [critPt_re]; norm_num
  have hI := integral_cpow (a := x) (b := x + h) (Or.inl hre)
  have hne1 := vk_critPt_add_one_ne_zero γ
  have hnum : ((x + h : ℝ) : ℂ) ^ (critPt γ + 1) - (x : ℂ) ^ (critPt γ + 1)
      = (critPt γ + 1) * ∫ t in x..x + h, (t : ℂ) ^ (critPt γ) := by
    rw [← (eq_div_iff hne1).mp hI]
    ring
  have hbd : ‖∫ t in x..x + h, (t : ℂ) ^ (critPt γ)‖ ≤ Real.sqrt (x + h) * |x + h - x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith : x ≤ x + h)] at ht
    have ht0 : 0 < t := lt_trans hx ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, critPt_re, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt ht.2
  have hq : vkQuot (x + h) γ - vkQuot x γ
      = ((critPt γ + 1) * ∫ t in x..x + h, (t : ℂ) ^ (critPt γ))
        / (critPt γ * (critPt γ + 1)) := by
    unfold vkQuot
    rw [← sub_div, hnum]
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr (vk_critPt_ne_zero γ)
  have hn1 : 0 < ‖critPt γ + 1‖ := norm_pos_iff.mpr hne1
  rw [hq, norm_div, norm_mul, norm_mul, mul_comm ‖critPt γ‖ ‖critPt γ + 1‖,
    mul_div_mul_left _ _ hn1.ne']
  refine (vk_div_le_div hbd hn0.le).trans_eq ?_
  rw [show x + h - x = h by ring, abs_of_nonneg hh]
  ring

/-- **Second increment bound.** `‖q_γ(x + h) - q_γ(x)‖ ≤ 20 x √x/(1 + γ²)` for `x > 0`,
`0 ≤ h ≤ x`, from `|y^{ρ+1}| = y √y` and `‖ρ(ρ + 1)‖ ≥ (1 + γ²)/4`. -/
theorem vk_norm_quot_sub_le_B (γ : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x) :
    ‖vkQuot (x + h) γ - vkQuot x γ‖ ≤ 20 * x * Real.sqrt x / (1 + γ ^ 2) := by
  have hxh : 0 < x + h := by linarith
  have hD := vk_norm_mul_ge γ
  have hD0 : 0 < (1 + γ ^ 2) / 4 := by positivity
  have hs := vk_sqrt_add_le hx.le hhx
  have hN : ‖((x + h : ℝ) : ℂ) ^ (critPt γ + 1) - (x : ℂ) ^ (critPt γ + 1)‖
      ≤ 5 * x * Real.sqrt x := by
    refine (norm_sub_le _ _).trans ?_
    rw [vk_norm_cpow_succ hxh, vk_norm_cpow_succ hx]
    have h1 : (x + h) * Real.sqrt (x + h) ≤ (2 * x) * (2 * Real.sqrt x) :=
      mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
    linarith
  have h5 : 0 ≤ 5 * x * Real.sqrt x := mul_nonneg (by linarith) (Real.sqrt_nonneg x)
  unfold vkQuot
  rw [← sub_div, norm_div]
  calc ‖((x + h : ℝ) : ℂ) ^ (critPt γ + 1) - (x : ℂ) ^ (critPt γ + 1)‖
        / ‖critPt γ * (critPt γ + 1)‖
      ≤ 5 * x * Real.sqrt x / ‖critPt γ * (critPt γ + 1)‖ := vk_div_le_div hN (norm_nonneg _)
    _ ≤ 5 * x * Real.sqrt x / ((1 + γ ^ 2) / 4) := div_le_div_of_nonneg_left h5 hD0 hD
    _ = 20 * x * Real.sqrt x / (1 + γ ^ 2) := by
        rw [div_div_eq_mul_div]
        ring

/-- The pair term's increment: `|Δ_h(2 Re q_γ)(x)| ≤ 12 h √x/(1 + |γ|)` for `x > 0`, `0 ≤ h ≤ x`. -/
theorem vk_term_sub_le_A (γ : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x) :
    |psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ| ≤ 12 * h * Real.sqrt x / (1 + |γ|) := by
  have e : psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ
      = 2 * (vkQuot (x + h) γ - vkQuot x γ).re := by
    unfold psiOneZeroTerm
    rw [Complex.sub_re]
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Complex.abs_re_le_norm (vkQuot (x + h) γ - vkQuot x γ)
  have h2 := vk_norm_quot_sub_le_A γ hx hh
  have h3 := vk_norm_critPt_ge γ
  have hs := vk_sqrt_add_le hx.le hhx
  have hg : 0 < (1 + |γ|) / 3 := by positivity
  have hρ : (1 + |γ|) / 3 ≤ ‖critPt γ‖ := by linarith
  have hnum : h * Real.sqrt (x + h) ≤ h * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hs hh
  have hnum0 : 0 ≤ h * (2 * Real.sqrt x) := mul_nonneg hh (by positivity)
  have h4 : h * Real.sqrt (x + h) / ‖critPt γ‖ ≤ h * (2 * Real.sqrt x) / ((1 + |γ|) / 3) :=
    (vk_div_le_div hnum (norm_nonneg _)).trans (div_le_div_of_nonneg_left hnum0 hg hρ)
  have e2 : h * (2 * Real.sqrt x) / ((1 + |γ|) / 3) = 6 * h * Real.sqrt x / (1 + |γ|) := by
    rw [div_div_eq_mul_div]
    ring
  have e3 : 12 * h * Real.sqrt x / (1 + |γ|) = 2 * (6 * h * Real.sqrt x / (1 + |γ|)) := by ring
  rw [e3]
  have := h1.trans (h2.trans (h4.trans_eq e2))
  linarith

/-- The pair term's increment: `|Δ_h(2 Re q_γ)(x)| ≤ 40 x √x/(1 + γ²)` for `x > 0`, `0 ≤ h ≤ x`. -/
theorem vk_term_sub_le_B (γ : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x) :
    |psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ| ≤ 40 * x * Real.sqrt x / (1 + γ ^ 2) := by
  have e : psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ
      = 2 * (vkQuot (x + h) γ - vkQuot x γ).re := by
    unfold psiOneZeroTerm
    rw [Complex.sub_re]
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Complex.abs_re_le_norm (vkQuot (x + h) γ - vkQuot x γ)
  have h2 := vk_norm_quot_sub_le_B γ hx hh hhx
  have e3 : 40 * x * Real.sqrt x / (1 + γ ^ 2) = 2 * (20 * x * Real.sqrt x / (1 + γ ^ 2)) := by
    ring
  rw [e3]
  have := h1.trans h2
  linarith

/-! ## Summing over the zeros -/

/-- `|∑_{γ∈s} f γ| ≤ ∑_{γ∈s} g γ` when `|f| ≤ g` on `s`. -/
theorem vk_msum_abs_le (f g : ℝ → ℝ) :
    ∀ s : Multiset ℝ, (∀ γ ∈ s, |f γ| ≤ g γ) → |(s.map f).sum| ≤ (s.map g).sum := by
  intro s
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih hfg
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := hfg a (Multiset.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun γ hγ => hfg γ (Multiset.mem_cons.mpr (Or.inr hγ)))
    exact abs_le.mpr ⟨by linarith [neg_abs_le (f a), neg_abs_le (s.map f).sum],
      by linarith [le_abs_self (f a), le_abs_self (s.map f).sum]⟩

/-- `|2 Re q_γ(x)| ≤ 8 x √x/(1 + γ²)` for `x > 0`. -/
theorem vk_term_abs_le (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    |psiOneZeroTerm x γ| ≤ 8 * x * Real.sqrt x * (1 / (1 + γ ^ 2)) := by
  unfold psiOneZeroTerm
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Complex.abs_re_le_norm (vkQuot x γ)
  have h2 : ‖vkQuot x γ‖ ≤ 4 * x * Real.sqrt x / (1 + γ ^ 2) := by
    unfold vkQuot
    rw [norm_div, vk_norm_cpow_succ hx]
    have hD := vk_norm_mul_ge γ
    have hD0 : 0 < (1 + γ ^ 2) / 4 := by positivity
    calc x * Real.sqrt x / ‖critPt γ * (critPt γ + 1)‖
        ≤ x * Real.sqrt x / ((1 + γ ^ 2) / 4) :=
          div_le_div_of_nonneg_left (mul_nonneg hx.le (Real.sqrt_nonneg x)) hD0 hD
      _ = 4 * x * Real.sqrt x / (1 + γ ^ 2) := by
          rw [div_div_eq_mul_div]
          ring
  have e : 8 * x * Real.sqrt x * (1 / (1 + γ ^ 2)) = 2 * (4 * x * Real.sqrt x / (1 + γ ^ 2)) := by
    ring
  rw [e]
  linarith

/-- For `T ≤ T'` the truncations differ by at most `4 x √x` times the growth of Chan's majorant
at `t = 0`: `|Z_{T'}(x) - Z_T(x)| ≤ 4 x √x (cauchyMaj (Γ T') 0 - cauchyMaj (Γ T) 0)`. -/
theorem vk_zeroSum_sub_le {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {T T' : ℝ} (h : T ≤ T') {x : ℝ} (hx : 0 < x) :
    |psiOneZeroSum (Γ T') x - psiOneZeroSum (Γ T) x|
      ≤ 4 * x * Real.sqrt x * (cauchyMaj (Γ T') 0 - cauchyMaj (Γ T) 0) := by
  obtain ⟨D, hD⟩ := zeroData_split hΓ h
  have e1 : psiOneZeroSum (Γ T') x - psiOneZeroSum (Γ T) x = (D.map (psiOneZeroTerm x)).sum := by
    unfold psiOneZeroSum
    rw [hD, Multiset.map_add, Multiset.sum_add]
    ring
  have e2 : cauchyMaj (Γ T') 0 - cauchyMaj (Γ T) 0 = cauchyMaj D 0 := by
    rw [hD, cauchyMaj_add]
    ring
  rw [e1, e2]
  have hb := vk_msum_abs_le (psiOneZeroTerm x)
    (fun γ => 4 * x * Real.sqrt x * (1 / (1 + (0 - γ) ^ 2) + 1 / (1 + (0 + γ) ^ 2))) D
    (fun γ _ => by
      have := vk_term_abs_le γ hx
      calc _ ≤ 8 * x * Real.sqrt x * (1 / (1 + γ ^ 2)) := this
        _ = 4 * x * Real.sqrt x * (1 / (1 + (0 - γ) ^ 2) + 1 / (1 + (0 + γ) ^ 2)) := by ring)
  refine hb.trans_eq ?_
  rw [Multiset.sum_map_mul_left]
  rfl

/-- **The zero sum of Ingham's formula converges** under RH: for zero data `Γ` and `x > 0` the
truncations `psiOneZeroSum (Γ T) x` converge as `T → ∞`, since they are Cauchy against Chan's
majorant at `t = 0`, which is monotone and bounded (`chanLemma37_holds`). So the convergence clause
of `PsiOneExplicitStatement` is a theorem; only its bound is an input
(`psiOneExplicit_of_bound`). -/
theorem psiOneZeroSum_converges (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {x : ℝ} (hx : 0 < x) :
    ∃ Z : ℝ, Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 Z) := by
  obtain ⟨C, hC⟩ := chanLemma37_holds hRH Γ hΓ
  have hb : ∀ T : ℝ, cauchyMaj (Γ T) 0 ≤ C * Real.log (0 + 2) := fun T => hC T 0 le_rfl
  have hmono : Monotone (fun T : ℝ => cauchyMaj (Γ T) 0) := fun T T' hTT' =>
    cauchyMaj_mono hΓ hTT' 0
  have hbdd : BddAbove (Set.range (fun T : ℝ => cauchyMaj (Γ T) 0)) := by
    refine ⟨C * Real.log (0 + 2), ?_⟩
    rintro _ ⟨T, rfl⟩
    exact hb T
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hK0 : 0 ≤ 4 * x * Real.sqrt x :=
    mul_nonneg (mul_nonneg (by norm_num) hx.le) (Real.sqrt_nonneg x)
  have hK : 0 < 4 * x * Real.sqrt x + 1 := by linarith
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε' : 0 < ε / (4 * x * Real.sqrt x + 1) := div_pos hε hK
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds
    (show (⨆ T : ℝ, cauchyMaj (Γ T) 0) - ε / (4 * x * Real.sqrt x + 1)
      < ⨆ T : ℝ, cauchyMaj (Γ T) 0 by linarith)))
  refine ⟨N, fun T hT => ?_⟩
  rw [Real.dist_eq]
  show |psiOneZeroSum (Γ T) x - psiOneZeroSum (Γ N) x| < ε
  have h1 := vk_zeroSum_sub_le hΓ hT hx
  have h2 : cauchyMaj (Γ T) 0 ≤ ⨆ T : ℝ, cauchyMaj (Γ T) 0 := le_ciSup hbdd T
  have h3 : (⨆ T : ℝ, cauchyMaj (Γ T) 0) - ε / (4 * x * Real.sqrt x + 1)
      < cauchyMaj (Γ N) 0 := hN N le_rfl
  have hd : cauchyMaj (Γ T) 0 - cauchyMaj (Γ N) 0 < ε / (4 * x * Real.sqrt x + 1) := by
    linarith
  have hd0 : 0 ≤ cauchyMaj (Γ T) 0 - cauchyMaj (Γ N) 0 := by
    linarith [cauchyMaj_mono hΓ hT 0]
  have hd' := (lt_div_iff₀ hK).mp hd
  have hprod : 4 * x * Real.sqrt x * (cauchyMaj (Γ T) 0 - cauchyMaj (Γ N) 0)
      ≤ (cauchyMaj (Γ T) 0 - cauchyMaj (Γ N) 0) * (4 * x * Real.sqrt x + 1) := by
    nlinarith [mul_nonneg hK0 hd0]
  linarith

/-- **`PsiOneExplicitStatement` from its bound alone.** Since the truncations converge under RH
(`psiOneZeroSum_converges`), it suffices that every limit `Z` satisfies `|ψ₁(x) - x²/2 + Z| ≤ C x`. -/
theorem psiOneExplicit_of_bound
    (h : RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Z : ℝ,
        Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 Z) →
        |psiOne x - x ^ 2 / 2 + Z| ≤ C * x) :
    PsiOneExplicitStatement := by
  intro hRH Γ hΓ
  obtain ⟨C, hC⟩ := h hRH Γ hΓ
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨Z, hZ⟩ := psiOneZeroSum_converges hRH hΓ (by linarith : (0 : ℝ) < x)
  exact ⟨Z, hZ, hC x hx Z hZ⟩

theorem vk_log_add_two_le {x : ℝ} (hx : 2 ≤ x) : Real.log (x + 2) ≤ 2 * Real.log x := by
  have h1 : x + 2 ≤ x ^ 2 := by nlinarith
  have h2 := Real.log_le_log (by linarith) h1
  have e : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]
    norm_num
  linarith

theorem vk_log_add_three_le {x : ℝ} (hx : 2 ≤ x) : Real.log (x + 3) ≤ 3 * Real.log x := by
  have hxx : 4 ≤ x * x := by nlinarith
  have h0 := mul_le_mul_of_nonneg_left hxx (by linarith : (0 : ℝ) ≤ x)
  have h1 : x + 3 ≤ x ^ 3 := by nlinarith
  have h2 := Real.log_le_log (by linarith) h1
  have e : Real.log (x ^ 3) = 3 * Real.log x := by
    rw [Real.log_pow]
    norm_num
  linarith

/-- **Zeros with `|γ| ≤ x`.** With block counts `≤ C log(|u| + 2)`:
`|∑ Δ_h(2 Re q_γ)(x)| ≤ 288 C h √x log² x`. -/
theorem vk_near_sum_le (t : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount t u : ℝ) ≤ C * Real.log (|u| + 2)) {x h : ℝ} (hx : 2 ≤ x)
    (hh : 0 ≤ h) (hhx : h ≤ x) (hnear : ∀ γ ∈ t, |γ| ≤ x) :
    |(t.map (fun γ => psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ)).sum|
      ≤ 288 * C * h * Real.sqrt x * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hA := vk_msum_abs_le (fun γ => psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ)
    (fun γ => 12 * h * Real.sqrt x * (1 / (1 + |γ - 0|))) t
    (fun γ _ => by
      rw [sub_zero]
      have := vk_term_sub_le_A γ hx0 hh hhx
      calc _ ≤ 12 * h * Real.sqrt x / (1 + |γ|) := this
        _ = 12 * h * Real.sqrt x * (1 / (1 + |γ|)) := by ring)
  refine hA.trans ?_
  rw [Multiset.sum_map_mul_left]
  have hJ : ∀ γ ∈ t, |γ - 0| < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    intro γ hγ
    rw [sub_zero, Nat.cast_add, Nat.cast_one]
    have h1 := hnear γ hγ
    have h2 := Nat.lt_floor_add_one x
    linarith
  have hS := sum_inv_one_add_abs_le t hC0 hC 0 (⌊x⌋₊ + 1) hJ
  have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl0 : (0 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have key : 4 * C * Real.log (|(0 : ℝ)| + ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 2)
        * Real.log (((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1)
      ≤ 24 * C * Real.log x ^ 2 := by
    have e1 : |(0 : ℝ)| + ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 2 = ((⌊x⌋₊ : ℕ) : ℝ) + 3 := by
      rw [abs_zero, Nat.cast_add, Nat.cast_one]
      ring
    have e2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1 = ((⌊x⌋₊ : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [e1, e2]
    have hA1 : Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 3) ≤ 3 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (vk_log_add_three_le hx)
    have hA2 : Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 2) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (vk_log_add_two_le hx)
    have hb0 : 0 ≤ Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hprod : Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 3) * Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 2)
        ≤ (3 * Real.log x) * (2 * Real.log x) :=
      mul_le_mul hA1 hA2 hb0 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ 4 * C)
    calc 4 * C * Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 3) * Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 2)
        = 4 * C * (Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 3) * Real.log (((⌊x⌋₊ : ℕ) : ℝ) + 2)) := by
          ring
      _ ≤ 4 * C * ((3 * Real.log x) * (2 * Real.log x)) := h4
      _ = 24 * C * Real.log x ^ 2 := by ring
  have hpre : 0 ≤ 12 * h * Real.sqrt x :=
    mul_nonneg (mul_nonneg (by norm_num) hh) (Real.sqrt_nonneg x)
  calc 12 * h * Real.sqrt x * (t.map (fun γ => 1 / (1 + |γ - 0|))).sum
      ≤ 12 * h * Real.sqrt x * (24 * C * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left (hS.trans key) hpre
    _ = 288 * C * h * Real.sqrt x * Real.log x ^ 2 := by ring

/-- **Zeros with `|γ| > x`.** With block counts `≤ C log(|u| + 2)`:
`|∑ Δ_h(2 Re q_γ)(x)| ≤ 24576 C √x log x`. -/
theorem vk_far_sum_le (t : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount t u : ℝ) ≤ C * Real.log (|u| + 2)) {x h : ℝ} (hx : 2 ≤ x)
    (hh : 0 ≤ h) (hhx : h ≤ x) (hfar : ∀ γ ∈ t, x < |γ|) :
    |(t.map (fun γ => psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ)).sum|
      ≤ 24576 * C * Real.sqrt x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hB := vk_msum_abs_le (fun γ => psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ)
    (fun γ => 40 * x * Real.sqrt x * (1 / (1 + (0 - γ) ^ 2))) t
    (fun γ _ => by
      have := vk_term_sub_le_B γ hx0 hh hhx
      calc _ ≤ 40 * x * Real.sqrt x / (1 + γ ^ 2) := this
        _ = 40 * x * Real.sqrt x * (1 / (1 + (0 - γ) ^ 2)) := by ring)
  refine hB.trans ?_
  rw [Multiset.sum_map_mul_left]
  have hS := cauchySum_le_of_blockCount_dist t hC0 hC 0 x hx0.le
    (fun γ hγ => by rw [sub_zero]; exact (hfar γ hγ).le)
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog : Real.log (|(0 : ℝ)| + 2) + Real.log (x + 1) + 2 ≤ 6 * Real.log x := by
    rw [abs_zero, zero_add]
    have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h2 : Real.log (x + 1) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith)).trans (vk_log_add_two_le hx)
    have h3 := Real.log_two_gt_d9
    linarith
  have hN0 : 0 ≤ Real.log (|(0 : ℝ)| + 2) + Real.log (x + 1) + 2 := by
    have h1 : 0 ≤ Real.log (|(0 : ℝ)| + 2) := Real.log_nonneg (by rw [abs_zero]; norm_num)
    have h2 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    linarith
  have hfrac : x / (1 + x) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hfrac0 : 0 ≤ x / (1 + x) := div_nonneg hx0.le (by linarith)
  have hK : 0 ≤ 2560 * C * Real.sqrt x := mul_nonneg (mul_nonneg (by norm_num) hC0) hs0
  have hpre : 0 ≤ 40 * x * Real.sqrt x := mul_nonneg (mul_nonneg (by norm_num) hx0.le) hs0
  have hM : 0 ≤ C * Real.sqrt x * Real.log x := mul_nonneg (mul_nonneg hC0 hs0) hL0
  calc 40 * x * Real.sqrt x * (t.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum
      ≤ 40 * x * Real.sqrt x
          * (64 * C * (Real.log (|(0 : ℝ)| + 2) + Real.log (x + 1) + 2) / (1 + x)) :=
        mul_le_mul_of_nonneg_left hS hpre
    _ = 2560 * C * Real.sqrt x * (Real.log (|(0 : ℝ)| + 2) + Real.log (x + 1) + 2)
          * (x / (1 + x)) := by ring
    _ ≤ 2560 * C * Real.sqrt x * (6 * Real.log x) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hK) hfrac hfrac0
          (mul_nonneg hK (by linarith))
    _ ≤ 24576 * C * Real.sqrt x * Real.log x := by linarith

/-- **The increment bound for the zero sum** (step 3): for every multiset `s` whose unit blocks
hold at most `C log(|u| + 2)` points (`C ≥ 0`), and `2 ≤ x`, `0 ≤ h ≤ x`,
`|∑_{γ∈s} (2 Re q_γ(x + h) - 2 Re q_γ(x))| ≤ 24576 C (h √x log² x + √x log x)`. -/
theorem psiOneZeroSum_sub_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {x h : ℝ} (hx : 2 ≤ x)
    (hh : 0 ≤ h) (hhx : h ≤ x) :
    |psiOneZeroSum s (x + h) - psiOneZeroSum s x|
      ≤ 24576 * C * (h * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x) := by
  have e : psiOneZeroSum s (x + h) - psiOneZeroSum s x
      = (s.map (fun γ => psiOneZeroTerm (x + h) γ - psiOneZeroTerm x γ)).sum := by
    unfold psiOneZeroSum
    rw [Multiset.sum_map_sub]
  have hex : ∃ sF sN : Multiset ℝ, sF + sN = s ∧ sF ≤ s ∧ sN ≤ s ∧
      (∀ γ ∈ sF, |γ| ≤ x) ∧ (∀ γ ∈ sN, x < |γ|) :=
    ⟨s.filter (fun γ : ℝ => |γ| ≤ x), s.filter (fun γ : ℝ => ¬ |γ| ≤ x),
      Multiset.filter_add_not (p := fun γ : ℝ => |γ| ≤ x) (s := s),
      Multiset.filter_le (p := fun γ : ℝ => |γ| ≤ x) (s := s),
      Multiset.filter_le (p := fun γ : ℝ => ¬ |γ| ≤ x) (s := s),
      fun γ hγ => (Multiset.mem_filter.mp hγ).2,
      fun γ hγ => not_le.mp (Multiset.mem_filter.mp hγ).2⟩
  obtain ⟨sF, sN, hsum, hFle, hNle, hFnear, hNfar⟩ := hex
  rw [e, ← hsum, Multiset.map_add, Multiset.sum_add]
  have hF := vk_near_sum_le sF hC0
    (fun u => (Nat.cast_le.mpr (blockCount_mono hFle u)).trans (hC u)) hx hh hhx hFnear
  have hN := vk_far_sum_le sN hC0
    (fun u => (Nat.cast_le.mpr (blockCount_mono hNle u)).trans (hC u)) hx hh hhx hNfar
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hM : 0 ≤ C * (h * Real.sqrt x * Real.log x ^ 2) :=
    mul_nonneg hC0 (mul_nonneg (mul_nonneg hh hsq) (sq_nonneg _))
  rw [abs_le] at hF hN ⊢
  constructor <;> linarith [hF.1, hF.2, hN.1, hN.2, hM]

/-! ## von Koch from Ingham -/

/-- **`VonKochStatement` from Ingham's explicit formula for `ψ₁`.** Under RH, zero data exist
(`zeroDataExists`), their block counts are `O(log(|u| + 2))` (`localZeroCount_holds`), so the
truncated zero sums satisfy the increment bound uniformly in the height
(`psiOneZeroSum_sub_le`); it passes to the limit `Z(x)`, and `vonKoch_of_smoothed` gives
`|ψ(x) - x| ≤ C √x log² x`. -/
theorem vonKoch_of_psiOne (hPsi : PsiOneExplicitStatement) : VonKochStatement := by
  intro hRH
  choose Γ hΓ using (zeroDataExists : ∀ T : ℝ, ∃ Γ : Multiset ℝ, IsCriticalOrdinates T Γ)
  obtain ⟨C₁, hC₁⟩ := hPsi hRH Γ hΓ
  obtain ⟨C, hC⟩ := localZeroCount_holds Γ hΓ
  have hC' : ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C 0 * Real.log (|u| + 2) := fun T u =>
    (hC T u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.log_nonneg (by linarith [abs_nonneg u])))
  choose! Z hZt hZb using hC₁
  refine vonKoch_of_smoothed Z (C₁ := C₁) (C₂ := 24576 * max C 0) hZb ?_
  intro x hx h h1 hhx
  have hlim : Tendsto (fun T : ℝ => |psiOneZeroSum (Γ T) (x + h) - psiOneZeroSum (Γ T) x|)
      atTop (𝓝 |Z (x + h) - Z x|) :=
    ((hZt (x + h) (by linarith)).sub (hZt x hx)).abs
  exact le_of_tendsto' hlim
    (fun T => psiOneZeroSum_sub_le (Γ T) (le_max_right C 0) (hC' T) hx (by linarith) hhx)

/-- **The backbone with von Koch replaced by Ingham's formula.** For `0 < η < 1`,
`ExplicitFormulaLemmaStatement`, `PsiOneExplicitStatement`, `SaffariVaughanBoundStatement` and the
open hypothesis `AvgPairHyp η` give `F ≈ 1` on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_psiOne (hEF : ExplicitFormulaLemmaStatement)
    (hPsi : PsiOneExplicitStatement) (hSV : SaffariVaughanBoundStatement) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_rhInputs hEF (vonKoch_of_psiOne hPsi) hSV hη0 hη1 hP

end MPCClean

#print axioms MPCClean.psiOne_eq_sum_of_le
#print axioms MPCClean.psiOne_sub_ge
#print axioms MPCClean.psiOne_sub_le
#print axioms MPCClean.vk_upper_alg
#print axioms MPCClean.vk_lower_alg
#print axioms MPCClean.vk_mono_bound
#print axioms MPCClean.vk_small_case
#print axioms MPCClean.vk_log_facts
#print axioms MPCClean.vk_large_case
#print axioms MPCClean.vonKoch_of_smoothed
#print axioms MPCClean.vk_critPt_ne_zero
#print axioms MPCClean.vk_critPt_add_one_ne_zero
#print axioms MPCClean.vk_norm_critPt_ge
#print axioms MPCClean.vk_norm_mul_ge
#print axioms MPCClean.vk_sqrt_add_le
#print axioms MPCClean.vk_div_le_div
#print axioms MPCClean.vk_norm_cpow_succ
#print axioms MPCClean.vk_norm_quot_sub_le_A
#print axioms MPCClean.vk_norm_quot_sub_le_B
#print axioms MPCClean.vk_term_sub_le_A
#print axioms MPCClean.vk_term_sub_le_B
#print axioms MPCClean.vk_msum_abs_le
#print axioms MPCClean.vk_term_abs_le
#print axioms MPCClean.vk_zeroSum_sub_le
#print axioms MPCClean.psiOneZeroSum_converges
#print axioms MPCClean.psiOneExplicit_of_bound
#print axioms MPCClean.vk_log_add_two_le
#print axioms MPCClean.vk_log_add_three_le
#print axioms MPCClean.vk_near_sum_le
#print axioms MPCClean.vk_far_sum_le
#print axioms MPCClean.psiOneZeroSum_sub_le
#print axioms MPCClean.vonKoch_of_psiOne
#print axioms MPCClean.fNearOne_of_avgPair_psiOne
