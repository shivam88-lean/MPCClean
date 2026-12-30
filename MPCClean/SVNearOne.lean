import Mathlib
import MPCClean.SVRelFixed
import MPCClean.FejerAssembly

/-!
# Angle 16 (run 67): `ContVarNearOneStatement`, windows of length `1 ≤ h ≤ 2`

Run 66 reduced `SVRelToFixedStatement` to two stated inputs (`svRelToFixed_of_steps`,
`SVRelFixed.lean`): `SVWindowStatement` (the analytic one) and `ContVarNearOneStatement`, the
asymptotic

`J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy = hX log(X/h) + o(hX log X)` uniformly for `1 ≤ h ≤ 2`.

This file proves `ContVarNearOneStatement` with no hypothesis about `ζ` (`contVarNearOne_holds`),
so `SVWindowStatement` alone gives `SVRelToFixedStatement` (`svRelToFixed_of_window`).

The steps, with `a(n) = Λ(n + 1)` (`lamS`):

* N1 (`vonMangoldt_le_log_two_of_even`, `lamS_mul_succ_le`): `Λ(m) ≤ log 2` for even `m` (an even
  prime power is a power of `2`), so `Λ(n + 1)Λ(n + 2) ≤ log 2 · (Λ(n + 1) + Λ(n + 2))`: one of the
  two arguments is even.
* N2 (`unitTerm_near_one`, `sum_unitTerm_near_one`): for `1 ≤ h ≤ 2` the unit term is
  `(2 - h)(a(n) - h)² + (h - 1)(a(n) + a(n + 1) - h)²` (the case `h = 2`, where `⌊h⌋ = 2`, is
  separate), and for natural `N`
  `J(N, h) = h ∑_{n<N} a(n)² + (h - 1)a(N)² + 2(h - 1) ∑_{n<N} a(n)a(n + 1) - 2h² ψ(N)
  - 2h(h - 1)a(N) + Nh²`.
* N3 (`contVar_near_one_sub_le`): `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ nearC · (N + 1)` with
  `nearC = 8(log 4 + 4) + 10`, from N1, Chebyshev's bound `ψ(N) ≤ (log 4 + 4)N`, `Λ(N + 1) ≤
  log(N + 1) ≤ N` and `log² y ≤ 4y` for `y ≥ 1`.
* N4 (`contVar_nat_near_one_bounds`, `contVarNearOne_holds`): with `∑_{m≤N} Λ(m)² ~ N log N`
  (`vonMangoldtSqStatement_holds`), the sandwich `J(⌊X⌋, h) ≤ J(X, h) ≤ J(⌊X⌋ + 1, h)` and
  `0 ≤ log h ≤ 1`, the asymptotic for real `X`.

The pair sum is `O(N)` here, not `O(log³ N)` as in run 66's plan; `O(N)` is enough, since the
target error is `o(N log N)`. For `h > 2` the pairs `Λ(n)Λ(n + 2)` enter and this argument fails.

Nothing here is new mathematics (it is the prime number theorem in the form `∑ Λ² ~ N log N` plus
the parity of consecutive integers), and nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds. `SVWindowStatement` is proved in run 69 (`svWindow_holds`, `SVWindow.lean`).
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## N1: pairs of consecutive prime powers -/

/-- `a(n) = Λ(n + 1)`. -/
noncomputable def lamS (n : ℕ) : ℝ := (Λ (n + 1) : ℝ)

theorem lamS_nonneg (n : ℕ) : 0 ≤ lamS n := ArithmeticFunction.vonMangoldt_nonneg

theorem lamS_zero : lamS 0 = 0 := by
  unfold lamS
  rw [zero_add, ArithmeticFunction.vonMangoldt_apply_one]

/-- `Λ(m) ≤ log 2` for even `m`: an even prime power is a power of `2`. -/
theorem vonMangoldt_le_log_two_of_even {m : ℕ} (hm : 2 ∣ m) : (Λ m : ℝ) ≤ Real.log 2 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hp
  · rw [(Nat.minFac_eq_two_iff m).mpr hm]
    norm_num
  · exact Real.log_nonneg (by norm_num)

/-- **N1**: `Λ(n + 1)Λ(n + 2) ≤ log 2 · (Λ(n + 1) + Λ(n + 2))`. -/
theorem lamS_mul_succ_le (n : ℕ) :
    lamS n * lamS (n + 1) ≤ Real.log 2 * (lamS n + lamS (n + 1)) := by
  have h0 := lamS_nonneg n
  have h1 := lamS_nonneg (n + 1)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 2 ∣ n + 1 ∨ 2 ∣ n + 1 + 1 := by omega
  rcases hd with hd | hd
  · have hb : lamS n ≤ Real.log 2 := vonMangoldt_le_log_two_of_even hd
    have k1 : lamS n * lamS (n + 1) ≤ Real.log 2 * lamS (n + 1) :=
      mul_le_mul_of_nonneg_right hb h1
    have k2 : 0 ≤ Real.log 2 * lamS n := mul_nonneg hl2 h0
    linarith
  · have hb : lamS (n + 1) ≤ Real.log 2 := vonMangoldt_le_log_two_of_even hd
    have k1 : lamS n * lamS (n + 1) ≤ lamS n * Real.log 2 :=
      mul_le_mul_of_nonneg_left hb h0
    have k2 : 0 ≤ Real.log 2 * lamS (n + 1) := mul_nonneg hl2 h1
    linarith

/-! ## N2: the exact formula for `1 ≤ h ≤ 2` -/

/-- **The unit term for `1 ≤ h ≤ 2`**: `(2 - h)(a(n) - h)² + (h - 1)(a(n) + a(n + 1) - h)²`. For
`h < 2`, `⌊h⌋ = 1` and `f = h - 1`; for `h = 2`, `⌊h⌋ = 2`, `f = 0`, and both sides are
`(Λ(n + 1) + Λ(n + 2) - 2)²`. -/
theorem unitTerm_near_one {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (n : ℕ) :
    unitTerm h n = (2 - h) * (lamS n - h) ^ 2 + (h - 1) * (lamS n + lamS (n + 1) - h) ^ 2 := by
  have e1 : psiN (n + 1) = psiN n + lamS n := psiN_succ n
  have e2 : psiN (n + 1 + 1) = psiN n + lamS n + lamS (n + 1) := by
    have k := psiN_succ (n + 1)
    rw [e1] at k
    exact k
  rcases h2.lt_or_eq with hlt | heq
  · have hf : ⌊h⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (show (0 : ℝ) ≤ h by linarith)]
      constructor <;> simp only [Nat.cast_one] <;> linarith
    unfold unitTerm
    rw [hf, e1, e2]
    simp only [Nat.cast_one]
    ring
  · have hf : ⌊h⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (show (0 : ℝ) ≤ h by linarith)]
      constructor <;> simp only [Nat.cast_ofNat] <;> linarith
    have e3 : psiN (n + 2) = psiN n + lamS n + lamS (n + 1) := e2
    unfold unitTerm
    rw [hf, e3, heq]
    simp only [Nat.cast_ofNat]
    ring

/-- **N2, summed**: for `1 ≤ h ≤ 2` and natural `N`,
`∑_{n<N} unitTerm h n = h ∑ a(n)² + (h - 1)a(N)² + 2(h - 1) ∑ a(n)a(n + 1) - 2h² ∑ a(n)
- 2h(h - 1)a(N) + Nh²`. -/
theorem sum_unitTerm_near_one {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (N : ℕ) :
    ∑ n ∈ range N, unitTerm h n
      = h * ∑ n ∈ range N, lamS n ^ 2 + (h - 1) * lamS N ^ 2
        + 2 * (h - 1) * ∑ n ∈ range N, lamS n * lamS (n + 1)
        - 2 * h ^ 2 * ∑ n ∈ range N, lamS n - 2 * h * (h - 1) * lamS N + N * h ^ 2 := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero, lamS_zero, Nat.cast_zero]
    ring
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [ih, unitTerm_near_one h1 h2 N]
    push_cast
    ring

/-- **N2 for the variance**: `J(N, h)` in closed form for `1 ≤ h ≤ 2`. -/
theorem contVar_near_one_eq {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (N : ℕ) :
    contVar N h
      = h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 + (h - 1) * lamS N ^ 2
        + 2 * (h - 1) * ∑ n ∈ range N, lamS n * lamS (n + 1)
        - 2 * h ^ 2 * Chebyshev.psi N - 2 * h * (h - 1) * lamS N + N * h ^ 2 := by
  have hS : ∑ n ∈ range N, lamS n ^ 2 = ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 :=
    sum_range_vonMangoldt_sq_succ N
  have hQ : ∑ n ∈ range N, lamS n = Chebyshev.psi N := sum_range_vonMangoldt_succ N
  rw [contVar_natCast_eq h (by linarith) N, sum_unitTerm_near_one h1 h2 N, hS, hQ]

/-! ## N3: the bound for natural `N` -/

/-- `∑_{n<N} b(n + 1) = ∑_{n<N} b(n) + b(N) - b(0)`. -/
theorem sum_range_shift_one (b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, b (n + 1) = ∑ n ∈ range N, b n + b N - b 0 := by
  have k1 := Finset.sum_range_succ' b N
  have k2 := Finset.sum_range_succ b N
  linarith

/-- `log² y ≤ 4y` for `y ≥ 1` (from `λ log²(1/λ) ≤ 4`, `FejerAssembly.lean`). -/
theorem log_sq_le_four_mul {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hy0 : 0 < y := by linarith
  have hl : 0 < y⁻¹ := inv_pos.mpr hy0
  have hl1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have k := fa_mul_neg_log_sq_le_four hl hl1
  rw [Real.log_inv, neg_neg] at k
  have k2 := mul_le_mul_of_nonneg_left k hy0.le
  rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul] at k2
  linarith

/-- The pair sum: `0 ≤ ∑_{n<N} a(n)a(n + 1) ≤ 2ψ(N) + a(N)`. -/
theorem pairSum_near_one_le (N : ℕ) :
    0 ≤ ∑ n ∈ range N, lamS n * lamS (n + 1) ∧
      ∑ n ∈ range N, lamS n * lamS (n + 1) ≤ 2 * Chebyshev.psi N + lamS N := by
  have hQ : ∑ n ∈ range N, lamS n = Chebyshev.psi N := sum_range_vonMangoldt_succ N
  have hsh := sum_range_shift_one lamS N
  rw [lamS_zero, sub_zero, hQ] at hsh
  have hP : ∑ n ∈ range N, lamS n * lamS (n + 1)
      ≤ Real.log 2 * (∑ n ∈ range N, lamS n + ∑ n ∈ range N, lamS (n + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => lamS_mul_succ_le n)
  rw [hQ, hsh] at hP
  have hψ0 := psi_natCast_nonneg N
  have ha0 := lamS_nonneg N
  have hl2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have k : Real.log 2 * (Chebyshev.psi N + (Chebyshev.psi N + lamS N))
      ≤ 1 * (Chebyshev.psi N + (Chebyshev.psi N + lamS N)) :=
    mul_le_mul_of_nonneg_right hl2 (by linarith)
  refine ⟨Finset.sum_nonneg (fun n _ => mul_nonneg (lamS_nonneg n) (lamS_nonneg (n + 1))), ?_⟩
  linarith

/-- The constant `8(log 4 + 4) + 10` of N3. -/
noncomputable def nearC : ℝ := 8 * (Real.log 4 + 4) + 10

theorem nearC_pos : 0 < nearC := by
  unfold nearC
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

/-- **N3**: for natural `N` and `1 ≤ h ≤ 2`, `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ nearC · (N + 1)`. -/
theorem contVar_near_one_sub_le {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (N : ℕ) :
    |contVar N h - h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2| ≤ nearC * ((N : ℝ) + 1) := by
  rw [contVar_near_one_eq h1 h2 N]
  obtain ⟨hP0, hP1⟩ := pairSum_near_one_le N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hψ0 := psi_natCast_nonneg N
  have hψ1 : Chebyshev.psi N ≤ (Real.log 4 + 4) * N := Chebyshev.psi_le_const_mul_self hN0
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have ha0 := lamS_nonneg N
  have halog : lamS N ≤ Real.log ((N : ℝ) + 1) := by
    have k := ArithmeticFunction.vonMangoldt_le_log (n := N + 1)
    push_cast at k
    exact k
  have hlogN : Real.log ((N : ℝ) + 1) ≤ N := by
    have := log_le_sub_one_of_pos' (show (0 : ℝ) < (N : ℝ) + 1 by linarith)
    linarith
  have haN : lamS N ≤ N := le_trans halog hlogN
  have hsq : lamS N ^ 2 ≤ 4 * ((N : ℝ) + 1) := by
    have k1 : lamS N ^ 2 ≤ Real.log ((N : ℝ) + 1) ^ 2 := pow_le_pow_left₀ ha0 halog 2
    have k2 := log_sq_le_four_mul (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith)
    linarith
  set P := ∑ n ∈ range N, lamS n * lamS (n + 1) with hPdef
  have hh0 : 0 ≤ h - 1 := by linarith
  have hh1 : h - 1 ≤ 1 := by linarith
  have hq : 0 ≤ (2 - h) * (h - 1) := mul_nonneg (by linarith) (by linarith)
  have hhsq : h ^ 2 ≤ 4 := by nlinarith
  have hhh : h * (h - 1) ≤ 2 := by nlinarith
  have hhh0 : 0 ≤ h * (h - 1) := mul_nonneg (by linarith) hh0
  have p1 : (h - 1) * lamS N ^ 2 ≤ 1 * lamS N ^ 2 :=
    mul_le_mul_of_nonneg_right hh1 (sq_nonneg _)
  have p1' : 0 ≤ (h - 1) * lamS N ^ 2 := mul_nonneg hh0 (sq_nonneg _)
  have p2 : (h - 1) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hh1 hP0
  have p2' : 0 ≤ (h - 1) * P := mul_nonneg hh0 hP0
  have p3 : h ^ 2 * Chebyshev.psi N ≤ 4 * Chebyshev.psi N :=
    mul_le_mul_of_nonneg_right hhsq hψ0
  have p3' : 0 ≤ h ^ 2 * Chebyshev.psi N := mul_nonneg (sq_nonneg h) hψ0
  have p4 : h * (h - 1) * lamS N ≤ 2 * lamS N := mul_le_mul_of_nonneg_right hhh ha0
  have p4' : 0 ≤ h * (h - 1) * lamS N := mul_nonneg hhh0 ha0
  have p5 : (N : ℝ) * h ^ 2 ≤ N * 4 := mul_le_mul_of_nonneg_left hhsq hN0
  have p5' : 0 ≤ (N : ℝ) * h ^ 2 := mul_nonneg hN0 (sq_nonneg h)
  have p6 : 0 ≤ Real.log 4 * N := mul_nonneg hl4 hN0
  unfold nearC
  rw [abs_le]
  constructor <;> linarith

/-! ## N4: the asymptotic -/

/-- Two-sided bounds for natural `N ≥ N₀(δ)`, uniformly in `1 ≤ h ≤ 2`:
`h(1 - δ) N log N - nearC (N + 1) ≤ J(N, h) ≤ h(1 + δ) N log N + nearC (N + 1)`. -/
theorem contVar_nat_near_one_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℝ,
    1 ≤ h → h ≤ 2 →
      h * ((1 - δ) * (N * Real.log N)) - nearC * ((N : ℝ) + 1) ≤ contVar N h ∧
        contVar N h ≤ h * ((1 + δ) * (N * Real.log N)) + nearC * ((N : ℝ) + 1) := by
  obtain ⟨N₀, hN₀⟩ := vonMangoldtSqStatement_holds δ hδ
  refine ⟨N₀, fun N hN h h1 h2 => ?_⟩
  have hS := hN₀ N hN
  have hJ := contVar_near_one_sub_le h1 h2 N
  rw [abs_le] at hS hJ
  obtain ⟨hS1, hS2⟩ := hS
  obtain ⟨hJ1, hJ2⟩ := hJ
  have hh : 0 ≤ h := by linarith
  have k1 : h * ((1 - δ) * (N * Real.log N)) ≤ h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hh
  have k2 : h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 ≤ h * ((1 + δ) * (N * Real.log N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hh
  constructor <;> linarith

/-- **`ContVarNearOneStatement` holds** (no hypothesis about `ζ`; the prime number theorem enters
through `vonMangoldtSqStatement_holds`): for every `ε > 0` and all large real `X`,
`|J(X, h) - hX log(X/h)| ≤ ε hX log X` for every real `1 ≤ h ≤ 2`. -/
theorem contVarNearOne_holds : ContVarNearOneStatement := by
  intro ε hε
  have hC := nearC_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 3) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_right _ _
  have hδε : δ ≤ ε / 3 := by rw [hδdef]; exact min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := contVar_nat_near_one_bounds hδ0
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (3 * (5 + 3 * nearC) / ε) 1)))
  refine ⟨max ((N₀ : ℝ) + 1) (max X₂ 2), fun X hX h h1 h2 => ?_⟩
  have hX' : max ((N₀ : ℝ) + 1) (max X₂ 2) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨hXN, hXX₂, hX2⟩ := hX'
  have hLmax : max (3 * (5 + 3 * nearC) / ε) 1 ≤ Real.log X := hX₂ X hXX₂
  have hL1 : 1 ≤ Real.log X := le_trans (le_max_right _ _) hLmax
  have hLK : 3 * (5 + 3 * nearC) / ε ≤ Real.log X := le_trans (le_max_left _ _) hLmax
  rw [div_le_iff₀ hε] at hLK
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hh0 : 0 < h := by linarith
  have hlogh0 : 0 ≤ Real.log h := Real.log_nonneg h1
  have hlogh1 : Real.log h ≤ 1 := by
    have k1 : Real.log h ≤ Real.log 2 := Real.log_le_log hh0 h2
    have k2 := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  -- the floor of `X`
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0.le
  have hN2 : X < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one X
  have hNN₀ : N₀ ≤ N := by rw [hNdef]; exact Nat.le_floor (by linarith)
  have hNpos : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hsw1, hsw2⟩ := contVar_floor_sandwich h hh0.le X hX0.le
  rw [← hNdef] at hsw1 hsw2
  obtain ⟨lo, -⟩ := hN₀ N hNN₀ h h1 h2
  obtain ⟨-, up⟩ := hN₀ (N + 1) (by omega) h h1 h2
  push_cast at up
  -- logarithms of `N`, `N + 1` and `X`
  have hlog2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have hNpos' : (0 : ℝ) < N := by linarith
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log X + 1 := by
    have k : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at k
    linarith
  have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLNl : Real.log X ≤ Real.log N + 1 := by
    have k : Real.log X ≤ Real.log (2 * N) := Real.log_le_log hX0 (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos'.ne'] at k
    linarith
  -- the upper bound
  have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (X + 1) * (Real.log X + 1) :=
    mul_le_mul (by linarith) hLN1 hLN1' (by linarith)
  have hLX : Real.log X ≤ X - 1 := log_le_sub_one_of_pos' hX0
  have u1' : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ X * Real.log X + 2 * X := by
    linarith
  have u2 : h * ((1 + δ) * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)))
      ≤ h * ((1 + δ) * (X * Real.log X + 2 * X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1' (by linarith)) hh0.le
  have u3 : nearC * ((N : ℝ) + 1 + 1) ≤ nearC * (3 * (h * X)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have k : X ≤ h * X := le_mul_of_one_le_left hX0.le h1
    linarith
  -- the lower bound
  have l1 : (X - 1) * (Real.log X - 1) ≤ (N : ℝ) * Real.log N :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hNpos'.le
  have l1' : X * Real.log X - 2 * X ≤ (N : ℝ) * Real.log N := by linarith
  have l2 : h * ((1 - δ) * (X * Real.log X - 2 * X))
      ≤ h * ((1 - δ) * ((N : ℝ) * Real.log N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1' (by linarith)) hh0.le
  have l3 : nearC * ((N : ℝ) + 1) ≤ nearC * (2 * (h * X)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have k : X ≤ h * X := le_mul_of_one_le_left hX0.le h1
    linarith
  -- comparison terms
  have hP0 : 0 ≤ h * X := mul_nonneg hh0.le hX0.le
  have g1 : h * X * δ ≤ h * X * 1 := mul_le_mul_of_nonneg_left hδ1 hP0
  have g2 : 0 ≤ h * X * δ := mul_nonneg hP0 hδ0.le
  have g4 : 0 ≤ h * X * nearC := mul_nonneg hP0 hC.le
  have g5 : 0 ≤ h * X * (ε / 3 * Real.log X) :=
    mul_nonneg hP0 (mul_nonneg (by linarith) hLpos.le)
  have f1 : h * X * (δ * Real.log X) ≤ h * X * (ε / 3 * Real.log X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδε hLpos.le) hP0
  have f2 : h * X * (5 + 3 * nearC) ≤ h * X * (ε / 3 * Real.log X) :=
    mul_le_mul_of_nonneg_left (by linarith) hP0
  have f4 : 0 ≤ h * X * Real.log h := mul_nonneg hP0 hlogh0
  have f5 : h * X * Real.log h ≤ h * X * 1 := mul_le_mul_of_nonneg_left hlogh1 hP0
  have hmain : Real.log (X / h) = Real.log X - Real.log h := Real.log_div hX0.ne' hh0.ne'
  rw [hmain, abs_le]
  constructor <;> linarith

/-! ## The composition -/

/-- **`SVRelToFixedStatement` from the window asymptotic alone**: run 66's
`svRelToFixed_of_steps` with `ContVarNearOneStatement` proved. -/
theorem svRelToFixed_of_window (hW : SVWindowStatement) : SVRelToFixedStatement :=
  svRelToFixed_of_steps hW contVarNearOne_holds

/-- **`GMDirectStatement` from three stated inputs**: `GMThm7DirectStatement` (known; its Lean
form was checked against Goldston's notes, not against the 1987 paper),
`SVWindowStatement` (not in the sources in this form; proved in run 69, `svWindow_holds`) and
`MontgomerySmallAlphaStatement`
(known). -/
theorem gmDirect_of_window_nearOne (hT7 : GMThm7DirectStatement) (hW : SVWindowStatement)
    (hM : MontgomerySmallAlphaStatement) : GMDirectStatement :=
  gmDirect_of_window hT7 hW contVarNearOne_holds hM

end MPCClean

#print axioms MPCClean.lamS_nonneg
#print axioms MPCClean.lamS_zero
#print axioms MPCClean.vonMangoldt_le_log_two_of_even
#print axioms MPCClean.lamS_mul_succ_le
#print axioms MPCClean.unitTerm_near_one
#print axioms MPCClean.sum_unitTerm_near_one
#print axioms MPCClean.contVar_near_one_eq
#print axioms MPCClean.sum_range_shift_one
#print axioms MPCClean.log_sq_le_four_mul
#print axioms MPCClean.pairSum_near_one_le
#print axioms MPCClean.nearC_pos
#print axioms MPCClean.contVar_near_one_sub_le
#print axioms MPCClean.contVar_nat_near_one_bounds
#print axioms MPCClean.contVarNearOne_holds
#print axioms MPCClean.svRelToFixed_of_window
#print axioms MPCClean.gmDirect_of_window_nearOne
