import Mathlib
import MPCClean.Diagonal

/-!
# The endpoint `α = 1` of Montgomery's theorem: the prime-gap sum (run 75, angle 16 step 10)

In Montgomery's proof (Goldston's notes, arXiv math/0412313, §4, eqs. 4.5–4.7) the mean value
theorem in the form `∫₀ᵀ |∑ b(n) n^{-it}|² = ∑ |b(n)|² (T + O(n))`, with `b(n) = Λ(n) a_n(x)`,
leaves an error `O(∑ n Λ(n)² a_n(x)²) = O(x² log x)`, so an error `O(x log x)` in `F(x, T)`. That
is `o(T log T)` only for `x = T^α` with `α < 1`; it is the one place where the range stops short
of `α = 1`. Goldston's notes say a sieve bound for prime twins improves it to `O(x)`.

Montgomery–Vaughan's weighted form (`HilbertMVStatement`, `MeanValue.lean`) replaces `n` by
`δ_n⁻¹`, with `δ_n` the distance from `log n` to the nearest other `log m` in the support. For a
prime `p` that is at most `2p / g(p) + 2`, with `g(p)` the distance from `p` to the nearest other
prime. So the endpoint needs the prime-gap sum `∑_{p≤N} log² p / g(p)` to be `o(N log N)`.

This file proves that in Lean from one stated input (`primeGapSum_small`):

* `BoundedShiftStatement`: for each fixed `h ≥ 1`, `∑_{n≤N} Λ(n)Λ(n + h) = o(N log N)`. This is
  the statement that, for each fixed even `h`, the primes `p` with `p + h` prime have density `0`
  among the primes. It is known (Brun's pure sieve, 1915, gives `≪_h N (log log N)²/log N`; his
  1919–1920 combinatorial sieve and Selberg's sieve give `≪ 𝔖(h) N` uniformly in `h`), and it
  asks for no uniformity in `h`. Not proved here.

The proof: `gap_term_le` splits `log² p / g(p)` at a cut `K`, into the pairs `(p, p ± h)` with
`h ≤ K` and the rest, which is at most `log² p / (K + 1)`. The upper pairs are bounded by
`∑ Λ(n)Λ(n + h)` (`upPairSum_le`); the lower pairs, after the shift `m = p - h`, by
`(1 + log(1 + K)/log 2) ∑ Λ(m)Λ(m + h)` (`downPairSum_le`); and `∑_{p≤N} log² p ≤ 2N log N`
for large `N` (`vonMangoldtSqStatement_holds`).

Not in this file (paper only, route in the run notes): the weighted mean value theorem in
`δ_n` form from `HilbertMVStatement`, the passage from `g(p)` to `δ_p`, the proper prime powers,
the tail `n > x`, and the assembly that turns `∑ Λ(n)² a_n(x)² / δ_n = o(x² log x)` into Montgomery's
theorem uniformly on `[δ, 1]`.

This route is not the shortest, and it is not new in substance. The run 75 review points out that
a smoothed mean value (Beurling–Selberg majorants and minorants of `1_[0,T]` with Fourier support
in `[-Δ, Δ]`) sees only pairs `m = n + h` with `h ≤ 2πΔ n/T`, so bounded shifts when `x ≤ T`; that
proves the same endpoint from the same input without `δ_n` or the gap sum, and gives `O(x)` under
the uniform sieve bound, where the `δ_n` route loses `log log x`. Goldston–Montgomery 1987 was not
read, so whether their argument already needs only bounded shifts is not checked. All of it is
classical in technique; nothing here bears on `α > 1`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- Every `p` has a prime at some distance `h ≥ 1` from it (above it, in fact). -/
theorem exists_prime_nbr (p : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ ((p + h).Prime ∨ (h ≤ p ∧ (p - h).Prime)) := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p + 1)
  refine ⟨q - p, by omega, Or.inl ?_⟩
  have e : p + (q - p) = q := by omega
  rw [e]
  exact hqp

/-- The distance from `p` to the nearest prime other than `p`: the least `h ≥ 1` with `p + h` or
`p - h` prime. -/
def primeNbrGap (p : ℕ) : ℕ := Nat.find (exists_prime_nbr p)

theorem primeNbrGap_spec (p : ℕ) :
    1 ≤ primeNbrGap p ∧
      ((p + primeNbrGap p).Prime ∨ (primeNbrGap p ≤ p ∧ (p - primeNbrGap p).Prime)) :=
  Nat.find_spec (exists_prime_nbr p)

theorem primeNbrGap_le {p h : ℕ} (h1 : 1 ≤ h) (hP : (p + h).Prime ∨ (h ≤ p ∧ (p - h).Prime)) :
    primeNbrGap p ≤ h :=
  Nat.find_min' (exists_prime_nbr p) ⟨h1, hP⟩

/-- The prime-gap sum `∑_{p≤N} log² p / g(p)`. -/
noncomputable def primeGapSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime then Real.log n ^ 2 / (primeNbrGap n : ℝ) else 0

/-- `∑_{p≤N, p + h prime} log² p`. -/
noncomputable def upPairSum (h N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime ∧ (n + h).Prime then Real.log n ^ 2 else 0

/-- `∑_{p≤N, h ≤ p, p - h prime} log² p`. -/
noncomputable def downPairSum (h N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime ∧ h ≤ n ∧ (n - h).Prime then Real.log n ^ 2 else 0

/-- `∑_{p≤N} log² p`. -/
noncomputable def primeLogSqSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime then Real.log n ^ 2 else 0

/-- One prime at a time: for `K ≥ 1`,
`log² p / g(p) ≤ ∑_{h=1}^{K} (1/h)(log² p [p + h prime] + log² p [p - h prime]) + log² p/(K + 1)`. -/
theorem gap_term_le (n K : ℕ) :
    (if n.Prime then Real.log n ^ 2 / (primeNbrGap n : ℝ) else 0)
      ≤ ∑ h ∈ Icc 1 K, 1 / (h : ℝ) *
          ((if n.Prime ∧ (n + h).Prime then Real.log n ^ 2 else 0)
            + (if n.Prime ∧ h ≤ n ∧ (n - h).Prime then Real.log n ^ 2 else 0))
        + 1 / ((K : ℝ) + 1) * (if n.Prime then Real.log n ^ 2 else 0) := by
  by_cases hn : n.Prime
  · simp only [hn, true_and, ↓reduceIte]
    obtain ⟨hg1, hgP⟩ := primeNbrGap_spec n
    have hL : 0 ≤ Real.log n ^ 2 := sq_nonneg _
    have hterm : ∀ h ∈ Icc 1 K, 0 ≤ 1 / (h : ℝ) *
        ((if (n + h).Prime then Real.log n ^ 2 else 0)
          + (if h ≤ n ∧ (n - h).Prime then Real.log n ^ 2 else 0)) := by
      intro h _
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> simp [hL]
    have hlast : 0 ≤ 1 / ((K : ℝ) + 1) * Real.log n ^ 2 := by positivity
    have hgpos : (0 : ℝ) < (primeNbrGap n : ℝ) := by exact_mod_cast hg1
    have e : Real.log n ^ 2 / (primeNbrGap n : ℝ) = 1 / (primeNbrGap n : ℝ) * Real.log n ^ 2 := by
      ring
    by_cases hgK : primeNbrGap n ≤ K
    · have hmem : primeNbrGap n ∈ Icc 1 K := Finset.mem_Icc.mpr ⟨hg1, hgK⟩
      have hsingle := Finset.single_le_sum hterm hmem
      have hge : Real.log n ^ 2 / (primeNbrGap n : ℝ)
          ≤ 1 / (primeNbrGap n : ℝ) *
            ((if (n + primeNbrGap n).Prime then Real.log n ^ 2 else 0)
              + (if primeNbrGap n ≤ n ∧ (n - primeNbrGap n).Prime then Real.log n ^ 2 else 0)) := by
        have hsum : Real.log n ^ 2
            ≤ (if (n + primeNbrGap n).Prime then Real.log n ^ 2 else 0)
              + (if primeNbrGap n ≤ n ∧ (n - primeNbrGap n).Prime then Real.log n ^ 2 else 0) := by
          rcases hgP with hP | hP
          · have h2 : 0 ≤ (if primeNbrGap n ≤ n ∧ (n - primeNbrGap n).Prime
                then Real.log n ^ 2 else 0) := by split_ifs <;> simp [hL]
            simp only [hP, ↓reduceIte]
            linarith
          · have h2 : 0 ≤ (if (n + primeNbrGap n).Prime then Real.log n ^ 2 else 0) := by
              split_ifs <;> simp [hL]
            simp only [hP, and_self, ↓reduceIte]
            linarith
        rw [e]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith
    · have hgK' : (K : ℝ) + 1 ≤ (primeNbrGap n : ℝ) := by
        have : K + 1 ≤ primeNbrGap n := by omega
        exact_mod_cast this
      have hsum := Finset.sum_nonneg hterm
      have hle : Real.log n ^ 2 / (primeNbrGap n : ℝ) ≤ 1 / ((K : ℝ) + 1) * Real.log n ^ 2 := by
        rw [e]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hgK') hL
      linarith
  · simp [hn]

/-- **The gap split, summed**: for every `N` and `K`,
`∑_{p≤N} log² p / g(p) ≤ ∑_{h=1}^{K} (1/h)(U_h(N) + D_h(N)) + (1/(K + 1)) ∑_{p≤N} log² p`. -/
theorem primeGapSum_le_split (N K : ℕ) :
    primeGapSum N ≤ ∑ h ∈ Icc 1 K, 1 / (h : ℝ) * (upPairSum h N + downPairSum h N)
      + 1 / ((K : ℝ) + 1) * primeLogSqSum N := by
  unfold primeGapSum upPairSum downPairSum primeLogSqSum
  calc ∑ n ∈ Icc 1 N, (if n.Prime then Real.log n ^ 2 / (primeNbrGap n : ℝ) else 0)
      ≤ ∑ n ∈ Icc 1 N, (∑ h ∈ Icc 1 K, 1 / (h : ℝ) *
          ((if n.Prime ∧ (n + h).Prime then Real.log n ^ 2 else 0)
            + (if n.Prime ∧ h ≤ n ∧ (n - h).Prime then Real.log n ^ 2 else 0))
        + 1 / ((K : ℝ) + 1) * (if n.Prime then Real.log n ^ 2 else 0)) :=
        Finset.sum_le_sum (fun n _ => gap_term_le n K)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- The shift `m = n - h` in a finite sum. -/
theorem sum_shift_eq (h : ℕ) (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (if h < n then g (n - h) else 0) = ∑ m ∈ Icc 1 (N - h), g m := by
  induction N with
  | zero => simp [Finset.Icc_eq_empty_of_lt]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    by_cases hh : h < N + 1
    · have e : N + 1 - h = (N - h) + 1 := by omega
      rw [e, Finset.sum_Icc_succ_top (by omega : 1 ≤ N - h + 1)]
      simp only [hh, ↓reduceIte]
    · have e : N + 1 - h = N - h := by omega
      rw [e]
      simp [hh]

/-- `U_h(N) ≤ ∑_{n≤N} Λ(n)Λ(n + h)`. -/
theorem upPairSum_le (h N : ℕ) :
    upPairSum h N ≤ ∑ n ∈ Icc 1 N, (Λ n : ℝ) * Λ (n + h) := by
  unfold upPairSum
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hΛ : 0 ≤ (Λ n : ℝ) * Λ (n + h) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  split_ifs with hP
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hP.1,
      ArithmeticFunction.vonMangoldt_apply_prime hP.2]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hle : Real.log n ≤ Real.log ((n + h : ℕ) : ℝ) :=
      Real.log_le_log hn0 (Nat.cast_le.mpr (Nat.le_add_right n h))
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle hl0
  · exact hΛ

/-- For `m ≥ 2` and `h ≤ K`: `log(m + h) ≤ (1 + log(1 + K)/log 2) log m`. -/
theorem log_add_le_mul_log {m h K : ℕ} (hm : 2 ≤ m) (hhK : h ≤ K) :
    Real.log ((m + h : ℕ) : ℝ) ≤ (1 + Real.log (1 + K) / Real.log 2) * Real.log m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hhK' : (h : ℝ) ≤ K := by exact_mod_cast hhK
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hm0 : (0 : ℝ) < m := by linarith
  have hK1 : (0 : ℝ) < 1 + K := by positivity
  have hmK : (1 : ℝ) * K ≤ m * K :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg K)
  have h1 : Real.log ((m + h : ℕ) : ℝ) ≤ Real.log (m * (1 + K)) := by
    refine Real.log_le_log ?_ ?_
    · push_cast
      linarith
    · push_cast
      linarith
  rw [Real.log_mul hm0.ne' hK1.ne'] at h1
  have h2 : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have h3 : Real.log (1 + K) ≤ Real.log (1 + K) / Real.log 2 * Real.log m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h2 hlK
  have e : (1 + Real.log (1 + K) / Real.log 2) * Real.log m
      = Real.log m + Real.log (1 + K) / Real.log 2 * Real.log m := by ring
  rw [e]
  linarith

/-- `D_h(N) ≤ (1 + log(1 + K)/log 2) ∑_{m≤N} Λ(m)Λ(m + h)` for `h ≤ K`. -/
theorem downPairSum_le {h K : ℕ} (hhK : h ≤ K) (N : ℕ) :
    downPairSum h N ≤ (1 + Real.log (1 + K) / Real.log 2) *
      ∑ m ∈ Icc 1 N, (Λ m : ℝ) * Λ (m + h) := by
  have hc : 0 ≤ 1 + Real.log (1 + K) / Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith)
    have hq : 0 ≤ Real.log (1 + K) / Real.log 2 := div_nonneg hlK hl2.le
    linarith
  set c := 1 + Real.log (1 + K) / Real.log 2 with hcdef
  have hg : ∀ m, 0 ≤ c * ((Λ m : ℝ) * Λ (m + h)) := fun m =>
    mul_nonneg hc (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg)
  unfold downPairSum
  calc ∑ n ∈ Icc 1 N, (if n.Prime ∧ h ≤ n ∧ (n - h).Prime then Real.log n ^ 2 else 0)
      ≤ ∑ n ∈ Icc 1 N, (if h < n then c * ((Λ (n - h) : ℝ) * Λ (n - h + h)) else 0) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hP : n.Prime ∧ h ≤ n ∧ (n - h).Prime
        · obtain ⟨hnP, hhn, hmP⟩ := hP
          have hm2 : 2 ≤ n - h := hmP.two_le
          have hlt : h < n := by omega
          simp only [hnP, hhn, hmP, and_self, hlt, ↓reduceIte]
          have e : n - h + h = n := Nat.sub_add_cancel hhn
          rw [e, ArithmeticFunction.vonMangoldt_apply_prime hmP,
            ArithmeticFunction.vonMangoldt_apply_prime hnP]
          have hlog := log_add_le_mul_log hm2 hhK
          rw [e, ← hcdef] at hlog
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
          rw [sq]
          calc Real.log n * Real.log n ≤ (c * Real.log ((n - h : ℕ) : ℝ)) * Real.log n :=
                mul_le_mul_of_nonneg_right hlog hl0
            _ = c * (Real.log ((n - h : ℕ) : ℝ) * Real.log n) := by ring
        · simp only [hP, ↓reduceIte]
          by_cases hlt : h < n
          · simp only [hlt, ↓reduceIte]
            exact hg (n - h)
          · simp [hlt]
    _ = ∑ m ∈ Icc 1 (N - h), c * ((Λ m : ℝ) * Λ (m + h)) :=
        sum_shift_eq h (fun m => c * ((Λ m : ℝ) * Λ (m + h))) N
    _ ≤ ∑ m ∈ Icc 1 N, c * ((Λ m : ℝ) * Λ (m + h)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc (le_refl 1) (Nat.sub_le N h)
        · intro m _ _
          exact hg m
    _ = c * ∑ m ∈ Icc 1 N, (Λ m : ℝ) * Λ (m + h) := by rw [Finset.mul_sum]

/-- `∑_{p≤N} log² p ≤ ∑_{n≤N} Λ(n)²`. -/
theorem primeLogSqSum_le (N : ℕ) :
    primeLogSqSum N ≤ ∑ n ∈ Icc 1 N, (Λ n : ℝ) ^ 2 := by
  unfold primeLogSqSum
  apply Finset.sum_le_sum
  intro n _
  split_ifs with hP
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hP]
  · exact sq_nonneg _

/-- STATEMENT of a known theorem (Brun's pure sieve, 1915; Brun's 1919–1920 sieve and Selberg's
upper-bound sieve give `∑_{n≤N} Λ(n)Λ(n + h) ≪ 𝔖(h) N` uniformly in `h`): for each fixed `h ≥ 1`,
`∑_{n≤N} Λ(n)Λ(n + h) = o(N log N)`. Equivalently, for each fixed even `h` the primes `p` with
`p + h` prime have density `0` among the primes. Not proved here. -/
def BoundedShiftStatement : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∑ n ∈ Icc 1 N, (Λ n : ℝ) * Λ (n + h) ≤ ε * N * Real.log N

/-- **The prime-gap sum is `o(N log N)`**, from `BoundedShiftStatement`:
`∑_{p≤N} log² p / g(p) ≤ ε N log N` for all large `N`. -/
theorem primeGapSum_small (hB : BoundedShiftStatement) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, primeGapSum N ≤ ε * N * Real.log N := by
  intro ε hε
  -- the cut `K`
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 + Real.log (1 + K) / Real.log 2 := ⟨_, rfl⟩
  have hc : 0 ≤ c := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
    have hq : 0 ≤ Real.log (1 + K) / Real.log 2 := div_nonneg hlK hl2.le
    rw [hcdef]
    linarith
  have hc1 : (0 : ℝ) < 1 + c := by linarith
  -- the pair sums, uniformly over `h ≤ K`
  have hMpos : (0 : ℝ) < 4 * K * (1 + c) :=
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hK0) hc1
  have hM : (4 * K * (1 + c) : ℝ) ≠ 0 := hMpos.ne'
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = ε / (4 * K * (1 + c)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; exact div_pos hε hMpos
  have hε'M : ε' * (4 * K * (1 + c)) = ε := by
    rw [hε'def]
    exact div_mul_cancel₀ ε hM
  have hpairs : ∀ᶠ N : ℕ in atTop, ∀ h ∈ Icc 1 K,
      ∑ n ∈ Icc 1 N, (Λ n : ℝ) * Λ (n + h) ≤ ε' * N * Real.log N := by
    rw [Filter.eventually_all_finset]
    intro h hh
    obtain ⟨N₀, hN₀⟩ := hB h (Finset.mem_Icc.mp hh).1 ε' hε'
    exact Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩
  -- `∑ Λ² ≤ 2 N log N`
  obtain ⟨N₁, hN₁⟩ := vonMangoldtSqStatement_holds 1 one_pos
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hpairs
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNl : 0 ≤ (N : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by exact_mod_cast hN3))
  have hsq : ∑ n ∈ Icc 1 N, (Λ n : ℝ) ^ 2 ≤ 2 * (N * Real.log N) := by
    have h := hN₁ N hN1
    have h' := (abs_le.mp h).2
    linarith
  have hP := hN₂ N hN2
  -- each `h ≤ K` contributes at most `(1 + c) ε' N log N`
  have hterm : ∀ h ∈ Icc 1 K, 1 / (h : ℝ) * (upPairSum h N + downPairSum h N)
      ≤ (1 + c) * ε' * (N * Real.log N) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhK : h ≤ K := (Finset.mem_Icc.mp hh).2
    have hS := hP h hh
    have hU := upPairSum_le h N
    have hD := downPairSum_le hhK N
    rw [← hcdef] at hD
    have hU0 : 0 ≤ upPairSum h N := by
      unfold upPairSum
      apply Finset.sum_nonneg
      intro n _
      split_ifs <;> simp [sq_nonneg]
    have hD0 : 0 ≤ downPairSum h N := by
      unfold downPairSum
      apply Finset.sum_nonneg
      intro n _
      split_ifs <;> simp [sq_nonneg]
    have hh1' : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hinv : 1 / (h : ℝ) ≤ 1 := by
      rw [div_le_one (show (0 : ℝ) < h by linarith)]
      exact hh1'
    have hUD : upPairSum h N + downPairSum h N ≤ (1 + c) * (ε' * N * Real.log N) := by
      have h1 : upPairSum h N + downPairSum h N
          ≤ (1 + c) * ∑ n ∈ Icc 1 N, (Λ n : ℝ) * Λ (n + h) := by linarith
      calc upPairSum h N + downPairSum h N
          ≤ (1 + c) * ∑ n ∈ Icc 1 N, (Λ n : ℝ) * Λ (n + h) := h1
        _ ≤ (1 + c) * (ε' * N * Real.log N) := mul_le_mul_of_nonneg_left hS hc1.le
    calc 1 / (h : ℝ) * (upPairSum h N + downPairSum h N)
        ≤ 1 * (upPairSum h N + downPairSum h N) :=
          mul_le_mul_of_nonneg_right hinv (by linarith)
      _ ≤ (1 + c) * (ε' * N * Real.log N) := by linarith
      _ = (1 + c) * ε' * (N * Real.log N) := by ring
  have hsumK : ∑ h ∈ Icc 1 K, 1 / (h : ℝ) * (upPairSum h N + downPairSum h N)
      ≤ K * ((1 + c) * ε' * (N * Real.log N)) := by
    calc ∑ h ∈ Icc 1 K, 1 / (h : ℝ) * (upPairSum h N + downPairSum h N)
        ≤ ∑ h ∈ Icc 1 K, (1 + c) * ε' * (N * Real.log N) := Finset.sum_le_sum hterm
      _ = K * ((1 + c) * ε' * (N * Real.log N)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfirst : (K : ℝ) * ((1 + c) * ε' * (N * Real.log N)) = ε / 4 * (N * Real.log N) := by
    linear_combination (N * Real.log N / 4) * hε'M
  -- the far part
  have hfar : 1 / ((K : ℝ) + 1) * primeLogSqSum N ≤ ε / 2 * (N * Real.log N) := by
    have hpl := primeLogSqSum_le N
    have hpl0 : 0 ≤ primeLogSqSum N := by
      unfold primeLogSqSum
      apply Finset.sum_nonneg
      intro n _
      split_ifs <;> simp [sq_nonneg]
    have hKinv : 1 / ((K : ℝ) + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ (show (0 : ℝ) < (K : ℝ) + 1 by positivity)]
      have h4 : 4 / ε < K := hK
      rw [div_lt_iff₀ hε] at h4
      linarith
    calc 1 / ((K : ℝ) + 1) * primeLogSqSum N
        ≤ ε / 4 * primeLogSqSum N := mul_le_mul_of_nonneg_right hKinv hpl0
      _ ≤ ε / 4 * (2 * (N * Real.log N)) :=
          mul_le_mul_of_nonneg_left (le_trans hpl hsq) (by positivity)
      _ = ε / 2 * (N * Real.log N) := by ring
  have hsplit := primeGapSum_le_split N K
  have hεX : 0 ≤ ε * (N * Real.log N) := mul_nonneg hε.le hNl
  have hfin : primeGapSum N ≤ ε / 4 * (N * Real.log N) + ε / 2 * (N * Real.log N) := by
    linarith
  have e : ε * N * Real.log N = ε * (N * Real.log N) := by ring
  rw [e]
  linarith

end MPCClean

#print axioms MPCClean.exists_prime_nbr
#print axioms MPCClean.primeNbrGap_spec
#print axioms MPCClean.primeNbrGap_le
#print axioms MPCClean.gap_term_le
#print axioms MPCClean.primeGapSum_le_split
#print axioms MPCClean.sum_shift_eq
#print axioms MPCClean.upPairSum_le
#print axioms MPCClean.log_add_le_mul_log
#print axioms MPCClean.downPairSum_le
#print axioms MPCClean.primeLogSqSum_le
#print axioms MPCClean.primeGapSum_small
