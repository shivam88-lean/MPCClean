import Mathlib

/-!
# The window identity (L3 of the checkpoint log)

For `a : ℤ → ℝ` supported on `[1, X]` and `H ≥ 1`,

`∑_{n=-H}^{X} (∑_{n<m≤n+H} a m)² = ∑_{|h|<H} (H - |h|) ∑_{m=1}^{X} a m · a (m+h)`.

Taking `a m = Λ(m) - 1` turns the variance of primes in short windows into a weighted sum of
prime-pair correlations (L5 in the log). Written in run 2 against Mathlib v4.34.0 (unchecked
there); ported unchanged in substance to Mathlib v4.36.0 in run 5.
-/

open Finset

namespace MPCClean

/-- A window `(n, n+H]` is the shift of `[1, H]` by `n`. -/
theorem window_sum_shift (a : ℤ → ℝ) (n : ℤ) (H : ℕ) :
    ∑ m ∈ Ioc n (n + H), a m = ∑ i ∈ Icc (1 : ℤ) H, a (n + i) := by
  apply Finset.sum_nbij' (fun m : ℤ => m - n) (fun i : ℤ => n + i)
  · intro m hm
    simp only [mem_Ioc, mem_Icc] at hm ⊢
    omega
  · intro i hi
    simp only [mem_Ioc, mem_Icc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i _
    simp
  · intro m _
    simp

/-- Shifting the summation variable in a correlation sum. Needs only `1 ≤ i ≤ H`;
`j` is arbitrary. -/
theorem shift_corr (a : ℤ → ℝ) (X H : ℕ) (ha : ∀ m, m ∉ Icc (1 : ℤ) X → a m = 0)
    {i j : ℤ} (hi : i ∈ Icc (1 : ℤ) H) :
    ∑ n ∈ Icc (-(H : ℤ)) X, a (n + i) * a (n + j)
      = ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + (j - i)) := by
  have h1 : ∑ n ∈ Icc (-(H : ℤ)) X, a (n + i) * a (n + j)
      = ∑ m ∈ Icc (i - H) (X + i), a m * a (m + (j - i)) := by
    apply Finset.sum_nbij' (fun n : ℤ => n + i) (fun m : ℤ => m - i)
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · intro m hm
      simp only [mem_Icc] at hm ⊢
      omega
    · intro n _
      simp
    · intro m _
      simp
    · intro n _
      simp only [add_add_sub_cancel]
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [mem_Icc] at hm hi ⊢
    omega
  · intro m _ hm
    rw [ha m hm, zero_mul]

/-- For `|h| < H`, exactly `H - |h|` of the `i ∈ [1, H]` have `i + h ∈ [1, H]`. -/
theorem card_window_overlap (H : ℕ) (h : ℤ) (hh : h ∈ Ioo (-(H : ℤ)) H) :
    ((((Icc (1 : ℤ) H).filter (fun i => 1 ≤ i + h ∧ i + h ≤ H)).card : ℕ) : ℝ)
      = (H : ℝ) - |(h : ℝ)| := by
  simp only [mem_Ioo] at hh
  rcases le_or_gt 0 h with h0 | h0
  · have hs : (Icc (1 : ℤ) H).filter (fun i => 1 ≤ i + h ∧ i + h ≤ H)
        = Icc (1 : ℤ) (H - h) := by
      ext i
      simp only [mem_filter, mem_Icc]
      omega
    have hc : ((Icc (1 : ℤ) (H - h)).card : ℤ) = (H : ℤ) - h := by
      rw [Int.card_Icc_of_le 1 ((H : ℤ) - h) (by omega)]
      ring
    rw [hs, abs_of_nonneg (show (0 : ℝ) ≤ h by exact_mod_cast h0)]
    have hc' := congrArg (Int.cast : ℤ → ℝ) hc
    push_cast at hc'
    linarith
  · have hs : (Icc (1 : ℤ) H).filter (fun i => 1 ≤ i + h ∧ i + h ≤ H)
        = Icc (1 - h) (H : ℤ) := by
      ext i
      simp only [mem_filter, mem_Icc]
      omega
    have hc : ((Icc (1 - h) (H : ℤ)).card : ℤ) = (H : ℤ) + h := by
      rw [Int.card_Icc_of_le (1 - h) (H : ℤ) (by omega)]
      ring
    rw [hs, abs_of_neg (show (h : ℝ) < 0 by exact_mod_cast h0), sub_neg_eq_add]
    have hc' := congrArg (Int.cast : ℤ → ℝ) hc
    push_cast at hc'
    linarith

/-- Counting pairs `(i, j) ∈ [1, H]²` by their difference. -/
theorem sum_sum_sub_eq (f : ℤ → ℝ) (H : ℕ) :
    ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, f (j - i)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * f h := by
  have step1 : ∀ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, f (j - i)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, if (1 ≤ i + h ∧ i + h ≤ H) then f h else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun j : ℤ => j - i) (fun h : ℤ => i + h)
    · intro j hj
      simp only [mem_Icc, mem_filter, mem_Ioo] at hj hi ⊢
      omega
    · intro h hh
      simp only [mem_Icc, mem_filter, mem_Ioo] at hh hi ⊢
      omega
    · intro j _
      simp
    · intro h _
      simp
    · intro j _
      rfl
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_window_overlap H h hh]

/-- L3, the window identity: for `a` supported on `[1, X]`,
`∑_{n=-H}^{X} (∑_{n<m≤n+H} a m)² = ∑_{|h|<H} (H-|h|) ∑_{m=1}^{X} a m a (m+h)`. -/
theorem window_identity (a : ℤ → ℝ) (X H : ℕ)
    (ha : ∀ m, m ∉ Icc (1 : ℤ) X → a m = 0) :
    ∑ n ∈ Icc (-(H : ℤ)) X, (∑ m ∈ Ioc n (n + H), a m) ^ 2
      = ∑ h ∈ Ioo (-(H : ℤ)) H,
          ((H : ℝ) - |(h : ℝ)|) * ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + h) := by
  calc ∑ n ∈ Icc (-(H : ℤ)) X, (∑ m ∈ Ioc n (n + H), a m) ^ 2
      = ∑ n ∈ Icc (-(H : ℤ)) X, ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H,
          a (n + i) * a (n + j) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [window_sum_shift, sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ n ∈ Icc (-(H : ℤ)) X, ∑ j ∈ Icc (1 : ℤ) H,
          a (n + i) * a (n + j) := Finset.sum_comm
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, ∑ n ∈ Icc (-(H : ℤ)) X,
          a (n + i) * a (n + j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H,
          ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + (j - i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j _
        exact shift_corr a X H ha hi
    _ = ∑ h ∈ Ioo (-(H : ℤ)) H,
          ((H : ℝ) - |(h : ℝ)|) * ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + h) :=
        sum_sum_sub_eq (fun h => ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + h)) H

end MPCClean

#print axioms MPCClean.window_identity
#print axioms MPCClean.sum_sum_sub_eq
#print axioms MPCClean.card_window_overlap
