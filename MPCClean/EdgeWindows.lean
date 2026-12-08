import MPCClean.GMSplit

/-!
# Edge windows (run 17): the truncated discrete variance against the continuous one

`primeVar x H` (`Backbone.lean`) sums the squared window sums of `a_m = Λ(m) - 1` on `[1, x]`,
truncated outside `[1, x]`, over `-H ≤ n ≤ x`. For integer `H`, `contVar x H` is the untruncated
sum `∑_{0≤n<x} (ψ(n + H) - ψ(n) - H)²` (`contVar_natCast_natCast`, `GMSplit.lean`). The two agree
on the windows `0 ≤ n ≤ x - H`, which lie inside `[1, x]`; the rest are at most `3H` edge windows,
each of size at most `H (log(x + H) + 1)`. So, for `1 ≤ H ≤ x`,

`|primeVar x H - J(x, H)| ≤ 3H · (H (log(x + H) + 1))²`   (`abs_primeVar_sub_contVar_le`).

For `H ≤ x^θ` with `θ < 1/2` this is `o(H x log x)`. This is the integer-window step of
`DiscreteToContStatement`; nothing here is new mathematics.
-/

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- `ψ(n + H) - ψ(n) - H = ∑_{n<k≤n+H} (Λ(k) - 1)`. -/
theorem psiN_window (n H : ℕ) :
    psiN (n + H) - psiN n - H = ∑ k ∈ Ioc n (n + H), ((Λ k : ℝ) - 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show n + (H + 1) = n + H + 1 by omega, psiN_succ,
      Finset.sum_Ioc_succ_top (by omega : n ≤ n + H), ← ih]
    push_cast
    ring

/-- Windows inside `[1, x]` see no truncation: for `n + H ≤ x`,
`∑_{n<m≤n+H} a_m = ψ(n + H) - ψ(n) - H`. -/
theorem window_primeDev_mid (x n H : ℕ) (hnx : n + H ≤ x) :
    ∑ m ∈ Ioc (n : ℤ) ((n : ℤ) + H), primeDev x m = psiN (n + H) - psiN n - H := by
  rw [psiN_window]
  have himg : Ioc (n : ℤ) ((n : ℤ) + H) = (Ioc n (n + H)).image (fun k : ℕ => (k : ℤ)) := by
    ext m
    simp only [mem_Ioc, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      lift m to ℕ using (by omega : (0 : ℤ) ≤ m) with k
      exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      constructor <;> omega
  have hinj : Set.InjOn (fun k : ℕ => (k : ℤ)) ((Ioc n (n + H) : Finset ℕ) : Set ℕ) := by
    intro a _ b _ h
    exact Nat.cast_injective h
  rw [himg, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mem_Ioc] at hk
  rw [primeDev_natCast, if_pos ⟨by omega, by omega⟩]

/-- `|a_m| ≤ log x + 1` for every `m`. -/
theorem abs_primeDev_le (x : ℕ) (m : ℤ) : |primeDev x m| ≤ Real.log x + 1 := by
  have hlog0 : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm with k
    rw [primeDev_natCast]
    split_ifs with hk
    · have hΛ0 : 0 ≤ (Λ k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
      have hΛ1 : (Λ k : ℝ) ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      have hkx : Real.log k ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk.2)
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_zero]
      linarith
  · rw [primeDev_support x m (by simp only [mem_Icc]; omega), abs_zero]
    linarith

/-- Every window of length `H` has `|∑_{n<m≤n+H} a_m| ≤ H (log x + 1)`. -/
theorem abs_window_le (x H : ℕ) (n : ℤ) :
    |∑ m ∈ Ioc n (n + H), primeDev x m| ≤ H * (Real.log x + 1) := by
  have hs : Ioc n (n + (H : ℤ)) = Icc (n + 1) (n + H) := by
    ext m
    simp only [mem_Ioc, mem_Icc]
    omega
  have hc : (((Ioc n (n + (H : ℤ))).card : ℕ) : ℤ) = (H : ℤ) := by
    rw [hs, Int.card_Icc_of_le (n + 1) (n + H) (by omega)]
    ring
  have hc' : (((Ioc n (n + (H : ℤ))).card : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hc
  calc |∑ m ∈ Ioc n (n + H), primeDev x m| ≤ ∑ m ∈ Ioc n (n + H), |primeDev x m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ioc n (n + H), (Real.log x + 1) :=
        Finset.sum_le_sum (fun m _ => abs_primeDev_le x m)
    _ = H * (Real.log x + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hc']

/-- `|ψ(n + H) - ψ(n) - H| ≤ H (log(n + H) + 1)`. -/
theorem abs_psiN_window_le (n H : ℕ) :
    |psiN (n + H) - psiN n - H| ≤ H * (Real.log (n + H : ℕ) + 1) := by
  rw [psiN_window]
  calc |∑ k ∈ Ioc n (n + H), ((Λ k : ℝ) - 1)| ≤ ∑ k ∈ Ioc n (n + H), |(Λ k : ℝ) - 1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ioc n (n + H), (Real.log (n + H : ℕ) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [mem_Ioc] at hk
        have hΛ0 : 0 ≤ (Λ k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ1 : (Λ k : ℝ) ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
        have hkx : Real.log k ≤ Real.log (n + H : ℕ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk.2)
        have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg k
        rw [abs_le]
        constructor <;> linarith
    _ = H * (Real.log (n + H : ℕ) + 1) := by
        rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- **Edge windows**: for `1 ≤ H ≤ x`,
`|primeVar x H - J(x, H)| ≤ 3H · (H (log(x + H) + 1))²`. -/
theorem abs_primeVar_sub_contVar_le (x H : ℕ) (hH : 1 ≤ H) (hHx : H ≤ x) :
    |primeVar x H - contVar x H| ≤ 3 * H * (H * (Real.log (x + H : ℕ) + 1)) ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = H * (Real.log (x + H : ℕ) + 1) := ⟨_, rfl⟩
  rw [← hB]
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hlx : Real.log x ≤ Real.log (x + H : ℕ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast (by omega : x ≤ x + H))
  have hW : ∀ n : ℤ, (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2 ≤ B ^ 2 := by
    intro n
    have h1 := abs_window_le x H n
    have h2 : (H : ℝ) * (Real.log x + 1) ≤ B := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left (by linarith) hH0
    have h3 := abs_le.mp (le_trans h1 h2)
    exact sq_le_sq' h3.1 h3.2
  have hU : ∀ k : ℕ, k < x → (psiN (k + H) - psiN k - H) ^ 2 ≤ B ^ 2 := by
    intro k hk
    have h1 := abs_psiN_window_le k H
    have hl : Real.log (k + H : ℕ) ≤ Real.log (x + H : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k + H))
        (by exact_mod_cast (by omega : k + H ≤ x + H))
    have h2 : (H : ℝ) * (Real.log (k + H : ℕ) + 1) ≤ B := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left (by linarith) hH0
    have h3 := abs_le.mp (le_trans h1 h2)
    exact sq_le_sq' h3.1 h3.2
  -- split the discrete variance into the left edge, the middle and the right edge
  have hs1 : Icc (-(H : ℤ)) x = Icc (-(H : ℤ)) (-1) ∪ Icc 0 (x : ℤ) := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  have hd1 : Disjoint (Icc (-(H : ℤ)) (-1)) (Icc 0 (x : ℤ)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  have hs2 : Icc 0 (x : ℤ) = Icc 0 ((x : ℤ) - H) ∪ Icc ((x : ℤ) - H + 1) x := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  have hd2 : Disjoint (Icc 0 ((x : ℤ) - H)) (Icc ((x : ℤ) - H + 1) (x : ℤ)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  have hmid : ∑ n ∈ Icc 0 ((x : ℤ) - H), (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2
      = ∑ k ∈ range (x - H + 1), (psiN (k + H) - psiN k - H) ^ 2 := by
    have himg : Icc 0 ((x : ℤ) - H) = (range (x - H + 1)).image (fun k : ℕ => (k : ℤ)) := by
      ext m
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        lift m to ℕ using h1 with k
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        constructor <;> omega
    have hinj : Set.InjOn (fun k : ℕ => (k : ℤ)) ((range (x - H + 1) : Finset ℕ) : Set ℕ) := by
      intro a _ b _ h
      exact Nat.cast_injective h
    rw [himg, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [window_primeDev_mid x k H (by omega)]
  have hV : primeVar x H
      = ∑ n ∈ Icc (-(H : ℤ)) (-1), (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2
        + ∑ k ∈ range (x - H + 1), (psiN (k + H) - psiN k - H) ^ 2
        + ∑ n ∈ Icc ((x : ℤ) - H + 1) x, (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2 := by
    unfold primeVar
    rw [hs1, Finset.sum_union hd1, hs2, Finset.sum_union hd2, hmid]
    ring
  have hJ : contVar x H
      = ∑ k ∈ range (x - H + 1), (psiN (k + H) - psiN k - H) ^ 2
        + ∑ k ∈ Ico (x - H + 1) x, (psiN (k + H) - psiN k - H) ^ 2 := by
    rw [contVar_natCast_natCast, Finset.sum_range_add_sum_Ico _ (show x - H + 1 ≤ x by omega)]
  -- the three edge sums
  have hc1 : (((Icc (-(H : ℤ)) (-1)).card : ℕ) : ℝ) = H := by
    have h : (((Icc (-(H : ℤ)) (-1)).card : ℕ) : ℤ) = (H : ℤ) := by
      rw [Int.card_Icc_of_le (-(H : ℤ)) (-1) (by omega)]
      ring
    exact_mod_cast h
  have hc3 : (((Icc ((x : ℤ) - H + 1) x).card : ℕ) : ℝ) = H := by
    have h : (((Icc ((x : ℤ) - H + 1) x).card : ℕ) : ℤ) = (H : ℤ) := by
      rw [Int.card_Icc_of_le ((x : ℤ) - H + 1) x (by omega)]
      ring
    exact_mod_cast h
  have hc2 : (((Ico (x - H + 1) x).card : ℕ) : ℝ) ≤ H := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : x - (x - H + 1) ≤ H)
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have e1 : ∑ n ∈ Icc (-(H : ℤ)) (-1), (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2 ≤ H * B ^ 2 := by
    calc _ ≤ (Icc (-(H : ℤ)) (-1)).card • B ^ 2 :=
          Finset.sum_le_card_nsmul _ _ _ (fun n _ => hW n)
      _ = H * B ^ 2 := by rw [nsmul_eq_mul, hc1]
  have e3 : ∑ n ∈ Icc ((x : ℤ) - H + 1) x, (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2
      ≤ H * B ^ 2 := by
    calc _ ≤ (Icc ((x : ℤ) - H + 1) x).card • B ^ 2 :=
          Finset.sum_le_card_nsmul _ _ _ (fun n _ => hW n)
      _ = H * B ^ 2 := by rw [nsmul_eq_mul, hc3]
  have e2 : ∑ k ∈ Ico (x - H + 1) x, (psiN (k + H) - psiN k - H) ^ 2 ≤ H * B ^ 2 := by
    calc _ ≤ (Ico (x - H + 1) x).card • B ^ 2 :=
          Finset.sum_le_card_nsmul _ _ _ (fun k hk => hU k (Finset.mem_Ico.mp hk).2)
      _ = (((Ico (x - H + 1) x).card : ℕ) : ℝ) * B ^ 2 := by rw [nsmul_eq_mul]
      _ ≤ H * B ^ 2 := mul_le_mul_of_nonneg_right hc2 hB2
  have n1 : 0 ≤ ∑ n ∈ Icc (-(H : ℤ)) (-1), (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have n3 : 0 ≤ ∑ n ∈ Icc ((x : ℤ) - H + 1) x, (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have n2 : 0 ≤ ∑ k ∈ Ico (x - H + 1) x, (psiN (k + H) - psiN k - H) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hHB : 0 ≤ (H : ℝ) * B ^ 2 := mul_nonneg hH0 hB2
  rw [hV, hJ, abs_le]
  constructor <;> linarith

end MPCClean

#print axioms MPCClean.psiN_window
#print axioms MPCClean.window_primeDev_mid
#print axioms MPCClean.abs_primeDev_le
#print axioms MPCClean.abs_window_le
#print axioms MPCClean.abs_psiN_window_le
#print axioms MPCClean.abs_primeVar_sub_contVar_le
