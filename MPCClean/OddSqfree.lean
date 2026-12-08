import MPCClean.SingSeriesAvg

/-!
# Odd squarefree sums: Euler products, the convolution identity and a weak Mertens estimate
(run 15, angle 13 step 5)

Write `g(d) = ∏_{p∣d} 1/(p - 2)` for odd squarefree `d` and `g(d) = 0` otherwise (`ssgD`,
`SingSeriesAvg.lean`), and `C₂ = twinConst`. This file proves:

1. `g` is multiplicative on coprime arguments, with `g(1) = 1`, `g(2) = 0`, `g(p) = 1/(p - 2)` for
   odd primes and `g(p^j) = 0` for `j ≥ 2` (`ssgD_mul` and the value lemmas).
2. A general Euler product for real functions `f` with `f(0) = 0`, `f(1) = 1`, multiplicative on
   coprime arguments and vanishing on `p^j` for `j ≥ 3`: if `|f(p)| + |f(p²)| ≤ c/p²` with `c ≥ 0`
   then `∑ |f| < ∞` (`summable_norm_of_local`), and `∑ f = ∏_p (1 + f(p) + f(p²))`
   (`tsum_eq_tprod_local`), from Mathlib's `EulerProduct`.
3. **The Euler-product identity** `∑_d g(d)/d = ∏_{p>2} (1 + 1/(p(p - 2)))` (`tsum_ssgDiv`), hence
   `C₂ ∑_d g(d)/d = 1` (`twinConst_mul_tsum_ssgDiv`).
4. **The convolution identity.** With `F(n) = n g(n)`, `k` is *defined* as `μ ⋆ F` (Dirichlet
   convolution with the Möbius function), so `∑_{e∣n} k(e) = n g(n)` (`sum_divisors_kfun`) is
   Möbius inversion and holds by construction. The content is in the values: `k` is
   multiplicative, `k(p) = p g(p) - 1` and `k(p²) = -p g(p)` for every prime (`kfun_prime`,
   `kfun_prime_sq`), so `k(2) = -1`, `k(4) = 0`, and for odd `p`, `k(p) = 2/(p - 2)`,
   `k(p²) = -p/(p - 2)` (stated for `k(e)/e` in `kDiv_prime_eq`, `kDiv_prime_sq_eq`); and
   `k(p^j) = 0` for `j ≥ 3` (`kfun_prime_pow_high`).
5. **The finite identity** `∑_{d≤N} g(d) = ∑_{e≤N} (k(e)/e) ∑_{m≤N/e} 1/m` (`sum_ssgD_Ioc`).
6. `∑_e |k(e)|/e < ∞` and `∑_e k(e)/e = (1/2) ∏_{p>2}(1 + 1/(p(p - 2))) = 1/(2 C₂)`
   (`summable_kDiv`, `tsum_kDiv`, `tsum_kDiv_eq_inv`).
7. **The weak Mertens-type estimate** `∑_{d≤N} g(d) = log N/(2 C₂) + o(log N)`
   (`oddSqfreeMertensWeak_holds`), from 5, 6 and `log(M + 1) ≤ ∑_{m≤M} 1/m ≤ 1 + log M`
   (Mathlib's `log_add_one_le_harmonic`, `harmonic_le_one_add_log`).

All of this is classical. Montgomery–Soundararajan, "Beyond pair correlation" (arXiv
math/0003234), in the proof of their theorem `∑_{k≤h} (h - k)𝔖(k) = h²/2 - (h/2) log h + Ah +
O(h^{1/2+ε})`, write `∑_d g(d) d^{-s} = ζ(s+1)(1 - 2^{-s-1})U(s)` with `U` an Euler product
converging for `Re s > -1/2`; the elementary real-variable proofs here use no Mertens theorem on
primes. The `O(1)` form `OddSqfreeMertensStatement` implies the weak form
(`oddSqfreeMertensWeak_of_strong`); only the weak form is proved here. Nothing here is new
mathematics, and nothing here bears on the open hypothesis `AvgPairHyp η`. What remains for
`SingSeriesAvgWeakStatement` is the assembly: partial summation for the tail `∑_{d>D} g(d)/d`,
an `O(D)` bound for `∑_{d≤D} g(d) d`, the reindexing of `sum_weighted_singSeries_eq` over odd
squarefree `d`, and the fractional-part range in `fejer_closed_form`.
-/

open Finset Filter
open scoped Topology

namespace MPCClean

/-! ## 1. Values and multiplicativity of `g` -/

theorem ssgD_zero : ssgD 0 = 0 := by
  have h0 : ¬ (Squarefree (0 : ℕ) ∧ ¬ 2 ∣ (0 : ℕ)) := fun h => not_squarefree_zero h.1
  unfold ssgD
  rw [if_neg h0]

theorem ssgD_one : ssgD 1 = 1 := by
  have h1 : Squarefree (1 : ℕ) ∧ ¬ 2 ∣ (1 : ℕ) := ⟨squarefree_one, by norm_num⟩
  unfold ssgD
  rw [if_pos h1, Nat.primeFactors_one, Finset.prod_empty]

theorem ssgD_two : ssgD 2 = 0 := by
  have h2 : ¬ (Squarefree (2 : ℕ) ∧ ¬ 2 ∣ (2 : ℕ)) := fun h => h.2 (dvd_refl 2)
  unfold ssgD
  rw [if_neg h2]

theorem ssgD_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : ssgD p = ssg p := by
  have hodd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hc : Squarefree p ∧ ¬ 2 ∣ p := ⟨hp.prime.squarefree, hodd⟩
  unfold ssgD
  rw [if_pos hc, hp.primeFactors, Finset.prod_singleton]

theorem ssgD_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) : ssgD (p ^ j) = 0 := by
  have hns : ¬ (Squarefree (p ^ j) ∧ ¬ 2 ∣ p ^ j) := by
    rintro ⟨hsq, -⟩
    have hdvd : p * p ∣ p ^ j := by
      rw [← pow_two]
      exact pow_dvd_pow p hj
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p hdvd))
  unfold ssgD
  rw [if_neg hns]

/-- `g` is multiplicative on coprime arguments. -/
theorem ssgD_mul {m n : ℕ} (h : Nat.Coprime m n) : ssgD (m * n) = ssgD m * ssgD n := by
  have hsq := Nat.squarefree_mul h
  have h2 : 2 ∣ m * n ↔ 2 ∣ m ∨ 2 ∣ n := Nat.prime_two.dvd_mul
  unfold ssgD
  by_cases hm : Squarefree m ∧ ¬ 2 ∣ m
  · by_cases hn : Squarefree n ∧ ¬ 2 ∣ n
    · have hmn : Squarefree (m * n) ∧ ¬ 2 ∣ m * n :=
        ⟨hsq.mpr ⟨hm.1, hn.1⟩, fun hd => (h2.mp hd).elim hm.2 hn.2⟩
      rw [if_pos hmn, if_pos hm, if_pos hn, Nat.Coprime.primeFactors_mul h,
        Finset.prod_union h.disjoint_primeFactors]
    · have hmn : ¬ (Squarefree (m * n) ∧ ¬ 2 ∣ m * n) := fun hc =>
        hn ⟨(hsq.mp hc.1).2, fun hd => hc.2 (h2.mpr (Or.inr hd))⟩
      rw [if_neg hmn, if_neg hn, mul_zero]
  · have hmn : ¬ (Squarefree (m * n) ∧ ¬ 2 ∣ m * n) := fun hc =>
      hm ⟨(hsq.mp hc.1).1, fun hd => hc.2 (h2.mpr (Or.inl hd))⟩
    rw [if_neg hmn, if_neg hm, zero_mul]

/-! ## 2. Euler products for functions supported on cube-free numbers -/

/-- The local factor `∑_j f(p^j) = 1 + f(p) + f(p²)` when `f(p^j) = 0` for `j ≥ 3`. -/
theorem tsum_prime_pow_local {f : ℕ → ℝ} (hf₁ : f 1 = 1) {p : ℕ}
    (hloc : ∀ j : ℕ, 3 ≤ j → f (p ^ j) = 0) :
    ∑' j : ℕ, f (p ^ j) = 1 + f p + f (p ^ 2) := by
  rw [tsum_eq_sum (s := range 3) (fun j hj => hloc j (by
    simp only [Finset.mem_range, not_lt] at hj
    exact hj))]
  simp [Finset.sum_range_succ, hf₁]

/-- Absolute summability from the local bound `|f(p)| + |f(p²)| ≤ c/p²`, for `f` multiplicative
on coprime arguments with `f(p^j) = 0` for `j ≥ 3`: every partial sum `∑_{n<N} |f(n)|` is at most
`∏_{p<N} (1 + |f(p)| + |f(p²)|) ≤ exp(∑_n c/n²)` (Mathlib's smooth-number Euler product). -/
theorem summable_norm_of_local {f : ℕ → ℝ} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hloc : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 3 ≤ j → f (p ^ j) = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ p : ℕ, p.Prime → |f p| + |f (p ^ 2)| ≤ c * (1 / (p : ℝ) ^ 2)) :
    Summable (fun n => ‖f n‖) := by
  set g : ℕ → ℝ := fun n => ‖f n‖ with hg
  have hg₁ : g 1 = 1 := by simp [hg, hf₁]
  have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n h
    simp only [hg, hmul h, norm_mul]
  have hgloc : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 3 ≤ j → g (p ^ j) = 0 := by
    intro p hp j hj
    simp [hg, hloc p hp j hj]
  have hgsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖g (p ^ n)‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := range 3)
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [hgloc p hp j hj, norm_zero]
  have hs : Summable (fun n : ℕ => c * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left c
  have hbound : ∀ N : ℕ, ∑ n ∈ range N, g n ≤ Real.exp (∑' n : ℕ, c * (1 / (n : ℝ) ^ 2)) := by
    intro N
    have hS := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      hg₁ hgmul hgsum N).2
    have hI : HasSum ((N.smoothNumbers).indicator g)
        (∏ p ∈ N.primesBelow, ∑' n : ℕ, g (p ^ n)) :=
      (hasSum_subtype_iff_indicator (f := g) (s := N.smoothNumbers)).mp hS
    have h1 : ∑ n ∈ range N, g n = ∑ n ∈ range N, (N.smoothNumbers).indicator g n := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h0 : n = 0
      · subst h0
        have hz : (0 : ℕ) ∉ N.smoothNumbers := fun h => (Nat.mem_smoothNumbers.mp h).1 rfl
        rw [Set.indicator_of_notMem hz]
        simp [hg, hf₀]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h0)
          (Finset.mem_range.mp hn))]
    have h2 : ∑ n ∈ range N, (N.smoothNumbers).indicator g n
        ≤ ∏ p ∈ N.primesBelow, ∑' n : ℕ, g (p ^ n) := by
      rw [← hI.tsum_eq]
      exact hI.summable.sum_le_tsum (range N)
        (fun n _ => Set.indicator_nonneg (fun m _ => norm_nonneg (f m)) n)
    have hloc' : ∀ p ∈ N.primesBelow, ∑' n : ℕ, g (p ^ n) = 1 + g p + g (p ^ 2) :=
      fun p hp => tsum_prime_pow_local hg₁ (hgloc p (Nat.mem_primesBelow.mp hp).2)
    have h3 : ∏ p ∈ N.primesBelow, ∑' n : ℕ, g (p ^ n)
        ≤ Real.exp (∑' n : ℕ, c * (1 / (n : ℝ) ^ 2)) := by
      rw [Finset.prod_congr rfl hloc']
      calc ∏ p ∈ N.primesBelow, (1 + g p + g (p ^ 2))
          ≤ ∏ p ∈ N.primesBelow, Real.exp (c * (1 / (p : ℝ) ^ 2)) := by
            apply prod_le_prod_of_nonneg
            · intro p _
              simp only [hg]
              positivity
            · intro p hp
              have hcp := hc p (Nat.mem_primesBelow.mp hp).2
              have hn1 : g p + g (p ^ 2) ≤ c * (1 / (p : ℝ) ^ 2) := by
                simp only [hg, Real.norm_eq_abs]
                exact hcp
              linarith [Real.add_one_le_exp (c * (1 / (p : ℝ) ^ 2))]
        _ = Real.exp (∑ p ∈ N.primesBelow, c * (1 / (p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' n : ℕ, c * (1 / (n : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            exact hs.sum_le_tsum _ (fun n _ => mul_nonneg hc0 (by positivity))
    linarith
  exact summable_of_sum_range_le (fun n => norm_nonneg _) hbound

/-- **Euler product** for `f` multiplicative on coprime arguments with `f(p^j) = 0` for `j ≥ 3`
and `∑ |f| < ∞`: `∑_n f(n) = ∏_p (1 + f(p) + f(p²))`, the product taken over all `n` with the
non-primes contributing `1`. -/
theorem tsum_eq_tprod_local {f : ℕ → ℝ} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hloc : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 3 ≤ j → f (p ^ j) = 0)
    (hsum : Summable (fun n => ‖f n‖)) :
    ∑' n, f n = ∏' n : ℕ, {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + f p + f (p ^ 2)) n := by
  rw [← (EulerProduct.eulerProduct_hasProd_mulIndicator hf₁ hmul hsum hf₀).tprod_eq]
  apply tprod_congr
  intro n
  by_cases hn : n.Prime
  · have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => ∑' e : ℕ, f (p ^ e)) n
        = ∑' e : ℕ, f (n ^ e) :=
      Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn) _
    have e2 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + f p + f (p ^ 2)) n
        = 1 + f n + f (n ^ 2) :=
      Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn) _
    rw [e1, e2]
    exact tsum_prime_pow_local hf₁ (hloc n hn)
  · have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => ∑' e : ℕ, f (p ^ e)) n = 1 :=
      Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn) _
    have e2 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + f p + f (p ^ 2)) n = 1 :=
      Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn) _
    rw [e1, e2]

/-! ## 3. The Euler-product identity `∑ g(d)/d = ∏_{p>2} (1 + 1/(p(p - 2)))` -/

/-- `g(n)/n`. -/
noncomputable def ssgDiv (n : ℕ) : ℝ := ssgD n / n

theorem ssgDiv_zero : ssgDiv 0 = 0 := by simp [ssgDiv]

theorem ssgDiv_one : ssgDiv 1 = 1 := by simp [ssgDiv, ssgD_one]

theorem ssgDiv_two : ssgDiv 2 = 0 := by simp [ssgDiv, ssgD_two]

theorem ssgDiv_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) : ssgDiv (p ^ j) = 0 := by
  simp [ssgDiv, ssgD_prime_pow hp hj]

theorem ssgDiv_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    ssgDiv p = 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  unfold ssgDiv
  rw [ssgD_prime hp h2]
  unfold ssg
  rw [div_div]
  ring

theorem ssgDiv_mul {m n : ℕ} (h : Nat.Coprime m n) : ssgDiv (m * n) = ssgDiv m * ssgDiv n := by
  unfold ssgDiv
  rw [ssgD_mul h, Nat.cast_mul, mul_div_mul_comm]

theorem ssgDiv_loc (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 3 ≤ j) : ssgDiv (p ^ j) = 0 :=
  ssgDiv_prime_pow hp (by omega)

theorem ssgDiv_local_bound {p : ℕ} (hp : p.Prime) :
    |ssgDiv p| + |ssgDiv (p ^ 2)| ≤ 3 * (1 / (p : ℝ) ^ 2) := by
  rw [ssgDiv_prime_pow hp le_rfl, abs_zero, add_zero]
  rcases hp.two_le.eq_or_lt with h2 | h2
  · subst h2
    rw [ssgDiv_two, abs_zero]
    positivity
  · rw [ssgDiv_prime hp h2]
    have e : 1 / ((p : ℝ) * ((p : ℝ) - 2)) = ssg p / p := by
      unfold ssg
      rw [div_div]
      ring
    rw [e, abs_of_nonneg (div_nonneg (ssg_pos h2).le (Nat.cast_nonneg p))]
    exact ssg_div_le h2

/-- `∑ g(d)/d` converges absolutely. -/
theorem summable_ssgDiv : Summable (fun n => ‖ssgDiv n‖) :=
  summable_norm_of_local ssgDiv_zero ssgDiv_one (fun h => ssgDiv_mul h) ssgDiv_loc
    (by norm_num) (fun p hp => ssgDiv_local_bound hp)

/-- `twinDual` as a product over all naturals with an indicator. -/
theorem twinDual_eq_tprod_indicator : twinDual = ∏' n : ℕ,
    {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n := by
  unfold twinDual
  exact tprod_subtype {p : ℕ | p.Prime ∧ 2 < p} (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))

/-- **The Euler-product identity**: `∑_d g(d)/d = ∏_{p>2} (1 + 1/(p(p - 2)))`. -/
theorem tsum_ssgDiv : ∑' n, ssgDiv n = twinDual := by
  rw [tsum_eq_tprod_local ssgDiv_zero ssgDiv_one (fun h => ssgDiv_mul h) ssgDiv_loc
    summable_ssgDiv, twinDual_eq_tprod_indicator]
  apply tprod_congr
  intro n
  by_cases hn : n.Prime
  · have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + ssgDiv p + ssgDiv (p ^ 2)) n
        = 1 + ssgDiv n + ssgDiv (n ^ 2) :=
      Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn) _
    rw [e1, ssgDiv_prime_pow hn le_rfl, add_zero]
    rcases hn.two_le.eq_or_lt with h2 | h2
    · subst h2
      have e2 : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
          (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) 2 = 1 :=
        Set.mulIndicator_of_notMem (show (2 : ℕ) ∉ {p : ℕ | p.Prime ∧ 2 < p} from
          fun h : Nat.Prime 2 ∧ 2 < 2 => lt_irrefl 2 h.2) _
      rw [e2, ssgDiv_two, add_zero]
    · have e2 : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
          (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n
            = 1 + 1 / ((n : ℝ) * ((n : ℝ) - 2)) :=
        Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime ∧ 2 < p} from
          (⟨hn, h2⟩ : n.Prime ∧ 2 < n)) _
      rw [e2, ssgDiv_prime hn h2]
  · have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + ssgDiv p + ssgDiv (p ^ 2)) n = 1 :=
      Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn) _
    have e2 : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
        (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n = 1 :=
      Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime ∧ 2 < p} from
        fun h : n.Prime ∧ 2 < n => hn h.1) _
    rw [e1, e2]

/-- `C₂ ∑_d g(d)/d = 1`, the identity behind the `H²/2` main term of the singular-series
average. -/
theorem twinConst_mul_tsum_ssgDiv : twinConst * ∑' n, ssgDiv n = 1 := by
  rw [tsum_ssgDiv]
  exact twinConst_mul_twinDual

/-! ## 4. The convolution identity `n g(n) = ∑_{e∣n} k(e)` -/

/-- `F(n) = n g(n)`, as an arithmetic function. -/
noncomputable def ssgF : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) * ssgD n, by simp⟩

theorem ssgF_apply (n : ℕ) : ssgF n = (n : ℝ) * ssgD n := rfl

theorem isMultiplicative_ssgF : ssgF.IsMultiplicative := by
  refine ⟨?_, fun {m n} h => ?_⟩
  · rw [ssgF_apply, ssgD_one, Nat.cast_one, one_mul]
  · simp only [ssgF_apply]
    rw [ssgD_mul h, Nat.cast_mul]
    ring

/-- `k = μ ⋆ F`. -/
noncomputable def kfun : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ssgF

theorem zeta_mul_kfun : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * kfun = ssgF := by
  unfold kfun
  rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]

/-- **The convolution identity** `∑_{e∣n} k(e) = n g(n)` for every `n`. Since `k = μ ⋆ F`, this
is Möbius inversion (`ζ ⋆ μ = 1`) and holds by construction; the arithmetic content is in the
prime-power values below. -/
theorem sum_divisors_kfun (n : ℕ) : ∑ e ∈ n.divisors, kfun e = (n : ℝ) * ssgD n := by
  have h : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * kfun) n
      = ∑ e ∈ n.divisors, kfun e := ArithmeticFunction.coe_zeta_mul_apply
  rw [← h, zeta_mul_kfun, ssgF_apply]

theorem isMultiplicative_kfun : kfun.IsMultiplicative := by
  unfold kfun
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.mul isMultiplicative_ssgF

theorem kfun_prime_pow_succ {p : ℕ} (hp : p.Prime) (j : ℕ) :
    kfun (p ^ (j + 1)) = ((p ^ (j + 1) : ℕ) : ℝ) * ssgD (p ^ (j + 1))
      - ((p ^ j : ℕ) : ℝ) * ssgD (p ^ j) := by
  have h1 := sum_divisors_kfun (p ^ (j + 1))
  have h0 := sum_divisors_kfun (p ^ j)
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] at h1
  rw [Nat.sum_divisors_prime_pow hp] at h0
  linarith

theorem kfun_one : kfun 1 = 1 := isMultiplicative_kfun.map_one

/-- `k(p) = p g(p) - 1`: `-1` at `p = 2` and `2/(p - 2)` at odd `p`. -/
theorem kfun_prime {p : ℕ} (hp : p.Prime) : kfun p = (p : ℝ) * ssgD p - 1 := by
  have h := kfun_prime_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero, ssgD_one, Nat.cast_one, one_mul] at h
  exact h

/-- `k(p²) = -p g(p)`: `0` at `p = 2` and `-p/(p - 2)` at odd `p`. -/
theorem kfun_prime_sq {p : ℕ} (hp : p.Prime) : kfun (p ^ 2) = -((p : ℝ) * ssgD p) := by
  have h := kfun_prime_pow_succ hp 1
  rw [ssgD_prime_pow hp (by norm_num : 2 ≤ 1 + 1)] at h
  simp only [mul_zero, zero_sub, pow_one] at h
  exact h

/-- `k(p^j) = 0` for `j ≥ 3`. -/
theorem kfun_prime_pow_high {p : ℕ} (hp : p.Prime) (j : ℕ) : kfun (p ^ (j + 3)) = 0 := by
  have h := kfun_prime_pow_succ hp (j + 2)
  rw [ssgD_prime_pow hp (by omega : 2 ≤ j + 2 + 1), ssgD_prime_pow hp (by omega : 2 ≤ j + 2)] at h
  simp only [mul_zero, sub_zero] at h
  exact h

/-! ## 5. The finite identity `∑_{d≤N} g(d) = ∑_{e≤N} (k(e)/e) ∑_{m≤N/e} 1/m` -/

/-- `k(n)/n`. -/
noncomputable def kDiv (n : ℕ) : ℝ := kfun n / n

theorem kDiv_zero : kDiv 0 = 0 := by simp [kDiv]

noncomputable def kDivAF : ArithmeticFunction ℝ := ⟨kDiv, kDiv_zero⟩

noncomputable def invAF : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

noncomputable def ssgDAF : ArithmeticFunction ℝ := ⟨ssgD, ssgD_zero⟩

theorem kDivAF_apply (n : ℕ) : kDivAF n = kDiv n := rfl

theorem invAF_apply (n : ℕ) : invAF n = 1 / (n : ℝ) := rfl

theorem ssgDAF_apply (n : ℕ) : ssgDAF n = ssgD n := rfl

/-- `g = (k/·) ⋆ (1/·)` as arithmetic functions. -/
theorem kDivAF_mul_invAF : kDivAF * invAF = ssgDAF := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  by_cases hn : n = 0
  · subst hn
    simp
  have hterm : ∀ x ∈ n.divisorsAntidiagonal, kDivAF x.1 * invAF x.2 = kfun x.1 / n := by
    intro x hx
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [kDivAF_apply, invAF_apply, kDiv, ← hmul, Nat.cast_mul, div_mul_div_comm, mul_one]
  have hsum : ∑ x ∈ n.divisorsAntidiagonal, kfun x.1 = ∑ d ∈ n.divisors, kfun d :=
    Nat.sum_divisorsAntidiagonal (fun a _ => kfun a)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum, sum_divisors_kfun, ssgDAF_apply]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)

/-- **The finite identity** `∑_{0<d≤N} g(d) = ∑_{0<e≤N} (k(e)/e) ∑_{0<m≤N/e} 1/m`. -/
theorem sum_ssgD_Ioc (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ssgD d = ∑ e ∈ Ioc 0 N, kDiv e * ∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum kDivAF invAF N
  rw [kDivAF_mul_invAF] at h
  simpa only [ssgDAF_apply, kDivAF_apply, invAF_apply] using h

/-! ## 6. `∑ k(e)/e = 1/(2 C₂)` -/

theorem kDiv_one : kDiv 1 = 1 := by simp [kDiv, kfun_one]

theorem kDiv_mul {m n : ℕ} (h : Nat.Coprime m n) : kDiv (m * n) = kDiv m * kDiv n := by
  unfold kDiv
  rw [isMultiplicative_kfun.2 h, Nat.cast_mul, mul_div_mul_comm]

theorem kDiv_loc (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 3 ≤ j) : kDiv (p ^ j) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  unfold kDiv
  rw [kfun_prime_pow_high hp i, zero_div]

theorem kDiv_two : kDiv 2 = -1 / 2 := by
  unfold kDiv
  rw [kfun_prime Nat.prime_two, ssgD_two]
  norm_num

theorem kDiv_two_sq : kDiv (2 ^ 2) = 0 := by
  unfold kDiv
  rw [kfun_prime_sq Nat.prime_two, ssgD_two]
  simp

theorem kDiv_prime_eq {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : kDiv p = 2 * (ssg p / p) := by
  unfold kDiv
  rw [kfun_prime hp, ssgD_prime hp h2]
  unfold ssg
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2 : (p : ℝ) - 2 ≠ 0 := (sub_two_pos h2).ne'
  field_simp
  ring

theorem kDiv_prime_sq_eq {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    kDiv (p ^ 2) = -(ssg p / p) := by
  unfold kDiv
  rw [kfun_prime_sq hp, ssgD_prime hp h2, Nat.cast_pow]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

theorem kDiv_local_bound {p : ℕ} (hp : p.Prime) :
    |kDiv p| + |kDiv (p ^ 2)| ≤ 9 * (1 / (p : ℝ) ^ 2) := by
  rcases hp.two_le.eq_or_lt with h2 | h2
  · subst h2
    rw [kDiv_two, kDiv_two_sq, abs_zero, add_zero,
      abs_of_neg (by norm_num : (-1 : ℝ) / 2 < 0)]
    norm_num
  · rw [kDiv_prime_eq hp h2, kDiv_prime_sq_eq hp h2]
    have hs : 0 ≤ ssg p / p := div_nonneg (ssg_pos h2).le (Nat.cast_nonneg p)
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (ssg p / p)), abs_neg, abs_of_nonneg hs]
    have := ssg_div_le h2
    linarith

/-- `∑ |k(e)|/e < ∞`. -/
theorem summable_kDiv : Summable (fun n => ‖kDiv n‖) :=
  summable_norm_of_local kDiv_zero kDiv_one (fun h => kDiv_mul h) kDiv_loc (by norm_num)
    (fun p hp => kDiv_local_bound hp)

theorem kDiv_prime_add {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    1 + kDiv p + kDiv (p ^ 2) = 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [kDiv_prime_eq hp h2, kDiv_prime_sq_eq hp h2]
  unfold ssg
  rw [div_div]
  ring

/-- `∑_e k(e)/e = (1/2) ∏_{p>2} (1 + 1/(p(p - 2)))`: the local factor is `1/2` at `p = 2` and
`1 + 2/(p(p - 2)) - 1/(p(p - 2))` at odd `p`. -/
theorem tsum_kDiv : ∑' n, kDiv n = twinDual / 2 := by
  have hB : Multipliable ({p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
      (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) :=
    (multipliable_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime ∧ 2 < p})
      (f := fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))).mp twinDual_multipliable
  have hC1 : ∀ b ∉ ({2} : Finset ℕ), (if b = 2 then (1 / 2 : ℝ) else 1) = 1 := by
    intro b hb
    rw [Finset.mem_singleton] at hb
    rw [if_neg hb]
  have hC : Multipliable (fun n : ℕ => if n = 2 then (1 / 2 : ℝ) else 1) :=
    multipliable_of_ne_finset_one hC1
  have hCval : ∏' n : ℕ, (if n = 2 then (1 / 2 : ℝ) else 1) = 1 / 2 := by
    rw [tprod_eq_prod hC1, Finset.prod_singleton]
    simp
  have hpt : ∀ n : ℕ, {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + kDiv p + kDiv (p ^ 2)) n
      = (if n = 2 then (1 / 2 : ℝ) else 1) *
        {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
          (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n := by
    intro n
    by_cases hn : n.Prime
    · have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + kDiv p + kDiv (p ^ 2)) n
          = 1 + kDiv n + kDiv (n ^ 2) :=
        Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn) _
      rw [e1]
      rcases hn.two_le.eq_or_lt with h2 | h2
      · subst h2
        have eB : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
            (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) 2 = 1 :=
          Set.mulIndicator_of_notMem (show (2 : ℕ) ∉ {p : ℕ | p.Prime ∧ 2 < p} from
            fun h : Nat.Prime 2 ∧ 2 < 2 => lt_irrefl 2 h.2) _
        rw [eB, kDiv_two, kDiv_two_sq]
        norm_num
      · have hne : n ≠ 2 := by omega
        have eB : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
            (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n
              = 1 + 1 / ((n : ℝ) * ((n : ℝ) - 2)) :=
          Set.mulIndicator_of_mem (show n ∈ {p : ℕ | p.Prime ∧ 2 < p} from
            (⟨hn, h2⟩ : n.Prime ∧ 2 < n)) _
        rw [eB, if_neg hne, one_mul, kDiv_prime_add hn h2]
    · have hne : n ≠ 2 := fun h => hn (h ▸ Nat.prime_two)
      have e1 : {p : ℕ | p.Prime}.mulIndicator (fun p => 1 + kDiv p + kDiv (p ^ 2)) n = 1 :=
        Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn) _
      have eB : {p : ℕ | p.Prime ∧ 2 < p}.mulIndicator
          (fun p : ℕ => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) n = 1 :=
        Set.mulIndicator_of_notMem (show n ∉ {p : ℕ | p.Prime ∧ 2 < p} from
          fun h : n.Prime ∧ 2 < n => hn h.1) _
      rw [e1, eB, if_neg hne, one_mul]
  rw [tsum_eq_tprod_local kDiv_zero kDiv_one (fun h => kDiv_mul h) kDiv_loc summable_kDiv,
    tprod_congr hpt, hC.tprod_mul hB, hCval, ← twinDual_eq_tprod_indicator]
  ring

/-- `∑_e k(e)/e = 1/(2 C₂)`. -/
theorem tsum_kDiv_eq_inv : ∑' n, kDiv n = 1 / (2 * twinConst) := by
  rw [tsum_kDiv, twinConst_eq_inv, mul_one_div, one_div_div]

/-! ## 7. The weak Mertens-type estimate -/

theorem sum_Ioc_eq_sum_range {f : ℕ → ℝ} (h0 : f 0 = 0) (N : ℕ) :
    ∑ i ∈ Ioc 0 N, f i = ∑ i ∈ range (N + 1), f i := by
  have hs : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hs, Finset.sum_insert (by simp), h0, zero_add]

theorem sumInv_eq_harmonic (M : ℕ) : ∑ m ∈ Ioc 0 M, (1 / (m : ℝ)) = (harmonic M : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  have hI : Finset.Icc 1 M = Finset.Ioc 0 M := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  simp only [one_div]

/-- `|∑_{m≤N/e} 1/m - log N| ≤ 1 + log e` for `1 ≤ e ≤ N`. -/
theorem sumInv_div_sub_log {N e : ℕ} (he : 0 < e) (heN : e ≤ N) :
    |∑ m ∈ Ioc 0 (N / e), (1 / (m : ℝ)) - Real.log N| ≤ 1 + Real.log e := by
  rw [sumInv_eq_harmonic]
  obtain ⟨M, hM⟩ : ∃ M, M = N / e := ⟨_, rfl⟩
  rw [← hM]
  have hM1 : 0 < M := by rw [hM]; exact Nat.div_pos heN he
  have hdm : e * M + N % e = N := by rw [hM]; exact Nat.div_add_mod N e
  have hmod : N % e < e := Nat.mod_lt N he
  have hdmR : (e : ℝ) * M + ((N % e : ℕ) : ℝ) = N := by exact_mod_cast hdm
  have hmodR : ((N % e : ℕ) : ℝ) < e := by exact_mod_cast hmod
  have hmod0 : (0 : ℝ) ≤ ((N % e : ℕ) : ℝ) := Nat.cast_nonneg _
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le he heN
  have hle : (M : ℝ) * e ≤ N := by linarith
  have hlt : (N : ℝ) < ((M : ℝ) + 1) * e := by linarith
  have hloge : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have h1 : Real.log M + Real.log e ≤ Real.log N := by
    rw [← Real.log_mul hMpos.ne' hepos.ne']
    exact Real.log_le_log (mul_pos hMpos hepos) hle
  have hM1ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2 : Real.log N ≤ Real.log ((M : ℝ) + 1) + Real.log e := by
    rw [← Real.log_mul hM1ne hepos.ne']
    exact Real.log_le_log hNpos hlt.le
  have hup := harmonic_le_one_add_log M
  have hlo : Real.log ((M : ℝ) + 1) ≤ (harmonic M : ℝ) := by
    have := log_add_one_le_harmonic M
    push_cast at this
    exact this
  rw [abs_le]
  constructor <;> linarith

/-- STATEMENT of the weak Mertens-type estimate: `∑_{d≤N} g(d) = log N/(2 C₂) + o(log N)`.
Proved below (`oddSqfreeMertensWeak_holds`). -/
def OddSqfreeMertensWeakStatement : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ Icc 1 N, ssgD d - Real.log N / (2 * twinConst)| ≤ ε * Real.log N + C

/-- The `O(1)` form implies the weak form. -/
theorem oddSqfreeMertensWeak_of_strong (h : OddSqfreeMertensStatement) :
    OddSqfreeMertensWeakStatement := by
  intro ε hε
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun N hN => ?_⟩
  have h1 := hC N hN
  have h2 : 0 ≤ ε * Real.log N := mul_nonneg hε.le (Real.log_natCast_nonneg N)
  linarith

/-- **The weak Mertens-type estimate holds.** Proof: by the finite identity,
`∑_{d≤N} g(d) - A log N = ∑_{e≤N} (k(e)/e)(∑_{m≤N/e} 1/m - log N) - (∑_{e>N} k(e)/e) log N` with
`A = ∑ k(e)/e = 1/(2 C₂)`; the bracket is at most `1 + log e` in absolute value; split the `e`-sum
at a point `E` beyond which `∑_{e>E} |k(e)|/e ≤ ε/2`. -/
theorem oddSqfreeMertensWeak_holds : OddSqfreeMertensWeakStatement := by
  intro ε hε
  have hSa : Summable (fun n => |kDiv n|) := by
    simpa only [Real.norm_eq_abs] using summable_kDiv
  have hSk : Summable kDiv := summable_kDiv.of_norm
  have hA : ∑' n, kDiv n = 1 / (2 * twinConst) := tsum_kDiv_eq_inv
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' n, |kDiv n| := ⟨_, rfl⟩
  have hP : ∀ n, ∑ i ∈ range n, |kDiv i| ≤ S := fun n => by
    rw [hSdef]
    exact hSa.sum_le_tsum (range n) (fun i _ => abs_nonneg _)
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact tsum_nonneg (fun n => abs_nonneg _)
  have hev : ∀ᶠ n in atTop, S - ε / 2 < ∑ i ∈ range n, |kDiv i| := by
    rw [hSdef]
    exact hSa.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hev
  have hlogE : 0 ≤ Real.log E := Real.log_natCast_nonneg E
  refine ⟨S + 2 * S * Real.log E, fun N hN => ?_⟩
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  -- the tail `∑_{e>N} k(e)/e`
  have hsplit : ∑ i ∈ Ioc 0 N, kDiv i + ∑' i, kDiv (i + (N + 1)) = ∑' n, kDiv n := by
    rw [sum_Ioc_eq_sum_range kDiv_zero N]
    exact hSk.sum_add_tsum_nat_add (N + 1)
  have hsplitA : ∑ i ∈ range (N + 1), |kDiv i| + ∑' i, |kDiv (i + (N + 1))| = S := by
    rw [hSdef]
    exact hSa.sum_add_tsum_nat_add (N + 1)
  have hRabs : |∑' i, kDiv (i + (N + 1))| ≤ ∑' i, |kDiv (i + (N + 1))| := by
    have hsum' : Summable (fun i => ‖kDiv (i + (N + 1))‖) :=
      (summable_nat_add_iff (f := fun n => ‖kDiv n‖) (N + 1)).mpr summable_kDiv
    have h1 := norm_tsum_le_tsum_norm hsum'
    simpa only [Real.norm_eq_abs] using h1
  -- the main sum
  have hterm : ∀ e ∈ Ioc 0 N,
      |kDiv e * (∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N)|
        ≤ |kDiv e| + |kDiv e| * Real.log E
          + (if E < e then |kDiv e| else 0) * Real.log N := by
    intro e he
    rw [Finset.mem_Ioc] at he
    have hb := sumInv_div_sub_log he.1 he.2
    have hk0 : 0 ≤ |kDiv e| := abs_nonneg _
    have he1 : (0 : ℝ) < e := by exact_mod_cast he.1
    have hlog : |kDiv e| * Real.log e
        ≤ |kDiv e| * Real.log E + (if E < e then |kDiv e| else 0) * Real.log N := by
      by_cases hEe : E < e
      · rw [if_pos hEe]
        have h1 : Real.log e ≤ Real.log N := Real.log_le_log he1 (by exact_mod_cast he.2)
        have h2 := mul_le_mul_of_nonneg_left h1 hk0
        have h3 := mul_nonneg hk0 hlogE
        linarith
      · rw [if_neg hEe, zero_mul, add_zero]
        have h1 : Real.log e ≤ Real.log E :=
          Real.log_le_log he1 (by exact_mod_cast (not_lt.mp hEe))
        exact mul_le_mul_of_nonneg_left h1 hk0
    rw [abs_mul]
    calc |kDiv e| * |∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N|
        ≤ |kDiv e| * (1 + Real.log e) := mul_le_mul_of_nonneg_left hb hk0
      _ = |kDiv e| + |kDiv e| * Real.log e := by ring
      _ ≤ _ := by linarith
  have hsumk : ∑ e ∈ Ioc 0 N, |kDiv e| ≤ S :=
    calc ∑ e ∈ Ioc 0 N, |kDiv e| = ∑ e ∈ range (N + 1), |kDiv e| :=
          sum_Ioc_eq_sum_range (f := fun e => |kDiv e|) (by simp [kDiv_zero]) N
      _ ≤ S := hP (N + 1)
  have hfilt' : ∑ e ∈ (Ioc 0 N).filter (fun e => E < e), |kDiv e| ≤ ε / 2 := by
    have hdisj : Disjoint ((Ioc 0 N).filter (fun e => E < e)) (range (E + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_range] at hb
      have := ha.2
      omega
    have hU := hSa.sum_le_tsum (((Ioc 0 N).filter (fun e => E < e)) ∪ range (E + 1))
      (fun i _ => abs_nonneg _)
    rw [Finset.sum_union hdisj, ← hSdef] at hU
    have := hE (E + 1) (by omega)
    linarith
  have hfilt : ∑ e ∈ Ioc 0 N, (if E < e then |kDiv e| else 0) ≤ ε / 2 := by
    rw [← Finset.sum_filter]
    exact hfilt'
  have hD : |∑ e ∈ Ioc 0 N, kDiv e * (∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N)|
      ≤ S + S * Real.log E + ε / 2 * Real.log N := by
    have h1 : |∑ e ∈ Ioc 0 N, kDiv e * (∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N)|
        ≤ ∑ e ∈ Ioc 0 N, |kDiv e * (∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 := Finset.sum_le_sum hterm
    have h3 : ∑ e ∈ Ioc 0 N, (|kDiv e| + |kDiv e| * Real.log E
          + (if E < e then |kDiv e| else 0) * Real.log N)
        = ∑ e ∈ Ioc 0 N, |kDiv e| + (∑ e ∈ Ioc 0 N, |kDiv e|) * Real.log E
          + (∑ e ∈ Ioc 0 N, (if E < e then |kDiv e| else 0)) * Real.log N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    have a1 : (∑ e ∈ Ioc 0 N, |kDiv e|) * Real.log E ≤ S * Real.log E :=
      mul_le_mul_of_nonneg_right hsumk hlogE
    have a2 : (∑ e ∈ Ioc 0 N, (if E < e then |kDiv e| else 0)) * Real.log N
        ≤ ε / 2 * Real.log N := mul_le_mul_of_nonneg_right hfilt hlogN
    linarith
  have hRtail : |∑' i, kDiv (i + (N + 1))| * Real.log N
      ≤ ε / 2 * Real.log N + S * Real.log E := by
    have hRle : |∑' i, kDiv (i + (N + 1))| ≤ S - ∑ i ∈ range (N + 1), |kDiv i| := by
      linarith
    have hSE := mul_nonneg hS0 hlogE
    by_cases hNE : E ≤ N + 1
    · have h1 := hE (N + 1) hNE
      have hb : |∑' i, kDiv (i + (N + 1))| ≤ ε / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right hb hlogN
      linarith
    · have hP0 : 0 ≤ ∑ i ∈ range (N + 1), |kDiv i| :=
        Finset.sum_nonneg (fun i _ => abs_nonneg _)
      have hb : |∑' i, kDiv (i + (N + 1))| ≤ S := by linarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hNE' : Real.log N ≤ Real.log E :=
        Real.log_le_log hNpos (by exact_mod_cast (show N ≤ E by omega))
      have h1 := mul_le_mul hb hNE' hlogN hS0
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ ε / 2) hlogN
      linarith
  have hAlog : Real.log N / (2 * twinConst) = (∑' n, kDiv n) * Real.log N := by
    rw [hA]
    ring
  have hdecomp : ∑ d ∈ Icc 1 N, ssgD d - Real.log N / (2 * twinConst)
      = ∑ e ∈ Ioc 0 N, kDiv e * (∑ m ∈ Ioc 0 (N / e), 1 / (m : ℝ) - Real.log N)
        - (∑' i, kDiv (i + (N + 1))) * Real.log N := by
    rw [hIcc, sum_ssgD_Ioc, hAlog, ← hsplit]
    simp only [mul_sub, add_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  rw [hdecomp]
  have hD' := abs_le.mp hD
  have hR1 : (∑' i, kDiv (i + (N + 1))) * Real.log N
      ≤ |∑' i, kDiv (i + (N + 1))| * Real.log N :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hlogN
  have hR2 : -|∑' i, kDiv (i + (N + 1))| * Real.log N
      ≤ (∑' i, kDiv (i + (N + 1))) * Real.log N :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) hlogN
  rw [abs_le]
  constructor <;> linarith [hD'.1, hD'.2]

end MPCClean

#print axioms MPCClean.ssgD_zero
#print axioms MPCClean.ssgD_one
#print axioms MPCClean.ssgD_two
#print axioms MPCClean.ssgD_prime
#print axioms MPCClean.ssgD_prime_pow
#print axioms MPCClean.ssgD_mul
#print axioms MPCClean.tsum_prime_pow_local
#print axioms MPCClean.summable_norm_of_local
#print axioms MPCClean.tsum_eq_tprod_local
#print axioms MPCClean.ssgDiv_prime
#print axioms MPCClean.ssgDiv_mul
#print axioms MPCClean.ssgDiv_local_bound
#print axioms MPCClean.summable_ssgDiv
#print axioms MPCClean.twinDual_eq_tprod_indicator
#print axioms MPCClean.tsum_ssgDiv
#print axioms MPCClean.twinConst_mul_tsum_ssgDiv
#print axioms MPCClean.isMultiplicative_ssgF
#print axioms MPCClean.zeta_mul_kfun
#print axioms MPCClean.sum_divisors_kfun
#print axioms MPCClean.isMultiplicative_kfun
#print axioms MPCClean.kfun_prime_pow_succ
#print axioms MPCClean.kfun_prime
#print axioms MPCClean.kfun_prime_sq
#print axioms MPCClean.kfun_prime_pow_high
#print axioms MPCClean.kDivAF_mul_invAF
#print axioms MPCClean.sum_ssgD_Ioc
#print axioms MPCClean.kDiv_prime_eq
#print axioms MPCClean.kDiv_prime_sq_eq
#print axioms MPCClean.kDiv_local_bound
#print axioms MPCClean.summable_kDiv
#print axioms MPCClean.tsum_kDiv
#print axioms MPCClean.tsum_kDiv_eq_inv
#print axioms MPCClean.sum_Ioc_eq_sum_range
#print axioms MPCClean.sumInv_eq_harmonic
#print axioms MPCClean.sumInv_div_sub_log
#print axioms MPCClean.oddSqfreeMertensWeak_holds
#print axioms MPCClean.ssgDiv_zero
#print axioms MPCClean.ssgDiv_one
#print axioms MPCClean.ssgDiv_two
#print axioms MPCClean.ssgDiv_prime_pow
#print axioms MPCClean.ssgDiv_loc
#print axioms MPCClean.kfun_one
#print axioms MPCClean.kDiv_zero
#print axioms MPCClean.kDiv_one
#print axioms MPCClean.kDiv_mul
#print axioms MPCClean.kDiv_loc
#print axioms MPCClean.kDiv_two
#print axioms MPCClean.kDiv_two_sq
#print axioms MPCClean.kDiv_prime_add
#print axioms MPCClean.oddSqfreeMertensWeak_of_strong
