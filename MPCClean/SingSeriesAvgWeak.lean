import MPCClean.OddSqfree

/-!
# The weak singular-series average is a theorem (run 16, angle 13 step 6)

`SingSeriesAvgWeakStatement` (`SingSeriesAvg.lean`) asks for
`|2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) + H log H| ≤ ε H log H + C(ε) H` for every `ε > 0` and all
`H ≥ 1`. This file proves it (`singSeriesAvgWeak_holds`), so the conditional backbone needs one
named input besides the open hypothesis `AvgPairHyp η`: `GoldstonMontgomeryStatement`
(`fNearOne_of_avgPair_one`).

Write `g = ssgD` (`g(d) = ∏_{p∣d} 1/(p - 2)` on odd squarefree `d`, else `0`), `C₂ = twinConst`,
`D = ⌊(H - 1)/2⌋`, and `W(H, d) = H K - d K(K + 1)` with `K = ⌊(H - 1)/(2d)⌋` (`fejW`). The steps:

1. **Reindexing** (`sum_weighted_singSeries_eq_Icc`): run 14's exact Fejér step, a sum over sets
   `t` of odd primes below `H`, becomes `∑_{1≤h<H} (H - h) 𝔖(h) = 2 C₂ ∑_{1≤d≤D} g(d) W(H, d)`,
   through `t ↦ ∏_{p∈t} p` (injective by `Nat.primeFactors_prod`, onto the odd squarefree
   `d ≤ D` by `Nat.prod_primeFactors_of_squarefree`); terms with `d > D` vanish (`fejW_eq_zero`).
2. **The fractional-part range** (`fejW_sub_bounds`): for `H, d ≥ 1`,
   `0 ≤ W(H, d) - (H²/(4d) - H/2) ≤ d/4`. With `H - 1 = 2dK + r`, `0 ≤ r < 2d`, the difference is
   exactly `(r + 1)(2d - r - 1)/(4d)`.
3. **The `O(D)` bound** (`sum_mul_ssgD_le`): `∑_{d≤N} d g(d) ≤ S N` with `S = ∑_e |k(e)|/e`, from
   `d g(d) = ∑_{e∣d} k(e)` (run 15) and `∑_{d≤N} (k ⋆ 1)(d) = ∑_{e≤N} k(e) ⌊N/e⌋`.
4. **The tail** (`tail_ssgDiv_le`): `∑_{d>D} g(d)/d ≤ 2S/D` for `D ≥ 1`, by Abel summation done as
   an induction (`tail_partial_aux`): `A(n) - F(n)/n² + 2S/n` does not increase in `n ≥ D`, where
   `A(n) = ∑_{D<d≤n} g(d)/d` and `F(n) = ∑_{d≤n} d g(d) ≤ S n`.
5. **Assembly** (`weak_avg_combine`, `singSeriesAvgWeak_holds`): with `P = ∑_{d≤D} g(d)/d`,
   `C₂ P = 1 - C₂ ∑_{d>D} g(d)/d` (run 15's Euler-product identity), the weak Mertens-type estimate
   for `G = ∑_{d≤D} g(d)` (run 15), and `H ≤ 4D` for `H ≥ 3`, the quantity equals
   `-C₂H²T - H(2C₂G - log D) + 4C₂R + H + H(log H - log D)` exactly, and each piece is bounded.

All of this is classical: the `O(H)` form (stronger than what is proved here) is due to Montgomery
(1971, unpublished; see Montgomery–Soundararajan, arXiv math/0003234) and Goldston (1990). Nothing
here is new mathematics, and nothing here bears on the open hypothesis `AvgPairHyp η`.
-/

open Finset Filter
open scoped Topology

namespace MPCClean

/-! ## 0. Small facts -/

theorem icc_one_eq_ioc_zero (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- `g(d) ≥ 0`. -/
theorem ssgD_nonneg (d : ℕ) : 0 ≤ ssgD d := by
  unfold ssgD
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.two_le.eq_or_lt with h2 | h2
    · exfalso
      apply h.2
      rw [h2]
      exact hpd
    · exact (ssg_pos h2).le
  · exact le_rfl

theorem ssgDiv_nonneg (d : ℕ) : 0 ≤ ssgDiv d := div_nonneg (ssgD_nonneg d) (Nat.cast_nonneg d)

/-- `2 ∑_{1≤h<H} (H - h) = H (H - 1)`. -/
theorem two_mul_sum_Ico_sub (H : ℕ) (hH : 1 ≤ H) :
    2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) = (H : ℝ) * ((H : ℝ) - 1) := by
  have hcongr : ∑ h ∈ Ico 1 H, ((H : ℝ) - h)
      = ∑ h ∈ Ico 1 H, (if 1 ∣ h then (H : ℝ) - h else 0) :=
    Finset.sum_congr rfl (fun h _ => (if_pos (one_dvd h)).symm)
  rw [hcongr, sum_Ico_dvd H 1 one_pos, Nat.div_one, Nat.cast_sub hH]
  first
    | (push_cast; ring)
    | ring

/-! ## 1. Reindexing the Fejér step over odd squarefree `d` -/

/-- `W(H, d) = H K - d K(K + 1)` with `K = ⌊(H - 1)/(2d)⌋`: the sum of `H - h` over the multiples
`h` of `2d` in `[1, H)`. -/
noncomputable def fejW (H d : ℕ) : ℝ :=
  (H : ℝ) * (((H - 1) / (2 * d) : ℕ) : ℝ)
    - (d : ℝ) * ((((H - 1) / (2 * d) : ℕ) : ℝ) * ((((H - 1) / (2 * d) : ℕ) : ℝ) + 1))

/-- `W(H, d) = 0` once `2d > H - 1`. -/
theorem fejW_eq_zero {H d : ℕ} (hd : (H - 1) / 2 < d) : fejW H d = 0 := by
  have hK : (H - 1) / (2 * d) = 0 := Nat.div_eq_of_lt (by omega)
  unfold fejW
  rw [hK]
  simp

/-- `g(∏_{p∈t} p) = ∏_{p∈t} 1/(p - 2)` for a set `t` of odd primes. -/
theorem ssgD_primeProd (t : Finset ℕ) :
    (∀ p ∈ t, p.Prime ∧ 2 < p) → ssgD (primeProd t) = ∏ p ∈ t, ssg p := by
  refine Finset.induction_on t ?_ ?_
  · intro _
    simp [primeProd, ssgD_one]
  · intro a s ha ih ht
    have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have haP : a.Prime ∧ 2 < a := ht a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (primeProd s) := by
      unfold primeProd
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes haP.1 (hs p hp).1).mpr
        (fun hap => ha (by rw [hap]; exact hp))
    have e : primeProd (insert a s) = a * primeProd s := by
      unfold primeProd
      exact Finset.prod_insert ha
    rw [e, ssgD_mul hcop, ssgD_prime haP.1 haP.2, ih hs, Finset.prod_insert ha]

/-- **Reindexing.** `∑_{1≤h<H} (H - h) 𝔖(h) = 2 C₂ ∑_{1≤d≤(H-1)/2} g(d) W(H, d)`. -/
theorem sum_weighted_singSeries_eq_Icc (H : ℕ) :
    ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * singSeries h
      = 2 * twinConst * ∑ d ∈ Icc 1 ((H - 1) / 2), ssgD d * fejW H d := by
  rw [sum_weighted_singSeries_eq H]
  congr 1
  have hQ : ∀ t ∈ (oddPrimesBelow H).powerset, ∀ p ∈ t, p.Prime ∧ 2 < p := by
    intro t ht p hp
    rw [Finset.mem_powerset] at ht
    have hp' := ht hp
    unfold oddPrimesBelow at hp'
    rw [Finset.mem_filter] at hp'
    exact hp'.2
  have step1 : ∀ t ∈ (oddPrimesBelow H).powerset, (∏ p ∈ t, ssg p) *
        ((H : ℝ) * (fejerK H t : ℝ)
          - (primeProd t : ℝ) * ((fejerK H t : ℝ) * ((fejerK H t : ℝ) + 1)))
      = ssgD (primeProd t) * fejW H (primeProd t) := by
    intro t ht
    rw [ssgD_primeProd t (hQ t ht)]
    rfl
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn primeProd ((oddPrimesBelow H).powerset : Set (Finset ℕ)) := by
    intro x hx y hy hxy
    have hx' := hQ x (Finset.mem_coe.mp hx)
    have hy' := hQ y (Finset.mem_coe.mp hy)
    have ex : (primeProd x).primeFactors = x := Nat.primeFactors_prod (fun p hp => (hx' p hp).1)
    have ey : (primeProd y).primeFactors = y := Nat.primeFactors_prod (fun p hp => (hy' p hp).1)
    calc x = (primeProd x).primeFactors := ex.symm
      _ = (primeProd y).primeFactors := by rw [hxy]
      _ = y := ey
  have himg : ∑ d ∈ (oddPrimesBelow H).powerset.image primeProd, ssgD d * fejW H d
      = ∑ t ∈ (oddPrimesBelow H).powerset, ssgD (primeProd t) * fejW H (primeProd t) :=
    Finset.sum_image hinj
  rw [← himg]
  have hsub1 : ∀ d ∈ (oddPrimesBelow H).powerset.image primeProd,
      d ∉ (oddPrimesBelow H).powerset.image primeProd ∩ Icc 1 ((H - 1) / 2) →
        ssgD d * fejW H d = 0 := by
    intro d hd hnot
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    have hpos : 0 < primeProd t := primeProd_pos (hQ t ht)
    have hgt : (H - 1) / 2 < primeProd t := by
      by_contra hle
      apply hnot
      rw [Finset.mem_inter, Finset.mem_Icc]
      exact ⟨hd, by omega, by omega⟩
    rw [fejW_eq_zero hgt, mul_zero]
  have hsub2 : ∀ d ∈ Icc 1 ((H - 1) / 2),
      d ∉ (oddPrimesBelow H).powerset.image primeProd ∩ Icc 1 ((H - 1) / 2) →
        ssgD d * fejW H d = 0 := by
    intro d hd hnot
    have hnotimg : d ∉ (oddPrimesBelow H).powerset.image primeProd :=
      fun h => hnot (Finset.mem_inter.mpr ⟨h, hd⟩)
    have hzero : ssgD d = 0 := by
      by_contra hne
      apply hnotimg
      have hc : Squarefree d ∧ ¬ 2 ∣ d := by
        by_contra hc
        apply hne
        unfold ssgD
        rw [if_neg hc]
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_image]
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hc.1⟩
      rw [Finset.mem_powerset]
      intro p hp
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
      have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
      unfold oddPrimesBelow
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hpp, ?_⟩
      rcases hpp.two_le.eq_or_lt with h2 | h2
      · exfalso
        apply hc.2
        rw [h2]
        exact hpd
      · exact h2
    rw [hzero, zero_mul]
  rw [← Finset.sum_subset (fun x hx => (Finset.mem_inter.mp hx).1) hsub1,
    Finset.sum_subset (fun x hx => (Finset.mem_inter.mp hx).2) hsub2]

/-! ## 2. The fractional-part range -/

/-- **The fractional-part range.** For `H, d ≥ 1`: `0 ≤ W(H, d) - (H²/(4d) - H/2) ≤ d/4`. -/
theorem fejW_sub_bounds {H d : ℕ} (hH : 1 ≤ H) (hd : 1 ≤ d) :
    0 ≤ fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2)
      ∧ fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2) ≤ (d : ℝ) / 4 := by
  obtain ⟨K, hK⟩ : ∃ K, K = (H - 1) / (2 * d) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (H - 1) % (2 * d) := ⟨_, rfl⟩
  have hdm : 2 * d * K + r = H - 1 := by
    rw [hK, hr]
    exact Nat.div_add_mod (H - 1) (2 * d)
  have hrlt : r < 2 * d := by
    rw [hr]
    exact Nat.mod_lt _ (by omega)
  have hHK : 2 * d * K + r + 1 = H := by
    rw [hdm]
    omega
  have hHR : (H : ℝ) = 2 * d * K + r + 1 := by exact_mod_cast hHK.symm
  have hrR : (r : ℝ) + 1 ≤ 2 * d := by exact_mod_cast (show r + 1 ≤ 2 * d by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hW : fejW H d = (H : ℝ) * K - (d : ℝ) * ((K : ℝ) * ((K : ℝ) + 1)) := by
    unfold fejW
    rw [← hK]
  have key : fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2)
      = ((r : ℝ) + 1) * (2 * d - ((r : ℝ) + 1)) / (4 * d) := by
    rw [hW, hHR]
    first
      | (field_simp; ring)
      | field_simp
  rw [key]
  have hnum0 : 0 ≤ ((r : ℝ) + 1) * (2 * d - ((r : ℝ) + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have hnum1 : ((r : ℝ) + 1) * (2 * d - ((r : ℝ) + 1)) ≤ (d : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((d : ℝ) - ((r : ℝ) + 1))]
  constructor
  · exact div_nonneg hnum0 (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- `∑_{d≤D} g(d) W(H, d) = (H²/4) ∑_{d≤D} g(d)/d - (H/2) ∑_{d≤D} g(d) + R`, with `R` the
weighted fractional-part remainder. An identity. -/
theorem sum_ssgD_fejW_decomp (H D : ℕ) :
    ∑ d ∈ Icc 1 D, ssgD d * fejW H d
      = (H : ℝ) ^ 2 / 4 * ∑ d ∈ Icc 1 D, ssgDiv d - (H : ℝ) / 2 * ∑ d ∈ Icc 1 D, ssgD d
        + ∑ d ∈ Icc 1 D, ssgD d * (fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold ssgDiv
  ring

/-! ## 3. The `O(D)` bound for `∑ d g(d)` -/

theorem sum_Ioc_zeta (M : ℕ) :
    ∑ m ∈ Ioc 0 M, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m = M := by
  have h : ∀ m ∈ Ioc 0 M, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m = 1 := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm0 : m ≠ 0 := by omega
    first
      | (simp [ArithmeticFunction.zeta_apply, hm0]; done)
      | rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hm0, Nat.cast_one]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.sub_zero]

/-- **The `O(D)` bound**: `∑_{0<d≤N} d g(d) ≤ (∑_e |k(e)|/e) N`. -/
theorem sum_mul_ssgD_le (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (d : ℝ) * ssgD d ≤ (∑' n, |kDiv n|) * N := by
  have hconv : kfun * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ssgF := by
    rw [mul_comm]
    exact zeta_mul_kfun
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum kfun
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) N
  rw [hconv] at h
  have hL : ∑ d ∈ Ioc 0 N, (d : ℝ) * ssgD d = ∑ n ∈ Ioc 0 N, ssgF n :=
    Finset.sum_congr rfl (fun n _ => (ssgF_apply n).symm)
  have hz : ∀ e ∈ Ioc 0 N,
      kfun e * ∑ m ∈ Ioc 0 (N / e), (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m
        = kfun e * ((N / e : ℕ) : ℝ) := fun e _ => by rw [sum_Ioc_zeta]
  rw [hL, h, Finset.sum_congr rfl hz]
  have hSa : Summable (fun n => |kDiv n|) := by
    simpa only [Real.norm_eq_abs] using summable_kDiv
  have hb : ∀ e ∈ Ioc 0 N, kfun e * ((N / e : ℕ) : ℝ) ≤ |kDiv e| * N := by
    intro e he
    rw [Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he.1
    have hfl : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e := Nat.cast_div_le
    have hfl0 : (0 : ℝ) ≤ ((N / e : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : |kDiv e| = |kfun e| / e := by
      unfold kDiv
      rw [abs_div, abs_of_pos he0]
    calc kfun e * ((N / e : ℕ) : ℝ) ≤ |kfun e| * ((N / e : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hfl0
      _ ≤ |kfun e| * ((N : ℝ) / e) := mul_le_mul_of_nonneg_left hfl (abs_nonneg _)
      _ = |kDiv e| * N := by rw [hk]; ring
  calc ∑ e ∈ Ioc 0 N, kfun e * ((N / e : ℕ) : ℝ)
      ≤ ∑ e ∈ Ioc 0 N, |kDiv e| * N := Finset.sum_le_sum hb
    _ = (∑ e ∈ Ioc 0 N, |kDiv e|) * N := by rw [Finset.sum_mul]
    _ ≤ (∑' n, |kDiv n|) * N :=
        mul_le_mul_of_nonneg_right (hSa.sum_le_tsum _ (fun i _ => abs_nonneg _))
          (Nat.cast_nonneg N)

theorem sum_range_mul_ssgD_le (n : ℕ) :
    ∑ d ∈ range (n + 1), (d : ℝ) * ssgD d ≤ (∑' e, |kDiv e|) * n := by
  rw [← sum_Ioc_eq_sum_range (f := fun d => (d : ℝ) * ssgD d) (by simp) n]
  exact sum_mul_ssgD_le n

/-! ## 4. The tail `∑_{d>D} g(d)/d ≤ 2S/D` -/

/-- One step of the Abel-summation induction, as real arithmetic. -/
theorem tail_abel_step {A F S a x B : ℝ} (hx : 1 ≤ x) (hS : 0 ≤ S) (hFle : F ≤ S * x)
    (ih : A - F / x ^ 2 + 2 * S / x ≤ B) :
    A + a / (x + 1) - (F + (x + 1) * a) / (x + 1) ^ 2 + 2 * S / (x + 1) ≤ B := by
  have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
  have hx1 : x + 1 ≠ 0 := (by linarith : (0 : ℝ) < x + 1).ne'
  have e : A + a / (x + 1) - (F + (x + 1) * a) / (x + 1) ^ 2 + 2 * S / (x + 1)
      = A - F / (x + 1) ^ 2 + 2 * S / (x + 1) := by
    first
      | (field_simp; ring)
      | field_simp
  have k : (2 * S / x - F / x ^ 2) - (2 * S / (x + 1) - F / (x + 1) ^ 2)
      = (2 * S * x * (x + 1) - F * (2 * x + 1)) / (x ^ 2 * (x + 1) ^ 2) := by
    first
      | (field_simp; ring)
      | field_simp
  have knum : 0 ≤ 2 * S * x * (x + 1) - F * (2 * x + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hFle) (by linarith : (0 : ℝ) ≤ 2 * x + 1),
      mul_nonneg hS (by linarith : (0 : ℝ) ≤ x)]
  have kpos : 0 ≤ (2 * S * x * (x + 1) - F * (2 * x + 1)) / (x ^ 2 * (x + 1) ^ 2) :=
    div_nonneg knum (by positivity)
  rw [e]
  linarith

/-- `F/x² ≤ 2S/x` when `F ≤ S x`, `S ≥ 0`, `x ≥ 1`. -/
theorem div_sq_le_two_div {F S x : ℝ} (hx : 1 ≤ x) (hS : 0 ≤ S) (hF : F ≤ S * x) :
    F / x ^ 2 ≤ 2 * S / x := by
  have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
  have e : 2 * S / x - F / x ^ 2 = (2 * S * x - F) / x ^ 2 := by
    first
      | (field_simp; ring)
      | field_simp
  have h0 : 0 ≤ (2 * S * x - F) / x ^ 2 :=
    div_nonneg (by nlinarith [mul_nonneg hS (by linarith : (0 : ℝ) ≤ x)]) (sq_nonneg x)
  linarith

/-- The Abel-summation invariant: for `D ≥ 1` and every `m`, with `x = D + m`,
`∑_{D<d≤D+m} g(d)/d - F(x)/x² + 2S/x ≤ 2S/D`, where `F(n) = ∑_{d≤n} d g(d)`. -/
theorem tail_partial_aux {D : ℕ} (hD : 1 ≤ D) (m : ℕ) :
    ∑ i ∈ range m, ssgDiv (D + 1 + i)
      - (∑ d ∈ range (D + m + 1), (d : ℝ) * ssgD d) / ((D : ℝ) + m) ^ 2
      + 2 * (∑' e, |kDiv e|) / ((D : ℝ) + m) ≤ 2 * (∑' e, |kDiv e|) / D := by
  have hS0 : 0 ≤ ∑' e, |kDiv e| := tsum_nonneg (fun e => abs_nonneg _)
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, zero_sub]
    have hF : 0 ≤ ∑ d ∈ range (D + 1), (d : ℝ) * ssgD d :=
      Finset.sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg d) (ssgD_nonneg d))
    have h1 : 0 ≤ (∑ d ∈ range (D + 1), (d : ℝ) * ssgD d) / (D : ℝ) ^ 2 :=
      div_nonneg hF (sq_nonneg _)
    linarith
  | succ m ih =>
    have hx1 : (1 : ℝ) ≤ (D : ℝ) + m := by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    have hFle : ∑ d ∈ range (D + m + 1), (d : ℝ) * ssgD d
        ≤ (∑' e, |kDiv e|) * ((D : ℝ) + m) := by
      have h := sum_range_mul_ssgD_le (D + m)
      push_cast at h
      exact h
    have eA : ∑ i ∈ range (m + 1), ssgDiv (D + 1 + i)
        = ∑ i ∈ range m, ssgDiv (D + 1 + i) + ssgD (D + m + 1) / (((D : ℝ) + m) + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      unfold ssgDiv
      rw [show D + 1 + m = D + m + 1 by omega]
      first
        | (push_cast; ring)
        | push_cast
    have eF : ∑ d ∈ range (D + (m + 1) + 1), (d : ℝ) * ssgD d
        = ∑ d ∈ range (D + m + 1), (d : ℝ) * ssgD d
          + (((D : ℝ) + m) + 1) * ssgD (D + m + 1) := by
      rw [show D + (m + 1) + 1 = D + m + 1 + 1 by omega, Finset.sum_range_succ]
      first
        | (push_cast; ring)
        | push_cast
    have ex : ((D : ℝ) + ((m + 1 : ℕ) : ℝ)) = ((D : ℝ) + m) + 1 := by
      push_cast
      ring
    rw [eA, eF, ex]
    exact tail_abel_step hx1 hS0 hFle ih

/-- **The tail bound**: `∑_{d>D} g(d)/d ≤ 2S/D` for `D ≥ 1`, with `S = ∑_e |k(e)|/e`. -/
theorem tail_ssgDiv_le {D : ℕ} (hD : 1 ≤ D) :
    ∑' i, ssgDiv (i + (D + 1)) ≤ 2 * (∑' e, |kDiv e|) / D := by
  have hs : Summable ssgDiv := summable_ssgDiv.of_norm
  have hs' : Summable (fun i => ssgDiv (i + (D + 1))) := (summable_nat_add_iff (D + 1)).mpr hs
  have hS0 : 0 ≤ ∑' e, |kDiv e| := tsum_nonneg (fun e => abs_nonneg _)
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  apply le_of_tendsto' hs'.hasSum.tendsto_sum_nat
  intro m
  show ∑ i ∈ range m, ssgDiv (i + (D + 1)) ≤ 2 * (∑' e, |kDiv e|) / D
  have h := tail_partial_aux hD m
  have e : ∑ i ∈ range m, ssgDiv (i + (D + 1)) = ∑ i ∈ range m, ssgDiv (D + 1 + i) :=
    Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm])
  have hx : (1 : ℝ) ≤ (D : ℝ) + m := by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hFle : ∑ d ∈ range (D + m + 1), (d : ℝ) * ssgD d
      ≤ (∑' e, |kDiv e|) * ((D : ℝ) + m) := by
    have h' := sum_range_mul_ssgD_le (D + m)
    push_cast at h'
    exact h'
  have hq := div_sq_le_two_div hx hS0 hFle
  rw [e]
  linarith

/-- `C₂ ∑_{d≤D} g(d)/d = 1 - C₂ ∑_{d>D} g(d)/d`, from `C₂ ∑_d g(d)/d = 1` (run 15). -/
theorem twinConst_mul_partial (D : ℕ) :
    twinConst * ∑ d ∈ Icc 1 D, ssgDiv d = 1 - twinConst * ∑' i, ssgDiv (i + (D + 1)) := by
  have hs : Summable ssgDiv := summable_ssgDiv.of_norm
  have hsplit : ∑ i ∈ range (D + 1), ssgDiv i + ∑' i, ssgDiv (i + (D + 1)) = ∑' i, ssgDiv i :=
    hs.sum_add_tsum_nat_add (D + 1)
  have hIcc : ∑ d ∈ Icc 1 D, ssgDiv d = ∑ d ∈ range (D + 1), ssgDiv d := by
    rw [icc_one_eq_ioc_zero, sum_Ioc_eq_sum_range ssgDiv_zero D]
  have h1 := twinConst_mul_tsum_ssgDiv
  rw [← hsplit, mul_add] at h1
  rw [hIcc]
  linarith

/-! ## 5. Assembly -/

/-- The final combination, as real arithmetic. `P, G, R, T` stand for `∑_{d≤D} g(d)/d`,
`∑_{d≤D} g(d)`, the fractional-part remainder and `∑_{d>D} g(d)/d`; `LH, LD` for `log H, log D`. -/
theorem weak_avg_combine {c H D P G R T S ε C₁ LH LD : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hD : 0 < D) (hHD : H ≤ 4 * D) (hDH : D ≤ H) (hS : 0 ≤ S)
    (hε : 0 < ε) (hP : c * P = 1 - c * T) (hT0 : 0 ≤ T) (hT1 : T ≤ 2 * S / D)
    (hR0 : 0 ≤ R) (hR1 : R ≤ S * D / 4)
    (hG : |G - LD / (2 * c)| ≤ ε / (2 * c) * LD + C₁)
    (hLD : 0 ≤ LD) (hLDH : LD ≤ LH) (hLH : LH ≤ LD + 3) :
    |2 * (2 * c * (H ^ 2 / 4 * P - H / 2 * G + R)) - H * (H - 1) + H * LH|
      ≤ ε * H * LH + (9 * c * S + 2 * c * |C₁| + 4) * H := by
  have hc0 : c ≠ 0 := hc.ne'
  have hQ : 2 * (2 * c * (H ^ 2 / 4 * P - H / 2 * G + R)) - H * (H - 1) + H * LH
      = -(c * H ^ 2 * T) - H * (2 * c * G - LD) + 4 * c * R + H + H * (LH - LD) := by
    linear_combination H ^ 2 * hP
  rw [hQ]
  have h2c : (0 : ℝ) < 2 * c := by linarith
  have hGm : 2 * c * (G - LD / (2 * c)) = 2 * c * G - LD := by
    first
      | (field_simp; ring)
      | field_simp
  have hεm : 2 * c * (ε / (2 * c) * LD + C₁) = ε * LD + 2 * c * C₁ := by
    first
      | (field_simp; ring)
      | field_simp
  have hG2 : |2 * c * G - LD| ≤ ε * LD + 2 * c * C₁ := by
    rw [← hGm, ← hεm, abs_mul, abs_of_pos h2c]
    exact mul_le_mul_of_nonneg_left hG h2c.le
  have hG3 := abs_le.mp hG2
  have hεL : ε * LD ≤ ε * LH := mul_le_mul_of_nonneg_left hLDH hε.le
  have hcC : 2 * c * C₁ ≤ 2 * c * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self C₁) h2c.le
  have hup : 2 * c * G - LD ≤ ε * LH + 2 * c * |C₁| := by linarith [hG3.2]
  have hlo : -(ε * LH + 2 * c * |C₁|) ≤ 2 * c * G - LD := by linarith [hG3.1]
  have hHup := mul_le_mul_of_nonneg_left hup hH.le
  have hHlo := mul_le_mul_of_nonneg_left hlo hH.le
  -- the tail term
  have hHT : H * T ≤ 8 * S := by
    have h1 : H * T ≤ H * (2 * S / D) := mul_le_mul_of_nonneg_left hT1 hH.le
    have h2 : H * (2 * S / D) = 2 * S * H / D := by ring
    have h3 : 2 * S * H / D ≤ 8 * S := by
      rw [div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left hHD (by linarith : (0 : ℝ) ≤ 2 * S)
      linarith
    linarith
  have hcHT : c * H ^ 2 * T ≤ 8 * c * S * H := by
    have := mul_le_mul_of_nonneg_left hHT (mul_pos hc hH).le
    first
      | linarith [this]
      | nlinarith [this]
  have hcHT0 : 0 ≤ c * H ^ 2 * T := mul_nonneg (mul_nonneg hc.le (sq_nonneg H)) hT0
  -- the fractional-part remainder
  have h4R : 4 * c * R ≤ c * S * H := by
    have h1 : 4 * c * R ≤ 4 * c * (S * D / 4) :=
      mul_le_mul_of_nonneg_left hR1 (by linarith)
    have h2 : c * S * D ≤ c * S * H := mul_le_mul_of_nonneg_left hDH (mul_nonneg hc.le hS)
    linarith
  have h4R0 : 0 ≤ 4 * c * R := mul_nonneg (by linarith) hR0
  have hcSH : 0 ≤ c * S * H := mul_nonneg (mul_nonneg hc.le hS) hH.le
  -- the logarithms
  have hL0 : 0 ≤ H * (LH - LD) := mul_nonneg hH.le (by linarith)
  have hL1 : H * (LH - LD) ≤ H * 3 := mul_le_mul_of_nonneg_left (by linarith) hH.le
  rw [abs_le]
  constructor
  · first
      | linarith [hHup, hHlo, hcHT, hcHT0, h4R, h4R0, hcSH, hL0, hL1]
      | nlinarith [hHup, hHlo, hcHT, hcHT0, h4R, h4R0, hcSH, hL0, hL1]
  · first
      | linarith [hHup, hHlo, hcHT, hcHT0, h4R, h4R0, hcSH, hL0, hL1]
      | nlinarith [hHup, hHlo, hcHT, hcHT0, h4R, h4R0, hcSH, hL0, hL1]

/-- **`SingSeriesAvgWeakStatement` holds**: for every `ε > 0` there is `C` with
`|2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) + H log H| ≤ ε H log H + C H` for all `H ≥ 1`. -/
theorem singSeriesAvgWeak_holds : SingSeriesAvgWeakStatement := by
  intro ε hε
  have hC2 : 0 < twinConst := twinConst_pos
  obtain ⟨C₁, hC₁⟩ := oddSqfreeMertensWeak_holds (ε / (2 * twinConst)) (div_pos hε (by linarith))
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' n, |kDiv n| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact tsum_nonneg (fun n => abs_nonneg _)
  refine ⟨9 * twinConst * S + 2 * twinConst * |C₁| + 4, fun H hH => ?_⟩
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hsplit : 2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1)
      = 2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * singSeries h
        - 2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [hsplit, two_mul_sum_Ico_sub H hH, sum_weighted_singSeries_eq_Icc]
  rcases Nat.lt_or_ge H 3 with hH3 | hH3
  · -- `H ≤ 2`: the `d`-sum is empty
    have h0 : ∑ d ∈ Icc 1 ((H - 1) / 2), ssgD d * fejW H d = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_Icc] at hd
      exfalso
      omega
    rw [h0]
    have hH2 : (H : ℝ) ≤ 2 := by exact_mod_cast (show H ≤ 2 by omega)
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hlog1 : Real.log H ≤ 1 := by
      have : Real.log H ≤ (H : ℝ) - 1 := by
        first
          | exact Real.log_le_sub_one_of_pos hHpos
          | exact Real.log_le_sub_one_of_nonneg hHpos.le
      linarith
    have hCnn : 0 ≤ (9 * twinConst * S + 2 * twinConst * |C₁|) * H := by
      have h1 : 0 ≤ 9 * twinConst * S := mul_nonneg (by linarith) hS0
      have h2 : 0 ≤ 2 * twinConst * |C₁| := mul_nonneg (by linarith) (abs_nonneg C₁)
      exact mul_nonneg (by linarith) hHpos.le
    have e1 : (H : ℝ) * ((H : ℝ) - 1) ≤ H := by
      nlinarith [mul_nonneg hHpos.le (by linarith : (0 : ℝ) ≤ 2 - H)]
    have e2 : (H : ℝ) * Real.log H ≤ H := by
      nlinarith [mul_nonneg hHpos.le (by linarith : (0 : ℝ) ≤ 1 - Real.log H)]
    have e3 : 0 ≤ (H : ℝ) * ((H : ℝ) - 1) := mul_nonneg hHpos.le (by linarith)
    have e4 : 0 ≤ (H : ℝ) * Real.log H := mul_nonneg hHpos.le hlogH
    have e5 : 0 ≤ ε * H * Real.log H := mul_nonneg (mul_nonneg hε.le hHpos.le) hlogH
    rw [abs_le]
    constructor
    · first
        | linarith
        | nlinarith
    · first
        | linarith
        | nlinarith
  · -- `H ≥ 3`, so `D = ⌊(H - 1)/2⌋ ≥ 1` and `H ≤ 4D`
    obtain ⟨D, hDdef⟩ : ∃ D, D = (H - 1) / 2 := ⟨_, rfl⟩
    rw [← hDdef]
    have hD1 : 1 ≤ D := by omega
    have hHD : H ≤ 4 * D := by omega
    have hDH : D ≤ H := by omega
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
    have hHDr : (H : ℝ) ≤ 4 * D := by exact_mod_cast hHD
    have hDHr : (D : ℝ) ≤ H := by exact_mod_cast hDH
    rw [sum_ssgD_fejW_decomp H D]
    have hT1 : ∑' i, ssgDiv (i + (D + 1)) ≤ 2 * S / D := by
      rw [hSdef]
      exact tail_ssgDiv_le hD1
    have hT0 : 0 ≤ ∑' i, ssgDiv (i + (D + 1)) := tsum_nonneg (fun i => ssgDiv_nonneg _)
    have hR0 : 0 ≤ ∑ d ∈ Icc 1 D, ssgD d * (fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2)) :=
      Finset.sum_nonneg (fun d hd =>
        mul_nonneg (ssgD_nonneg d) (fejW_sub_bounds hH (Finset.mem_Icc.mp hd).1).1)
    have hR1 : ∑ d ∈ Icc 1 D, ssgD d * (fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2))
        ≤ S * D / 4 := by
      calc ∑ d ∈ Icc 1 D, ssgD d * (fejW H d - ((H : ℝ) ^ 2 / (4 * d) - H / 2))
          ≤ ∑ d ∈ Icc 1 D, ssgD d * ((d : ℝ) / 4) :=
            Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
              (fejW_sub_bounds hH (Finset.mem_Icc.mp hd).1).2 (ssgD_nonneg d))
        _ = (∑ d ∈ Icc 1 D, (d : ℝ) * ssgD d) / 4 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun d _ => by ring)
        _ ≤ S * D / 4 := by
            have h1 := sum_mul_ssgD_le D
            rw [← hSdef, ← icc_one_eq_ioc_zero] at h1
            linarith
    have hlogD0 : 0 ≤ Real.log D := Real.log_natCast_nonneg D
    have hlogDH : Real.log D ≤ Real.log H := Real.log_le_log hDpos hDHr
    have hlogHD : Real.log H ≤ Real.log D + 3 := by
      have h4 : Real.log (4 * (D : ℝ)) = Real.log 4 + Real.log D :=
        Real.log_mul (by norm_num) hDpos.ne'
      have hl4 : Real.log (4 : ℝ) ≤ 4 - 1 := by
        first
          | exact Real.log_le_sub_one_of_pos (by norm_num)
          | exact Real.log_le_sub_one_of_nonneg (by norm_num)
      have hle : Real.log H ≤ Real.log (4 * (D : ℝ)) := Real.log_le_log hHpos hHDr
      linarith
    exact weak_avg_combine hC2 hHpos hDpos hHDr hDHr hS0 hε (twinConst_mul_partial D) hT0 hT1
      hR0 hR1 (hC₁ D hD1) hlogD0 hlogDH hlogHD

/-- **The backbone with one named input.** For `0 < η < 1`, RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η` and `GoldstonMontgomeryStatement` give `F(α) = 1 + o(1)` uniformly on
`[1, 1 + η']` for every `η' ∈ (0, η)`. The singular-series input is now a theorem
(`singSeriesAvgWeak_holds`); `DiagonalStatement` and `SingSeriesMeanStatement` were proved in runs
12 and 13. -/
theorem fNearOne_of_avgPair_one (hGM : GoldstonMontgomeryStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_weak hGM singSeriesAvgWeak_holds hη0 hη1 hP

end MPCClean

#print axioms MPCClean.icc_one_eq_ioc_zero
#print axioms MPCClean.ssgD_nonneg
#print axioms MPCClean.ssgDiv_nonneg
#print axioms MPCClean.two_mul_sum_Ico_sub
#print axioms MPCClean.fejW_eq_zero
#print axioms MPCClean.ssgD_primeProd
#print axioms MPCClean.sum_weighted_singSeries_eq_Icc
#print axioms MPCClean.fejW_sub_bounds
#print axioms MPCClean.sum_ssgD_fejW_decomp
#print axioms MPCClean.sum_Ioc_zeta
#print axioms MPCClean.sum_mul_ssgD_le
#print axioms MPCClean.sum_range_mul_ssgD_le
#print axioms MPCClean.tail_abel_step
#print axioms MPCClean.div_sq_le_two_div
#print axioms MPCClean.tail_partial_aux
#print axioms MPCClean.tail_ssgDiv_le
#print axioms MPCClean.twinConst_mul_partial
#print axioms MPCClean.weak_avg_combine
#print axioms MPCClean.singSeriesAvgWeak_holds
#print axioms MPCClean.fNearOne_of_avgPair_one
