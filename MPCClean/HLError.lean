import Mathlib
import MPCClean.BarrierQuant

/-!
# Angle 15, Q4 (run 64): the `ℓ¹` criterion for the raw Hardy–Littlewood error

Run 63 (`BarrierQuant.lean`) put the core barrier in `ℓ¹` form for the centred pair error
`Ẽ = centeredErr`: `TopL1Small centeredErr β` with `η/(1+η) ≤ β` gives `AvgPairHyp η`, and with RH
allowed in the input it gives `F ≈ 1` on `[1, 1 + η']` for every `η' ∈ (0, η)`. The literature states
prime-pair hypotheses for the raw Hardy–Littlewood error

  `hlErr x h = ∑_{1 ≤ m ≤ x - h} Λ(m)Λ(m + h) - 𝔖(h)(x - h)`.

This file moves the criterion to that form.

* **Q4a** (`sum_Icc_vonMangoldt_shift`, `centeredErr_eq_hlErr`): with no hypothesis, for `h ≤ x`,
  `Ẽ(x, h) = hlErr x h - (ψ(x - h) - (x - h)) - (ψ(x) - x) + (ψ(h) - h)`, from
  `∑_{1 ≤ m ≤ n} Λ(m + h) = ψ(n + h) - ψ(h)`.
* **Q4b** (`exists_psi_nat_err_le`, `eventually_psiTerms_small`, `psiTerms_l1_small`,
  `topL1Small_iff_hl_of_rh`, `fNearOne_of_topL1Small_hl`): under RH, von Koch's bound
  (`vonKoch_holds`) makes the three `ψ` terms `O(√x log² x)` uniformly in `h ≤ x`, so their `ℓ¹`
  mass over `1 ≤ h ≤ x^β` is `O(x^(β+1/2) log² x) = o(x log x)` when `β < 1/2`. Hence, under RH and
  for `β < 1/2`, `TopL1Small centeredErr β ↔ TopL1Small hlErr β`, and
  `RH → TopL1Small hlErr β` with `η/(1+η) ≤ β < 1/2` gives `FNearOne 1 (1 + η')` for every
  `η' ∈ (0, η)`. The condition `β < 1/2` is where von Koch's bound stops: at `β = 1/2` the bound on
  the `ψ` terms is `x log² x`, not `o(x log x)`. It is no restriction for the backbone, since
  `η/(1+η) < 1/2` exactly when `η < 1`.
* **A classical hypothesis that meets the criterion** (`HLPairUniform`, `ChanTPCStatement`,
  `topL1Small_hl_of_hlPairUniform`, `avgPairHyp_of_chanTPC`, `fNearOne_of_hlPairUniform`,
  `fNearOne_of_chanTPC`, `fNearOne_of_chanTPC_all`). `HLPairUniform κ` is the Hardy–Littlewood
  prime-pair formula with an error `C N^κ` uniform in the shift:
  `|∑_{n ≤ N} Λ(n)Λ(n + d) - 𝔖(d) N| ≤ C N^κ` for `N ≥ N₀` and `1 ≤ d ≤ N`. Chan (arXiv
  math/0305340, §4, hypothesis TPC) assumes this for every `κ > 1/2`, written "uniformly in
  `|d| ≤ N`". Read literally that is false at `d = 0` (`∑ Λ(n)² ~ N log N`) and for negative `d` with
  `|d| ≍ N` (the sum is then about `𝔖(|d|)(N - |d|)`); Chan uses only positive shifts. So
  `ChanTPCStatement`, for `1 ≤ d ≤ N`, is the intended hypothesis, as in Goldston's notes (arXiv
  math/0412313, eq. (6.3), with `0 < k ≤ N`). If `0 ≤ κ` and `β + κ ≤ 1` with `β < 1`, then
  `HLPairUniform κ` gives `TopL1Small hlErr β`; only the shifts `d ≤ N^(1/2)` are used. So RH and
  `ChanTPCStatement` give `AvgPairHyp η` for every `0 < η < 1` (`avgPairHyp_of_chanTPC`), and
  `RH → ChanTPCStatement` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, 1)`, that is `F ≈ 1` on
  `[1, 2 - ε]` for every `ε > 0`. In the uniform-limit form `FNearOne`, this is the leading-order,
  `h = 0` case of Chan's Theorem 1.4 (RH and TPC give the pair correlation asymptotic for
  `T ≤ x ≤ T^(2-29ε)`). The implication is older: Montgomery (1973) remarked that the
  Hardy–Littlewood formula with a uniform error would give `F ~ 1` up to `α = 2 - ε`; Bolanz (1987)
  carried it out, and Goldston–Montgomery (1987) derived it through the short-interval variance
  (Goldston's notes, §6 and §9). Chan (2004) adds the second-order terms; Montgomery–Soundararajan
  (2004) use the same uniform hypothesis for moments of primes in short intervals.

What this does and does not say. Everything here is elementary and known; it is formalized, not
new. TPC, and `HLPairUniform κ` for any `κ < 1`, are open: each gives the twin prime conjecture
with a power saving. `HLPairUniform κ` for `κ ≤ 1/2` is expected to be false, so those cases of
`fNearOne_of_hlPairUniform` are empty, which is harmless. The theorems show that the backbone's
single hypothesis `AvgPairHyp η` is no stronger than RH plus a standard conjecture from the
literature (this does not show that it holds), and that under RH the barrier is the same whether it
is written with `Ẽ` or with the raw error. `TopL1Small hlErr β` itself says nothing about `ψ` (the
odd shifts contribute only `O(log³ x)`), which is why RH enters the equivalence and why `hlErr` is
the better-posed form of the open input. Nothing here bears on whether `AvgPairHyp η` holds.
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Q4a: the raw Hardy–Littlewood error and the decomposition of `Ẽ` -/

/-- The raw Hardy–Littlewood pair error
`hlErr x h = ∑_{1 ≤ m ≤ x - h} Λ(m)Λ(m + h) - 𝔖(h)(x - h)`, with `𝔖 = singSeries`. -/
noncomputable def hlErr (x h : ℕ) : ℝ :=
  (∑ m ∈ Icc 1 (x - h), (Λ m : ℝ) * (Λ (m + h) : ℝ)) - singSeries h * ((x : ℝ) - h)

/-- Shifted Chebyshev sums: `∑_{1 ≤ m ≤ n} Λ(m + h) = ψ(n + h) - ψ(h)`. -/
theorem sum_Icc_vonMangoldt_shift (n h : ℕ) :
    ∑ m ∈ Icc 1 n, (Λ (m + h) : ℝ) = Chebyshev.psi ((n + h : ℕ) : ℝ) - Chebyshev.psi (h : ℝ) := by
  rw [← sum_Icc_vonMangoldt_eq_psi, ← sum_Icc_vonMangoldt_eq_psi]
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty, zero_add,
      sub_self]
  | succ n ih =>
    have e1 : ∑ m ∈ Icc 1 (n + 1), (Λ (m + h) : ℝ)
        = ∑ m ∈ Icc 1 n, (Λ (m + h) : ℝ) + (Λ (n + 1 + h) : ℝ) :=
      Finset.sum_Icc_succ_top (by omega) _
    have e2 : ∑ m ∈ Icc 1 (n + 1 + h), (Λ m : ℝ)
        = ∑ m ∈ Icc 1 (n + h), (Λ m : ℝ) + (Λ (n + 1 + h) : ℝ) := by
      rw [show n + 1 + h = n + h + 1 by omega]
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [e1, e2, ih]
    ring

/-- **Q4a**: for `h ≤ x`, with no hypothesis,
`Ẽ(x, h) = hlErr x h - (ψ(x - h) - (x - h)) - (ψ(x) - x) + (ψ(h) - h)`. -/
theorem centeredErr_eq_hlErr {x h : ℕ} (hhx : h ≤ x) :
    centeredErr x h = hlErr x h - (Chebyshev.psi ((x - h : ℕ) : ℝ) - ((x - h : ℕ) : ℝ))
      - (Chebyshev.psi (x : ℝ) - x) + (Chebyshev.psi (h : ℝ) - h) := by
  have e : ∀ m : ℕ, ((Λ m : ℝ) - 1) * ((Λ (m + h) : ℝ) - 1)
      = ((Λ m : ℝ) * (Λ (m + h) : ℝ) - (Λ m : ℝ) - (Λ (m + h) : ℝ)) + 1 := fun m => by ring
  have hone : ∑ m ∈ Icc 1 (x - h), (1 : ℝ) = ((x - h : ℕ) : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hshift := sum_Icc_vonMangoldt_shift (x - h) h
  rw [Nat.sub_add_cancel hhx] at hshift
  have hcast : ((x - h : ℕ) : ℝ) = (x : ℝ) - h := Nat.cast_sub hhx
  unfold centeredErr hlErr
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hone, hshift,
    sum_Icc_vonMangoldt_eq_psi]
  rw [hcast]
  ring

/-! ## Q4b: under RH the `ψ` terms are `o(x log x)` in `ℓ¹` for `β < 1/2` -/

/-- Under RH, von Koch's bound at natural arguments up to `x`: there is `C ≥ 0` with
`|ψ(n) - n| ≤ C √x log² x + 16` for every `x ≥ 2` and every natural `n ≤ x` (for `n < 2`,
`ψ(n) = 0`). -/
theorem exists_psi_nat_err_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → ∀ n : ℕ, (n : ℝ) ≤ x →
      |Chebyshev.psi (n : ℝ) - n| ≤ C * Real.sqrt x * Real.log x ^ 2 + 16 := by
  obtain ⟨C₀, hC₀⟩ := vonKoch_holds hRH
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx n hnx => ?_⟩
  have hA : 0 ≤ max C₀ 0 * Real.sqrt x * Real.log x ^ 2 :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  by_cases hn2 : (2 : ℝ) ≤ n
  · have h1 := hC₀ n hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hlog : Real.log n ≤ Real.log x := Real.log_le_log hn0 hnx
    have hsq : Real.sqrt n ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
    have hpow : Real.log n ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlogn hlog 2
    have hs0 : 0 ≤ Real.sqrt n * Real.log n ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hB : C₀ * Real.sqrt n * Real.log n ^ 2 ≤ max C₀ 0 * Real.sqrt x * Real.log x ^ 2 := by
      calc C₀ * Real.sqrt n * Real.log n ^ 2 = C₀ * (Real.sqrt n * Real.log n ^ 2) := by ring
        _ ≤ max C₀ 0 * (Real.sqrt n * Real.log n ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
        _ ≤ max C₀ 0 * (Real.sqrt x * Real.log x ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hpow (sq_nonneg _) (Real.sqrt_nonneg _))
              (le_max_right _ _)
        _ = max C₀ 0 * Real.sqrt x * Real.log x ^ 2 := by ring
    linarith [le_abs_self (Chebyshev.psi (n : ℝ) - n), h1]
  · have hlt : (n : ℝ) < 2 := not_le.mp hn2
    have hψ : Chebyshev.psi (n : ℝ) = 0 := Chebyshev.psi_eq_zero_of_lt_two hlt
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hψ, zero_sub, abs_neg, abs_of_nonneg hn0]
    linarith

/-- For `C ≥ 0`, `β < 1/2` and `ε > 0`, eventually `3 y^β (C √y log² y + 16) ≤ ε y log y`
(and `y ≥ 3`), since `y^(β + 1/2) log y = o(y)`. -/
theorem eventually_psiTerms_small {C β : ℝ} (hC : 0 ≤ C) (hβ : β < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 3 ≤ y ∧
      3 * y ^ β * (C * Real.sqrt y * Real.log y ^ 2 + 16) ≤ ε * y * Real.log y := by
  have hr : 0 < 1 / 2 - β := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 3 * C + 48 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; linarith
  have h1 := (isLittleO_log_rpow_atTop hr).def (div_pos hε hK0)
  have h2 : ∀ᶠ y : ℝ in atTop, (1 : ℝ) ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y := eventually_ge_atTop 3
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  refine ⟨hy3, ?_⟩
  have hy0 : (0 : ℝ) < y := by linarith
  have hy1' : ‖Real.log y‖ ≤ ε / K * ‖y ^ (1 / 2 - β)‖ := hy1
  have e1 : ‖Real.log y‖ = Real.log y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ Real.log y by linarith)]
  have e2 : ‖y ^ (1 / 2 - β)‖ = y ^ (1 / 2 - β) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  rw [e1, e2] at hy1'
  have hs1 : 1 ≤ Real.sqrt y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL2 : 1 ≤ Real.log y ^ 2 := by nlinarith
  have hSL : 1 ≤ Real.sqrt y * Real.log y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hL2)]
  have hyβ : 0 < y ^ β := Real.rpow_pos_of_pos hy0 β
  have hP0 : 0 ≤ y ^ β * Real.sqrt y := mul_nonneg hyβ.le (Real.sqrt_nonneg _)
  have hprod : y ^ β * Real.sqrt y = y ^ (β + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
  have hexp : y ^ (β + 1 / 2) * y ^ (1 / 2 - β) = y := by
    rw [← Real.rpow_add hy0, show β + 1 / 2 + (1 / 2 - β) = (1 : ℝ) by ring, Real.rpow_one]
  have hKc : K * (ε / K) = ε := mul_div_cancel₀ ε hK0.ne'
  have h48 : 48 * y ^ β * 1 ≤ 48 * y ^ β * (Real.sqrt y * Real.log y ^ 2) :=
    mul_le_mul_of_nonneg_left hSL (by linarith)
  calc 3 * y ^ β * (C * Real.sqrt y * Real.log y ^ 2 + 16)
      = 3 * C * (y ^ β * Real.sqrt y) * Real.log y ^ 2 + 48 * y ^ β * 1 := by ring
    _ ≤ 3 * C * (y ^ β * Real.sqrt y) * Real.log y ^ 2
          + 48 * y ^ β * (Real.sqrt y * Real.log y ^ 2) := by linarith
    _ = K * (y ^ β * Real.sqrt y) * Real.log y * Real.log y := by rw [hK]; ring
    _ ≤ K * (y ^ β * Real.sqrt y) * (ε / K * y ^ (1 / 2 - β)) * Real.log y := by
        refine mul_le_mul_of_nonneg_right ?_ (show (0 : ℝ) ≤ Real.log y by linarith)
        exact mul_le_mul_of_nonneg_left hy1' (mul_nonneg hK0.le hP0)
    _ = (K * (ε / K)) * ((y ^ β * Real.sqrt y) * y ^ (1 / 2 - β)) * Real.log y := by ring
    _ = ε * y * Real.log y := by rw [hKc, hprod, hexp]

/-- Under RH and for `β < 1/2`, the `ℓ¹` mass of `Ẽ - hlErr` (the three `ψ` terms of Q4a) over
`1 ≤ h ≤ x^β` is eventually at most `ε x log x`, for every `ε > 0`. -/
theorem psiTerms_l1_small (hRH : RiemannHypothesis) {β : ℝ} (hβ : β < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h - hlErr x h|
      ≤ ε * x * Real.log x := by
  obtain ⟨C, hC, hψ⟩ := exists_psi_nat_err_le hRH
  have hev := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    (eventually_psiTerms_small hC hβ hε)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hx3, hmain⟩ := hx₀ x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hterm : ∀ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1),
      |centeredErr x h - hlErr x h| ≤ 3 * (C * Real.sqrt x * Real.log x ^ 2 + 16) := by
    intro h hh
    have hh' : h ≤ ⌊(x : ℝ) ^ β⌋₊ := by
      have := (Finset.mem_Ico.mp hh).2
      omega
    have hhr : (h : ℝ) ≤ (x : ℝ) ^ β :=
      le_trans (Nat.cast_le.mpr hh') (Nat.floor_le (Real.rpow_nonneg hx0.le _))
    have hxβ : (x : ℝ) ^ β ≤ x := by
      calc (x : ℝ) ^ β ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one _
    have hhx : h ≤ x := by exact_mod_cast le_trans hhr hxβ
    rw [centeredErr_eq_hlErr hhx]
    have e1 := hψ x hx2 (x - h) (by exact_mod_cast Nat.sub_le x h)
    have e2 := hψ x hx2 x le_rfl
    have e3 := hψ x hx2 h (by exact_mod_cast hhx)
    obtain ⟨a1, a2⟩ := abs_le.mp e1
    obtain ⟨b1, b2⟩ := abs_le.mp e2
    obtain ⟨c1, c2⟩ := abs_le.mp e3
    rw [abs_le]
    constructor <;> linarith
  have hN : ((⌊(x : ℝ) ^ β⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hB0 : 0 ≤ 3 * (C * Real.sqrt x * Real.log x ^ 2 + 16) := by
    have := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg (x : ℝ))) (sq_nonneg (Real.log x))
    linarith
  calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h - hlErr x h|
      ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), 3 * (C * Real.sqrt x * Real.log x ^ 2 + 16) :=
        Finset.sum_le_sum hterm
    _ = (⌊(x : ℝ) ^ β⌋₊ : ℝ) * (3 * (C * Real.sqrt x * Real.log x ^ 2 + 16)) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (x : ℝ) ^ β * (3 * (C * Real.sqrt x * Real.log x ^ 2 + 16)) :=
        mul_le_mul_of_nonneg_right hN hB0
    _ = 3 * (x : ℝ) ^ β * (C * Real.sqrt x * Real.log x ^ 2 + 16) := by ring
    _ ≤ ε * x * Real.log x := hmain

/-- **Q4b**: under RH and for `β < 1/2`, the `ℓ¹` criterion is the same for `Ẽ` and for the raw
Hardy–Littlewood error: `TopL1Small centeredErr β ↔ TopL1Small hlErr β`. -/
theorem topL1Small_iff_hl_of_rh (hRH : RiemannHypothesis) {β : ℝ} (hβ : β < 1 / 2) :
    TopL1Small centeredErr β ↔ TopL1Small hlErr β := by
  constructor
  · intro hc ε hε
    obtain ⟨x₁, hx₁⟩ := hc (ε / 2) (by linarith)
    obtain ⟨x₂, hx₂⟩ := psiTerms_l1_small hRH hβ (by linarith : (0 : ℝ) < ε / 2)
    refine ⟨max x₁ x₂, fun x hx => ?_⟩
    have h1 := hx₁ x (le_trans (le_max_left _ _) hx)
    have h2 := hx₂ x (le_trans (le_max_right _ _) hx)
    have hle : ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h|
        ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h|
          + ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h - hlErr x h| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro h _
      have a1 := le_abs_self (centeredErr x h)
      have a2 := neg_abs_le (centeredErr x h)
      have a3 := le_abs_self (centeredErr x h - hlErr x h)
      have a4 := neg_abs_le (centeredErr x h - hlErr x h)
      rw [abs_le]
      constructor <;> linarith
    linarith
  · intro hl ε hε
    obtain ⟨x₁, hx₁⟩ := hl (ε / 2) (by linarith)
    obtain ⟨x₂, hx₂⟩ := psiTerms_l1_small hRH hβ (by linarith : (0 : ℝ) < ε / 2)
    refine ⟨max x₁ x₂, fun x hx => ?_⟩
    have h1 := hx₁ x (le_trans (le_max_left _ _) hx)
    have h2 := hx₂ x (le_trans (le_max_right _ _) hx)
    have hle : ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h|
        ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h|
          + ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |centeredErr x h - hlErr x h| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro h _
      have a1 := le_abs_self (hlErr x h)
      have a2 := neg_abs_le (hlErr x h)
      have a3 := le_abs_self (centeredErr x h - hlErr x h)
      have a4 := neg_abs_le (centeredErr x h - hlErr x h)
      rw [abs_le]
      constructor <;> linarith
    linarith

/-- **Q4b** through the backbone: for `0 < η < 1` and `η/(1+η) ≤ β < 1/2`,
`RH → TopL1Small hlErr β` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`. The open input is
then exactly `∑_{1 ≤ h ≤ x^β} |∑_{m ≤ x - h} Λ(m)Λ(m + h) - 𝔖(h)(x - h)| = o(x log x)`. The
hypothesis `hη1` is redundant here (it follows from `hβ` and `hβ2`); it is kept to match
`fNearOne_of_topL1Small`. -/
theorem fNearOne_of_topL1Small_hl {β η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hβ : η / (1 + η) ≤ β)
    (hβ2 : β < 1 / 2) (hE : RiemannHypothesis → TopL1Small hlErr β) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_topL1Small hη0 hη1 hβ (fun hRH => (topL1Small_iff_hl_of_rh hRH hβ2).mpr (hE hRH))

/-! ## A classical hypothesis that meets the criterion: Hardy–Littlewood with a uniform error -/

/-- Hardy–Littlewood for prime pairs with an error `C N^κ` uniform in the shift: there are `C ≥ 0`
and `N₀` with `|∑_{1 ≤ n ≤ N} Λ(n)Λ(n + d) - 𝔖(d) N| ≤ C N^κ` for all `N ≥ N₀` and `1 ≤ d ≤ N`.
Open for every `κ < 1` (it gives twin primes with a power saving at `d = 2`), and expected to be
false for `κ ≤ 1/2`. -/
def HLPairUniform (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ, 1 ≤ d → d ≤ N →
    |(∑ n ∈ Icc 1 N, (Λ n : ℝ) * (Λ (n + d) : ℝ)) - singSeries d * N| ≤ C * (N : ℝ) ^ κ

/-- Chan's hypothesis TPC (arXiv math/0305340, §4) for positive shifts: for every `κ > 1/2`,
`HLPairUniform κ`. Chan writes `∑_{n ≤ N} Λ(n)Λ(n + d) = 𝔖(d) N + O(N^(1/2+ε))` for every
`ε > 0`, uniformly in `|d| ≤ N`; read literally that fails at `d = 0` and for negative `d` with
`|d| ≍ N`, and Chan uses only positive shifts, so this is the intended hypothesis (Goldston's notes,
arXiv math/0412313, eq. (6.3), with `0 < k ≤ N`). An open conjecture. -/
def ChanTPCStatement : Prop :=
  ∀ κ : ℝ, 1 / 2 < κ → HLPairUniform κ

/-- A uniform Hardy–Littlewood error `C N^κ` with `0 ≤ κ`, `β < 1` and `β + κ ≤ 1` gives
`TopL1Small hlErr β`: the `ℓ¹` mass over `1 ≤ h ≤ x^β` is at most `C x^(β+κ) ≤ C x`. -/
theorem topL1Small_hl_of_hlPairUniform {β κ : ℝ} (hβ : β < 1) (hκ0 : 0 ≤ κ) (hβκ : β + κ ≤ 1)
    (hHL : HLPairUniform κ) : TopL1Small hlErr β := by
  obtain ⟨C, hC, N₀, hN₀⟩ := hHL
  intro ε hε
  have hr : 0 < 1 - β := by linarith
  have h1 : ∀ᶠ y : ℝ in atTop, (2 : ℝ) ≤ y ^ (1 - β) :=
    (tendsto_rpow_atTop hr).eventually_ge_atTop 2
  have h2 : ∀ᶠ y : ℝ in atTop, C / ε ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop (C / ε)
  have h3 : ∀ᶠ y : ℝ in atTop, 2 * ((N₀ : ℝ) + 1) ≤ y := eventually_ge_atTop _
  have hR : ∀ᶠ y : ℝ in atTop,
      (2 : ℝ) ≤ y ^ (1 - β) ∧ C / ε ≤ Real.log y ∧ 2 * ((N₀ : ℝ) + 1) ≤ y :=
    h1.and (h2.and h3)
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hR
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hN
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hxa, hxb, hxc⟩ := hx₀ x hx
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpos : 0 ≤ (x : ℝ) ^ β := Real.rpow_nonneg hx0.le _
  have hxβ2 : 2 * (x : ℝ) ^ β ≤ x := by
    have hsplit : (x : ℝ) ^ β * (x : ℝ) ^ (1 - β) = x := by
      rw [← Real.rpow_add hx0, show β + (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hxa hpos
    linarith
  have hterm : ∀ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h| ≤ C * (x : ℝ) ^ κ := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hh' : h ≤ ⌊(x : ℝ) ^ β⌋₊ := by
      have := (Finset.mem_Ico.mp hh).2
      omega
    have hhr : (h : ℝ) ≤ (x : ℝ) ^ β :=
      le_trans (Nat.cast_le.mpr hh') (Nat.floor_le hpos)
    have hhx : h ≤ x := by exact_mod_cast (show (h : ℝ) ≤ x by linarith)
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hcast : ((x - h : ℕ) : ℝ) = (x : ℝ) - h := Nat.cast_sub hhx
    have hdN : h ≤ x - h := by
      have : (h : ℝ) ≤ ((x - h : ℕ) : ℝ) := by rw [hcast]; linarith
      exact_mod_cast this
    have hNN : N₀ ≤ x - h := by
      have : (N₀ : ℝ) ≤ ((x - h : ℕ) : ℝ) := by rw [hcast]; linarith
      exact_mod_cast this
    have hb := hN₀ (x - h) hNN h hh1 hdN
    have hpowle : ((x - h : ℕ) : ℝ) ^ κ ≤ (x : ℝ) ^ κ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hcast]; linarith) hκ0
    unfold hlErr
    rw [← hcast]
    calc _ ≤ C * ((x - h : ℕ) : ℝ) ^ κ := hb
      _ ≤ C * (x : ℝ) ^ κ := mul_le_mul_of_nonneg_left hpowle hC
  have hsum : ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h| ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) := by
    calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h|
        ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), C * (x : ℝ) ^ κ := Finset.sum_le_sum hterm
      _ = (⌊(x : ℝ) ^ β⌋₊ : ℝ) * (C * (x : ℝ) ^ κ) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hpos)
            (mul_nonneg hC (Real.rpow_nonneg hx0.le _))
  have hpow : (x : ℝ) ^ β * (x : ℝ) ^ κ ≤ x := by
    rw [← Real.rpow_add hx0]
    calc (x : ℝ) ^ (β + κ) ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hβκ
      _ = x := Real.rpow_one _
  have hC' : C ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hxb
    linarith
  calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |hlErr x h| ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) := hsum
    _ = C * ((x : ℝ) ^ β * (x : ℝ) ^ κ) := by ring
    _ ≤ C * x := mul_le_mul_of_nonneg_left hpow hC
    _ = x * C := by ring
    _ ≤ x * (ε * Real.log x) := mul_le_mul_of_nonneg_left hC' hx0.le
    _ = ε * x * Real.log x := by ring

/-- **RH and Chan's TPC give the backbone's hypothesis**: for `0 < η < 1`, RH and
`ChanTPCStatement` give `AvgPairHyp η`. It uses `β = η/(1+η) < 1/2` and `κ = 1 - β > 1/2`. -/
theorem avgPairHyp_of_chanTPC (hRH : RiemannHypothesis) (hTPC : ChanTPCStatement) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) : AvgPairHyp η := by
  have hβ2 : η / (1 + η) < 1 / 2 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  exact avgPairHyp_of_topL1Small le_rfl
    ((topL1Small_iff_hl_of_rh hRH hβ2).mpr
      (topL1Small_hl_of_hlPairUniform (by linarith) (by linarith) (by linarith)
        (hTPC (1 - η / (1 + η)) (by linarith))))

/-- For `0 < η < 1`, `0 ≤ κ ≤ 1 - η/(1+η)` and `RH → HLPairUniform κ`, the backbone gives
`FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_hlPairUniform {η κ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 - η / (1 + η)) (hHL : RiemannHypothesis → HLPairUniform κ) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') := by
  have hβ2 : η / (1 + η) < 1 / 2 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  exact fNearOne_of_topL1Small_hl hη0 hη1 le_rfl hβ2
    (fun hRH => topL1Small_hl_of_hlPairUniform (by linarith) hκ0 (by linarith) (hHL hRH))

/-- **Chan's hypothesis gives `F ≈ 1` past `α = 1`**: for `0 < η < 1`, `RH → ChanTPCStatement` gives
`FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`. It uses `κ = 1 - η/(1+η) > 1/2`. This is the
leading-order, `h = 0` case of Chan's Theorem 1.4 (arXiv math/0305340) in the uniform-limit form;
the implication goes back to Montgomery (1973), Bolanz (1987) and Goldston–Montgomery (1987). -/
theorem fNearOne_of_chanTPC {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hTPC : RiemannHypothesis → ChanTPCStatement) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') := by
  have hβ2 : η / (1 + η) < 1 / 2 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  exact fNearOne_of_hlPairUniform (κ := 1 - η / (1 + η)) hη0 hη1 (by linarith) le_rfl
    (fun hRH => hTPC hRH _ (by linarith))

/-- RH and Chan's TPC give `F ≈ 1` on `[1, 1 + η']` for every `η' ∈ (0, 1)`, i.e. on `[1, 2 - ε]`
for every `ε > 0`. -/
theorem fNearOne_of_chanTPC_all (hTPC : RiemannHypothesis → ChanTPCStatement) :
    ∀ η' ∈ Set.Ioo (0 : ℝ) 1, FNearOne 1 (1 + η') := by
  intro η' hη'
  obtain ⟨h0, h1⟩ := hη'
  exact fNearOne_of_chanTPC (η := (1 + η') / 2) (by linarith) (by linarith) hTPC η'
    ⟨h0, by linarith⟩

end MPCClean

#print axioms MPCClean.sum_Icc_vonMangoldt_shift
#print axioms MPCClean.centeredErr_eq_hlErr
#print axioms MPCClean.exists_psi_nat_err_le
#print axioms MPCClean.eventually_psiTerms_small
#print axioms MPCClean.psiTerms_l1_small
#print axioms MPCClean.topL1Small_iff_hl_of_rh
#print axioms MPCClean.fNearOne_of_topL1Small_hl
#print axioms MPCClean.topL1Small_hl_of_hlPairUniform
#print axioms MPCClean.avgPairHyp_of_chanTPC
#print axioms MPCClean.fNearOne_of_hlPairUniform
#print axioms MPCClean.fNearOne_of_chanTPC
#print axioms MPCClean.fNearOne_of_chanTPC_all
