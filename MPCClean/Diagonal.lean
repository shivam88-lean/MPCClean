import MPCClean.Backbone
import MPCClean.MontgomeryInputs

/-!
# The diagonal inputs, proved from Mathlib's prime number theorem (run 12)

Mathlib v4.36.0 proves the prime number theorem, `Chebyshev.tendsto_psi_div_atTop`:
`ψ(x)/x → 1`. With it, Mathlib's Chebyshev bound `ψ(x) ≤ (log 4 + 4) x`, and Mathlib's
`Chebyshev.isLittleO_sum_vonMangoldt_with_sum_prime_log_with` (which gives
`∑_{m≤x, m not prime} Λ(m) = o(x)`), this file proves two inputs that earlier runs had only stated:

* `vonMangoldtSqStatement_holds`: `VonMangoldtSqStatement` (`MontgomeryInputs.lean`),
  `∑_{m=1}^{n} Λ(m)² = n log n + o(n log n)`;
* `diagonalStatement_holds`: `DiagonalStatement` (`Backbone.lean`),
  `∑_{m=1}^{n} (Λ(m) - 1)² = n log n + o(n log n)`.

Proof. Upper bound: `0 ≤ Λ(m) ≤ log m ≤ log n`, so `∑ Λ² ≤ log n · ψ(n) ≤ (1 + δ) n log n`.
Lower bound: put `c = log 4 + 4` and `y = δn/c ≥ 1`. For every `m`,
`Λ(m)² ≥ log y · (Λ(m) - Λ(m)[m not prime] - Λ(m)[m ≤ y])` (`vonMangoldt_sq_ge`), so
`∑ Λ² ≥ log y · (ψ(n) - o(n) - ψ(y)) ≥ log y · (1 - 3δ) n ≥ (1 - 4δ) n log n` for large `n`.
The diagonal is `∑ Λ² - 2ψ(n) + n`, and `2ψ(n) + n = O(n) = o(n log n)`.

Nothing here is new mathematics; it removes two named inputs.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- `∑_{m=1}^{n} Λ(m) = ψ(n)`. -/
theorem sum_Icc_vonMangoldt_eq_psi (n : ℕ) :
    ∑ m ∈ Icc 1 n, (Λ m : ℝ) = Chebyshev.psi n := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm hm'
    simp only [Finset.mem_Icc] at hm hm'
    have h0 : m = 0 := by omega
    subst h0
    simp

/-- The prime number theorem along the integers. -/
theorem pnt_nat : Tendsto (fun n : ℕ => Chebyshev.psi n / n) atTop (𝓝 1) :=
  Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_psi_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N,
    (1 - δ) * n ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ (1 + δ) * n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp pnt_nat δ hδ
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (n : ℝ) ≠ 0 := hpos.ne'
  have h := hN n hnN
  rw [Real.dist_eq, abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  have e : Chebyshev.psi n = Chebyshev.psi n / n * n := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e]
  constructor <;> nlinarith

/-- A sum over an empty filter. -/
theorem sum_filter_prime_and_not_prime (s : Finset ℕ) (f : ℕ → ℝ)
    {inst : DecidablePred (fun p : ℕ => p.Prime ∧ ¬ p.Prime)} :
    ∑ p ∈ @Finset.filter ℕ (fun p : ℕ => p.Prime ∧ ¬ p.Prime) inst s, f p = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter] at hp
  exact absurd hp.2.1 hp.2.2

/-- `∑_{m≤n, m not prime} Λ(m) = o(n)` (from Mathlib). -/
theorem eventually_nonprime_sum_le {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N,
    ∑ m ∈ Icc 1 n with ¬ m.Prime, (Λ m : ℝ) ≤ δ * n := by
  have h := (Chebyshev.isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (fun m : ℕ => ¬ m.Prime)).def hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun n hn => ?_⟩
  have hb := hN n hn
  simp only [Nat.floor_natCast, id_eq, id, Real.norm_eq_abs] at hb
  rw [sum_filter_prime_and_not_prime, sub_zero] at hb
  have hI : Icc 1 n = Ioc 0 n := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ m ∈ Ioc 0 n with ¬ m.Prime, (Λ m : ℝ)
      ≤ |∑ m ∈ Ioc 0 n with ¬ m.Prime, (Λ m : ℝ)| := le_abs_self _
    _ ≤ δ * |(n : ℝ)| := hb
    _ = δ * n := by rw [abs_of_nonneg hnn]

/-- `∑_{m ≤ n, m ≤ y} Λ(m) ≤ ψ(y) ≤ (log 4 + 4) y`. -/
theorem sum_le_y_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ Icc 1 n with ((m : ℕ) : ℝ) ≤ y, (Λ m : ℝ) ≤ (Real.log 4 + 4) * y := by
  calc ∑ m ∈ Icc 1 n with ((m : ℕ) : ℝ) ≤ y, (Λ m : ℝ) ≤ ∑ m ∈ Icc 0 ⌊y⌋₊, (Λ m : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [Finset.mem_Icc]
          exact ⟨Nat.zero_le m, Nat.le_floor hm.2⟩
        · intro m _ _
          exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi y := (Chebyshev.psi_eq_sum_Icc y).symm
    _ ≤ (Real.log 4 + 4) * y := Chebyshev.psi_le_const_mul_self hy

/-- `Λ(m)² ≥ log y · (Λ(m) - Λ(m)[m not prime] - Λ(m)[m ≤ y])` for `y ≥ 1`. -/
theorem vonMangoldt_sq_ge (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    Real.log y * Λ m - Real.log y * (if ¬ m.Prime then (Λ m : ℝ) else 0)
      - Real.log y * (if (m : ℝ) ≤ y then (Λ m : ℝ) else 0) ≤ (Λ m : ℝ) ^ 2 := by
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hΛ : 0 ≤ (Λ m : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have hll : 0 ≤ Real.log y * Λ m := mul_nonneg hl hΛ
  by_cases hp : m.Prime
  · have hnp : ¬ ¬ m.Prime := not_not.mpr hp
    rw [if_neg hnp, mul_zero, sub_zero]
    by_cases hmy : (m : ℝ) ≤ y
    · rw [if_pos hmy, sub_self]
      positivity
    · rw [if_neg hmy, mul_zero, sub_zero]
      push_neg at hmy
      have hm : (Λ m : ℝ) = Real.log m := ArithmeticFunction.vonMangoldt_apply_prime hp
      have hlog : Real.log y ≤ Real.log m := Real.log_le_log (by linarith) hmy.le
      rw [hm] at hΛ ⊢
      nlinarith [mul_le_mul_of_nonneg_right hlog hΛ]
  · rw [if_pos hp]
    split_ifs <;> nlinarith [sq_nonneg (Λ m : ℝ)]

/-- Lower bound: `∑_{m≤n} Λ(m)² ≥ log y · (ψ(n) - ∑_{m≤n, not prime} Λ(m) - (log 4 + 4) y)`. -/
theorem sum_vonMangoldt_sq_ge (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    Real.log y * (Chebyshev.psi n - ∑ m ∈ Icc 1 n with ¬ m.Prime, (Λ m : ℝ)
      - (Real.log 4 + 4) * y) ≤ ∑ m ∈ Icc 1 n, (Λ m : ℝ) ^ 2 := by
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Icc 1 n) => vonMangoldt_sq_ge m hy)
  have key : ∑ m ∈ Icc 1 n, (Real.log y * Λ m
        - Real.log y * (if ¬ m.Prime then (Λ m : ℝ) else 0)
        - Real.log y * (if (m : ℝ) ≤ y then (Λ m : ℝ) else 0))
      = Real.log y * ∑ m ∈ Icc 1 n, (Λ m : ℝ)
        - Real.log y * ∑ m ∈ Icc 1 n with ¬ m.Prime, (Λ m : ℝ)
        - Real.log y * ∑ m ∈ Icc 1 n with ((m : ℕ) : ℝ) ≤ y, (Λ m : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  have hQ := sum_le_y_le n (show (0 : ℝ) ≤ y by linarith)
  rw [key, sum_Icc_vonMangoldt_eq_psi] at hsum
  have h3 : Real.log y * ∑ m ∈ Icc 1 n with ((m : ℕ) : ℝ) ≤ y, (Λ m : ℝ)
      ≤ Real.log y * ((Real.log 4 + 4) * y) := mul_le_mul_of_nonneg_left hQ hl
  linarith [h3]

/-- Upper bound: `∑_{m≤n} Λ(m)² ≤ log n · ψ(n)`. -/
theorem sum_vonMangoldt_sq_le (n : ℕ) :
    ∑ m ∈ Icc 1 n, (Λ m : ℝ) ^ 2 ≤ Real.log n * Chebyshev.psi n := by
  rw [← sum_Icc_vonMangoldt_eq_psi, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hΛ : 0 ≤ (Λ m : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : (Λ m : ℝ) ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
  have h2 : Real.log m ≤ Real.log n :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2)
  nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2) hΛ]

/-- **`∑_{m=1}^{n} Λ(m)² = n log n + o(n log n)`**, from Mathlib's prime number theorem. -/
theorem vonMangoldtSqStatement_holds : VonMangoldtSqStatement := by
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ε 1 / 8 := ⟨_, rfl⟩
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 8 := by rw [hδdef]; linarith [min_le_right ε 1]
  have hδε : δ ≤ ε / 8 := by rw [hδdef]; linarith [min_le_left ε 1]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log 4 + 4 := ⟨_, rfl⟩
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    rw [hcdef]
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_psi_bounds hδ0
  obtain ⟨N₂, hN₂⟩ := eventually_nonprime_sum_le hδ0
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (hlog.eventually (eventually_ge_atTop (-(Real.log (δ / c)) / δ)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c / δ)))
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) 1), fun n hn => ?_⟩
  have hn' : max (max N₁ N₂) (max (max N₃ N₄) 1) ≤ n := hn
  simp only [max_le_iff] at hn'
  obtain ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn5⟩ := hn'
  obtain ⟨hP1, hP2⟩ := hN₁ n hn1
  have hNP := hN₂ n hn2
  have hL3 : -(Real.log (δ / c)) / δ ≤ Real.log n := hN₃ n hn3
  have hn4' : c / δ ≤ (n : ℝ) := hN₄ n hn4
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn5)
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = δ * n / c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by
    rw [hydef, le_div_iff₀ hc]
    rw [div_le_iff₀ hδ0] at hn4'
    linarith
  have hc' : c ≠ 0 := hc.ne'
  have hcy : c * y = δ * n := by
    rw [hydef]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hlogy : Real.log y = Real.log (δ / c) + Real.log n := by
    rw [hydef, show δ * (n : ℝ) / c = δ / c * n by ring]
    exact Real.log_mul (by positivity) hnpos.ne'
  have hℓ : (1 - δ) * Real.log n ≤ Real.log y := by
    rw [hlogy]
    have := (div_le_iff₀ hδ0).mp hL3
    linarith
  have hℓ0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlow := sum_vonMangoldt_sq_ge n hy1
  rw [← hcdef, hcy] at hlow
  have hmid : (1 - 3 * δ) * n ≤ Chebyshev.psi n
      - ∑ m ∈ Icc 1 n with ¬ m.Prime, (Λ m : ℝ) - δ * n := by
    linarith
  have h1 := mul_le_mul_of_nonneg_left hmid hℓ0
  have h2 : (1 - δ) * Real.log n * ((1 - 3 * δ) * n) ≤ Real.log y * ((1 - 3 * δ) * n) :=
    mul_le_mul_of_nonneg_right hℓ (mul_nonneg (by linarith) hnpos.le)
  have h3 : 0 ≤ δ ^ 2 * n * Real.log n := by positivity
  have h4 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg hnpos.le hL0
  have h5 := mul_le_mul_of_nonneg_right (show 4 * δ ≤ ε by linarith) h4
  have hup := sum_vonMangoldt_sq_le n
  have hup2 := mul_le_mul_of_nonneg_left hP2 hL0
  have h6 : 0 ≤ δ * ((n : ℝ) * Real.log n) := mul_nonneg hδ0.le h4
  rw [abs_le]
  constructor
  · linarith [hlow, h1, h2, h3, h5]
  · linarith [hup, hup2, h5, h6]

/-- `∑_{m=1}^{n} (Λ(m) - 1)² = ∑ Λ(m)² - 2 ∑ Λ(m) + n`. -/
theorem diagSum_eq (n : ℕ) : diagSum n
    = ∑ m ∈ Icc 1 n, (Λ m : ℝ) ^ 2 - 2 * ∑ m ∈ Icc 1 n, (Λ m : ℝ) + n := by
  have e : ∀ m ∈ Icc 1 n, ((Λ m : ℝ) - 1) ^ 2 = (Λ m : ℝ) ^ 2 - 2 * Λ m + 1 := by
    intro m _
    ring
  unfold diagSum
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp

/-- **`DiagonalStatement` holds**: `∑_{m=1}^{n} (Λ(m) - 1)² = n log n + o(n log n)`. -/
theorem diagonalStatement_holds : DiagonalStatement := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := vonMangoldtSqStatement_holds (ε / 2) (by positivity)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log 4 + 4 := ⟨_, rfl⟩
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    rw [hcdef]
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hlog.eventually (eventually_ge_atTop (2 * (2 * c + 1) / ε)))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hA := hN₁ n hn1
  have hL : 2 * (2 * c + 1) / ε ≤ Real.log n := hN₂ n hn2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hψ0 : 0 ≤ Chebyshev.psi n := by
    rw [← sum_Icc_vonMangoldt_eq_psi]
    exact Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hψ1 : Chebyshev.psi n ≤ c * n := by
    rw [hcdef]
    exact Chebyshev.psi_le_const_mul_self hn0
  have hεL : 2 * (2 * c + 1) ≤ ε * Real.log n := by
    have := (div_le_iff₀ hε).mp hL
    linarith
  have hk : 2 * (2 * c + 1) * n ≤ ε * Real.log n * n := mul_le_mul_of_nonneg_right hεL hn0
  have hcn : 0 ≤ c * n := mul_nonneg hc.le hn0
  rw [diagSum_eq, sum_Icc_vonMangoldt_eq_psi]
  rw [abs_le] at hA ⊢
  obtain ⟨hA1, hA2⟩ := hA
  constructor
  · linarith [hA1, hψ1, hk, hcn, hn0]
  · linarith [hA2, hψ0, hk, hcn, hn0]

/-- The backbone with `DiagonalStatement` discharged: for `0 < η < 1`, under RH (inside
`FNearOne`), the open hypothesis `AvgPairHyp η` and three named inputs give `F ≈ 1` on
`[1, 1 + η']` for every `η' ∈ (0, η)`. `GoldstonMontgomeryStatement` is unverified in its exact
discrete form, and `SingSeriesAvgStatement` needs `twinConst` to be the twin prime constant
(`TwinConst.lean`). Run 13 discharges `SingSeriesMeanStatement` too: see
`fNearOne_of_avgPair_two` in `SingSeriesMean.lean`. -/
theorem fNearOne_of_avgPair_three (hGM : GoldstonMontgomeryStatement)
    (hS : SingSeriesAvgStatement) (hM : SingSeriesMeanStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair hGM diagonalStatement_holds hS hM hη0 hη1 hP

end MPCClean

#print axioms MPCClean.sum_Icc_vonMangoldt_eq_psi
#print axioms MPCClean.eventually_psi_bounds
#print axioms MPCClean.eventually_nonprime_sum_le
#print axioms MPCClean.vonMangoldt_sq_ge
#print axioms MPCClean.sum_vonMangoldt_sq_ge
#print axioms MPCClean.sum_vonMangoldt_sq_le
#print axioms MPCClean.vonMangoldtSqStatement_holds
#print axioms MPCClean.diagSum_eq
#print axioms MPCClean.diagonalStatement_holds
#print axioms MPCClean.fNearOne_of_avgPair_three
