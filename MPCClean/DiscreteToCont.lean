import MPCClean.ContVarSmall

/-!
# Angle 13 step 8 (run 18): `DiscreteToContStatement` is a theorem

`DiscreteToContStatement` (`GMSplit.lean`) says: for `0 < η < 1`, the discrete, truncated,
integer-`H` variance asymptotic `VarianceAsymp η` (`Backbone.lean`) gives the continuous fixed-`h`
asymptotic `ContVarAsymp θ` for every `0 < θ < η/(1+η)`:

`J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy = hX log(X/h) + o(hX log X)`,
uniformly for real `h` with `(log X)⁻⁴ ≤ h ≤ X^θ`.

`ContVarSmall.lean` proves the part `h < 1` unconditionally (`contVarAsymp_small`). This file
proves the part `1 ≤ h ≤ X^θ` from `VarianceAsymp η` (`contVarAsymp_large`) and assembles the two
(`discreteToCont_holds`). Write `β = η/(1+η) < 1/2`.

1. Integer windows (`contVar_int_bound`): for natural `N ≥ N₁(δ)` and integer `1 ≤ H ≤ N^β`,
   `|J(N, H) - HN log(N/H)| ≤ 2δ HN log N`. This is `VarianceAsymp η` plus the edge-window bound
   `|V(N, H) - J(N, H)| ≤ 3H (H (log(N + H) + 1))²` (`EdgeWindows.lean`), which is
   `≤ 12 H³ log² N ≤ δ HN log N` because `H² ≤ N^{2β}` and `log N = o(N^{1-2β})`.
2. Real `h ≥ 1`, natural `N` (`contVar_nat_bound_of_int`): with `H = ⌊h⌋` and `f = h - H`,
   `J(N, h) = (1 - f) J(N, H) + f J(N, H + 1) + R` (`contVar_interp`, `GMSplit.lean`), where
   `|R| ≤ (4(log 4 + 4) + 3) N` by Chebyshev's bound (`interp_rem_bound`). The main terms combine
   to `hN log N - N Φ` with `Φ = (1 - f) H log H + f (H + 1) log(H + 1)`, and
   `|h log h - Φ| ≤ log(H + 1) + 1 ≤ 2h` (`interp_mul_log_bound`: `t log t` is increasing on
   `[1, ∞)` and `(t + 1) log(t + 1) - t log t ≤ log(t + 1) + 1`). So
   `|J(N, h) - hN log(N/h)| ≤ δ' hN log N + largeK · hN`.
3. Real `X` (`contVarAsymp_large`): the sandwich `J(⌊X⌋, h) ≤ J(X, h) ≤ J(⌊X⌋ + 1, h)`
   (`contVar_floor_sandwich`), and `⌊h⌋ + 1 ≤ X^θ + 1 ≤ (X/2)^β ≤ ⌊X⌋^β` for large `X`
   (`range_aux`, since `θ < β`).

Consequences: `fNearOne_of_avgPair_two_split` is the backbone with two unproved named inputs,
`SaffariVaughanStatement` and `GMConverseStatement`, besides RH (inside `FNearOne`) and the open
hypothesis `AvgPairHyp η`. Nothing here is new mathematics, and nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open Finset Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Elementary facts about `t log t` -/

/-- `t log t` is increasing on `[1, ∞)`. -/
theorem mul_log_le_mul_log {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a ≤ b * Real.log b :=
  mul_le_mul hab (Real.log_le_log (by linarith) hab) (Real.log_nonneg ha) (by linarith)

/-- `(t + 1) log(t + 1) - t log t ≤ log(t + 1) + 1` for `t > 0`. -/
theorem succ_mul_log_sub_le {t : ℝ} (ht : 0 < t) :
    (t + 1) * Real.log (t + 1) - t * Real.log t ≤ Real.log (t + 1) + 1 := by
  have h1 := log_le_sub_one_of_pos' (show 0 < (t + 1) / t by positivity)
  rw [Real.log_div (show t + 1 ≠ 0 by positivity) ht.ne'] at h1
  have h2 : t * ((t + 1) / t - 1) = 1 := by
    first
      | (field_simp; ring)
      | field_simp
      | (rw [mul_sub, mul_div_cancel₀ _ ht.ne']; ring)
  have h3 : t * (Real.log (t + 1) - Real.log t) ≤ t * ((t + 1) / t - 1) :=
    mul_le_mul_of_nonneg_left h1 ht.le
  linarith

/-- **The interpolation defect of `t log t`**: for `1 ≤ H ≤ h ≤ H + 1`,
`|h log h - ((1 - (h - H)) H log H + (h - H)(H + 1) log(H + 1))| ≤ log(H + 1) + 1`. -/
theorem interp_mul_log_bound {H h : ℝ} (hH : 1 ≤ H) (h0 : H ≤ h) (h1 : h ≤ H + 1) :
    |h * Real.log h - ((1 - (h - H)) * (H * Real.log H)
        + (h - H) * ((H + 1) * Real.log (H + 1)))| ≤ Real.log (H + 1) + 1 := by
  have m1 := mul_log_le_mul_log hH h0
  have m2 := mul_log_le_mul_log (le_trans hH h0) h1
  have d := succ_mul_log_sub_le (show 0 < H by linarith)
  have m3 := mul_log_le_mul_log hH (show H ≤ H + 1 by linarith)
  have k1 : 0 ≤ (h - H) * ((H + 1) * Real.log (H + 1) - H * Real.log H) :=
    mul_nonneg (by linarith) (by linarith)
  have k2 : (h - H) * ((H + 1) * Real.log (H + 1) - H * Real.log H)
      ≤ 1 * ((H + 1) * Real.log (H + 1) - H * Real.log H) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-! ## `ψ` at integers -/

theorem psiN_nonneg (k : ℕ) : 0 ≤ psiN k := by
  unfold psiN
  exact Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Chebyshev's bound at integers: `ψ(k) ≤ (log 4 + 4) k`. -/
theorem psiN_le (k : ℕ) : psiN k ≤ (Real.log 4 + 4) * k := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  rw [psi_eq_psiN, Nat.floor_natCast] at h
  exact h

/-- `∑_{n<N} Λ(n + H + 1) = ψ(N + H) - ψ(H)`. -/
theorem sum_range_vonMangoldt_shift (H N : ℕ) :
    ∑ n ∈ range N, (Λ (n + H + 1) : ℝ) = psiN (N + H) - psiN H := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + H = N + H + 1 by omega, psiN_succ]
    ring

/-! ## Step 2: real `h ≥ 1` at natural `N` -/

/-- The remainder in `contVar_interp` is `O(N)`: for `0 ≤ h` and `⌊h⌋ ≤ N`,
`|∑_{n<N} (2f(1 - f)(Λ(n + H + 1) - 1) + f(1 - f))| ≤ (4(log 4 + 4) + 3) N`. -/
theorem interp_rem_bound (h : ℝ) (hh : 0 ≤ h) (N : ℕ) (hHN : ⌊h⌋₊ ≤ N) :
    |∑ n ∈ range N, (2 * (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) * ((Λ (n + ⌊h⌋₊ + 1) : ℝ) - 1)
        + (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)))| ≤ (4 * (Real.log 4 + 4) + 3) * N := by
  have hf0 : 0 ≤ h - ⌊h⌋₊ := by linarith [Nat.floor_le hh]
  have hf1 : h - ⌊h⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one h]
  have hq0 : 0 ≤ (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) := mul_nonneg hf0 (by linarith)
  have hq1 : (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) ≤ 1 := by nlinarith
  have hterm : ∀ n ∈ range N,
      |2 * (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) * ((Λ (n + ⌊h⌋₊ + 1) : ℝ) - 1)
        + (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊))| ≤ 2 * (Λ (n + ⌊h⌋₊ + 1) : ℝ) + 3 := by
    intro n _
    have hΛ : 0 ≤ (Λ (n + ⌊h⌋₊ + 1) : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have e1 := mul_le_mul_of_nonneg_right hq1 hΛ
    have e2 := mul_nonneg hq0 hΛ
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ n ∈ range N, (2 * (Λ (n + ⌊h⌋₊ + 1) : ℝ) + 3)
      = 2 * (psiN (N + ⌊h⌋₊) - psiN ⌊h⌋₊) + 3 * N := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_vonMangoldt_shift, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hp1 := psiN_le (N + ⌊h⌋₊)
  have hp2 := psiN_nonneg ⌊h⌋₊
  have hc : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hNH : ((⌊h⌋₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hHN
  push_cast at hp1
  have hp3 : (Real.log 4 + 4) * ((N : ℝ) + ⌊h⌋₊) ≤ (Real.log 4 + 4) * (2 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum hterm) ?_)
  rw [hsum]
  linarith

/-- The constant `4(log 4 + 4) + 5` in the bound for real `h ≥ 1`. -/
noncomputable def largeK : ℝ := 4 * (Real.log 4 + 4) + 5

theorem largeK_pos : 0 < largeK := by
  unfold largeK
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

/-- **From integer windows to real `h ≥ 1`** at natural `N`: if `J(N, H)` and `J(N, H + 1)`
(`H = ⌊h⌋`, `H + 1 ≤ N`) are within `δ H N log N` and `δ (H + 1) N log N` of their main terms, then
`|J(N, h) - (hN log N - N h log h)| ≤ δ hN log N + largeK · hN`. -/
theorem contVar_nat_bound_of_int {δ : ℝ} (N : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hHN : ⌊h⌋₊ + 1 ≤ N)
    (hA : |contVar N (⌊h⌋₊ : ℝ) - (⌊h⌋₊ : ℝ) * N * Real.log (N / (⌊h⌋₊ : ℝ))|
      ≤ δ * (⌊h⌋₊ : ℝ) * N * Real.log N)
    (hB : |contVar N ((⌊h⌋₊ + 1 : ℕ) : ℝ)
        - ((⌊h⌋₊ + 1 : ℕ) : ℝ) * N * Real.log (N / ((⌊h⌋₊ + 1 : ℕ) : ℝ))|
      ≤ δ * ((⌊h⌋₊ + 1 : ℕ) : ℝ) * N * Real.log N) :
    |contVar N h - (h * N * Real.log N - N * (h * Real.log h))|
      ≤ δ * h * N * Real.log N + largeK * h * N := by
  have hI := contVar_interp h (by linarith) N
  have hR := interp_rem_bound h (by linarith) N (by omega)
  have hHh : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hhH : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
  have hH1 : (1 : ℝ) ≤ ⌊h⌋₊ := by
    have : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by exact_mod_cast hh)
    exact_mod_cast this
  have hNr : (⌊h⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hHN
  have hN : (0 : ℝ) < N := by linarith
  have hC := interp_mul_log_bound hH1 hHh hhH.le
  push_cast at hI hB
  have hHpos : (0 : ℝ) < ⌊h⌋₊ := by linarith
  rw [Real.log_div hN.ne' hHpos.ne'] at hA
  rw [Real.log_div hN.ne' (show ((⌊h⌋₊ : ℝ) + 1) ≠ 0 by positivity)] at hB
  have hf0 : 0 ≤ h - ⌊h⌋₊ := by linarith
  have hf1 : 0 ≤ 1 - (h - ⌊h⌋₊) := by linarith
  rw [abs_le] at hA hB hC hR
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hC1, hC2⟩ := hC
  obtain ⟨hR1, hR2⟩ := hR
  have pA1 := mul_le_mul_of_nonneg_left hA2 hf1
  have pA2 := mul_le_mul_of_nonneg_left hA1 hf1
  have pB1 := mul_le_mul_of_nonneg_left hB2 hf0
  have pB2 := mul_le_mul_of_nonneg_left hB1 hf0
  have pC1 := mul_le_mul_of_nonneg_left hC2 hN.le
  have pC2 := mul_le_mul_of_nonneg_left hC1 hN.le
  have hlogF : Real.log ((⌊h⌋₊ : ℝ) + 1) ≤ ⌊h⌋₊ := by
    have := log_le_sub_one_of_pos' (show (0 : ℝ) < (⌊h⌋₊ : ℝ) + 1 by linarith)
    linarith
  have pD : (N : ℝ) * (Real.log ((⌊h⌋₊ : ℝ) + 1) + 1) ≤ N * (2 * h) :=
    mul_le_mul_of_nonneg_left (by linarith) hN.le
  have hc : 0 ≤ 4 * (Real.log 4 + 4) + 3 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have pE : (4 * (Real.log 4 + 4) + 3) * (N : ℝ) * 1 ≤ (4 * (Real.log 4 + 4) + 3) * N * h :=
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc hN.le)
  unfold largeK
  rw [hI, abs_le]
  constructor <;> linarith

/-! ## Step 1: integer windows from `VarianceAsymp η` -/

/-- `log x = o(x^r)` for `r > 0`. -/
theorem isLittleO_log_rpow' {r : ℝ} (hr : 0 < r) :
    (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ r) := by
  first
    | exact isLittleO_log_rpow_atTop hr
    | exact Real.isLittleO_log_rpow_atTop hr

/-- **Integer windows**: from `VarianceAsymp η` and the edge-window bound, for natural
`N ≥ N₁(δ)` and integer `1 ≤ H ≤ N^{η/(1+η)}`, `|J(N, H) - HN log(N/H)| ≤ 2δ HN log N`. -/
theorem contVar_int_bound {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hV : VarianceAsymp η)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ H : ℕ, 1 ≤ H →
      (H : ℝ) ≤ (N : ℝ) ^ (η / (1 + η)) →
      |contVar N H - H * N * Real.log (N / H)| ≤ 2 * δ * H * N * Real.log N := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = η / (1 + η) := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos hη0 (by linarith)
  have hβ1 : β < 1 / 2 := by
    rw [hβ, div_lt_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  obtain ⟨x₀, hx₀⟩ := hV δ hδ
  rw [← hβ] at hx₀
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow' (show (0 : ℝ) < 1 - 2 * β by linarith)).def
      (show (0 : ℝ) < δ / 12 by linarith))
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, max y₁ y₂ ≤ N₂ := exists_nat_ge _
  refine ⟨max N₂ (max x₀ 1), fun N hN H hH hHN => ?_⟩
  have hN' : max N₂ (max x₀ 1) ≤ N := hN
  simp only [max_le_iff] at hN'
  obtain ⟨hNN₂, hNx₀, hN1⟩ := hN'
  have hNr : max y₁ y₂ ≤ (N : ℝ) := le_trans hN₂ (by exact_mod_cast hNN₂)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL2 : 2 ≤ Real.log N := hy₂ N (le_trans (le_max_right _ _) hNr)
  have hlogN : Real.log N ≤ δ / 12 * (N : ℝ) ^ (1 - 2 * β) := by
    have h1 := hy₁ N (le_trans (le_max_left _ _) hNr)
    simp only [Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.log N by linarith),
      abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * β) by positivity)] at h1
    exact h1
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hβN : (N : ℝ) ^ β ≤ N := by
    have h1 : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 : ℝ) := by
      first
        | exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
        | exact Real.monotone_rpow_of_base_ge_one hN1r (by linarith)
    rwa [Real.rpow_one] at h1
  have hHN' : H ≤ N := by exact_mod_cast le_trans hHN hβN
  have hHNr : (H : ℝ) ≤ N := le_trans hHN hβN
  -- the edge windows
  have hE := abs_primeVar_sub_contVar_le N H hH hHN'
  have hVa := hx₀ N hNx₀ H hH hHN
  have hLNH : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log N + 1 := by
    have h1 : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log (2 * N) :=
      Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at h1
    have h2 := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLNH0 : 0 ≤ Real.log ((N + H : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have q1 : (H : ℝ) * (Real.log ((N + H : ℕ) : ℝ) + 1) ≤ H * (2 * Real.log N) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0
  have q2 : 0 ≤ (H : ℝ) * (Real.log ((N + H : ℕ) : ℝ) + 1) := mul_nonneg hH0 (by linarith)
  have q3 := mul_le_mul q1 q1 q2 (le_trans q2 q1)
  have q4 := mul_le_mul_of_nonneg_left q3 (show (0 : ℝ) ≤ 3 * H by positivity)
  have hprod : (N : ℝ) ^ β * (N : ℝ) ^ β * (N : ℝ) ^ (1 - 2 * β) = N := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
      show β + β + (1 - 2 * β) = (1 : ℝ) by ring, Real.rpow_one]
  have hHH : (H : ℝ) * H ≤ (N : ℝ) ^ β * (N : ℝ) ^ β :=
    mul_le_mul hHN hHN hH0 (by positivity)
  have q5 : (H : ℝ) * H * Real.log N ≤ δ / 12 * N := by
    calc (H : ℝ) * H * Real.log N
        ≤ (N : ℝ) ^ β * (N : ℝ) ^ β * (δ / 12 * (N : ℝ) ^ (1 - 2 * β)) :=
          mul_le_mul hHH hlogN (by linarith) (by positivity)
      _ = δ / 12 * ((N : ℝ) ^ β * (N : ℝ) ^ β * (N : ℝ) ^ (1 - 2 * β)) := by ring
      _ = δ / 12 * N := by rw [hprod]
  have q6 : (H : ℝ) * Real.log N * (12 * ((H : ℝ) * H * Real.log N))
      ≤ (H : ℝ) * Real.log N * (12 * (δ / 12 * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hH0 (by linarith))
  rw [abs_le] at hE hVa ⊢
  obtain ⟨hE1, hE2⟩ := hE
  obtain ⟨hV1, hV2⟩ := hVa
  constructor <;> linarith

/-! ## Step 3: real `X` -/

/-- For `0 < θ < β ≤ 1` and all large `X`: `X^θ + 1 ≤ (X/2)^β`. -/
theorem range_aux {θ β : ℝ} (hθ0 : 0 < θ) (hθβ : θ < β) (hβ1 : β ≤ 1) :
    ∃ X₃ : ℝ, ∀ X ≥ X₃, X ^ θ + 1 ≤ (X / 2) ^ β := by
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < β - θ by linarith)).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max X₃ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have h4 : 4 ≤ X ^ (β - θ) := hX₃ X (le_trans (le_max_left _ _) hX)
  have hθ1 : 1 ≤ X ^ θ := Real.one_le_rpow hX1 hθ0.le
  have hsplit : X ^ β = X ^ θ * X ^ (β - θ) := by
    rw [← Real.rpow_add hX0]
    congr 1
    ring
  have h2β : (2 : ℝ) ^ β ≤ 2 := by
    have h1 : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) := by
      first
        | exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        | exact Real.monotone_rpow_of_base_ge_one (by norm_num) hβ1
    rwa [Real.rpow_one] at h1
  have h2β0 : 0 < (2 : ℝ) ^ β := by positivity
  rw [Real.div_rpow hX0.le (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ h2β0, hsplit]
  have k1 : (X ^ θ + 1) * 2 ^ β ≤ (X ^ θ + 1) * 2 := mul_le_mul_of_nonneg_left h2β (by linarith)
  have k2 : X ^ θ * 4 ≤ X ^ θ * X ^ (β - θ) := mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

/-- **Windows of length at least 1** (the `h ≥ 1` part of `ContVarAsymp θ`): for `0 < η < 1`,
`VarianceAsymp η` and `0 < θ < η/(1+η)`, for every `ε > 0` and all large real `X`,
`|J(X, h) - hX log(X/h)| ≤ ε hX log X` for every real `h` with `1 ≤ h ≤ X^θ`. -/
theorem contVarAsymp_large {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hV : VarianceAsymp η)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < η / (1 + η)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ h : ℝ, 1 ≤ h → h ≤ X ^ θ →
      |contVar X h - h * X * Real.log (X / h)| ≤ ε * h * X * Real.log X := by
  have hK := largeK_pos
  have hβ1 : η / (1 + η) ≤ 1 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  have hβ0 : 0 ≤ η / (1 + η) := div_nonneg hη0.le (by linarith)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 4) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_right _ _
  have hδε : δ ≤ ε / 4 := by rw [hδdef]; exact min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := contVar_int_bound hη0 hη1 hV hδ0
  obtain ⟨X₃, hX₃⟩ := range_aux hθ0 hθ hβ1
  obtain ⟨X₄, hX₄⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (2 * (6 + 2 * largeK) / ε) 1)))
  refine ⟨max (max ((N₁ : ℝ) + 1) X₃) (max X₄ 1), fun X hX h hh1 hhX => ?_⟩
  have hX' : max (max ((N₁ : ℝ) + 1) X₃) (max X₄ 1) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨⟨hXN, hXX₃⟩, hXX₄, hX1⟩ := hX'
  have hLmax : max (2 * (6 + 2 * largeK) / ε) 1 ≤ Real.log X := hX₄ X hXX₄
  have hL1 : 1 ≤ Real.log X := le_trans (le_max_right _ _) hLmax
  have hLK : 2 * (6 + 2 * largeK) / ε ≤ Real.log X := le_trans (le_max_left _ _) hLmax
  rw [div_le_iff₀ hε] at hLK
  have hX0 : 0 < X := by linarith
  have hLX : Real.log X ≤ X - 1 := log_le_sub_one_of_pos' hX0
  have hLpos : 0 < Real.log X := by linarith
  have hX2 : 2 ≤ X := by linarith
  have hh0 : 0 < h := by linarith
  -- the floor of `X`
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0.le
  have hN2 : X < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one X
  have hNN₁ : N₁ ≤ N := by rw [hNdef]; exact Nat.le_floor (by linarith)
  have hNpos : (1 : ℝ) ≤ N := by linarith
  have hNpos' : (0 : ℝ) < N := by linarith
  -- the window range
  have hrange := hX₃ X hXX₃
  have hfl : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hh0.le
  have hH1 : (⌊h⌋₊ : ℝ) + 1 ≤ (N : ℝ) ^ (η / (1 + η)) := by
    have a2 : (X / 2) ^ (η / (1 + η)) ≤ (N : ℝ) ^ (η / (1 + η)) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hβ0
    linarith
  have hH1' : (⌊h⌋₊ : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ (η / (1 + η)) := by
    have a3 : (N : ℝ) ^ (η / (1 + η)) ≤ ((N : ℝ) + 1) ^ (η / (1 + η)) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hβ0
    linarith
  have hNβ : (N : ℝ) ^ (η / (1 + η)) ≤ N := by
    have h1 : (N : ℝ) ^ (η / (1 + η)) ≤ (N : ℝ) ^ (1 : ℝ) := by
      first
        | exact Real.rpow_le_rpow_of_exponent_le hNpos hβ1
        | exact Real.monotone_rpow_of_base_ge_one hNpos hβ1
    rwa [Real.rpow_one] at h1
  have hHN : ⌊h⌋₊ + 1 ≤ N := by
    have : ((⌊h⌋₊ + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have hHN' : ⌊h⌋₊ + 1 ≤ N + 1 := by omega
  have hHge : 1 ≤ ⌊h⌋₊ := Nat.le_floor (by exact_mod_cast hh1)
  -- integer windows at `N` and `N + 1`
  have iA := hN₁ N hNN₁ ⌊h⌋₊ hHge (by linarith)
  have iB := hN₁ N hNN₁ (⌊h⌋₊ + 1) (by omega) (by push_cast; linarith)
  have iA' := hN₁ (N + 1) (by omega) ⌊h⌋₊ hHge (by push_cast; linarith)
  have iB' := hN₁ (N + 1) (by omega) (⌊h⌋₊ + 1) (by omega) (by push_cast; linarith)
  have bN := contVar_nat_bound_of_int (δ := 2 * δ) N h hh1 hHN iA iB
  have bN1 := contVar_nat_bound_of_int (δ := 2 * δ) (N + 1) h hh1 hHN' iA' iB'
  push_cast at bN1
  -- the sandwich
  obtain ⟨hsw1, hsw2⟩ := contVar_floor_sandwich h hh0.le X hX0.le
  rw [← hNdef] at hsw1 hsw2
  -- logarithms of `N`, `N + 1` and `X`
  have hlog2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLN0 : 0 ≤ Real.log N := Real.log_nonneg hNpos
  have hLNX : Real.log N ≤ Real.log X := Real.log_le_log hNpos' hN1
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log X + 1 := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at h1
    linarith
  have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLNl : Real.log X ≤ Real.log N + 1 := by
    have h1 : Real.log X ≤ Real.log (2 * N) := Real.log_le_log hX0 (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos'.ne'] at h1
    linarith
  have hlh : 0 ≤ Real.log h := Real.log_nonneg hh1
  have hφ : 0 ≤ h * Real.log h := mul_nonneg hh0.le hlh
  -- the upper bound
  have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (X + 1) * (Real.log X + 1) :=
    mul_le_mul (by linarith) hLN1 hLN1' (by linarith)
  have u1' : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ X * Real.log X + 2 * X := by linarith
  have U1 : h * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) ≤ h * (X * Real.log X + 2 * X) :=
    mul_le_mul_of_nonneg_left u1' hh0.le
  have U2 : 2 * δ * h * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1))
      ≤ 2 * δ * h * (X * Real.log X + 2 * X) :=
    mul_le_mul_of_nonneg_left u1' (by positivity)
  have U3 : largeK * h * ((N : ℝ) + 1) ≤ largeK * h * (X + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have U4 : 0 ≤ ((N : ℝ) + 1 - X) * (h * Real.log h) := mul_nonneg (by linarith) hφ
  -- the lower bound
  have l1 : (X - 1) * (Real.log X - 1) ≤ (N : ℝ) * Real.log N :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hNpos'.le
  have l1' : X * Real.log X - 2 * X ≤ (N : ℝ) * Real.log N := by linarith
  have L1 : h * (X * Real.log X - 2 * X) ≤ h * ((N : ℝ) * Real.log N) :=
    mul_le_mul_of_nonneg_left l1' hh0.le
  have l2 : (N : ℝ) * Real.log N ≤ X * Real.log X := mul_le_mul hN1 hLNX hLN0 hX0.le
  have L2 : 2 * δ * h * ((N : ℝ) * Real.log N) ≤ 2 * δ * h * (X * Real.log X) :=
    mul_le_mul_of_nonneg_left l2 (by positivity)
  have L3 : largeK * h * (N : ℝ) ≤ largeK * h * X :=
    mul_le_mul_of_nonneg_left hN1 (by positivity)
  have L4 : 0 ≤ (X - N) * (h * Real.log h) := mul_nonneg (by linarith) hφ
  -- comparison terms
  have hP0 : 0 ≤ h * X := mul_nonneg hh0.le hX0.le
  have g1 : h * X * δ ≤ h * X * 1 := mul_le_mul_of_nonneg_left hδ1 hP0
  have g2 : 0 ≤ h * X * δ := mul_nonneg hP0 hδ0.le
  have g3 : largeK * h * 1 ≤ largeK * h * X := mul_le_mul_of_nonneg_left hX1 (by positivity)
  have g4 : 0 ≤ largeK * h * X := by positivity
  have g5 : 0 ≤ h * X * (ε / 2 * Real.log X) :=
    mul_nonneg hP0 (mul_nonneg (by linarith) hLpos.le)
  have f1 : h * X * (2 * δ * Real.log X) ≤ h * X * (ε / 2 * Real.log X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hLpos.le) hP0
  have f2 : h * X * (6 + 2 * largeK) ≤ h * X * (ε / 2 * Real.log X) :=
    mul_le_mul_of_nonneg_left (by linarith) hP0
  have hmain : Real.log (X / h) = Real.log X - Real.log h := Real.log_div hX0.ne' hh0.ne'
  rw [hmain]
  rw [abs_le] at bN bN1 ⊢
  obtain ⟨bN1l, bN1u⟩ := bN1
  obtain ⟨bNl, bNu⟩ := bN
  constructor <;> linarith

/-! ## The assembly -/

/-- **`DiscreteToContStatement` holds** (run 18): `contVarAsymp_small` for `h < 1` and
`contVarAsymp_large` for `1 ≤ h ≤ X^θ`. -/
theorem discreteToCont_holds : DiscreteToContStatement := by
  intro η hη0 hη1 hV θ hθ0 hθ ε hε
  obtain ⟨X₁, hX₁⟩ := contVarAsymp_small hε
  obtain ⟨X₂, hX₂⟩ := contVarAsymp_large hη0 hη1 hV hθ0 hθ hε
  refine ⟨max X₁ X₂, fun X hX h hlo hhi => ?_⟩
  by_cases h1 : h < 1
  · exact hX₁ X (le_trans (le_max_left _ _) hX) h hlo h1
  · exact hX₂ X (le_trans (le_max_right _ _) hX) h (not_lt.mp h1) hhi

/-- **The backbone with two unproved named inputs**: under RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η`, `SaffariVaughanStatement` and `GMConverseStatement` give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_two_split (h2 : SaffariVaughanStatement)
    (h3 : GMConverseStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_split discreteToCont_holds h2 h3 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.mul_log_le_mul_log
#print axioms MPCClean.succ_mul_log_sub_le
#print axioms MPCClean.interp_mul_log_bound
#print axioms MPCClean.psiN_nonneg
#print axioms MPCClean.psiN_le
#print axioms MPCClean.sum_range_vonMangoldt_shift
#print axioms MPCClean.interp_rem_bound
#print axioms MPCClean.largeK_pos
#print axioms MPCClean.contVar_nat_bound_of_int
#print axioms MPCClean.isLittleO_log_rpow'
#print axioms MPCClean.contVar_int_bound
#print axioms MPCClean.range_aux
#print axioms MPCClean.contVarAsymp_large
#print axioms MPCClean.discreteToCont_holds
#print axioms MPCClean.fNearOne_of_avgPair_two_split
