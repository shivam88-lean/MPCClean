import Mathlib
import MPCClean.SVBlock

/-!
# Angle 13 step 51, SV3c (run 60): the coefficient sum, uniformly in the height

Run 60's `sq_block_zeroData` bounds the block mean square of the differenced truncated zero sum by
`4Y² · 5 · (π/2) · ∑_{γ∈Γ T} 8C |c±_γ|² log(|γ| + 3)`. This file bounds the sum on the right by
`C' δ log²(4/δ)`, uniformly in `T`, from the local count alone. No hypothesis about ζ.

* **Unit blocks** (`exists_blockInd_eq_one`, `le_sum_blockInd_mul`, `msum_sum_blockInd_eq`): a
  point `γ ∈ (u, u + J]` lies in a block `(u + i, u + i + 1]` with `i < J`, so a weight `g` that is at
  most `w_i` on that block satisfies `g(γ) ≤ ∑_{i<J} w_i 1_{(u+i, u+i+1]}(γ)`, and summing over `s`
  gives `∑_{i<J} w_i blockCount s (u + i)`.
* **A telescoping bound** (`logSq_telescope_step`, `sum_logSq_div_sq_from`): for `a ≥ 0`,
  `log²(a + 4)/(a + 1)² ≤ 2(φ(a) - φ(a + 1))` with `φ(a) = (log(a + 4) + 2)²/(a + 1)`, so
  `∑_{i<J} log²(m + i + 4)/(m + i + 1)² ≤ 2 (log(m + 4) + 2)²/(m + 1)` for `m ≥ 0`.
* **SV3c** (`coefSum_le`): if all points of `s` are positive, `blockCount s u ≤ C log(|u| + 2)`
  (`C ≥ 0`), `0 < δ ≤ 1`, and `|c_γ| ≤ 4δ`, `|c_γ| ≤ 12/(1 + |γ|)` for every `γ`, then
  `∑_{γ∈s} |c_γ|² log(|γ| + 3) ≤ 4736 C δ log²(4/δ)`. The split is at `N = ⌈1/δ⌉`: below it
  `|c|² ≤ 16δ²` and there are `≤ N C log(N + 2)` points; above it `|c|² ≤ 144/(1 + γ)²` and the
  telescoping bound applies.
* **For `c±`** (`coefSum_svCoefPlus_le`, `coefSum_svCoefMinus_le`): with `0 < ε ≤ min(δ, 1/2)`, run
  58's `norm_svCoefPlus_le_A`, `norm_svCoefMinus_le_A` and the `_B` bounds give the hypotheses.
* **SV3 on a block, uniform in `T`** (`sq_block_zeroData_uniform`): there is `K` such that for every
  height `T`, `0 < δ ≤ 1`, `0 < ε ≤ min(δ, 1/2)` and `Y > 0`,
  `∫_Y^{2Y} (D±Z_{Γ T}(y))² dy ≤ K δ Y² log²(4/δ)`.

On a block with `ε = √(δ/Y)`, `δY ≥ 1` gives `ε ≤ δ` and `Y ≥ 4δ` gives `ε ≤ 1/2`; that step is
left to the assembly SV4 and is not proved here. Classical (Saffari–Vaughan 1977, Part II), only
formalized; nothing here bears on `AvgPairHyp η`.
-/

open Finset
open scoped Real

namespace MPCClean

/-! ## Unit blocks -/

/-- A point `γ ∈ (u, u + J]` lies in a block `(u + i, u + i + 1]` with `i < J`. -/
theorem exists_blockInd_eq_one (γ u : ℝ) (J : ℕ) (h1 : u < γ) (h2 : γ ≤ u + J) :
    ∃ i ∈ range J, blockInd (u + i) γ = 1 := by
  have hx0 : 0 < γ - u := by linarith
  have hc1 : 0 < ⌈γ - u⌉₊ := Nat.ceil_pos.mpr hx0
  have hcJ : ⌈γ - u⌉₊ ≤ J := Nat.ceil_le.mpr (by linarith)
  refine ⟨⌈γ - u⌉₊ - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have hcast : ((⌈γ - u⌉₊ - 1 : ℕ) : ℝ) = (⌈γ - u⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hle := Nat.le_ceil (γ - u)
  have hlt := Nat.ceil_lt_add_one hx0.le
  unfold blockInd
  rw [hcast]
  exact if_pos ⟨by linarith, by linarith⟩

/-- **Pointwise block majorant**: if `γ ∈ (u, u + J]` and `g(γ) ≤ w_i` whenever `γ` lies in the
block `(u + i, u + i + 1]`, with `w ≥ 0`, then `g(γ) ≤ ∑_{i<J} w_i 1_{(u+i, u+i+1]}(γ)`. -/
theorem le_sum_blockInd_mul (γ u : ℝ) (J : ℕ) (h1 : u < γ) (h2 : γ ≤ u + J) (g : ℝ → ℝ)
    (w : ℕ → ℝ) (hw0 : ∀ i ∈ range J, 0 ≤ w i)
    (hgw : ∀ i ∈ range J, u + i < γ → γ ≤ u + i + 1 → g γ ≤ w i) :
    g γ ≤ ∑ i ∈ range J, w i * blockInd (u + i) γ := by
  obtain ⟨i, hi, hb⟩ := exists_blockInd_eq_one γ u J h1 h2
  have hcond : u + i < γ ∧ γ ≤ u + i + 1 := by
    unfold blockInd at hb
    split_ifs at hb with h
    · exact h
    · norm_num at hb
  calc g γ ≤ w i := hgw i hi hcond.1 hcond.2
    _ = w i * blockInd (u + i) γ := by rw [hb, mul_one]
    _ ≤ ∑ j ∈ range J, w j * blockInd (u + j) γ :=
        Finset.single_le_sum (f := fun j => w j * blockInd (u + j) γ)
          (fun j hj => mul_nonneg (hw0 j hj) (blockInd_nonneg _ _)) hi

/-- Summing the block majorant over `s`: `∑_{γ∈s} ∑_{i<J} w_i 1_{(u+i, u+i+1]}(γ) =
∑_{i<J} w_i blockCount s (u + i)`. -/
theorem msum_sum_blockInd_eq (s : Multiset ℝ) (u : ℝ) (J : ℕ) (w : ℕ → ℝ) :
    (s.map fun γ => ∑ i ∈ range J, w i * blockInd (u + i) γ).sum =
      ∑ i ∈ range J, w i * (blockCount s (u + i) : ℝ) := by
  rw [multiset_sum_map_finset_sum s J (fun i γ => w i * blockInd (u + i) γ)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Multiset.sum_map_mul_left, ← sum_map_blockInd s (u + i)]

/-! ## A telescoping bound with `log²` -/

theorem one_lt_log_four : 1 < Real.log 4 := by
  have h := Real.log_two_gt_d9
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [e]
  norm_num at h
  linarith

/-- `log²(a + 4)/(a + 1)² ≤ 2(φ(a) - φ(a + 1))` with `φ(a) = (log(a + 4) + 2)²/(a + 1)`, `a ≥ 0`. -/
theorem logSq_telescope_step (a : ℝ) (ha : 0 ≤ a) :
    Real.log (a + 4) ^ 2 / (a + 1) ^ 2 ≤
      2 * ((Real.log (a + 4) + 2) ^ 2 / (a + 1) - (Real.log (a + 5) + 2) ^ 2 / (a + 2)) := by
  have h1 : (0 : ℝ) < a + 1 := by linarith
  have h2 : (0 : ℝ) < a + 2 := by linarith
  have h4 : (0 : ℝ) < a + 4 := by linarith
  have h5 : (0 : ℝ) < a + 5 := by linarith
  have h1' : a + 1 ≠ 0 := h1.ne'
  have h2' : a + 2 ≠ 0 := h2.ne'
  have hL1 : 1 ≤ Real.log (a + 4) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ a + 4)
    linarith [one_lt_log_four]
  have hD0 : Real.log (a + 4) ≤ Real.log (a + 5) := Real.log_le_log h4 (by linarith)
  have hD1 : (a + 1) * (Real.log (a + 5) - Real.log (a + 4)) ≤ 1 := by
    rw [← Real.log_div h5.ne' h4.ne']
    have h3 := Real.log_le_sub_one_of_pos (div_pos h5 h4)
    have e : (a + 5) / (a + 4) - 1 = 1 / (a + 4) := by
      rw [div_sub_one h4.ne']
      congr 1
      ring
    have h6 : (a + 1) * (1 / (a + 4)) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ h4]
      linarith
    calc (a + 1) * Real.log ((a + 5) / (a + 4)) ≤ (a + 1) * (1 / (a + 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1.le
      _ ≤ 1 := h6
  set L := Real.log (a + 4) with hL
  set L' := Real.log (a + 5) with hL'
  have hk1 : 0 ≤ (1 - (a + 1) * (L' - L)) * (4 * (L + 2) * (a + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h1.le)
  have hk2 : 0 ≤ (1 - (a + 1) * (L' - L)) * (1 + (a + 1) * (L' - L)) :=
    mul_nonneg (by linarith) (add_nonneg zero_le_one (mul_nonneg h1.le (by linarith)))
  have hk3 : 0 ≤ a * L ^ 2 := mul_nonneg ha (sq_nonneg L)
  have hk4 : 0 ≤ a * (L - 1) := mul_nonneg ha (by linarith)
  have key : L ^ 2 * (a + 2) ≤
      2 * ((L + 2) ^ 2 * (a + 1) * (a + 2) - (L' + 2) ^ 2 * (a + 1) ^ 2) := by
    nlinarith [hk1, hk2, hk3, hk4, hL1, ha]
  have e : 2 * ((L + 2) ^ 2 / (a + 1) - (L' + 2) ^ 2 / (a + 2)) - L ^ 2 / (a + 1) ^ 2 =
      (2 * ((L + 2) ^ 2 * (a + 1) * (a + 2) - (L' + 2) ^ 2 * (a + 1) ^ 2) - L ^ 2 * (a + 2)) /
        ((a + 1) ^ 2 * (a + 2)) := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hnn : 0 ≤ (2 * ((L + 2) ^ 2 * (a + 1) * (a + 2) - (L' + 2) ^ 2 * (a + 1) ^ 2) -
      L ^ 2 * (a + 2)) / ((a + 1) ^ 2 * (a + 2)) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- `∑_{i<J} log²(m + i + 4)/(m + i + 1)² ≤ 2 (log(m + 4) + 2)²/(m + 1)` for `m ≥ 0`. -/
theorem sum_logSq_div_sq_from (m : ℝ) (hm : 0 ≤ m) (J : ℕ) :
    ∑ i ∈ range J, Real.log (m + i + 4) ^ 2 / (m + i + 1) ^ 2 ≤
      2 * ((Real.log (m + 4) + 2) ^ 2 / (m + 1)) := by
  have aux : ∀ K : ℕ, ∑ i ∈ range K, Real.log (m + i + 4) ^ 2 / (m + i + 1) ^ 2 ≤
      2 * ((Real.log (m + 4) + 2) ^ 2 / (m + 1) -
        (Real.log (m + K + 4) + 2) ^ 2 / (m + K + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hc4 : m + ((K + 1 : ℕ) : ℝ) + 4 = m + K + 5 := by push_cast; ring
      have hc1 : m + ((K + 1 : ℕ) : ℝ) + 1 = m + K + 2 := by push_cast; ring
      rw [hc4, hc1]
      have e := logSq_telescope_step (m + K) (by positivity)
      linarith
  have h := aux J
  have hpos : 0 ≤ (Real.log (m + J + 4) + 2) ^ 2 / (m + J + 1) := by positivity
  linarith

/-! ## SV3c: the coefficient sum -/

/-- The numerical step of SV3c: with `1/δ ≤ N < 1/δ + 1`,
`N · 16δ² log(N + 3) · C log(N + 2) + 144 C · 2 (log(N + 4) + 2)²/(N + 1) ≤ 4736 C δ log²(4/δ)`. -/
theorem coefSum_numeric {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC0 : 0 ≤ C) (N : ℕ)
    (hN1 : 1 / δ ≤ N) (hN2 : (N : ℝ) < 1 / δ + 1) :
    (N : ℝ) * (16 * δ ^ 2 * Real.log (N + 3)) * (C * Real.log (N + 2)) +
        144 * C * (2 * ((Real.log (N + 4) + 2) ^ 2 / (N + 1))) ≤
      4736 * C * δ * Real.log (4 / δ) ^ 2 := by
  have ht1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hN0 : (1 : ℝ) ≤ N := le_trans ht1 hN1
  have hN2δ : (N : ℝ) ≤ 2 / δ := by
    have e : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
    linarith
  have hsq : (N : ℝ) + 4 ≤ (4 / δ) ^ 2 := by
    have e : (4 / δ) ^ 2 = 16 * (1 / δ) ^ 2 := by ring
    rw [e]
    nlinarith [ht1, hN2]
  have hΛ2 : Real.log ((N : ℝ) + 4) ≤ 2 * Real.log (4 / δ) := by
    calc Real.log ((N : ℝ) + 4) ≤ Real.log ((4 / δ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (4 / δ) := by rw [Real.log_pow]; norm_num
  have hl3 : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log (4 / δ) :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) hΛ2
  have hl2 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log (4 / δ) :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) hΛ2
  have hΛ1 : 1 ≤ Real.log (4 / δ) := by
    have h4 : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have := Real.log_le_log (by norm_num) h4
    linarith [one_lt_log_four]
  have hlog3 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log ((N : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hΛ0 : 0 ≤ Real.log (4 / δ) := by linarith
  -- the first term
  have hA1 : 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) ≤ 16 * δ ^ 2 * (2 * Real.log (4 / δ)) :=
    mul_le_mul_of_nonneg_left hl3 (by positivity)
  have hA2 : (N : ℝ) * (16 * δ ^ 2 * Real.log ((N : ℝ) + 3)) ≤
      2 / δ * (16 * δ ^ 2 * (2 * Real.log (4 / δ))) :=
    mul_le_mul hN2δ hA1 (mul_nonneg (by positivity) hlog3) (by positivity)
  have hA3 : (N : ℝ) * (16 * δ ^ 2 * Real.log ((N : ℝ) + 3)) * (C * Real.log ((N : ℝ) + 2)) ≤
      2 / δ * (16 * δ ^ 2 * (2 * Real.log (4 / δ))) * (C * (2 * Real.log (4 / δ))) :=
    mul_le_mul hA2 (mul_le_mul_of_nonneg_left hl2 hC0) (mul_nonneg hC0 hlog2)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
  have hδne : δ ≠ 0 := hδ0.ne'
  have hδδ : 2 / δ * δ ^ 2 = 2 * δ := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hA4 : 2 / δ * (16 * δ ^ 2 * (2 * Real.log (4 / δ))) * (C * (2 * Real.log (4 / δ))) =
      128 * C * δ * Real.log (4 / δ) ^ 2 := by
    calc 2 / δ * (16 * δ ^ 2 * (2 * Real.log (4 / δ))) * (C * (2 * Real.log (4 / δ)))
        = (2 / δ * δ ^ 2) * (64 * C * Real.log (4 / δ) ^ 2) := by ring
      _ = (2 * δ) * (64 * C * Real.log (4 / δ) ^ 2) := by rw [hδδ]
      _ = 128 * C * δ * Real.log (4 / δ) ^ 2 := by ring
  -- the second term
  have hB1 : Real.log ((N : ℝ) + 4) + 2 ≤ 4 * Real.log (4 / δ) := by linarith
  have hB2 : (Real.log ((N : ℝ) + 4) + 2) ^ 2 ≤ (4 * Real.log (4 / δ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hB1 2
  have hNδ : 1 ≤ δ * ((N : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hN1 hδ0.le
    rw [mul_one_div_cancel hδ0.ne'] at h
    nlinarith
  have hB3 : (Real.log ((N : ℝ) + 4) + 2) ^ 2 / ((N : ℝ) + 1) ≤
      (4 * Real.log (4 / δ)) ^ 2 * δ := by
    rw [div_le_iff₀ (by positivity)]
    have hX : 0 ≤ (4 * Real.log (4 / δ)) ^ 2 := sq_nonneg _
    calc (Real.log ((N : ℝ) + 4) + 2) ^ 2 ≤ (4 * Real.log (4 / δ)) ^ 2 := hB2
      _ = (4 * Real.log (4 / δ)) ^ 2 * 1 := by ring
      _ ≤ (4 * Real.log (4 / δ)) ^ 2 * (δ * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hNδ hX
      _ = (4 * Real.log (4 / δ)) ^ 2 * δ * ((N : ℝ) + 1) := by ring
  have hB4 : 144 * C * (2 * ((Real.log ((N : ℝ) + 4) + 2) ^ 2 / ((N : ℝ) + 1))) ≤
      144 * C * (2 * ((4 * Real.log (4 / δ)) ^ 2 * δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB3 (by norm_num)) (by positivity)
  have hB5 : 144 * C * (2 * ((4 * Real.log (4 / δ)) ^ 2 * δ)) =
      4608 * C * δ * Real.log (4 / δ) ^ 2 := by ring
  linarith

/-- **SV3c**: if every point of `s` is positive, `blockCount s u ≤ C log(|u| + 2)` (`C ≥ 0`),
`0 < δ ≤ 1`, and `|c_γ| ≤ 4δ`, `|c_γ| ≤ 12/(1 + |γ|)` for every `γ`, then
`∑_{γ∈s} |c_γ|² log(|γ| + 3) ≤ 4736 C δ log²(4/δ)`. -/
theorem coefSum_le (s : Multiset ℝ) (hs : ∀ γ ∈ s, 0 < γ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (c : ℝ → ℂ) (hcA : ∀ γ, ‖c γ‖ ≤ 4 * δ) (hcB : ∀ γ, ‖c γ‖ ≤ 12 / (1 + |γ|)) :
    (s.map fun γ => ‖c γ‖ ^ 2 * Real.log (|γ| + 3)).sum ≤ 4736 * C * δ * Real.log (4 / δ) ^ 2 := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1 / δ⌉₊ := ⟨_, rfl⟩
  have hN1 : 1 / δ ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) < 1 / δ + 1 := by rw [hNdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨J, hJ⟩ := exists_nat_bound s 0
  -- the two weights are `16 δ² log(N + 3)` (blocks below `N`) and
  -- `144 log(N + i + 4)/(N + i + 1)²` (the block `(N + i, N + i + 1]`)
  have hw₁0 : ∀ i ∈ range N, (0 : ℝ) ≤ 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) := fun i _ =>
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hw₂0 : ∀ i ∈ range J,
      (0 : ℝ) ≤ 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 := fun i _ => by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity)
  -- the pointwise majorant
  have hpt : ∀ γ ∈ s, ‖c γ‖ ^ 2 * Real.log (|γ| + 3) ≤
      (∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * blockInd (0 + i) γ) +
        ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
          blockInd ((N : ℝ) + i) γ := by
    intro γ hγ
    have hγ0 := hs γ hγ
    have habs : |γ| = γ := abs_of_pos hγ0
    have hγJ : γ < J := by
      have := hJ γ hγ
      rw [sub_zero, habs] at this
      exact this
    have hS1 : 0 ≤ ∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * blockInd (0 + i) γ :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw₁0 i hi) (blockInd_nonneg _ _)
    have hS2 : 0 ≤ ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
        blockInd ((N : ℝ) + i) γ :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw₂0 i hi) (blockInd_nonneg _ _)
    have hlog0 : 0 ≤ Real.log (γ + 3) := Real.log_nonneg (by linarith)
    rcases le_or_gt γ (N : ℝ) with hle | hgt
    · have h := le_sum_blockInd_mul γ 0 N (by linarith) (by linarith)
        (fun γ => ‖c γ‖ ^ 2 * Real.log (|γ| + 3))
        (fun _ => 16 * δ ^ 2 * Real.log ((N : ℝ) + 3)) hw₁0 (fun i _ _ _ => by
          show ‖c γ‖ ^ 2 * Real.log (|γ| + 3) ≤ 16 * δ ^ 2 * Real.log ((N : ℝ) + 3)
          rw [habs]
          have hc2 : ‖c γ‖ ^ 2 ≤ (4 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcA γ) 2
          have hl : Real.log (γ + 3) ≤ Real.log ((N : ℝ) + 3) :=
            Real.log_le_log (by linarith) (by linarith)
          calc ‖c γ‖ ^ 2 * Real.log (γ + 3) ≤ (4 * δ) ^ 2 * Real.log ((N : ℝ) + 3) :=
                mul_le_mul hc2 hl hlog0 (sq_nonneg _)
            _ = 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) := by ring)
      linarith
    · have h := le_sum_blockInd_mul γ (N : ℝ) J hgt (by linarith)
        (fun γ => ‖c γ‖ ^ 2 * Real.log (|γ| + 3))
        (fun i => 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2) hw₂0
        (fun i _ hi1 hi2 => by
          show ‖c γ‖ ^ 2 * Real.log (|γ| + 3) ≤
            144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2
          rw [habs]
          have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hpos : (0 : ℝ) < (N : ℝ) + i + 1 := by linarith
          have hcB' : ‖c γ‖ ≤ 12 / (1 + γ) := by
            have h := hcB γ
            rwa [habs] at h
          have hdiv : 12 / (1 + γ) ≤ 12 / ((N : ℝ) + i + 1) :=
            div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
          have hc2 : ‖c γ‖ ^ 2 ≤ (12 / ((N : ℝ) + i + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hcB'.trans hdiv) 2
          have hl : Real.log (γ + 3) ≤ Real.log ((N : ℝ) + i + 4) :=
            Real.log_le_log (by linarith) (by linarith)
          calc ‖c γ‖ ^ 2 * Real.log (γ + 3)
              ≤ (12 / ((N : ℝ) + i + 1)) ^ 2 * Real.log ((N : ℝ) + i + 4) :=
                mul_le_mul hc2 hl hlog0 (sq_nonneg _)
            _ = 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 := by
                rw [div_pow]
                ring)
      linarith
  -- summing
  have hsum1 : ∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (blockCount s (0 + i) : ℝ) ≤
      (N : ℝ) * (16 * δ ^ 2 * Real.log ((N : ℝ) + 3)) * (C * Real.log ((N : ℝ) + 2)) := by
    have hb : ∀ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (blockCount s (0 + i) : ℝ) ≤
        16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (C * Real.log ((N : ℝ) + 2)) := by
      intro i hi
      have hiN : (i : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hbc : (blockCount s (0 + i) : ℝ) ≤ C * Real.log ((N : ℝ) + 2) := by
        refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        rw [zero_add, abs_of_nonneg hi0]
        exact Real.log_le_log (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left hbc (hw₁0 i hi)
    calc ∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (blockCount s (0 + i) : ℝ)
        ≤ ∑ _i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (C * Real.log ((N : ℝ) + 2)) :=
          Finset.sum_le_sum hb
      _ = (N : ℝ) * (16 * δ ^ 2 * Real.log ((N : ℝ) + 3)) * (C * Real.log ((N : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsum2 : ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
        (blockCount s ((N : ℝ) + i) : ℝ) ≤
      144 * C * (2 * ((Real.log ((N : ℝ) + 4) + 2) ^ 2 / ((N : ℝ) + 1))) := by
    have hb : ∀ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
          (blockCount s ((N : ℝ) + i) : ℝ) ≤
        144 * C * (Real.log ((N : ℝ) + i + 4) ^ 2 / ((N : ℝ) + i + 1) ^ 2) := by
      intro i hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hbc : (blockCount s ((N : ℝ) + i) : ℝ) ≤ C * Real.log ((N : ℝ) + i + 4) := by
        refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) + i)]
        exact Real.log_le_log (by linarith) (by linarith)
      calc 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
            (blockCount s ((N : ℝ) + i) : ℝ)
          ≤ 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
            (C * Real.log ((N : ℝ) + i + 4)) := mul_le_mul_of_nonneg_left hbc (hw₂0 i hi)
        _ = 144 * C * (Real.log ((N : ℝ) + i + 4) ^ 2 / ((N : ℝ) + i + 1) ^ 2) := by ring
    calc ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
          (blockCount s ((N : ℝ) + i) : ℝ)
        ≤ ∑ i ∈ range J, 144 * C * (Real.log ((N : ℝ) + i + 4) ^ 2 / ((N : ℝ) + i + 1) ^ 2) :=
          Finset.sum_le_sum hb
      _ = 144 * C * ∑ i ∈ range J, Real.log ((N : ℝ) + i + 4) ^ 2 / ((N : ℝ) + i + 1) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 144 * C * (2 * ((Real.log ((N : ℝ) + 4) + 2) ^ 2 / ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (sum_logSq_div_sq_from (N : ℝ) hN0 J) (by positivity)
  have hnum := coefSum_numeric hδ0 hδ1 hC0 N hN1 hN2
  calc (s.map fun γ => ‖c γ‖ ^ 2 * Real.log (|γ| + 3)).sum
      ≤ (s.map fun γ =>
          (∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * blockInd (0 + i) γ) +
            ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
              blockInd ((N : ℝ) + i) γ).sum :=
        Multiset.sum_map_le_sum_map _ _ hpt
    _ = (s.map fun γ =>
          ∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * blockInd (0 + i) γ).sum +
          (s.map fun γ => ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) /
            ((N : ℝ) + i + 1) ^ 2 * blockInd ((N : ℝ) + i) γ).sum :=
        Multiset.sum_map_add
    _ = ∑ i ∈ range N, 16 * δ ^ 2 * Real.log ((N : ℝ) + 3) * (blockCount s (0 + i) : ℝ) +
          ∑ i ∈ range J, 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2 *
            (blockCount s ((N : ℝ) + i) : ℝ) := by
        rw [msum_sum_blockInd_eq s 0 N (fun _ => 16 * δ ^ 2 * Real.log ((N : ℝ) + 3)),
          msum_sum_blockInd_eq s (N : ℝ) J
            (fun i => 144 * Real.log ((N : ℝ) + i + 4) / ((N : ℝ) + i + 1) ^ 2)]
    _ ≤ 4736 * C * δ * Real.log (4 / δ) ^ 2 := by linarith

/-! ## SV3c for `c±` and SV3 on a block, uniformly in the height -/

/-- **SV3c for `c⁺`**: for `0 < δ ≤ 1` and `0 < ε ≤ min(δ, 1/2)`,
`∑_{γ∈s} |c⁺_γ|² log(|γ| + 3) ≤ 4736 C δ log²(4/δ)`. -/
theorem coefSum_svCoefPlus_le (s : Multiset ℝ) (hs : ∀ γ ∈ s, 0 < γ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ) (hε1 : ε ≤ 1 / 2) :
    (s.map fun γ => ‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum ≤
      4736 * C * δ * Real.log (4 / δ) ^ 2 :=
  coefSum_le s hs hC0 hC hδ0 hδ1 (fun γ => svCoefPlus γ δ ε)
    (fun γ => (norm_svCoefPlus_le_A γ hδ0.le hε0 hε1).trans (by linarith))
    (fun γ => norm_svCoefPlus_le_B γ hδ0.le hδ1 hε0 hε1)

/-- **SV3c for `c⁻`**: the same bound with `c⁻_γ`. -/
theorem coefSum_svCoefMinus_le (s : Multiset ℝ) (hs : ∀ γ ∈ s, 0 < γ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ) (hε1 : ε ≤ 1 / 2) :
    (s.map fun γ => ‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum ≤
      4736 * C * δ * Real.log (4 / δ) ^ 2 :=
  coefSum_le s hs hC0 hC hδ0 hδ1 (fun γ => svCoefMinus γ δ ε)
    (fun γ => (norm_svCoefMinus_le_A γ hε0 hεδ).trans (by linarith))
    (fun γ => norm_svCoefMinus_le_B γ hδ0.le hδ1 hε0 hε1)

/-- `∑_{γ∈s} 8C a_γ ≤ 8C · B` from `∑_{γ∈s} a_γ ≤ B` (`C ≥ 0`). -/
theorem msum_eight_mul_le (s : Multiset ℝ) (f : ℝ → ℝ) {C B : ℝ} (hC0 : 0 ≤ C)
    (h : (s.map f).sum ≤ B) : (s.map fun γ => 8 * C * f γ).sum ≤ 8 * C * B := by
  rw [Multiset.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **SV3 on a block for the zero data, uniformly in the height**: there is `K` such that for
every `T`, `0 < δ ≤ 1`, `0 < ε ≤ min(δ, 1/2)` and `Y > 0`,
`∫_Y^{2Y} (D±Z_{Γ T}(y))² dy ≤ K δ Y² log²(4/δ)`. No hypothesis about ζ. -/
theorem sq_block_zeroData_uniform (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T δ ε Y : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ δ → ε ≤ 1 / 2 → 0 < Y →
      ∫ y in Y..2 * Y, svDplus (fun x => psiOneZeroSum (Γ T) x) δ ε y ^ 2 ≤
          K * δ * Y ^ 2 * Real.log (4 / δ) ^ 2 ∧
        ∫ y in Y..2 * Y, svDminus (fun x => psiOneZeroSum (Γ T) x) δ ε y ^ 2 ≤
          K * δ * Y ^ 2 * Real.log (4 / δ) ^ 2 := by
  obtain ⟨C, hC0, hblk⟩ := sq_block_zeroData Γ hΓ
  obtain ⟨C₀, hC₀⟩ := localZeroCount_holds Γ hΓ
  have hC'0 : 0 ≤ max C₀ 0 := le_max_right _ _
  refine ⟨4 * 5 * (π / 2) * (8 * C * (4736 * max C₀ 0)),
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hC'0)),
    fun T δ ε Y hδ0 hδ1 hε0 hεδ hε1 hY => ?_⟩
  have hcount : ∀ u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C₀ 0 * Real.log (|u| + 2) := by
    intro u
    refine (hC₀ T u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.log_nonneg (by linarith [abs_nonneg u])
  have hpos : ∀ γ ∈ Γ T, 0 < γ := fun γ hγ => mem_zeroData_pos (hΓ T) hγ
  obtain ⟨h1, h2⟩ := hblk T δ ε Y hδ0.le hε0 (by linarith) hY
  have hP := msum_eight_mul_le (Γ T) (fun γ => ‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)) hC0
    (coefSum_svCoefPlus_le (Γ T) hpos hC'0 hcount hδ0 hδ1 hε0 hεδ hε1)
  have hM := msum_eight_mul_le (Γ T) (fun γ => ‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)) hC0
    (coefSum_svCoefMinus_le (Γ T) hpos hC'0 hcount hδ0 hδ1 hε0 hεδ hε1)
  have e1 : ((Γ T).map fun γ => 8 * C * ‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum =
      ((Γ T).map fun γ => 8 * C * (‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3))).sum := by
    congr 1
    exact Multiset.map_congr rfl (fun γ _ => by ring)
  have e2 : ((Γ T).map fun γ => 8 * C * ‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum =
      ((Γ T).map fun γ => 8 * C * (‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3))).sum := by
    congr 1
    exact Multiset.map_congr rfl (fun γ _ => by ring)
  have hY2 : 0 ≤ 4 * Y ^ 2 := by positivity
  have hfin : ∀ S : ℝ, S ≤ 8 * C * (4736 * max C₀ 0 * δ * Real.log (4 / δ) ^ 2) →
      4 * Y ^ 2 * (5 * (π / 2 * S)) ≤
        4 * 5 * (π / 2) * (8 * C * (4736 * max C₀ 0)) * δ * Y ^ 2 * Real.log (4 / δ) ^ 2 := by
    intro S hS
    have h3 : 4 * Y ^ 2 * (5 * (π / 2 * S)) ≤
        4 * Y ^ 2 * (5 * (π / 2 * (8 * C * (4736 * max C₀ 0 * δ * Real.log (4 / δ) ^ 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by norm_num)) hY2
    calc 4 * Y ^ 2 * (5 * (π / 2 * S))
        ≤ 4 * Y ^ 2 * (5 * (π / 2 * (8 * C * (4736 * max C₀ 0 * δ * Real.log (4 / δ) ^ 2)))) := h3
      _ = 4 * 5 * (π / 2) * (8 * C * (4736 * max C₀ 0)) * δ * Y ^ 2 * Real.log (4 / δ) ^ 2 := by
          ring
  refine ⟨h1.trans (hfin _ ?_), h2.trans (hfin _ ?_)⟩
  · rw [e1]
    exact hP
  · rw [e2]
    exact hM

end MPCClean

#print axioms MPCClean.exists_blockInd_eq_one
#print axioms MPCClean.le_sum_blockInd_mul
#print axioms MPCClean.msum_sum_blockInd_eq
#print axioms MPCClean.one_lt_log_four
#print axioms MPCClean.logSq_telescope_step
#print axioms MPCClean.sum_logSq_div_sq_from
#print axioms MPCClean.coefSum_numeric
#print axioms MPCClean.coefSum_le
#print axioms MPCClean.coefSum_svCoefPlus_le
#print axioms MPCClean.coefSum_svCoefMinus_le
#print axioms MPCClean.msum_eight_mul_le
#print axioms MPCClean.sq_block_zeroData_uniform
