import MPCClean.ZeroCounting

/-!
# Run 30, toward `TruncationStatement`: decay of Cauchy sums away from the points

`TruncationStatement` (G1) compares `F(x, T) = (2/π) ∫_ℝ |S_T|²` with `(2/π) ∫₀ᵀ |Z|²`. Its error
terms need Cauchy sums that *decay* with the distance between `t` and the points summed over: the
zeros above `T` seen from `t ≤ T`, the reflected zeros `-γ` seen from `t ≥ 0`, and `S_T(t)` for
`t ∉ [0, T]`. The uniform bound of `ZeroCounting.lean` does not decay. Here, given the same block
counts `≤ C log(|u| + 2)`:

* `exists_block`: every `γ` lies in a block `(t + j, t + j + 1]` or `(t - j - 1, t - j]` with
  `j ≤ |γ - t| ≤ j + 1`.
* `cauchy_le_blocks_from`: if `m + 1 ≤ |γ - t| < m + J`, only the blocks with index `j ≥ m` are
  needed.
* Shifted telescoping sums: `∑_{i<J} 1/(1 + (m + i)²) ≤ 4/(m + 1)` and
  `∑_{i<J} log(m + i + 2)/(1 + (m + i)²) ≤ 4 (log(m + 1) + 2)/(m + 1)`.
* `cauchySum_le_of_blockCount_far`: if every point of `s` is at distance `≥ m + 1` from `t`, then
  `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 8 C (log(|t| + 2) + log(m + 1) + 2)/(m + 1)`.

Standard: routine unit-block summation from the local count `N(u + 1) - N(u) ≪ log(|u| + 2)`, the
estimate behind the tails and cross terms of Goldston's eq. 4.4 (Montgomery 1973). Davenport ch. 15
goes the other way (the `m = 0` sum from the partial fractions of `ζ'/ζ`, then the local count);
the `m`-decay form is not stated there. Applied to `TruncationStatement` in run 31
(`TruncationProof.lean`, through `cauchySum_le_of_blockCount_dist`); nothing here bears on
`AvgPairHyp η`.
-/

open Finset

namespace MPCClean

/-- Every `γ` lies in a block at index `j` from `t`, with `j ≤ |γ - t| ≤ j + 1`. -/
theorem exists_block (t γ : ℝ) : ∃ j : ℕ, (j : ℝ) ≤ |γ - t| ∧ |γ - t| ≤ (j : ℝ) + 1 ∧
    (blockInd (t + j) γ = 1 ∨ blockInd (t - j - 1) γ = 1) := by
  rcases lt_or_ge t γ with h | h
  · have hx0 : 0 < γ - t := by linarith
    have hc : 0 < ⌈γ - t⌉₊ := Nat.ceil_pos.mpr hx0
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈γ - t⌉₊ = j + 1 := ⟨⌈γ - t⌉₊ - 1, by omega⟩
    have hjx : (j : ℝ) < γ - t := Nat.lt_ceil.mp (by omega)
    have hxj : γ - t ≤ (j : ℝ) + 1 := by
      have h0 := Nat.le_ceil (γ - t)
      rw [hj] at h0
      push_cast at h0
      exact h0
    have habs : |γ - t| = γ - t := abs_of_pos hx0
    refine ⟨j, by linarith, by linarith, Or.inl ?_⟩
    have hb : t + (j : ℝ) < γ ∧ γ ≤ t + j + 1 := ⟨by linarith, by linarith⟩
    unfold blockInd
    exact if_pos hb
  · have hx0 : 0 ≤ t - γ := by linarith
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌊t - γ⌋₊ := ⟨_, rfl⟩
    have hjx : (j : ℝ) ≤ t - γ := by rw [hjdef]; exact Nat.floor_le hx0
    have hxj : t - γ < (j : ℝ) + 1 := by rw [hjdef]; exact Nat.lt_floor_add_one (t - γ)
    have habs : |γ - t| = t - γ := by rw [abs_sub_comm]; exact abs_of_nonneg hx0
    refine ⟨j, by linarith, by linarith, Or.inr ?_⟩
    have hb : t - (j : ℝ) - 1 < γ ∧ γ ≤ t - j - 1 + 1 := ⟨by linarith, by linarith⟩
    unfold blockInd
    exact if_pos hb

/-- **Pointwise majorant from index `m`.** If `m + 1 ≤ |γ - t| < m + J`, then
`1/(1 + (t - γ)²) ≤ ∑_{i<J} (1/(1 + (m + i)²)) (1_{(t+m+i, t+m+i+1]}(γ) + 1_{(t-m-i-1, t-m-i]}(γ))`. -/
theorem cauchy_le_blocks_from (t γ : ℝ) (m J : ℕ) (hm : (m : ℝ) + 1 ≤ |γ - t|)
    (hJ : |γ - t| < (m : ℝ) + J) :
    1 / (1 + (t - γ) ^ 2) ≤ ∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
      (blockInd (t + ((m + i : ℕ) : ℝ)) γ + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ) := by
  obtain ⟨j, hj1, hj2, hb⟩ := exists_block t γ
  have hmj : m ≤ j := by
    have hle : (m : ℝ) ≤ j := by linarith
    exact_mod_cast hle
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = m + i := ⟨j - m, by omega⟩
  have hiJ : i < J := by
    have h1 : ((m + i : ℕ) : ℝ) < (m : ℝ) + J := by linarith
    push_cast at h1
    have h2 : (i : ℝ) < J := by linarith
    exact_mod_cast h2
  have hnn : ∀ k ∈ range J, 0 ≤ 1 / (1 + ((m + k : ℕ) : ℝ) ^ 2) *
      (blockInd (t + ((m + k : ℕ) : ℝ)) γ + blockInd (t - ((m + k : ℕ) : ℝ) - 1) γ) := by
    intro k _
    exact mul_nonneg (by positivity)
      (add_nonneg (blockInd_nonneg _ γ) (blockInd_nonneg _ γ))
  have hj0 : (0 : ℝ) ≤ ((m + i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : ((m + i : ℕ) : ℝ) ^ 2 ≤ (t - γ) ^ 2 := by
    have e : (t - γ) ^ 2 = |γ - t| ^ 2 := by rw [sq_abs]; ring
    rw [e]
    exact pow_le_pow_left₀ hj0 hj1 2
  have hpos : (0 : ℝ) < 1 + ((m + i : ℕ) : ℝ) ^ 2 := by positivity
  have h1 : 1 / (1 + (t - γ) ^ 2) ≤ 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) :=
    one_div_le_one_div_of_le hpos (by linarith)
  have h2 : 1 ≤ blockInd (t + ((m + i : ℕ) : ℝ)) γ
      + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ := by
    have e1 := blockInd_nonneg (t + ((m + i : ℕ) : ℝ)) γ
    have e2 := blockInd_nonneg (t - ((m + i : ℕ) : ℝ) - 1) γ
    rcases hb with hb | hb <;> linarith
  have h3 := le_mul_of_one_le_right (le_of_lt (one_div_pos.mpr hpos)) h2
  have h4 := Finset.single_le_sum (f := fun k : ℕ => 1 / (1 + ((m + k : ℕ) : ℝ) ^ 2) *
      (blockInd (t + ((m + k : ℕ) : ℝ)) γ + blockInd (t - ((m + k : ℕ) : ℝ) - 1) γ)) hnn
    (Finset.mem_range.mpr hiJ)
  exact h1.trans (h3.trans h4)

/-! ## Shifted telescoping sums -/

/-- `1/((a + 1)(a + 2)) = 1/(a + 1) - 1/(a + 2)`. -/
theorem inv_telescope_step (a : ℝ) (ha : 0 ≤ a) :
    1 / ((a + 1) * (a + 2)) = 1 / (a + 1) - 1 / (a + 2) := by
  have h1 : (0 : ℝ) < a + 1 := by linarith
  have h2 : (0 : ℝ) < a + 2 := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

/-- `log(a + 2)/((a + 1)(a + 2)) ≤ φ(a) - φ(a + 1)` with `φ(a) = (log(a + 1) + 2)/(a + 1)`. -/
theorem log_telescope_step (a : ℝ) (ha : 0 ≤ a) :
    Real.log (a + 2) / ((a + 1) * (a + 2))
      ≤ (Real.log (a + 1) + 2) / (a + 1) - (Real.log (a + 2) + 2) / (a + 2) := by
  have h1 : (0 : ℝ) < a + 1 := by linarith
  have h2 : (0 : ℝ) < a + 2 := by linarith
  have hlog : Real.log (a + 2) - Real.log (a + 1) ≤ 1 / (a + 1) := by
    rw [← Real.log_div h2.ne' h1.ne']
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have e : (a + 2) / (a + 1) - 1 = 1 / (a + 1) := by
      rw [div_sub_one h1.ne']
      congr 1
      ring
    linarith
  have h3 : (a + 2) * (Real.log (a + 2) - Real.log (a + 1)) ≤ 2 := by
    have h4 : (a + 2) * (1 / (a + 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ h1]
      linarith
    calc (a + 2) * (Real.log (a + 2) - Real.log (a + 1))
        ≤ (a + 2) * (1 / (a + 1)) := mul_le_mul_of_nonneg_left hlog h2.le
      _ ≤ 2 := h4
  rw [div_sub_div _ _ h1.ne' h2.ne']
  gcongr
  nlinarith [h3]

/-- `∑_{i<J} 1/((m + i + 1)(m + i + 2)) ≤ 1/(m + 1) - 1/(m + J + 1)`. -/
theorem sum_inv_succ_mul_from (m J : ℕ) :
    ∑ i ∈ range J, 1 / ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))
      ≤ 1 / ((m : ℝ) + 1) - 1 / (((m + J : ℕ) : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((m + (J + 1) : ℕ) : ℝ) + 1 = ((m + J : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have e := inv_telescope_step ((m + J : ℕ) : ℝ) (Nat.cast_nonneg _)
    linarith

/-- `∑_{i<J} log(m + i + 2)/((m + i + 1)(m + i + 2)) ≤ φ(m) - φ(m + J)`. -/
theorem sum_log_succ_mul_from (m J : ℕ) :
    ∑ i ∈ range J, Real.log (((m + i : ℕ) : ℝ) + 2) /
        ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))
      ≤ (Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1)
        - (Real.log (((m + J : ℕ) : ℝ) + 1) + 2) / (((m + J : ℕ) : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((m + (J + 1) : ℕ) : ℝ) + 1 = ((m + J : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have e := log_telescope_step ((m + J : ℕ) : ℝ) (Nat.cast_nonneg _)
    linarith

/-- `∑_{i<J} 1/(1 + (m + i)²) ≤ 4/(m + 1)`. -/
theorem sum_inv_one_add_sq_from (m J : ℕ) :
    ∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) ≤ 4 / ((m : ℝ) + 1) := by
  have h1 := sum_inv_succ_mul_from m J
  have h2 : 0 ≤ 1 / (((m + J : ℕ) : ℝ) + 1) := by positivity
  calc ∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2)
      ≤ ∑ i ∈ range J, 4 * (1 / ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))) :=
        Finset.sum_le_sum (fun i _ => inv_one_add_sq_le _ (Nat.cast_nonneg _))
    _ = 4 * ∑ i ∈ range J, 1 / ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (1 / ((m : ℝ) + 1)) := by linarith
    _ = 4 / ((m : ℝ) + 1) := by rw [mul_one_div]

/-- `∑_{i<J} log(m + i + 2)/(1 + (m + i)²) ≤ 4 (log(m + 1) + 2)/(m + 1)`. -/
theorem sum_log_div_one_add_sq_from (m J : ℕ) :
    ∑ i ∈ range J, Real.log (((m + i : ℕ) : ℝ) + 2) / (1 + ((m + i : ℕ) : ℝ) ^ 2)
      ≤ 4 * ((Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1)) := by
  have hterm : ∀ i ∈ range J,
      Real.log (((m + i : ℕ) : ℝ) + 2) / (1 + ((m + i : ℕ) : ℝ) ^ 2)
        ≤ 4 * (Real.log (((m + i : ℕ) : ℝ) + 2) /
          ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))) := by
    intro i _
    have hj : (0 : ℝ) ≤ ((m + i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl : 0 ≤ Real.log (((m + i : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h := inv_one_add_sq_le (((m + i : ℕ) : ℝ)) hj
    calc Real.log (((m + i : ℕ) : ℝ) + 2) / (1 + ((m + i : ℕ) : ℝ) ^ 2)
        = Real.log (((m + i : ℕ) : ℝ) + 2) * (1 / (1 + ((m + i : ℕ) : ℝ) ^ 2)) := by
          rw [mul_one_div]
      _ ≤ Real.log (((m + i : ℕ) : ℝ) + 2) *
          (4 * (1 / ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left h hl
      _ = 4 * (Real.log (((m + i : ℕ) : ℝ) + 2) /
          ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))) := by ring
  have h1 := sum_log_succ_mul_from m J
  have hJ : (0 : ℝ) ≤ ((m + J : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (Real.log (((m + J : ℕ) : ℝ) + 1) + 2) / (((m + J : ℕ) : ℝ) + 1) := by
    have h3 : 0 ≤ Real.log (((m + J : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  calc ∑ i ∈ range J, Real.log (((m + i : ℕ) : ℝ) + 2) / (1 + ((m + i : ℕ) : ℝ) ^ 2)
      ≤ ∑ i ∈ range J, 4 * (Real.log (((m + i : ℕ) : ℝ) + 2) /
          ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2))) := Finset.sum_le_sum hterm
    _ = 4 * ∑ i ∈ range J, Real.log (((m + i : ℕ) : ℝ) + 2) /
          ((((m + i : ℕ) : ℝ) + 1) * (((m + i : ℕ) : ℝ) + 2)) := by rw [Finset.mul_sum]
    _ ≤ 4 * ((Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1)) := by linarith

/-! ## The decay bound -/

/-- One block pair against its weight: `(1/(1 + j²)) (n_{t+j} + n_{t-j-1})
≤ 2C log(|t| + 2)/(1 + j²) + 2C log(j + 2)/(1 + j²)`. -/
theorem block_term_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (t : ℝ) (j : ℕ) :
    1 / (1 + (j : ℝ) ^ 2) * ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ))
      ≤ 2 * C * Real.log (|t| + 2) * (1 / (1 + (j : ℝ) ^ 2))
        + 2 * C * (Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ht : 0 ≤ |t| := abs_nonneg t
  have hL : Real.log (|t| + j + 3) ≤ Real.log (|t| + 2) + Real.log ((j : ℝ) + 2) :=
    log_block_le |t| ht j
  have h1 : (blockCount s (t + j) : ℝ) ≤ C * Real.log (|t| + j + 3) := by
    refine (hC (t + j)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine Real.log_le_log (by positivity) ?_
    have hab : |t + (j : ℝ)| ≤ |t| + j :=
      abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    linarith
  have h2 : (blockCount s (t - j - 1) : ℝ) ≤ C * Real.log (|t| + j + 3) := by
    refine (hC (t - j - 1)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine Real.log_le_log (by positivity) ?_
    have hab : |t - (j : ℝ) - 1| ≤ |t| + j + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    linarith
  have hCL := mul_le_mul_of_nonneg_left hL hC0
  have hsum : (blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ)
      ≤ 2 * C * (Real.log (|t| + 2) + Real.log ((j : ℝ) + 2)) := by
    linarith
  calc 1 / (1 + (j : ℝ) ^ 2) * ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ))
      ≤ 1 / (1 + (j : ℝ) ^ 2) * (2 * C * (Real.log (|t| + 2) + Real.log ((j : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * C * Real.log (|t| + 2) * (1 / (1 + (j : ℝ) ^ 2))
        + 2 * C * (Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)) := by ring

/-- **Decay of the Cauchy sum away from the points.** If every unit block `(u, u + 1]` holds at
most `C log(|u| + 2)` points of `s` (`C ≥ 0`) and every point of `s` is at distance `≥ m + 1` from
`t`, then `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 8 C (log(|t| + 2) + log(m + 1) + 2)/(m + 1)`. -/
theorem cauchySum_le_of_blockCount_far (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (t : ℝ) (m : ℕ)
    (hfar : ∀ γ ∈ s, (m : ℝ) + 1 ≤ |γ - t|) :
    (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
      ≤ 8 * C * (Real.log (|t| + 2) + Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1) := by
  obtain ⟨J, hJ⟩ := exists_nat_bound s t
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpt : ∀ γ ∈ s, 1 / (1 + (t - γ) ^ 2) ≤ ∑ i ∈ range J,
      1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
        (blockInd (t + ((m + i : ℕ) : ℝ)) γ + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ) := by
    intro γ hγ
    exact cauchy_le_blocks_from t γ m J (hfar γ hγ) (by linarith [hJ γ hγ])
  have hA := sum_inv_one_add_sq_from m J
  have hB := sum_log_div_one_add_sq_from m J
  have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hCL0 : 0 ≤ 2 * C * Real.log (|t| + 2) := mul_nonneg (mul_nonneg (by norm_num) hC0) hL0
  have hC2 : (0 : ℝ) ≤ 2 * C := by linarith
  calc (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
      ≤ (s.map (fun γ => ∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
          (blockInd (t + ((m + i : ℕ) : ℝ)) γ
            + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ))).sum :=
        Multiset.sum_map_le_sum_map _ _ hpt
    _ = ∑ i ∈ range J, (s.map (fun γ => 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
          (blockInd (t + ((m + i : ℕ) : ℝ)) γ
            + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ))).sum :=
        multiset_sum_map_finset_sum s J (fun i γ => 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
          (blockInd (t + ((m + i : ℕ) : ℝ)) γ + blockInd (t - ((m + i : ℕ) : ℝ) - 1) γ))
    _ = ∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2) *
          ((blockCount s (t + ((m + i : ℕ) : ℝ)) : ℝ)
            + (blockCount s (t - ((m + i : ℕ) : ℝ) - 1) : ℝ)) :=
        Finset.sum_congr rfl (fun i _ => sum_map_block_pair s _ _ _)
    _ ≤ ∑ i ∈ range J, (2 * C * Real.log (|t| + 2) * (1 / (1 + ((m + i : ℕ) : ℝ) ^ 2))
          + 2 * C * (Real.log (((m + i : ℕ) : ℝ) + 2) / (1 + ((m + i : ℕ) : ℝ) ^ 2))) :=
        Finset.sum_le_sum (fun i _ => block_term_le s hC0 hC t (m + i))
    _ = 2 * C * Real.log (|t| + 2) * (∑ i ∈ range J, 1 / (1 + ((m + i : ℕ) : ℝ) ^ 2))
          + 2 * C * (∑ i ∈ range J, Real.log (((m + i : ℕ) : ℝ) + 2) /
              (1 + ((m + i : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * C * Real.log (|t| + 2) * (4 / ((m : ℝ) + 1))
          + 2 * C * (4 * ((Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1))) := by
        have e1 := mul_le_mul_of_nonneg_left hA hCL0
        have e2 := mul_le_mul_of_nonneg_left hB hC2
        linarith
    _ = 8 * C * (Real.log (|t| + 2) + Real.log ((m : ℝ) + 1) + 2) / ((m : ℝ) + 1) := by
        ring

end MPCClean

#print axioms MPCClean.exists_block
#print axioms MPCClean.cauchy_le_blocks_from
#print axioms MPCClean.inv_telescope_step
#print axioms MPCClean.log_telescope_step
#print axioms MPCClean.sum_inv_one_add_sq_from
#print axioms MPCClean.sum_log_div_one_add_sq_from
#print axioms MPCClean.block_term_le
#print axioms MPCClean.cauchySum_le_of_blockCount_far
