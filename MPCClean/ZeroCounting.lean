import MPCClean.ZeroSumChan

/-!
# Run 30, angle 13 step 19: Chan's Lemma 3.7 from local zero counting

`ChanLemma37Statement` (run 29) bounds the Cauchy majorant of the zero data,
`∑_{γ∈Γ T} (1/(1 + (t - γ)²) + 1/(1 + (t + γ)²)) ≪ log(t + 2)` for `t ≥ 0`. Here it is proved
from the classical local zero count `N(u + 1) - N(u) ≪ log(|u| + 2)` (Titchmarsh, *The Theory of
the Riemann Zeta-Function*, Thm 9.2; Davenport, *Multiplicative Number Theory*, ch. 15), stated on
the zero data as `LocalZeroCountStatement`. That statement is unconditional, as in the sources.

The argument, all proved here:

* `cauchy_le_blocks`: with blocks `(t + j, t + j + 1]` and `(t - j - 1, t - j]`, `j ∈ ℕ`, every
  `γ` lies in a block at distance `≥ j` from `t`, so
  `1/(1 + (t - γ)²) ≤ ∑_{j<J} (1/(1 + j²)) (1_{(t+j, t+j+1]}(γ) + 1_{(t-j-1, t-j]}(γ))`
  whenever `|γ - t| < J`.
* Summing over `s` turns the indicators into block counts (`sum_map_blockInd`), each at most
  `C log(|t| + j + 3) ≤ C (log(|t| + 2) + log(j + 2))` (`log_block_le`).
* Two telescoping sums: `∑_{j<J} 1/(1 + j²) ≤ 4` and `∑_{j<J} log(j + 2)/(1 + j²) ≤ 8`, from
  `1/(1 + x²) ≤ 4/((x + 1)(x + 2))` and `log(j + 2)/((j + 1)(j + 2)) ≤ φ(j) - φ(j + 1)` with
  `φ(j) = (log(j + 1) + 2)/(j + 1)`.
* `cauchySum_le_of_blockCount`: `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 32 C log(|t| + 2)` for every real `t`
  and every finite multiset `s` whose blocks hold at most `C log(|u| + 2)` points (`C ≥ 0`).
* `chanLemma37_of_localCount`: `ChanLemma37Statement` with constant `64 max(C, 0)`, using
  `1/(1 + (t + γ)²) ≤ 1/(1 + (t - γ)²)` for `t ≥ 0 < γ`.
* `oneSidedSum_bound_of_localCount`: the one-sided truncated sum of eq. 4.2,
  `S_T(x, t) = ∑_{γ∈Γ T} x^{iγ}/(1 + (t - γ)²)`, has `‖S_T(x, t)‖ ≤ C' log(|t| + 2)` for all
  `T, x, t`. An ingredient toward `TruncationStatement` (for the cross terms on `[0, T]`): a
  uniform bound is not square-integrable, so the tails `t ∉ [0, T]` need the decay bound of
  `CauchyDecay.lean`. Run 31 proves `TruncationStatement` from `LocalZeroCountStatement`
  (`truncation_of_localCount`, `TruncationProof.lean`).
* `gmConverse_of_lzc`, `fNearOne_of_avgPair_lzc`: `GMConverseStatement` and the backbone with
  `TruncationStatement` (G1), `LocalZeroCountStatement` and `PrimesToFejerStatement` (G2).

Classical and only formalized here; nothing here bears on `AvgPairHyp η`.
-/

open Finset Filter Topology

namespace MPCClean

/-! ## Blocks and block counts -/

/-- The number of points of `s` in the unit block `(u, u + 1]`, with multiplicity. -/
noncomputable def blockCount (s : Multiset ℝ) (u : ℝ) : ℕ :=
  (s.filter (fun γ => u < γ ∧ γ ≤ u + 1)).card

/-- The indicator of the unit block `(u, u + 1]`. -/
noncomputable def blockInd (u γ : ℝ) : ℝ := if u < γ ∧ γ ≤ u + 1 then 1 else 0

/-- STATEMENT of a consequence of a known theorem (Titchmarsh, Thm 9.2; Davenport, ch. 15:
`N(T + 1) - N(T) = O(log T)`), on the zero data: there is `C` with
`#{γ ∈ Γ T : u < γ ≤ u + 1} ≤ C log(|u| + 2)` for all `T` and all real `u`, counted with
multiplicity. The zero data list only zeros on the critical line with `0 < γ ≤ T`, a subset of
all zeros, so this follows from the sources (for `|u|` bounded the count is bounded because zeros
are isolated; for `u ≤ -1` it is `0`). Unconditional. Not proved in this file. Run 32 proves it
from `ZetaStripGrowthStatement` (a polynomial growth bound for `ζ` in a vertical strip) and
Mathlib's Jensen formula (`localZeroCount_of_growth`, `LocalCount.lean`), and run 33 proves the
growth bound, so this statement is a theorem (`localZeroCount_holds`, `ZetaGrowth.lean`). -/
def LocalZeroCountStatement : Prop :=
  ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∃ C : ℝ, ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ C * Real.log (|u| + 2)

theorem blockInd_nonneg (u γ : ℝ) : 0 ≤ blockInd u γ := by
  unfold blockInd
  split_ifs <;> norm_num

/-- Summing the indicator over `s` gives the block count. -/
theorem sum_map_blockInd (s : Multiset ℝ) (u : ℝ) :
    (s.map (blockInd u)).sum = (blockCount s u : ℝ) := by
  unfold blockCount
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : u < a ∧ a ≤ u + 1
    · have hb : blockInd u a = 1 := by
        unfold blockInd
        exact if_pos h
      rw [hb]
      rw [Multiset.filter_cons_of_pos (p := fun γ => u < γ ∧ γ ≤ u + 1) s h,
        Multiset.card_cons, Nat.cast_succ]
      ring
    · have hb : blockInd u a = 0 := by
        unfold blockInd
        exact if_neg h
      rw [hb]
      rw [Multiset.filter_cons_of_neg (p := fun γ => u < γ ∧ γ ≤ u + 1) s h]
      ring

/-- Two indicators against a weight: `∑_{γ∈s} a (1_u(γ) + 1_v(γ)) = a (n_u + n_v)`. -/
theorem sum_map_block_pair (s : Multiset ℝ) (a u v : ℝ) :
    (s.map (fun γ => a * (blockInd u γ + blockInd v γ))).sum
      = a * ((blockCount s u : ℝ) + (blockCount s v : ℝ)) := by
  rw [Multiset.sum_map_mul_left, Multiset.sum_map_add, ← sum_map_blockInd s u,
    ← sum_map_blockInd s v]

/-- A multiset sum of a finite sum is the finite sum of the multiset sums. -/
theorem multiset_sum_map_finset_sum (s : Multiset ℝ) (J : ℕ) (g : ℕ → ℝ → ℝ) :
    (s.map (fun γ => ∑ j ∈ range J, g j γ)).sum = ∑ j ∈ range J, (s.map (g j)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]

/-- Every finite multiset lies within some natural distance `J` of `t`. -/
theorem exists_nat_bound (s : Multiset ℝ) (t : ℝ) : ∃ J : ℕ, ∀ γ ∈ s, |γ - t| < J := by
  refine ⟨⌈(s.map (fun γ => |γ - t|)).sum⌉₊ + 1, fun γ hγ => ?_⟩
  have hmem : |γ - t| ∈ s.map (fun γ => |γ - t|) :=
    Multiset.mem_map_of_mem (fun γ => |γ - t|) hγ
  have h1 : |γ - t| ≤ (s.map (fun γ => |γ - t|)).sum := by
    refine Multiset.single_le_sum (fun x hx => ?_) _ hmem
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  have h2 := Nat.le_ceil ((s.map (fun γ => |γ - t|)).sum)
  push_cast
  linarith

/-! ## The pointwise majorant -/

/-- **Pointwise majorant.** If `|γ - t| < J`, then
`1/(1 + (t - γ)²) ≤ ∑_{j<J} (1/(1 + j²)) (1_{(t+j, t+j+1]}(γ) + 1_{(t-j-1, t-j]}(γ))`. -/
theorem cauchy_le_blocks (t γ : ℝ) (J : ℕ) (hJ : |γ - t| < J) :
    1 / (1 + (t - γ) ^ 2) ≤ ∑ j ∈ range J,
      1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) := by
  have hnn : ∀ j ∈ range J,
      0 ≤ 1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) := by
    intro j _
    have h1 := blockInd_nonneg (t + j) γ
    have h2 := blockInd_nonneg (t - j - 1) γ
    exact mul_nonneg (by positivity) (add_nonneg h1 h2)
  suffices H : ∃ j : ℕ, j < J ∧ (j : ℝ) ^ 2 ≤ (t - γ) ^ 2 ∧
      (blockInd (t + j) γ = 1 ∨ blockInd (t - j - 1) γ = 1) by
    obtain ⟨j, hjJ, hsq, hb⟩ := H
    have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
    have h1 : 1 / (1 + (t - γ) ^ 2) ≤ 1 / (1 + (j : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hpos (by linarith)
    have h2 : 1 ≤ blockInd (t + j) γ + blockInd (t - j - 1) γ := by
      have e1 := blockInd_nonneg (t + j) γ
      have e2 := blockInd_nonneg (t - j - 1) γ
      rcases hb with hb | hb <;> linarith
    have h3 : 1 / (1 + (j : ℝ) ^ 2)
        ≤ 1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) :=
      le_mul_of_one_le_right (by positivity) h2
    have h4 := Finset.single_le_sum (f := fun j : ℕ =>
        1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ)) hnn
      (Finset.mem_range.mpr hjJ)
    exact h1.trans (h3.trans h4)
  rcases lt_or_ge t γ with h | h
  · -- `γ > t`: the block `(t + j, t + j + 1]` with `j = ⌈γ - t⌉₊ - 1`
    have hx0 : 0 < γ - t := by linarith
    have hc : 0 < ⌈γ - t⌉₊ := Nat.ceil_pos.mpr hx0
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈γ - t⌉₊ = j + 1 := ⟨⌈γ - t⌉₊ - 1, by omega⟩
    have hjx : (j : ℝ) < γ - t := Nat.lt_ceil.mp (by omega)
    have hxj : γ - t ≤ (j : ℝ) + 1 := by
      have h0 := Nat.le_ceil (γ - t)
      rw [hj] at h0
      push_cast at h0
      exact h0
    have habs : |γ - t| = γ - t := abs_of_pos hx0
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨j, ?_, ?_, Or.inl ?_⟩
    · have hlt : (j : ℝ) < J := by linarith
      exact_mod_cast hlt
    · nlinarith [mul_le_mul hjx.le hjx.le hj0 hx0.le]
    · have hb : t + (j : ℝ) < γ ∧ γ ≤ t + j + 1 := ⟨by linarith, by linarith⟩
      unfold blockInd
      exact if_pos hb
  · -- `γ ≤ t`: the block `(t - j - 1, t - j]` with `j = ⌊t - γ⌋₊`
    have hx0 : 0 ≤ t - γ := by linarith
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌊t - γ⌋₊ := ⟨_, rfl⟩
    have hjx : (j : ℝ) ≤ t - γ := by rw [hjdef]; exact Nat.floor_le hx0
    have hxj : t - γ < (j : ℝ) + 1 := by rw [hjdef]; exact Nat.lt_floor_add_one (t - γ)
    have habs : |γ - t| = t - γ := by rw [abs_sub_comm]; exact abs_of_nonneg hx0
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨j, ?_, ?_, Or.inr ?_⟩
    · have hlt : (j : ℝ) < J := by linarith
      exact_mod_cast hlt
    · nlinarith [mul_le_mul hjx hjx hj0 hx0]
    · have hb : t - (j : ℝ) - 1 < γ ∧ γ ≤ t - j - 1 + 1 := ⟨by linarith, by linarith⟩
      unfold blockInd
      exact if_pos hb

/-! ## Two telescoping sums -/

/-- `1/(1 + x²) ≤ 4/((x + 1)(x + 2))` for `x ≥ 0` (indeed for all real `x > -1`). -/
theorem inv_one_add_sq_le (x : ℝ) (hx : 0 ≤ x) :
    1 / (1 + x ^ 2) ≤ 4 * (1 / ((x + 1) * (x + 2))) := by
  have hpos : 0 < (x + 1) * (x + 2) / 4 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have e : 4 * (1 / ((x + 1) * (x + 2))) = 1 / ((x + 1) * (x + 2) / 4) := by
    rw [one_div_div, mul_one_div]
  rw [e]
  exact one_div_le_one_div_of_le hpos (by nlinarith [sq_nonneg (x - 1 / 2)])

/-- `∑_{j<J} 1/((j + 1)(j + 2)) ≤ 1 - 1/(J + 1)`. -/
theorem sum_inv_succ_mul_le (J : ℕ) :
    ∑ j ∈ range J, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((J + 1 : ℕ) : ℝ) + 1 = (J : ℝ) + 2 := by
      rw [Nat.cast_succ]
      ring
    rw [hcast]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have ha : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (J : ℝ) + 2 := by positivity
    have e : 1 / ((J : ℝ) + 1) - 1 / ((J : ℝ) + 2)
        = 1 / (((J : ℝ) + 1) * ((J : ℝ) + 2)) := by
      rw [div_sub_div _ _ ha.ne' hb.ne']
      congr 1
      ring
    linarith

/-- `∑_{j<J} 1/(1 + j²) ≤ 4`. -/
theorem sum_inv_one_add_sq_le (J : ℕ) : ∑ j ∈ range J, 1 / (1 + (j : ℝ) ^ 2) ≤ 4 := by
  have h1 := sum_inv_succ_mul_le J
  have h2 : 0 ≤ 1 / ((J : ℝ) + 1) := by positivity
  calc ∑ j ∈ range J, 1 / (1 + (j : ℝ) ^ 2)
      ≤ ∑ j ∈ range J, 4 * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
        Finset.sum_le_sum (fun j _ => inv_one_add_sq_le j (Nat.cast_nonneg j))
    _ = 4 * ∑ j ∈ range J, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by rw [Finset.mul_sum]
    _ ≤ 4 := by linarith

/-- `∑_{j<J} log(j + 2)/((j + 1)(j + 2)) ≤ 2 - (log(J + 1) + 2)/(J + 1)`, by telescoping
`φ(j) = (log(j + 1) + 2)/(j + 1)`. -/
theorem sum_log_succ_mul_le (J : ℕ) :
    ∑ j ∈ range J, Real.log ((j : ℝ) + 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
      ≤ 2 - (Real.log ((J : ℝ) + 1) + 2) / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((J + 1 : ℕ) : ℝ) + 1 = (J : ℝ) + 2 := by
      rw [Nat.cast_succ]
      ring
    rw [hcast]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have ha : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (J : ℝ) + 2 := by positivity
    have hlog : Real.log ((J : ℝ) + 2) - Real.log ((J : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := by
      rw [← Real.log_div hb.ne' ha.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have e : ((J : ℝ) + 2) / ((J : ℝ) + 1) - 1 = 1 / ((J : ℝ) + 1) := by
        rw [div_sub_one ha.ne']
        congr 1
        ring
      linarith
    have h3 : ((J : ℝ) + 2) * (Real.log ((J : ℝ) + 2) - Real.log ((J : ℝ) + 1)) ≤ 2 := by
      have h4 : ((J : ℝ) + 2) * (1 / ((J : ℝ) + 1)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ ha]
        linarith
      calc ((J : ℝ) + 2) * (Real.log ((J : ℝ) + 2) - Real.log ((J : ℝ) + 1))
          ≤ ((J : ℝ) + 2) * (1 / ((J : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog hb.le
        _ ≤ 2 := h4
    have key : Real.log ((J : ℝ) + 2) / (((J : ℝ) + 1) * ((J : ℝ) + 2))
        ≤ (Real.log ((J : ℝ) + 1) + 2) / ((J : ℝ) + 1)
          - (Real.log ((J : ℝ) + 2) + 2) / ((J : ℝ) + 2) := by
      rw [div_sub_div _ _ ha.ne' hb.ne']
      gcongr
      nlinarith [h3]
    linarith

/-- `∑_{j<J} log(j + 2)/(1 + j²) ≤ 8`. -/
theorem sum_log_div_one_add_sq_le (J : ℕ) :
    ∑ j ∈ range J, Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2) ≤ 8 := by
  have hterm : ∀ j ∈ range J, Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)
      ≤ 4 * (Real.log ((j : ℝ) + 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hl : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h := inv_one_add_sq_le (j : ℝ) hj
    calc Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)
        = Real.log ((j : ℝ) + 2) * (1 / (1 + (j : ℝ) ^ 2)) := by rw [mul_one_div]
      _ ≤ Real.log ((j : ℝ) + 2) * (4 * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left h hl
      _ = 4 * (Real.log ((j : ℝ) + 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by ring
  have h1 := sum_log_succ_mul_le J
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h2 : 0 ≤ (Real.log ((J : ℝ) + 1) + 2) / ((J : ℝ) + 1) := by
    have h3 : 0 ≤ Real.log ((J : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  calc ∑ j ∈ range J, Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)
      ≤ ∑ j ∈ range J, 4 * (Real.log ((j : ℝ) + 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ j ∈ range J, Real.log ((j : ℝ) + 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
        rw [Finset.mul_sum]
    _ ≤ 8 := by linarith

/-- `log(a + j + 3) ≤ log(a + 2) + log(j + 2)` for `a ≥ 0`, since `a + j + 3 ≤ (a + 2)(j + 2)`. -/
theorem log_block_le (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    Real.log (a + j + 3) ≤ Real.log (a + 2) + Real.log ((j : ℝ) + 2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : a + 2 ≠ 0 := (by linarith : (0 : ℝ) < a + 2).ne'
  have hy : (j : ℝ) + 2 ≠ 0 := (by linarith : (0 : ℝ) < (j : ℝ) + 2).ne'
  rw [← Real.log_mul hx hy]
  exact Real.log_le_log (by linarith) (by nlinarith [mul_nonneg ha hj])

/-! ## The Cauchy sum from block counts -/

/-- **Chan-type bound from block counts.** If every unit block `(u, u + 1]` holds at most
`C log(|u| + 2)` points of `s` (with multiplicity, `C ≥ 0`), then
`∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 32 C log(|t| + 2)` for every real `t`. -/
theorem cauchySum_le_of_blockCount (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (t : ℝ) :
    (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum ≤ 32 * C * Real.log (|t| + 2) := by
  obtain ⟨J, hJ⟩ := exists_nat_bound s t
  have hpt : ∀ γ ∈ s, 1 / (1 + (t - γ) ^ 2) ≤ ∑ j ∈ range J,
      1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) :=
    fun γ hγ => cauchy_le_blocks t γ J (hJ γ hγ)
  have ht : 0 ≤ |t| := abs_nonneg t
  have hterm : ∀ j ∈ range J, 1 / (1 + (j : ℝ) ^ 2) *
      ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ))
      ≤ 2 * C * Real.log (|t| + 2) * (1 / (1 + (j : ℝ) ^ 2))
        + 2 * C * (Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)) := by
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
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
  have hL2 : (2 : ℝ) / 3 ≤ Real.log (|t| + 2) := by
    have h3 := Real.log_two_gt_d9
    have h4 : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hA := sum_inv_one_add_sq_le J
  have hB := sum_log_div_one_add_sq_le J
  have hCL0 : 0 ≤ 2 * C * Real.log (|t| + 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) (by linarith)
  have hC2 : (0 : ℝ) ≤ 2 * C := by linarith
  calc (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
      ≤ (s.map (fun γ => ∑ j ∈ range J,
          1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ))).sum :=
        Multiset.sum_map_le_sum_map _ _ hpt
    _ = ∑ j ∈ range J, (s.map (fun γ =>
          1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ))).sum :=
        multiset_sum_map_finset_sum s J
          (fun j γ => 1 / (1 + (j : ℝ) ^ 2) * (blockInd (t + j) γ + blockInd (t - j - 1) γ))
    _ = ∑ j ∈ range J, 1 / (1 + (j : ℝ) ^ 2) *
          ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ)) :=
        Finset.sum_congr rfl (fun j _ => sum_map_block_pair s _ _ _)
    _ ≤ ∑ j ∈ range J, (2 * C * Real.log (|t| + 2) * (1 / (1 + (j : ℝ) ^ 2))
          + 2 * C * (Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2))) := Finset.sum_le_sum hterm
    _ = 2 * C * Real.log (|t| + 2) * (∑ j ∈ range J, 1 / (1 + (j : ℝ) ^ 2))
          + 2 * C * (∑ j ∈ range J, Real.log ((j : ℝ) + 2) / (1 + (j : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 32 * C * Real.log (|t| + 2) := by
        have e1 := mul_le_mul_of_nonneg_left hA hCL0
        have e2 := mul_le_mul_of_nonneg_left hB hC2
        nlinarith [mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ 3 * Real.log (|t| + 2) - 2)]

/-! ## Chan's Lemma 3.7 -/

/-- The zero data are positive: every `γ ∈ Γ T` has `0 < γ`. -/
theorem mem_zeroData_pos {T : ℝ} {s : Multiset ℝ} (hs : IsCriticalOrdinates T s) {γ : ℝ}
    (hγ : γ ∈ s) : 0 < γ := by
  have hc : 0 < s.count γ := Multiset.count_pos.mpr hγ
  rw [hs γ] at hc
  unfold critOrder at hc
  by_contra hneg
  have hn : ¬ (0 < γ ∧ γ ≤ T) := fun h => hneg h.1
  rw [if_neg hn] at hc
  exact lt_irrefl 0 hc

/-- For `t ≥ 0` and positive points, the majorant is at most twice the one-sided Cauchy sum. -/
theorem cauchyMaj_le_two_mul (s : Multiset ℝ) (hs : ∀ γ ∈ s, 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    cauchyMaj s t ≤ 2 * (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum := by
  unfold cauchyMaj
  rw [← Multiset.sum_map_mul_left]
  apply Multiset.sum_map_le_sum_map
  intro γ hγ
  show 1 / (1 + (t - γ) ^ 2) + 1 / (1 + (t + γ) ^ 2) ≤ 2 * (1 / (1 + (t - γ) ^ 2))
  have hγ0 := hs γ hγ
  have h1 : (0 : ℝ) < 1 + (t - γ) ^ 2 := by positivity
  have h2 : 1 / (1 + (t + γ) ^ 2) ≤ 1 / (1 + (t - γ) ^ 2) :=
    one_div_le_one_div_of_le h1 (by nlinarith [mul_nonneg ht hγ0.le])
  linarith

/-- **`ChanLemma37Statement` from the local zero count**, with constant `64 max(C, 0)`. -/
theorem chanLemma37_of_localCount (h : LocalZeroCountStatement) : ChanLemma37Statement := by
  intro _ Γ hΓ
  obtain ⟨C, hC⟩ := h Γ hΓ
  refine ⟨64 * max C 0, fun T t ht => ?_⟩
  have hC' : ∀ u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C 0 * Real.log (|u| + 2) := by
    intro u
    have hl : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
    exact (hC T u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hl)
  have hpos : ∀ γ ∈ Γ T, 0 < γ := fun γ hγ => mem_zeroData_pos (hΓ T) hγ
  have h1 := cauchyMaj_le_two_mul (Γ T) hpos ht
  have h2 := cauchySum_le_of_blockCount (Γ T) (le_max_right C 0) hC' t
  rw [abs_of_nonneg ht] at h2
  linarith

/-! ## The one-sided truncated sum (an ingredient toward `TruncationStatement`) -/

/-- The one-sided truncated zero sum of eq. 4.2,
`S(s, x, t) = ∑_{γ∈s} x^{iγ}/(1 + (t - γ)²)`. -/
noncomputable def oneSidedSum (s : Multiset ℝ) (x t : ℝ) : ℂ :=
  (s.map (fun γ => xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ))).sum

/-- `‖S(s, x, t)‖ ≤ ∑_{γ∈s} 1/(1 + (t - γ)²)`, since `|x^{iγ}| = 1`. -/
theorem norm_oneSidedSum_le (s : Multiset ℝ) (x t : ℝ) :
    ‖oneSidedSum s x t‖ ≤ (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum := by
  unfold oneSidedSum
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ih)
    have h1 : (0 : ℝ) ≤ 1 + (t - a) ^ 2 := by positivity
    rw [norm_div, norm_xPowI, norm_ofReal_of_nonneg h1]

/-- **The one-sided truncated sum is `O(log(|t| + 2))`**, uniformly in `T` and `x`, given the
local zero count. -/
theorem oneSidedSum_bound_of_localCount (h : LocalZeroCountStatement) (Γ : ℝ → Multiset ℝ)
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T x t : ℝ, ‖oneSidedSum (Γ T) x t‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC⟩ := h Γ hΓ
  refine ⟨32 * max C 0, mul_nonneg (by norm_num) (le_max_right C 0), fun T x t => ?_⟩
  have hC' : ∀ u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C 0 * Real.log (|u| + 2) := by
    intro u
    have hl : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
    exact (hC T u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hl)
  have h1 := norm_oneSidedSum_le (Γ T) x t
  have h2 := cauchySum_le_of_blockCount (Γ T) (le_max_right C 0) hC' t
  linarith

/-! ## The composition -/

/-- **`GMConverseStatement` from G1, the local zero count and G2.** -/
theorem gmConverse_of_lzc (hTr : TruncationStatement) (hL : LocalZeroCountStatement)
    (hG2 : PrimesToFejerStatement) : GMConverseStatement :=
  gmConverse_of_chan hTr (chanLemma37_of_localCount hL) hG2

/-- **The backbone with three named inputs**: under RH (inside `FNearOne`), the open hypothesis
`AvgPairHyp η`, `TruncationStatement` (G1), `LocalZeroCountStatement` (unconditional, classical)
and `PrimesToFejerStatement` (G2) give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_lzc (hTr : TruncationStatement) (hL : LocalZeroCountStatement)
    (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_chan hTr (chanLemma37_of_localCount hL) hG2 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.sum_map_blockInd
#print axioms MPCClean.exists_nat_bound
#print axioms MPCClean.cauchy_le_blocks
#print axioms MPCClean.sum_inv_one_add_sq_le
#print axioms MPCClean.sum_log_div_one_add_sq_le
#print axioms MPCClean.log_block_le
#print axioms MPCClean.cauchySum_le_of_blockCount
#print axioms MPCClean.mem_zeroData_pos
#print axioms MPCClean.cauchyMaj_le_two_mul
#print axioms MPCClean.chanLemma37_of_localCount
#print axioms MPCClean.norm_oneSidedSum_le
#print axioms MPCClean.oneSidedSum_bound_of_localCount
#print axioms MPCClean.gmConverse_of_lzc
#print axioms MPCClean.fNearOne_of_avgPair_lzc
