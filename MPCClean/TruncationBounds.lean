import MPCClean.CauchyDecay

/-!
# Run 31, toward `TruncationStatement`: the elementary bounds

`TruncationStatement` (G1, `MontgomeryInputs.lean`) compares `F(x, T) = (2/π) ∫_ℝ |S_T|²` with
`(2/π) ∫₀ᵀ |Z|²`, where `S_T(t) = ∑_{γ∈Γ T} x^{iγ}/(1 + (t - γ)²)` and `Z` is the full zero sum.
`TruncationProof.lean` proves it from `LocalZeroCountStatement`. This file collects the
elementary inputs, all proved here with no hypotheses beyond those displayed:

* glue: block counts are monotone in the multiset (`blockCount_mono`, `blockCount_le_of_split`),
  and the zeros added between heights `T ≤ T'` lie above `T` (`zeroData_split_gt`);
  `mem_zeroData_le`;
* a harmonic bound `∑_{j<J} 1/(j + 1) ≤ 2 log(J + 1)` (`sum_inv_succ_le_two_log`);
* a weighted block sum: if every block `(u, u + 1]` holds at most `C log(|u| + 2)` points of `s`
  and `|γ - t| < J` on `s`, then `∑_{γ∈s} 1/(1 + |γ - t|) ≤ 4 C log(|t| + J + 2) log(J + 1)`
  (`sum_inv_one_add_abs_le`);
* the decay bound of `CauchyDecay.lean` at a real distance `d ≥ 0`:
  `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 64 C (log(|t| + 2) + log(d + 1) + 2)/(1 + d)` when every point is
  at distance `≥ d` from `t` (`cauchySum_le_of_blockCount_dist`);
* the scaled Cauchy integral `∫_ℝ dt/(w² + (t - c)²) = π/w` for `w ≥ 1`
  (`integral_scaledCauchy`) and the comparison `1/(1 + (a + b)²) ≤ 2/((1 + a)² + b²)` for
  `a, b ≥ 0` (`inv_one_add_sq_add_le`);
* `∫₀ᵀ ((1 + t)⁻¹ + (1 + T - t)⁻¹) dt = 2 log(1 + T)` (`integral_inv_pair`);
* the split of the symmetric truncation into the one-sided sum and the reflected sum
  (`zeroCauchySum_eq_add`), and `|S_T|²` is integrable on `ℝ`
  (`integrable_normSq_oneSidedSum`).

Standard estimates (Montgomery 1973; Goldston's notes, arXiv math/0412313, eq. 4.4, where they
are used without being written out); nothing here bears on `AvgPairHyp η`.
-/

open Finset Filter Topology MeasureTheory
open scoped Real

namespace MPCClean

/-! ## Glue -/

/-- Block counts are monotone in the multiset. -/
theorem blockCount_mono {s s' : Multiset ℝ} (h : s ≤ s') (u : ℝ) :
    blockCount s u ≤ blockCount s' u := by
  unfold blockCount
  exact Multiset.card_le_card (Multiset.filter_le_filter _ h)

/-- If `s' = s + D`, the block counts of `D` are at most those of `s'`. -/
theorem blockCount_le_of_split {s D s' : Multiset ℝ} (hD : s' = s + D) (u : ℝ) :
    blockCount D u ≤ blockCount s' u := by
  apply blockCount_mono
  rw [hD]
  exact Multiset.le_add_left D s

/-- The zero data lie below the height: every `γ ∈ Γ T` has `γ ≤ T`. -/
theorem mem_zeroData_le {T : ℝ} {s : Multiset ℝ} (hs : IsCriticalOrdinates T s) {γ : ℝ}
    (hγ : γ ∈ s) : γ ≤ T := by
  have hc : 0 < s.count γ := Multiset.count_pos.mpr hγ
  rw [hs γ] at hc
  unfold critOrder at hc
  by_contra hneg
  have hn : ¬ (0 < γ ∧ γ ≤ T) := fun h => hneg h.2
  rw [if_neg hn] at hc
  exact lt_irrefl 0 hc

/-- **The zeros added between heights `T ≤ T'` lie above `T`**: if `Γ T' = Γ T + D`, every
`γ ∈ D` has `T < γ`. -/
theorem zeroData_split_gt {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {T T' : ℝ} (h : T ≤ T') {D : Multiset ℝ} (hD : Γ T' = Γ T + D) : ∀ γ ∈ D, T < γ := by
  intro γ hγ
  by_contra hle
  push_neg at hle
  have hc : 0 < D.count γ := Multiset.count_pos.mpr hγ
  have h1 : (Γ T').count γ = (Γ T).count γ + D.count γ := by
    rw [hD, Multiset.count_add]
  rw [hΓ T' γ, hΓ T γ] at h1
  have h2 : critOrder T' γ = critOrder T γ := by
    unfold critOrder
    by_cases h0 : 0 < γ
    · rw [if_pos ⟨h0, le_trans hle h⟩, if_pos ⟨h0, hle⟩]
    · rw [if_neg (fun h' => h0 h'.1), if_neg (fun h' => h0 h'.1)]
  omega

/-- A multiset sum of nonnegative terms is nonnegative. -/
theorem msum_nonneg {s : Multiset ℝ} {f : ℝ → ℝ} (h : ∀ γ ∈ s, 0 ≤ f γ) :
    0 ≤ (s.map f).sum := by
  refine Multiset.sum_nonneg (fun y hy => ?_)
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hy
  exact h γ hγ

/-- `a ≤ b` and `c > 0` give `a/c ≤ b/c`. -/
theorem div_le_div_of_le_num {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [← mul_one_div a c, ← mul_one_div b c]
  exact mul_le_mul_of_nonneg_right hab (le_of_lt (one_div_pos.mpr hc))

/-- `log y ≤ 2 log(T + 2)` for `0 < y ≤ (T + 2)²`. -/
theorem log_le_two_log {y T : ℝ} (hy0 : 0 < y) (hy : y ≤ (T + 2) ^ 2) :
    Real.log y ≤ 2 * Real.log (T + 2) := by
  have h := Real.log_le_log hy0 hy
  rw [Real.log_pow] at h
  push_cast at h
  exact h

/-! ## A harmonic bound and the weighted block sum -/

/-- `∑_{j<J} 1/(j + 1) ≤ 2 log(J + 1)`, from `1/(j + 1) ≤ 2/(j + 2) ≤ 2 (log(j + 2) - log(j + 1))`. -/
theorem sum_inv_succ_le_two_log (J : ℕ) :
    ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ≤ 2 * Real.log ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((J + 1 : ℕ) : ℝ) + 1 = (J : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have ha : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (J : ℝ) + 2 := by positivity
    have hlog : 1 / ((J : ℝ) + 2) ≤ Real.log ((J : ℝ) + 2) - Real.log ((J : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at h1
      have e : ((J : ℝ) + 1) / ((J : ℝ) + 2) - 1 = -(1 / ((J : ℝ) + 2)) := by
        rw [div_sub_one hb.ne', show (J : ℝ) + 1 - ((J : ℝ) + 2) = -1 by ring, neg_div]
      linarith
    have h2 : 1 / ((J : ℝ) + 1) ≤ 2 * (1 / ((J : ℝ) + 2)) := by
      have e : 2 * (1 / ((J : ℝ) + 2)) = 1 / (((J : ℝ) + 2) / 2) := by
        rw [one_div_div, mul_one_div]
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- **Pointwise majorant with harmonic weights.** If `|γ - t| < J`, then
`1/(1 + |γ - t|) ≤ ∑_{j<J} (1/(j + 1)) (1_{(t+j, t+j+1]}(γ) + 1_{(t-j-1, t-j]}(γ))`. -/
theorem inv_one_add_abs_le_blocks (t γ : ℝ) (J : ℕ) (hJ : |γ - t| < J) :
    1 / (1 + |γ - t|) ≤ ∑ j ∈ range J,
      1 / ((j : ℝ) + 1) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) := by
  obtain ⟨j, hj1, _, hb⟩ := exists_block t γ
  have hjJ : j < J := by
    have h1 : (j : ℝ) < J := lt_of_le_of_lt hj1 hJ
    exact_mod_cast h1
  have hnn : ∀ k ∈ range J,
      0 ≤ 1 / ((k : ℝ) + 1) * (blockInd (t + k) γ + blockInd (t - k - 1) γ) := by
    intro k _
    exact mul_nonneg (by positivity) (add_nonneg (blockInd_nonneg _ γ) (blockInd_nonneg _ γ))
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : 1 / (1 + |γ - t|) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos (by linarith)
  have h2 : 1 ≤ blockInd (t + j) γ + blockInd (t - j - 1) γ := by
    have e1 := blockInd_nonneg (t + j) γ
    have e2 := blockInd_nonneg (t - j - 1) γ
    rcases hb with hb | hb <;> linarith
  have h3 := le_mul_of_one_le_right (le_of_lt (one_div_pos.mpr hpos)) h2
  have h4 := Finset.single_le_sum (f := fun k : ℕ => 1 / ((k : ℝ) + 1) *
      (blockInd (t + k) γ + blockInd (t - k - 1) γ)) hnn (Finset.mem_range.mpr hjJ)
  exact h1.trans (h3.trans h4)

/-- **Weighted block sum.** If every unit block `(u, u + 1]` holds at most `C log(|u| + 2)` points
of `s` (`C ≥ 0`) and `|γ - t| < J` for every `γ ∈ s`, then
`∑_{γ∈s} 1/(1 + |γ - t|) ≤ 4 C log(|t| + J + 2) log(J + 1)`. -/
theorem sum_inv_one_add_abs_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (t : ℝ) (J : ℕ)
    (hJ : ∀ γ ∈ s, |γ - t| < J) :
    (s.map (fun γ => 1 / (1 + |γ - t|))).sum
      ≤ 4 * C * Real.log (|t| + J + 2) * Real.log ((J : ℝ) + 1) := by
  have hpt : ∀ γ ∈ s, 1 / (1 + |γ - t|) ≤ ∑ j ∈ range J,
      1 / ((j : ℝ) + 1) * (blockInd (t + j) γ + blockInd (t - j - 1) γ) :=
    fun γ hγ => inv_one_add_abs_le_blocks t γ J (hJ γ hγ)
  have ht : 0 ≤ |t| := abs_nonneg t
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hL0 : 0 ≤ Real.log (|t| + J + 2) := Real.log_nonneg (by linarith)
  have hterm : ∀ j ∈ range J, 1 / ((j : ℝ) + 1) *
      ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ))
      ≤ 1 / ((j : ℝ) + 1) * (2 * C * Real.log (|t| + J + 2)) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hj1 : j + 1 ≤ J := by omega
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (blockCount s (t + j) : ℝ) ≤ C * Real.log (|t| + J + 2) := by
      refine (hC (t + j)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      refine Real.log_le_log (by positivity) ?_
      have hab : |t + (j : ℝ)| ≤ |t| + j :=
        abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      linarith
    have h2 : (blockCount s (t - j - 1) : ℝ) ≤ C * Real.log (|t| + J + 2) := by
      refine (hC (t - j - 1)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      refine Real.log_le_log (by positivity) ?_
      have hab : |t - (j : ℝ) - 1| ≤ |t| + j + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      linarith
    have hsum : (blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ)
        ≤ 2 * C * Real.log (|t| + J + 2) := by linarith
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hH := sum_inv_succ_le_two_log J
  have hK : 0 ≤ 2 * C * Real.log (|t| + J + 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) hL0
  calc (s.map (fun γ => 1 / (1 + |γ - t|))).sum
      ≤ (s.map (fun γ => ∑ j ∈ range J, 1 / ((j : ℝ) + 1) *
          (blockInd (t + j) γ + blockInd (t - j - 1) γ))).sum :=
        Multiset.sum_map_le_sum_map _ _ hpt
    _ = ∑ j ∈ range J, (s.map (fun γ => 1 / ((j : ℝ) + 1) *
          (blockInd (t + j) γ + blockInd (t - j - 1) γ))).sum :=
        multiset_sum_map_finset_sum s J
          (fun j γ => 1 / ((j : ℝ) + 1) * (blockInd (t + j) γ + blockInd (t - j - 1) γ))
    _ = ∑ j ∈ range J, 1 / ((j : ℝ) + 1) *
          ((blockCount s (t + j) : ℝ) + (blockCount s (t - j - 1) : ℝ)) :=
        Finset.sum_congr rfl (fun j _ => sum_map_block_pair s _ _ _)
    _ ≤ ∑ j ∈ range J, 1 / ((j : ℝ) + 1) * (2 * C * Real.log (|t| + J + 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ range J, 1 / ((j : ℝ) + 1)) * (2 * C * Real.log (|t| + J + 2)) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * Real.log ((J : ℝ) + 1)) * (2 * C * Real.log (|t| + J + 2)) :=
        mul_le_mul_of_nonneg_right hH hK
    _ = 4 * C * Real.log (|t| + J + 2) * Real.log ((J : ℝ) + 1) := by ring

/-! ## The decay bound at a real distance -/

/-- **Decay of the Cauchy sum at a real distance.** If every unit block `(u, u + 1]` holds at most
`C log(|u| + 2)` points of `s` (`C ≥ 0`) and every point of `s` is at distance `≥ d ≥ 0` from
`t`, then `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 64 C (log(|t| + 2) + log(d + 1) + 2)/(1 + d)`.
For `d < 1` this is the uniform bound `32 C log(|t| + 2)`; for `d ≥ 1` it is
`cauchySum_le_of_blockCount_far` with `m + 1 = ⌊d⌋₊ ≥ (1 + d)/4`. -/
theorem cauchySum_le_of_blockCount_dist (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (t d : ℝ) (hd : 0 ≤ d)
    (hfar : ∀ γ ∈ s, d ≤ |γ - t|) :
    (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
      ≤ 64 * C * (Real.log (|t| + 2) + Real.log (d + 1) + 2) / (1 + d) := by
  have hL0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hl0 : 0 ≤ Real.log (d + 1) := Real.log_nonneg (by linarith)
  have hN0 : 0 ≤ Real.log (|t| + 2) + Real.log (d + 1) + 2 := by linarith
  have h1d : (0 : ℝ) < 1 + d := by linarith
  rcases lt_or_ge d 1 with hd1 | hd1
  · have h := cauchySum_le_of_blockCount s hC0 hC t
    refine h.trans ?_
    rw [le_div_iff₀ h1d]
    have e1 : C * Real.log (|t| + 2) * (1 + d) ≤ C * Real.log (|t| + 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 hL0)
    have e2 : 0 ≤ C * (Real.log (d + 1) + 2) := mul_nonneg hC0 (by linarith)
    nlinarith [e1, e2]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊d⌋₊ := ⟨_, rfl⟩
    have hnd : (n : ℝ) ≤ d := by rw [hn]; exact Nat.floor_le hd
    have hdn : d < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one d
    have hn0 : 0 < n := by
      have h' : (0 : ℝ) < n := by linarith
      exact_mod_cast h'
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hmR : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
    rw [hmR] at hnd hdn
    have hfar' : ∀ γ ∈ s, (m : ℝ) + 1 ≤ |γ - t| := fun γ hγ => le_trans hnd (hfar γ hγ)
    have h := cauchySum_le_of_blockCount_far s hC0 hC t m hfar'
    refine h.trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlog : Real.log ((m : ℝ) + 1) ≤ Real.log (d + 1) := Real.log_le_log hm1 (by linarith)
    rw [div_le_iff₀ hm1, div_mul_eq_mul_div, le_div_iff₀ h1d]
    have e1 : C * (Real.log (|t| + 2) + Real.log ((m : ℝ) + 1) + 2)
        ≤ C * (Real.log (|t| + 2) + Real.log (d + 1) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    have e2 : 1 + d ≤ 8 * ((m : ℝ) + 1) := by linarith
    have e4 := mul_le_mul e1 e2 h1d.le (mul_nonneg hC0 hN0)
    nlinarith [e4]

/-! ## Cauchy integrals -/

/-- `1/(1 + (a + b)²) ≤ 2/((1 + a)² + b²)` for `a, b ≥ 0`. -/
theorem inv_one_add_sq_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / (1 + (a + b) ^ 2) ≤ 2 * (1 / ((1 + a) ^ 2 + b ^ 2)) := by
  have h1 : 0 < (1 + a) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg a]
  have e : 2 * (1 / ((1 + a) ^ 2 + b ^ 2)) = 1 / (((1 + a) ^ 2 + b ^ 2) / 2) := by
    rw [one_div_div, mul_one_div]
  rw [e]
  exact one_div_le_one_div_of_le (by linarith)
    (by nlinarith [sq_nonneg (1 - a), mul_nonneg ha hb, sq_nonneg b])

/-- The scaled Cauchy kernel is integrable for `w ≥ 1`. -/
theorem integrable_scaledCauchy {w : ℝ} (hw : 1 ≤ w) (c : ℝ) :
    Integrable (fun t : ℝ => 1 / (w ^ 2 + (t - c) ^ 2)) := by
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hg : Integrable (fun t : ℝ => (1 + (t - c) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_sub_right c
  have hc : Continuous (fun t : ℝ => 1 / (w ^ 2 + (t - c) ^ 2)) := by
    have hD : Continuous (fun t : ℝ => w ^ 2 + (t - c) ^ 2) := by fun_prop
    have hI : Continuous (fun t : ℝ => (w ^ 2 + (t - c) ^ 2)⁻¹) :=
      hD.inv₀ (fun t => (show (0 : ℝ) < w ^ 2 + (t - c) ^ 2 by
        linarith [sq_nonneg (t - c)]).ne')
    simpa only [one_div] using hI
  refine hg.mono' hc.aestronglyMeasurable (ae_of_all _ (fun t => ?_))
  have h1 : 0 < 1 + (t - c) ^ 2 := by positivity
  have h3 : 0 ≤ 1 / (w ^ 2 + (t - c) ^ 2) := by positivity
  show ‖1 / (w ^ 2 + (t - c) ^ 2)‖ ≤ (1 + (t - c) ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg h3, ← one_div]
  exact one_div_le_one_div_of_le h1 (by linarith)

/-- **The scaled Cauchy integral**: `∫_ℝ dt/(w² + (t - c)²) = π/w` for `w ≥ 1`. -/
theorem integral_scaledCauchy {w : ℝ} (hw : 1 ≤ w) (c : ℝ) :
    ∫ t : ℝ, 1 / (w ^ 2 + (t - c) ^ 2) = π / w := by
  have hw0 : 0 < w := by linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.arctan ((t - c) / w) / w)
      (1 / (w ^ 2 + (t - c) ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t - c) / w) (1 / w) t :=
      ((hasDerivAt_id' t).sub_const c).div_const w
    have h2 := h1.arctan.div_const w
    convert h2 using 1
    have hw0' : w ≠ 0 := hw0.ne'
    have hq : w ^ 2 + (t - c) ^ 2 ≠ 0 := (show (0 : ℝ) < w ^ 2 + (t - c) ^ 2 by
      nlinarith [sq_nonneg (t - c)]).ne'
    field_simp
  have htop : Tendsto (fun t : ℝ => Real.arctan ((t - c) / w) / w) atTop (𝓝 (π / 2 / w)) := by
    have h1 : Tendsto (fun t : ℝ => (t - c) / w) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b * w + c, fun t ht => by
        rw [le_div_iff₀ hw0]
        linarith⟩)
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).div_const w
  have hbot : Tendsto (fun t : ℝ => Real.arctan ((t - c) / w) / w) atBot
      (𝓝 (-(π / 2) / w)) := by
    have h1 : Tendsto (fun t : ℝ => (t - c) / w) atBot atBot :=
      tendsto_atBot_atBot.mpr (fun b => ⟨b * w + c, fun t ht => by
        rw [div_le_iff₀ hw0]
        linarith⟩)
    exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).div_const w
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_scaledCauchy hw c) hbot htop]
  ring

/-- Integrability of a finite multiset sum, given integrability of the terms indexed by `s`. -/
theorem integrable_msum_map_mem (s : Multiset ℝ) (f : ℝ → ℝ → ℝ) :
    (∀ i ∈ s, Integrable (f i)) → Integrable (fun x : ℝ => (s.map (fun i => f i x)).sum) := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih hf
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons.mpr (Or.inl rfl))).add
      (ih (fun i hi => hf i (Multiset.mem_cons.mpr (Or.inr hi))))

/-- Integrals commute with finite multiset sums whose terms indexed by `s` are integrable. -/
theorem integral_msum_map_mem (s : Multiset ℝ) (f : ℝ → ℝ → ℝ) :
    (∀ i ∈ s, Integrable (f i)) →
      ∫ x : ℝ, (s.map (fun i => f i x)).sum = (s.map (fun i => ∫ x : ℝ, f i x)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ih hf
    have hs : ∀ i ∈ s, Integrable (f i) := fun i hi => hf i (Multiset.mem_cons.mpr (Or.inr hi))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hf a (Multiset.mem_cons.mpr (Or.inl rfl))) (integrable_msum_map_mem s f hs),
      ih hs]

/-! ## `∫₀ᵀ ((1 + t)⁻¹ + (1 + T - t)⁻¹) dt = 2 log(1 + T)` -/

theorem continuousOn_inv_one_add {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Set.uIcc 0 T) := by
  have h1 : ContinuousOn (fun t : ℝ => 1 + t) (Set.uIcc 0 T) := by fun_prop
  have h2 : Set.MapsTo (fun t : ℝ => 1 + t) (Set.uIcc 0 T) {0}ᶜ := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact Set.mem_compl_singleton_iff.mpr (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
  exact continuousOn_inv₀.comp h1 h2

theorem continuousOn_inv_one_add_sub {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t : ℝ => (1 + T - t)⁻¹) (Set.uIcc 0 T) := by
  have h1 : ContinuousOn (fun t : ℝ => 1 + T - t) (Set.uIcc 0 T) := by fun_prop
  have h2 : Set.MapsTo (fun t : ℝ => 1 + T - t) (Set.uIcc 0 T) {0}ᶜ := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact Set.mem_compl_singleton_iff.mpr (by linarith [ht.2] : (0 : ℝ) < 1 + T - t).ne'
  exact continuousOn_inv₀.comp h1 h2

theorem intervalIntegrable_inv_pair {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹ + (1 + T - t)⁻¹) volume 0 T :=
  (continuousOn_inv_one_add hT).intervalIntegrable.add
    (continuousOn_inv_one_add_sub hT).intervalIntegrable

/-- `∫₀ᵀ ((1 + t)⁻¹ + (1 + T - t)⁻¹) dt = 2 log(1 + T)` for `T ≥ 0`. -/
theorem integral_inv_pair {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ((1 + t)⁻¹ + (1 + T - t)⁻¹) = 2 * Real.log (1 + T) := by
  rw [intervalIntegral.integral_add (continuousOn_inv_one_add hT).intervalIntegrable
    (continuousOn_inv_one_add_sub hT).intervalIntegrable]
  have e1 : ∫ t in (0 : ℝ)..T, (1 + t)⁻¹ = ∫ u in (1 + 0 : ℝ)..(1 + T), u⁻¹ :=
    intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) 1
  have e2 : ∫ t in (0 : ℝ)..T, (1 + T - t)⁻¹ = ∫ u in (1 + T - T : ℝ)..(1 + T - 0), u⁻¹ :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) (1 + T)
  have h1T : (0 : ℝ) < 1 + T := by linarith
  rw [e1, e2, add_zero, sub_zero, show (1 : ℝ) + T - T = 1 by ring,
    integral_inv_of_pos one_pos h1T, div_one]
  ring

/-! ## The symmetric truncation split, and integrability of `|S_T|²` -/

/-- The reflected half of the symmetric truncation, `∑_{γ∈s} x^{-iγ}/(1 + (t + γ)²)`. -/
noncomputable def reflSum (s : Multiset ℝ) (x t : ℝ) : ℂ :=
  (s.map (fun γ => xPowI x (-γ) / (((1 + (t + γ) ^ 2 : ℝ)) : ℂ))).sum

/-- `zeroCauchySum = oneSidedSum + reflSum`. -/
theorem zeroCauchySum_eq_add (s : Multiset ℝ) (x t : ℝ) :
    zeroCauchySum s x t = oneSidedSum s x t + reflSum s x t := by
  unfold zeroCauchySum oneSidedSum reflSum
  rw [Multiset.sum_map_add]

/-- `‖reflSum s x t‖ ≤ ∑_{γ∈s} 1/(1 + (t + γ)²)`. -/
theorem norm_reflSum_le (s : Multiset ℝ) (x t : ℝ) :
    ‖reflSum s x t‖ ≤ (s.map (fun γ => 1 / (1 + (t + γ) ^ 2))).sum := by
  unfold reflSum
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ih)
    have h1 : (0 : ℝ) ≤ 1 + (t + a) ^ 2 := by positivity
    rw [norm_div, norm_xPowI, norm_ofReal_of_nonneg h1]

/-- `|S(s, x, t)|²` is integrable on `ℝ`: it is a finite sum of Cauchy pair kernels. -/
theorem integrable_normSq_oneSidedSum (s : Multiset ℝ) (x : ℝ) :
    Integrable (fun t : ℝ => Complex.normSq (oneSidedSum s x t)) := by
  have e : (fun t : ℝ => Complex.normSq (oneSidedSum s x t))
      = fun t : ℝ => ((s ×ˢ s).map (fun p : ℝ × ℝ => Real.cos (Real.log x * (p.1 - p.2)) *
          (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum := by
    funext t
    unfold oneSidedSum
    rw [normSq_xPowI_sum]
    exact (cauchy_pair_sum_eq s (Real.log x) t).symm
  rw [e]
  exact integrable_msum_map (s ×ˢ s)
    (fun p t => Real.cos (Real.log x * (p.1 - p.2)) *
      (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))
    (fun p => (integrable_cauchy_pair p.1 p.2).const_mul _)

end MPCClean

#print axioms MPCClean.blockCount_mono
#print axioms MPCClean.blockCount_le_of_split
#print axioms MPCClean.mem_zeroData_le
#print axioms MPCClean.zeroData_split_gt
#print axioms MPCClean.sum_inv_succ_le_two_log
#print axioms MPCClean.inv_one_add_abs_le_blocks
#print axioms MPCClean.sum_inv_one_add_abs_le
#print axioms MPCClean.cauchySum_le_of_blockCount_dist
#print axioms MPCClean.inv_one_add_sq_add_le
#print axioms MPCClean.integrable_scaledCauchy
#print axioms MPCClean.integral_scaledCauchy
#print axioms MPCClean.integrable_msum_map_mem
#print axioms MPCClean.integral_msum_map_mem
#print axioms MPCClean.integral_inv_pair
#print axioms MPCClean.zeroCauchySum_eq_add
#print axioms MPCClean.norm_reflSum_le
#print axioms MPCClean.integrable_normSq_oneSidedSum
