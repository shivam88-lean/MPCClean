import Mathlib
import MPCClean.PsiOneZeros

/-!
# Angle 13 step 36 (run 46), M3: good heights

The horizontal edges of `perronEdges` (`PsiOneZeros.lean`) need heights `T` that stay away from
the ordinates of the zeros. This file proves the classical choice for the zeros on the critical
line, without RH (under RH, which `perron_integral_eq_zeroSum` assumes, these are all the
nontrivial zeros; a bound for `ζ'/ζ` on the edges by Landau's lemma, M4, needs distance from all
of them, so M4 is to be stated under RH or this lemma strengthened):

* **Pigeonhole** (`exists_far_point`). For a finite set `S ⊆ ℝ` and any `a`, some
  `t ∈ [a, a + 1]` has `|t - γ| ≥ 1/(2(#S + 1))` for every `γ ∈ S`: of the `#S + 2` grid points
  `a + j/(#S + 1)`, each point of `S` is closer than `1/(2(#S + 1))` to at most one.
* **Good heights** (`exists_good_height`). There is `c > 0` such that for every `T₀ ≥ 2` some
  `T ∈ [T₀, T₀ + 1]` has `|T - γ| ≥ c/log(T₀ + 3)` for every `γ` with `ζ(1/2 + iγ) = 0`. The local
  zero count (`localZeroCount_holds`, run 33) puts at most `3C log(T₀ + 3)` distinct ordinates in
  `(T₀ - 1, T₀ + 2]`, and ordinates outside it are at distance at least `1` from `[T₀, T₀ + 1]`.
  In particular `ζ(1/2 + iT) ≠ 0` (`good_height_ne_zero`), so these `T` satisfy
  `perron_integral_eq_zeroSum`'s hypothesis.

This is link M3 of the plan; the bounds for `ζ'/ζ` on the edges at such heights (M4, M5) are not
here. Classical (Davenport, *Multiplicative Number Theory*, chs. 15 and 17), only formalized.
Nothing here bears on `AvgPairHyp η`.
-/

open scoped Real

namespace MPCClean

/-- **Pigeonhole.** For a finite `S ⊆ ℝ` and any `a`, some `t ∈ [a, a + 1]` is at distance at least
`1/(2(#S + 1))` from every point of `S`. -/
theorem exists_far_point (S : Finset ℝ) (a : ℝ) :
    ∃ t ∈ Set.Icc a (a + 1), ∀ γ ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |t - γ| := by
  by_contra hcon
  have hN : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hbad : ∀ j ∈ Finset.range (S.card + 2), ∃ γ ∈ S,
      |a + (j : ℝ) / ((S.card : ℝ) + 1) - γ| < 1 / (2 * ((S.card : ℝ) + 1)) := by
    intro j hj
    have hj' : (j : ℝ) ≤ (S.card : ℝ) + 1 := by
      have h : j ≤ S.card + 1 := by
        have := Finset.mem_range.mp hj
        omega
      exact_mod_cast h
    have hmem : a + (j : ℝ) / ((S.card : ℝ) + 1) ∈ Set.Icc a (a + 1) := by
      constructor
      · have h : 0 ≤ (j : ℝ) / ((S.card : ℝ) + 1) := div_nonneg (Nat.cast_nonneg j) hN.le
        linarith
      · have h : (j : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := (div_le_one hN).mpr hj'
        linarith
    by_contra h
    apply hcon
    refine ⟨_, hmem, fun γ hγ => ?_⟩
    by_contra h'
    exact h ⟨γ, hγ, not_le.mp h'⟩
  choose! f hfS hf using hbad
  have hinj : Set.InjOn f (Finset.range (S.card + 2) : Set ℕ) := by
    intro j hj j' hj' hjj
    by_contra hne
    have h1 := hf j hj
    have h2 := hf j' hj'
    rw [← hjj] at h2
    have htri := abs_sub_le (a + (j : ℝ) / ((S.card : ℝ) + 1)) (f j)
      (a + (j' : ℝ) / ((S.card : ℝ) + 1))
    rw [abs_sub_comm (f j)] at htri
    have hdiff : a + (j : ℝ) / ((S.card : ℝ) + 1) - (a + (j' : ℝ) / ((S.card : ℝ) + 1)) =
        ((j : ℝ) - j') / ((S.card : ℝ) + 1) := by ring
    rw [hdiff, abs_div, abs_of_pos hN] at htri
    have hjj' : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h' : j + 1 ≤ j' := h
        have h'' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h'
        rw [abs_of_neg (by linarith)]
        linarith
      · have h' : j' + 1 ≤ j := h
        have h'' : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [abs_of_pos (by linarith)]
        linarith
    have hlow : 1 / ((S.card : ℝ) + 1) ≤ |(j : ℝ) - j'| / ((S.card : ℝ) + 1) := by
      first
        | exact div_le_div_of_nonneg_right hjj' hN.le
        | gcongr
    have heq : 1 / (2 * ((S.card : ℝ) + 1)) = 1 / 2 * (1 / ((S.card : ℝ) + 1)) :=
      (one_div_mul_one_div 2 _).symm
    linarith
  have hcard := Finset.card_le_card_of_injOn f (fun j hj => hfS j hj) hinj
  rw [Finset.card_range] at hcard
  omega

/-- The distinct ordinates of a multiset in the unit block `(u, u + 1]`. -/
noncomputable def ordBlock (s : Multiset ℝ) (u : ℝ) : Finset ℝ :=
  (s.filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset

theorem mem_ordBlock {s : Multiset ℝ} {u γ : ℝ} :
    γ ∈ ordBlock s u ↔ γ ∈ s ∧ u < γ ∧ γ ≤ u + 1 := by
  unfold ordBlock
  rw [Multiset.mem_toFinset, Multiset.mem_filter]

theorem card_ordBlock_le (s : Multiset ℝ) (u : ℝ) : (ordBlock s u).card ≤ blockCount s u :=
  Multiset.toFinset_card_le _

/-- **M3, good heights.** There is `c > 0` such that every `[T₀, T₀ + 1]` with `T₀ ≥ 2` contains a
height `T` with `|T - γ| ≥ c/log(T₀ + 3)` for every `γ` with `ζ(1/2 + iγ) = 0`. -/
theorem exists_good_height : ∃ c > 0, ∀ T₀ : ℝ, 2 ≤ T₀ → ∃ T ∈ Set.Icc T₀ (T₀ + 1),
    ∀ γ : ℝ, riemannZeta (critPt γ) = 0 → c / Real.log (T₀ + 3) ≤ |T - γ| := by
  have hz : ∀ T : ℝ, ∃ Γ : Multiset ℝ, IsCriticalOrdinates T Γ := zeroDataExists
  choose Γ hΓ using hz
  obtain ⟨C, hC⟩ := localZeroCount_holds Γ hΓ
  obtain ⟨C', hC'0, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ C' * Real.log (|u| + 2) :=
    ⟨max C 0, le_max_right _ _, fun T u => (hC T u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.log_nonneg (by linarith [abs_nonneg u])))⟩
  have hc0 : (0 : ℝ) < 2 * (3 * C' + 1) := by linarith
  refine ⟨1 / (2 * (3 * C' + 1)), one_div_pos.mpr hc0, fun T₀ hT₀ => ?_⟩
  set S : Finset ℝ := ordBlock (Γ (T₀ + 3)) (T₀ - 1) ∪ ordBlock (Γ (T₀ + 3)) T₀ ∪
    ordBlock (Γ (T₀ + 3)) (T₀ + 1) with hS
  obtain ⟨T, hT, hfar⟩ := exists_far_point S T₀
  refine ⟨T, hT, fun γ hγ => ?_⟩
  have hL : 1 < Real.log (T₀ + 3) := by
    have he : Real.exp 1 < T₀ + 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hblk : ∀ u : ℝ, |u| ≤ T₀ + 1 →
      ((ordBlock (Γ (T₀ + 3)) u).card : ℝ) ≤ C' * Real.log (T₀ + 3) := by
    intro u hu
    have h1 : ((ordBlock (Γ (T₀ + 3)) u).card : ℝ) ≤ blockCount (Γ (T₀ + 3)) u := by
      exact_mod_cast card_ordBlock_le _ _
    have h2 : Real.log (|u| + 2) ≤ Real.log (T₀ + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    calc ((ordBlock (Γ (T₀ + 3)) u).card : ℝ) ≤ blockCount (Γ (T₀ + 3)) u := h1
      _ ≤ C' * Real.log (|u| + 2) := hC' _ _
      _ ≤ C' * Real.log (T₀ + 3) := mul_le_mul_of_nonneg_left h2 hC'0
  have hcard : (S.card : ℝ) ≤ 3 * C' * Real.log (T₀ + 3) := by
    have e1 := hblk (T₀ - 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have e2 := hblk T₀ (by rw [abs_of_nonneg (by linarith)]; linarith)
    have e3 := hblk (T₀ + 1) (le_of_eq (abs_of_nonneg (by linarith)))
    have hu : S.card ≤ (ordBlock (Γ (T₀ + 3)) (T₀ - 1)).card +
        (ordBlock (Γ (T₀ + 3)) T₀).card + (ordBlock (Γ (T₀ + 3)) (T₀ + 1)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hu' : (S.card : ℝ) ≤ ((ordBlock (Γ (T₀ + 3)) (T₀ - 1)).card : ℝ) +
        ((ordBlock (Γ (T₀ + 3)) T₀).card : ℝ) + ((ordBlock (Γ (T₀ + 3)) (T₀ + 1)).card : ℝ) := by
      exact_mod_cast hu
    linarith
  have hkey : 1 / (2 * (3 * C' + 1)) / Real.log (T₀ + 3) ≤ 1 / (2 * ((S.card : ℝ) + 1)) := by
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  by_cases hnear : T₀ - 1 < γ ∧ γ ≤ T₀ + 2
  · have hγΓ : γ ∈ Γ (T₀ + 3) := (mem_of_isCriticalOrdinates (hΓ (T₀ + 3))).mpr
      ⟨by linarith [hnear.1], by linarith [hnear.2], hγ⟩
    have hγS : γ ∈ S := by
      rw [hS, Finset.mem_union, Finset.mem_union, mem_ordBlock, mem_ordBlock, mem_ordBlock]
      by_cases h1 : γ ≤ T₀
      · exact Or.inl (Or.inl ⟨hγΓ, hnear.1, by linarith⟩)
      · have h1' : T₀ < γ := not_le.mp h1
        by_cases h2 : γ ≤ T₀ + 1
        · exact Or.inl (Or.inr ⟨hγΓ, h1', h2⟩)
        · exact Or.inr ⟨hγΓ, not_le.mp h2, by linarith [hnear.2]⟩
    exact le_trans hkey (hfar γ hγS)
  · have h1 : 1 ≤ |T - γ| := by
      rcases not_and_or.mp hnear with h | h
      · have h' : γ ≤ T₀ - 1 := not_lt.mp h
        rw [abs_of_nonneg (by linarith [hT.1])]
        linarith [hT.1]
      · have h' : T₀ + 2 < γ := not_le.mp h
        rw [abs_of_neg (by linarith [hT.2])]
        linarith [hT.2]
    have hc2 : 1 / (2 * (3 * C' + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsmall : 1 / (2 * (3 * C' + 1)) / Real.log (T₀ + 3) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith

/-- A good height is not an ordinate: if `c > 0`, `T₀ ≥ 2` and `|T - γ| ≥ c/log(T₀ + 3)` for every
`γ` with `ζ(1/2 + iγ) = 0`, then `ζ(1/2 + iT) ≠ 0`. -/
theorem good_height_ne_zero {c T₀ T : ℝ} (hc : 0 < c) (hT₀ : 2 ≤ T₀)
    (h : ∀ γ : ℝ, riemannZeta (critPt γ) = 0 → c / Real.log (T₀ + 3) ≤ |T - γ|) :
    riemannZeta (critPt T) ≠ 0 := by
  intro hz
  have h1 := h T hz
  rw [sub_self, abs_zero] at h1
  have h2 : 0 < c / Real.log (T₀ + 3) := div_pos hc (Real.log_pos (by linarith))
  linarith

end MPCClean

#print axioms MPCClean.exists_far_point
#print axioms MPCClean.ordBlock
#print axioms MPCClean.mem_ordBlock
#print axioms MPCClean.card_ordBlock_le
#print axioms MPCClean.exists_good_height
#print axioms MPCClean.good_height_ne_zero
