import MPCClean.CMRBound
import MPCClean.SVAvgReduce

/-!
# Lower bounds for long averages of `F(α)` past `α = 1` (run 72, angle 4)

The shadow of `[-L, L]` under the unit Fejér triangle is
`G_L(α) = ∫_{-L}^{L} (1 - |α - y|)₊ dy` (`shadowW`). It satisfies `0 ≤ G_L ≤ 1`
(`shadowW_nonneg`, `shadowW_le_one`) and, by Fubini on `[-L - 1, L + 1] × [-L, L]`, its pair-sum
kernel is `sinc(D/2)² · 2L sinc(LD)` with `D = (γ - γ') log T`
(`integral_shadowW_montgomeryF`). Since `sinc ≥ -1/4` (`sinc_ge_neg_quarter`), every pair
contributes at least `-(L/2) sinc(D/2)² w(γ - γ')`, and the diagonal pairs contribute `2L` each.
So, for every finite multiset `Γ`, every `T > 1` and every `L > 0`, with no hypothesis about `ζ`
(`fejer1_lower_window`):

`∫_{-L-1}^{L+1} F(α, T) dα ≥ (5L/2) · #Γ · ((T/2π) log T)⁻¹ - (L/2) ∫_{-1}^{1} (1 - |α|) F(α, T) dα`.

With `ZeroCountAsymptoticStatement` and the upper half of `MontgomeryFullStatement`
(`fejer1_le_of_montgomery`, run 71), this gives `∫_{-L-1}^{L+1} F ≥ 2L(11/12 - ε)` for all large
`T` (`symm_window_ge_of_montgomery`). `F` is even, so `∫_b^{b+ℓ} F = ½∫_{-(b+ℓ)}^{b+ℓ} F - ∫_0^b F`,
and the last integral is at most `(b + 2)(4/3 + ε)` (`integral_le_fejer1_real`). Hence
`(1/ℓ) ∫_b^{b+ℓ} F ≥ 11/12 - ε` for `b ≥ 0`, `ℓ ≥ (3b + 8)/min(ε, 1/2)` and `T ≥ T₀(ε)`
(`avgLower_eleven_twelfths_uniform`), and `AvgLowerBound (11/12)` in CMR's form, with `ℓ₀`
depending on `b` (`avgLowerBound_eleven_twelfths`). With run 71's upper bound this is a two-sided
window `[11/12, 4/3]` for long averages (`avgWindow_two_sided`).

All of this is known and not optimal. The argument is the Fejér case of the lower half of
Carneiro–Milinovich–Ramos (CMR, arXiv 2310.01913, Lemma 8 and Theorem 1), whose continuous shadow
gives `1 + c₀(C₁ - 1)` with `c₀ = min sin x / x = -0.217233…`. The Fejér constant itself is in
Carneiro–Chandee–Chirre–Milinovich (CCCM, arXiv 2108.09258, §2.4.2): with `c₀` in place of `-1/4`
the Fejér function gives `1 + c₀/3 = 0.92758…`, which CCCM reach through discrete Dirichlet kernels
(eq. (2.37)); a perturbation gives their `0.9278`, and CMR's Corollary 2 gives `0.9303`. `CMRLowerStatement` states CMR's constant in the form `AvgLowerBound`; it is not
proved here. CMR normalize by `N(T)` and the shadow there is `ĝ ∗ χ_[-L, L]` for a general test
function; here `F` is normalized by `(T/2π) log T` and `ĝ` is the Fejér triangle.

Nothing here bears on `F(α)` at a single point past `α = 1`. Both PCC and the Alternative
Hypothesis give long-range average `1`, so no bound of this kind can separate them (run 4), and
nothing here bears on `AvgPairHyp η`, the core barrier.
-/

namespace MPCClean

open Real

/-! ### `sinc ≥ -1/4` -/

/-- `sin y ≥ -y/4` for `y > 0`: `sin ≥ 0` on `[0, π]`, `sin y = -sin(y - π) ≥ π - y` on `[π, 4]`,
and `sin ≥ -1` beyond. -/
theorem sin_ge_neg_quarter_mul {y : ℝ} (hy : 0 < y) : -(y / 4) ≤ Real.sin y := by
  by_cases h1 : y ≤ Real.pi
  · have h := Real.sin_nonneg_of_nonneg_of_le_pi hy.le h1
    linarith
  · have h1' : Real.pi < y := lt_of_not_ge h1
    by_cases h2 : y ≤ 4
    · have hs : Real.sin (y - Real.pi) ≤ y - Real.pi := Real.sin_le (by linarith)
      rw [Real.sin_sub_pi] at hs
      have hpi := Real.pi_gt_three
      linarith
    · have h2' : 4 < y := lt_of_not_ge h2
      have h := Real.neg_one_le_sin y
      linarith

/-- `sinc x ≥ -1/4` for every real `x`. The true minimum is `c₀ = -0.217233…` (CMR, eq. (1.6)). -/
theorem sinc_ge_neg_quarter (x : ℝ) : -(1 / 4 : ℝ) ≤ Real.sinc x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy : 0 < -x := neg_pos.mpr hx
    have e : Real.sinc x = Real.sinc (-x) := (Real.sinc_neg x).symm
    rw [e, Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy]
    have h := sin_ge_neg_quarter_mul hy
    linarith
  · rw [hx, Real.sinc_zero]
    norm_num
  · rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
    have h := sin_ge_neg_quarter_mul hx
    linarith

/-! ### The unit triangle `trapW y 0` -/

theorem trapW_eq_zero {c s α : ℝ} (h : s + 1 ≤ |α - c|) : trapW c s α = 0 := by
  unfold trapW
  rw [min_eq_right (show s + 1 - |α - c| ≤ 1 by linarith [abs_nonneg (α - c)]),
    max_eq_left (show s + 1 - |α - c| ≤ 0 by linarith)]

theorem trapW_le_one (c s α : ℝ) : trapW c s α ≤ 1 := by
  unfold trapW
  exact max_le zero_le_one (min_le_left _ _)

/-- `(y, α) ↦ (1 - |α - y|)₊` is jointly continuous. -/
theorem continuous_trapW_uncurry : Continuous (fun p : ℝ × ℝ => trapW p.2 0 p.1) := by
  unfold trapW
  fun_prop

/-- The cosine transform of the unit triangle centred at `c`: `cos(cD) sinc(D/2)²`. -/
theorem integral_tri_cos (c D : ℝ) :
    ∫ α in (c - 0 - 1)..(c + 0 + 1), trapW c 0 α * Real.cos (α * D)
      = Real.cos (c * D) * Real.sinc (D / 2) ^ 2 := by
  by_cases hD : D = 0
  · subst hD
    rw [integral_trapW_cos_zero c 0 le_rfl]
    simp
  · have hD' : D ≠ 0 := hD
    rw [integral_trapW_cos_ne hD' c 0 le_rfl]
    have hx0 : D / 2 ≠ 0 := div_ne_zero hD' two_ne_zero
    have e1 : (c - 0) * D = c * D - (D / 2 - D / 2) := by ring
    have e2 : (c - 0 - 1) * D = c * D - (D / 2 + D / 2) := by ring
    have e3 : (c + 0) * D = c * D + (D / 2 - D / 2) := by ring
    have e4 : (c + 0 + 1) * D = c * D + (D / 2 + D / 2) := by ring
    rw [e1, e2, e3, e4, cos_four_combo, Real.sinc_of_ne_zero hx0]
    set v := Real.sin (D / 2) with hv
    have hR : Real.cos (c * D) * (v / (D / 2)) ^ 2 = 4 * (Real.cos (c * D) * v ^ 2) / D ^ 2 := by
      field_simp
      ring
    rw [hR]
    ring

/-- The integrand `trapW y 0 α · f α` vanishes off `[y - 1, y + 1]`, so for `a ≤ y - 1` and
`y + 1 ≤ b` its integral over `[a, b]` is its integral over `[y - 1, y + 1]`. -/
theorem integral_tri_shrink {a b y : ℝ} (ha : a ≤ y - 0 - 1) (hb : y + 0 + 1 ≤ b) (f : ℝ → ℝ)
    (hf : Continuous f) :
    ∫ α in a..b, trapW y 0 α * f α = ∫ α in (y - 0 - 1)..(y + 0 + 1), trapW y 0 α * f α := by
  have hcont : Continuous (fun α => trapW y 0 α * f α) := (continuous_trapW y 0).mul hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a (y - 0 - 1))
      (hcont.intervalIntegrable (y - 0 - 1) b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (y - 0 - 1) (y + 0 + 1)) (hcont.intervalIntegrable (y + 0 + 1) b)]
  have h1 : ∫ α in a..(y - 0 - 1), trapW y 0 α * f α = 0 := by
    have e : ∫ α in a..(y - 0 - 1), trapW y 0 α * f α = ∫ α in a..(y - 0 - 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun α hα => ?_)
      rw [Set.uIcc_of_le ha] at hα
      have hz : trapW y 0 α = 0 := trapW_eq_zero (show (0 : ℝ) + 1 ≤ |α - y| by
        rw [abs_of_nonpos (show α - y ≤ 0 by linarith [hα.2])]
        linarith [hα.2])
      show trapW y 0 α * f α = 0
      rw [hz, zero_mul]
    rw [e, intervalIntegral.integral_zero]
  have h3 : ∫ α in (y + 0 + 1)..b, trapW y 0 α * f α = 0 := by
    have e : ∫ α in (y + 0 + 1)..b, trapW y 0 α * f α = ∫ α in (y + 0 + 1)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun α hα => ?_)
      rw [Set.uIcc_of_le hb] at hα
      have hz : trapW y 0 α = 0 := trapW_eq_zero (show (0 : ℝ) + 1 ≤ |α - y| by
        rw [abs_of_nonneg (show 0 ≤ α - y by linarith [hα.1])]
        linarith [hα.1])
      show trapW y 0 α * f α = 0
      rw [hz, zero_mul]
    rw [e, intervalIntegral.integral_zero]
  rw [h1, h3]
  ring

/-- `∫_{-L}^{L} cos(yD) dy = 2L sinc(LD)` for `L > 0`. -/
theorem integral_cos_symm {L : ℝ} (hL : 0 < L) (D : ℝ) :
    ∫ y in (-L)..L, Real.cos (y * D) = 2 * L * Real.sinc (L * D) := by
  by_cases hD : D = 0
  · subst hD
    rw [integral_trapMid_zero]
    simp only [mul_zero, Real.sinc_zero, mul_one]
    ring
  · have hD' : D ≠ 0 := hD
    have hL' : L ≠ 0 := hL.ne'
    have hLD : L * D ≠ 0 := mul_ne_zero hL' hD'
    rw [integral_trapMid_cos hD', Real.sinc_of_ne_zero hLD, neg_mul, Real.sin_neg]
    field_simp
    ring

/-! ### The shadow `G_L` -/

/-- The shadow of `[-L, L]` under the unit Fejér triangle:
`G_L(α) = ∫_{-L}^{L} (1 - |α - y|)₊ dy`, written with `trapW y 0 α = (1 - |α - y|)₊`. -/
noncomputable def shadowW (L α : ℝ) : ℝ := ∫ y in (-L)..L, trapW y 0 α

theorem shadowW_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ) : 0 ≤ shadowW L α :=
  intervalIntegral.integral_nonneg (by linarith) (fun y _ => trapW_nonneg _ _ _)

/-- `G_L ≤ 1`: the triangle centred at `α` has total mass `1` and is nonnegative. -/
theorem shadowW_le_one (L α : ℝ) (hL : 0 ≤ L) : shadowW L α ≤ 1 := by
  unfold shadowW
  have hm1 : min (-L) (α - 1) ≤ -L := min_le_left _ _
  have hm2 : min (-L) (α - 1) ≤ α - 1 := min_le_right _ _
  have hM1 : L ≤ max L (α + 1) := le_max_left _ _
  have hM2 : α + 1 ≤ max L (α + 1) := le_max_right _ _
  have hcont : Continuous (fun y : ℝ => trapW y 0 α) := by
    unfold trapW
    fun_prop
  have h1 : ∫ y in (-L)..L, trapW y 0 α ≤ ∫ y in (min (-L) (α - 1))..(max L (α + 1)), trapW y 0 α := by
    refine intervalIntegral.integral_mono_interval hm1 (by linarith) hM1 ?_ ?_
    · exact Filter.Eventually.of_forall (fun y => trapW_nonneg _ _ _)
    · exact hcont.intervalIntegrable _ _
  have hsplit : ∫ y in (min (-L) (α - 1))..(max L (α + 1)), trapW y 0 α
      = (∫ y in (min (-L) (α - 1))..(α - 1), trapW y 0 α)
        + (∫ y in (α - 1)..(α + 1), trapW y 0 α)
        + ∫ y in (α + 1)..(max L (α + 1)), trapW y 0 α := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (min (-L) (α - 1)) (α - 1))
        (hcont.intervalIntegrable (α - 1) (α + 1)),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (min (-L) (α - 1)) (α + 1))
        (hcont.intervalIntegrable (α + 1) (max L (α + 1)))]
  have hA : ∫ y in (min (-L) (α - 1))..(α - 1), trapW y 0 α = 0 := by
    have e : ∫ y in (min (-L) (α - 1))..(α - 1), trapW y 0 α
        = ∫ y in (min (-L) (α - 1))..(α - 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le hm2] at hy
      show trapW y 0 α = 0
      exact trapW_eq_zero (show (0 : ℝ) + 1 ≤ |α - y| by
        rw [abs_of_nonneg (show 0 ≤ α - y by linarith [hy.2])]
        linarith [hy.2])
    rw [e, intervalIntegral.integral_zero]
  have hC : ∫ y in (α + 1)..(max L (α + 1)), trapW y 0 α = 0 := by
    have e : ∫ y in (α + 1)..(max L (α + 1)), trapW y 0 α
        = ∫ y in (α + 1)..(max L (α + 1)), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le hM2] at hy
      show trapW y 0 α = 0
      exact trapW_eq_zero (show (0 : ℝ) + 1 ≤ |α - y| by
        rw [abs_of_nonpos (show α - y ≤ 0 by linarith [hy.1])]
        linarith [hy.1])
    rw [e, intervalIntegral.integral_zero]
  have hB : ∫ y in (α - 1)..(α + 1), trapW y 0 α = 1 := by
    have h := integral_trapW_cos_zero α 0 le_rfl
    simp only [sub_zero, add_zero, mul_zero, Real.cos_zero, mul_one, zero_add] at h
    have e : ∫ y in (α - 1)..(α + 1), trapW y 0 α = ∫ y in (α - 1)..(α + 1), trapW α 0 y := by
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      show trapW y 0 α = trapW α 0 y
      unfold trapW
      rw [abs_sub_comm]
    rw [e]
    exact h
  linarith [h1, hsplit, hA, hB, hC]

theorem continuous_shadowW (L : ℝ) : Continuous (fun α => shadowW L α) := by
  have h : Continuous (Function.uncurry fun (α y : ℝ) => trapW y 0 α) := continuous_trapW_uncurry
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-L) L

/-! ### The shadow integral of `F` as a pair sum -/

/-- The shadow integral of `F(α, T)` as a pair sum, exact at every `T`, by Fubini on
`[-L - 1, L + 1] × [-L, L]`: with `D = (γ - γ') log T`,
`∫_{-L-1}^{L+1} G_L F = ((T/2π) log T)⁻¹ Σ 2L sinc(LD) sinc(D/2)² w(γ - γ')`. -/
theorem integral_shadowW_montgomeryF (Γ : Multiset ℝ) (T : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ α in (-L - 1)..(L + 1), shadowW L α * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          2 * L * Real.sinc (L * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum := by
  have hF := montgomeryF_continuous Γ T
  have h1 : ∫ α in (-L - 1)..(L + 1), shadowW L α * montgomeryF Γ T α
      = ∫ α in (-L - 1)..(L + 1), ∫ y in (-L)..L, trapW y 0 α * montgomeryF Γ T α := by
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    show shadowW L α * montgomeryF Γ T α = ∫ y in (-L)..L, trapW y 0 α * montgomeryF Γ T α
    unfold shadowW
    exact (intervalIntegral.integral_mul_const _ _).symm
  have hcont2 : Continuous (fun p : ℝ × ℝ => trapW p.2 0 p.1 * montgomeryF Γ T p.1) :=
    continuous_trapW_uncurry.mul (hF.comp continuous_fst)
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_Icc (a := -L - 1) (b := L + 1)).prod (isCompact_Icc (a := -L) (b := L)))
    hcont2.continuousOn
  have h2 : ∫ α in (-L - 1)..(L + 1), ∫ y in (-L)..L, trapW y 0 α * montgomeryF Γ T α
      = ∫ y in (-L)..L, ∫ α in (-L - 1)..(L + 1), trapW y 0 α * montgomeryF Γ T α :=
    intervalIntegral_swap_of_bound (F := fun α y => trapW y 0 α * montgomeryF Γ T α)
      (M := M) (by linarith) (by linarith) hcont2.measurable
      (fun α hα y hy => by
        have h := hM (α, y) (Set.mk_mem_prod hα hy)
        rw [Real.norm_eq_abs] at h
        exact h)
  have h3 : ∫ y in (-L)..L, ∫ α in (-L - 1)..(L + 1), trapW y 0 α * montgomeryF Γ T α
      = ∫ y in (-L)..L, (T / (2 * π) * Real.log T)⁻¹ *
          ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (show -L ≤ L by linarith)] at hy
    show ∫ α in (-L - 1)..(L + 1), trapW y 0 α * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
          ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum
    rw [integral_tri_shrink (show -L - 1 ≤ y - 0 - 1 by linarith [hy.1])
      (show y + 0 + 1 ≤ L + 1 by linarith [hy.2]) _ hF, integral_trapW_montgomeryF]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun p _ => ?_))
    rw [integral_tri_cos]
    ring
  have h4 : ∫ y in (-L)..L, (T / (2 * π) * Real.log T)⁻¹ *
          ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          2 * L * Real.sinc (L * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum := by
    rw [intervalIntegral.integral_const_mul, integral_multiset_sum_map]
    · congr 1
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun p _ => ?_))
      rw [intervalIntegral.integral_mul_const, integral_cos_symm hL]
    · intro p
      show Continuous (fun y : ℝ => Real.cos (y * ((p.1 - p.2) * Real.log T))
        * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))
      fun_prop
  rw [h1, h2, h3, h4]

/-! ### The finite-`T` lower bound, no hypothesis about `ζ` -/

/-- The nonnegative pair weight `(2L sinc(L u log T) + L/2) sinc(u log T / 2)² w(u)`. -/
noncomputable def shadowPair (L T u : ℝ) : ℝ :=
  (2 * L * Real.sinc (L * (u * Real.log T)) + L / 2) * (Real.sinc (u * Real.log T / 2) ^ 2 * mWeight u)

/-- The pair-sum inequality: the diagonal gives `#Γ · 5L/2` and every pair loses at most
`(L/2) sinc(D/2)² w`. -/
theorem pairSum_shadow_ge (Γ : Multiset ℝ) (T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    5 * L / 2 * (Γ.card : ℝ)
        - L / 2 * ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
            Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2))).sum
      ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          2 * L * Real.sinc (L * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum := by
  have hgnn : ∀ u, 0 ≤ shadowPair L T u := by
    intro u
    unfold shadowPair
    have h1 := sinc_ge_neg_quarter (L * (u * Real.log T))
    have h2 : 0 ≤ 2 * L * Real.sinc (L * (u * Real.log T)) + L / 2 := by
      nlinarith [mul_nonneg hL (show (0 : ℝ) ≤ Real.sinc (L * (u * Real.log T)) + 1 / 4 by
        linarith)]
    have h3 : 0 ≤ Real.sinc (u * Real.log T / 2) ^ 2 * mWeight u := by
      unfold mWeight
      positivity
    exact mul_nonneg h2 h3
  have hw0 : mWeight 0 = 1 := by norm_num [mWeight]
  have hg0 : shadowPair L T 0 = 5 * L / 2 := by
    simp only [shadowPair, zero_mul, mul_zero, zero_div, Real.sinc_zero, hw0]
    ring
  have key := multiset_pair_sum_ge Γ (shadowPair L T) hgnn
  rw [hg0] at key
  have hsplit : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => shadowPair L T (p.1 - p.2))).sum
      = ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          2 * L * Real.sinc (L * ((p.1 - p.2) * Real.log T))
            * (Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2)))).sum
        + L / 2 * ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
            Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2))).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun p _ => ?_))
    simp only [shadowPair]
    ring
  linarith [key, hsplit]

/-- **Finite-`T` lower bound, no hypothesis about `ζ`.** For every finite multiset `Γ`, `T > 1`
and `L > 0`:
`∫_{-L-1}^{L+1} F(α, T) dα ≥ (5L/2) · #Γ · ((T/2π) log T)⁻¹ - (L/2) ∫_{-1}^{1} (1 - |α|) F(α, T) dα`. -/
theorem fejer1_lower_window (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) {L : ℝ} (hL : 0 < L) :
    5 * L / 2 * ((Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹)
        - L / 2 * ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α
      ≤ ∫ α in (-L - 1)..(L + 1), montgomeryF Γ T α := by
  have hF := montgomeryF_continuous Γ T
  have hFnn := montgomeryF_nonneg Γ hT
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 : 0 < Real.log T := Real.log_pos hT
    have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
    positivity
  have hA : ∫ α in (-L - 1)..(L + 1), shadowW L α * montgomeryF Γ T α
      ≤ ∫ α in (-L - 1)..(L + 1), montgomeryF Γ T α := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact ((continuous_shadowW L).mul hF).intervalIntegrable _ _
    · exact hF.intervalIntegrable _ _
    · intro α _
      exact mul_le_of_le_one_left (hFnn α) (shadowW_le_one L α hL.le)
  rw [integral_shadowW_montgomeryF Γ T hL] at hA
  rw [integral_fejer1_montgomeryF]
  have key := pairSum_shadow_ge Γ T hL.le
  have hmul := mul_le_mul_of_nonneg_left key hC
  linarith [hmul, hA]

/-! ### The asymptotic reading -/

/-- From `ZeroCountAsymptoticStatement` and `MontgomeryFullStatement` (its upper half only):
`∫_{-L-1}^{L+1} F(α, T) dα ≥ 2L(11/12 - ε)` for every `L > 0` and all `T ≥ T₀(ε)`. -/
theorem symm_window_ge_of_montgomery (hN : ZeroCountAsymptoticStatement)
    (hM : MontgomeryFullStatement) (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ)
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L > 0,
      2 * L * (11 / 12 - ε) ≤ ∫ α in (-L - 1)..(L + 1), montgomeryF (Γ T) T α := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hN hRH Γ hΓ (ε / 2) (by positivity)
  obtain ⟨T₂, hT₂⟩ := fejer1_le_of_montgomery hM hRH Γ hΓ (ε / 2) (by positivity)
  refine ⟨max (max T₁ T₂) 2, fun T hT L hL => ?_⟩
  have hm0 := le_max_left (max T₁ T₂) 2
  have hm1 : T₁ ≤ T := le_trans (le_trans (le_max_left T₁ T₂) hm0) hT
  have hm2 : T₂ ≤ T := le_trans (le_trans (le_max_right T₁ T₂) hm0) hT
  have hm3 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1 : ℝ) < T := by linarith
  have hcount := (abs_le.mp (hT₁ T hm1)).1
  have hfej := hT₂ T hm2
  have hlow := fejer1_lower_window (Γ T) hT1 hL
  have p1 := mul_nonneg hL.le (show (0 : ℝ) ≤
    ((Γ T).card : ℝ) * (T / (2 * π) * Real.log T)⁻¹ - (1 - ε / 2) by linarith)
  have p2 := mul_nonneg hL.le (show (0 : ℝ) ≤
    4 / 3 + ε / 2 - ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF (Γ T) T α by linarith)
  have p3 := mul_nonneg hL.le hε.le
  linarith [p1, p2, p3, hlow]

/-- `∫_{-X}^{X} F = 2 ∫_0^X F`, since `F` is even. -/
theorem integral_symm_eq_two_mul (Γ : Multiset ℝ) (T X : ℝ) :
    ∫ α in (-X)..X, montgomeryF Γ T α = 2 * ∫ α in (0 : ℝ)..X, montgomeryF Γ T α := by
  have hF := montgomeryF_continuous Γ T
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := X)
    (f := fun α : ℝ => montgomeryF Γ T α)
  simp only [neg_zero, montgomeryF_neg] at h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := MeasureTheory.volume) (-X) 0)
    (hF.intervalIntegrable (μ := MeasureTheory.volume) 0 X)
  linarith [h, hsplit]

/-- The Fejér constant `11/12`, with `T₀` depending on `ε` only: from
`ZeroCountAsymptoticStatement` and `MontgomeryFullStatement`, for every `ε > 0` there is `T₀`
such that `(1/ℓ) ∫_b^{b+ℓ} F(α, T) dα ≥ 11/12 - ε` for every `b ≥ 0`, every
`ℓ ≥ (3b + 8)/min(ε, 1/2)` and every `T ≥ T₀`. -/
theorem avgLower_eleven_twelfths_uniform (hN : ZeroCountAsymptoticStatement)
    (hM : MontgomeryFullStatement) (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ)
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ b ≥ (0 : ℝ), ∀ ℓ ≥ (3 * b + 8) / min ε (1 / 2), ∀ T ≥ T₀,
      11 / 12 - ε ≤ (∫ α in b..(b + ℓ), montgomeryF (Γ T) T α) / ℓ := by
  intro ε hε
  have hε'pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hε'le : min ε (1 / 2) ≤ ε := min_le_left _ _
  have hε'half : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  obtain ⟨T₁, hT₁⟩ := symm_window_ge_of_montgomery hN hM hRH Γ hΓ (min ε (1 / 2) / 2)
    (by positivity)
  obtain ⟨T₂, hT₂⟩ := fejer1_le_of_montgomery hM hRH Γ hΓ (min ε (1 / 2) / 3) (by positivity)
  refine ⟨max (max T₁ T₂) 2, fun b hb ℓ hℓ T hT => ?_⟩
  set ε' := min ε (1 / 2) with hε'
  have hm0 := le_max_left (max T₁ T₂) 2
  have hm1 : T₁ ≤ T := le_trans (le_trans (le_max_left T₁ T₂) hm0) hT
  have hm2 : T₂ ≤ T := le_trans (le_trans (le_max_right T₁ T₂) hm0) hT
  have hm3 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1 : ℝ) < T := by linarith
  have hF := montgomeryF_continuous (Γ T) T
  have hℓε : 3 * b + 8 ≤ ℓ * ε' := by
    have h := mul_le_mul_of_nonneg_right hℓ hε'pos.le
    rwa [div_mul_cancel₀ _ hε'pos.ne'] at h
  have hq : 0 < (3 * b + 8) / ε' := div_pos (by linarith) hε'pos
  have hℓpos : 0 < ℓ := by linarith
  have hℓ16 : 16 ≤ ℓ := by
    have h := mul_nonneg hℓpos.le (show (0 : ℝ) ≤ 1 / 2 - ε' by linarith)
    nlinarith [h, hℓε, hb]
  have hL : 0 < b + ℓ - 1 := by linarith
  have hsym := hT₁ T hm1 (b + ℓ - 1) hL
  have e1 : -(b + ℓ - 1) - 1 = -(b + ℓ) := by ring
  have e2 : b + ℓ - 1 + 1 = b + ℓ := by ring
  rw [e1, e2, integral_symm_eq_two_mul] at hsym
  have hup := integral_le_fejer1_real (Γ T) hT1 0 hb
  rw [zero_add] at hup
  have hupb : ∫ α in (0 : ℝ)..b, montgomeryF (Γ T) T α ≤ (b + 2) * (4 / 3 + ε' / 3) :=
    hup.trans (mul_le_mul_of_nonneg_left (hT₂ T hm2) (by linarith))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
    (hF.intervalIntegrable (μ := MeasureTheory.volume) b (b + ℓ))
  have p1 := mul_nonneg hb (show (0 : ℝ) ≤ 1 / 2 - ε' by linarith)
  have p2 := mul_nonneg hℓpos.le (show (0 : ℝ) ≤ ε - ε' by linarith)
  rw [le_div_iff₀ hℓpos]
  linarith [hsym, hupb, hsplit, hℓε, p1, p2, hε'half, hε'pos.le, hb]

/-! ### CMR's form of the long-average lower bound -/

/-- A long-average lower bound `c` for `F` in the form of CMR's Theorem 1 (arXiv 2310.01913,
lower half, Lemma 8): under RH, for every `ε > 0` and every `b ≥ 1` there is `ℓ₀` such that for
every window length `ℓ ≥ ℓ₀`, `(1/ℓ) ∫_b^{b+ℓ} F(α, T) dα ≥ c - ε` for all large `T`. Here `ℓ₀`
depends on `b`, as in CMR. `F` is normalized by `(T/2π) log T`; CMR normalize by `N(T)`, which
differs by a factor `1 + o(1)` under RH (Riemann–von Mangoldt); that translation is not
formalized. -/
def AvgLowerBound (c : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∀ b ≥ (1 : ℝ), ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        c - ε ≤ (∫ α in b..(b + ℓ), montgomeryF (Γ T) T α) / ℓ

theorem AvgLowerBound.mono {c c' : ℝ} (hc : c' ≤ c) (h : AvgLowerBound c) :
    AvgLowerBound c' := by
  intro hRH Γ hΓ ε hε b hb
  obtain ⟨ℓ₀, hℓ₀⟩ := h hRH Γ hΓ ε hε b hb
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hℓ₀ ℓ hℓ
  exact ⟨T₀, fun T hT => le_trans (by linarith) (hT₀ T hT)⟩

/-- `AvgLowerBound (11/12)` from `ZeroCountAsymptoticStatement` and `MontgomeryFullStatement`.
CCCM's `0.9278` and CMR's `0.9303` are sharper. -/
theorem avgLowerBound_eleven_twelfths (hN : ZeroCountAsymptoticStatement)
    (hM : MontgomeryFullStatement) : AvgLowerBound (11 / 12) := by
  intro hRH Γ hΓ ε hε b hb
  obtain ⟨T₀, h⟩ := avgLower_eleven_twelfths_uniform hN hM hRH Γ hΓ ε hε
  exact ⟨(3 * b + 8) / min ε (1 / 2),
    fun ℓ hℓ => ⟨T₀, fun T hT => h b (by linarith) ℓ hℓ T hT⟩⟩

/-- The two-sided window for long averages: `AvgLowerBound (11/12)` and `AvgUpperBound (4/3)`. -/
theorem avgWindow_two_sided (hN : ZeroCountAsymptoticStatement) (hM : MontgomeryFullStatement) :
    AvgLowerBound (11 / 12) ∧ AvgUpperBound (4 / 3) :=
  ⟨avgLowerBound_eleven_twelfths hN hM, avgUpperBound_four_thirds hM⟩

/-- STATEMENT of a consequence of a known theorem (Carneiro–Milinovich–Ramos, arXiv 2310.01913,
Theorem 1 lower half and Corollary 2, `0.9303`), in the form of `AvgLowerBound`. Passing to this
normalization needs Riemann–von Mangoldt. Not proved here. -/
def CMRLowerStatement : Prop := AvgLowerBound (9303 / 10000)

/-- CMR's constant implies the Fejér one, since `11/12 ≤ 0.9303`. -/
theorem avgLowerBound_eleven_twelfths_of_cmr (h : CMRLowerStatement) : AvgLowerBound (11 / 12) :=
  AvgLowerBound.mono (by norm_num) h

end MPCClean

#print axioms MPCClean.sin_ge_neg_quarter_mul
#print axioms MPCClean.sinc_ge_neg_quarter
#print axioms MPCClean.trapW_eq_zero
#print axioms MPCClean.trapW_le_one
#print axioms MPCClean.continuous_trapW_uncurry
#print axioms MPCClean.integral_tri_cos
#print axioms MPCClean.integral_tri_shrink
#print axioms MPCClean.integral_cos_symm
#print axioms MPCClean.shadowW_nonneg
#print axioms MPCClean.shadowW_le_one
#print axioms MPCClean.continuous_shadowW
#print axioms MPCClean.integral_shadowW_montgomeryF
#print axioms MPCClean.pairSum_shadow_ge
#print axioms MPCClean.fejer1_lower_window
#print axioms MPCClean.symm_window_ge_of_montgomery
#print axioms MPCClean.integral_symm_eq_two_mul
#print axioms MPCClean.avgLower_eleven_twelfths_uniform
#print axioms MPCClean.AvgLowerBound.mono
#print axioms MPCClean.avgLowerBound_eleven_twelfths
#print axioms MPCClean.avgWindow_two_sided
#print axioms MPCClean.avgLowerBound_eleven_twelfths_of_cmr
