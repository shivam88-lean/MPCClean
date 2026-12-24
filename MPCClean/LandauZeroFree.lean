import Mathlib

/-!
# Angle 13 step 40, second part (run 50): Landau's lemma for zero-free functions (L3, L4)

`LandauLemmaStatement` (stated in `PsiOneHorizontal.lean`, run 49; Montgomery–Vaughan,
*Multiplicative Number Theory I*, Lemma 6.3) is the last stated input of Ingham's formula for `ψ₁`
(`psiOneExplicit_of_landau`, `PsiOneLimit.lean`). This file proves its zero-free case.

* **L4** (`norm_deriv_le_of_re_le`). If `h` is holomorphic on `ball z₀ R`, `h z₀ = 0` and
  `Re h ≤ A` there with `A > 0`, then for `0 ≤ ρ < R` and `|z - z₀| ≤ ρ`,
  `‖h'(z)‖ ≤ 8 A R/(R - ρ)²`. Proof: Mathlib's `Complex.borelCaratheodory_zero` on the translate
  `w ↦ h(w + z₀)` gives `‖h(u)‖ ≤ 2A‖u - z₀‖/(R - ‖u - z₀‖) ≤ 2A R₁/(R - R₁)` for
  `‖u - z₀‖ ≤ R₁ = (R + ρ)/2`, and Cauchy's estimate
  (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the circle of radius `s = (R - ρ)/2`
  about `z`, which lies in `closedBall z₀ R₁`, gives `‖h'(z)‖ ≤ 2A R₁/s² = 4A(R + ρ)/(R - ρ)²`.
  This is the classical derivative form of Borel–Carathéodory (Titchmarsh, *The Theory of
  Functions*, §5.5), here with `h(z₀) = 0`.
* **L3, a holomorphic logarithm on a disc** (`exists_log_ball`). If `F` is holomorphic and
  zero-free on `ball z₀ R`, there is `H` holomorphic there with `H z₀ = 0`,
  `F = F(z₀) exp H` and `H' = F'/F` on the ball. Proof: `F'/F` is holomorphic on the ball, so it
  has a primitive `G` (`DifferentiableOn.isExactOn_ball`); with `H = G - G(z₀)`,
  `(F e^{-H})' = 0`, so `F e^{-H}` is constant on the (connected) ball.
* **Landau's lemma for zero-free functions** (`norm_logDeriv_le_of_zeroFree`). If `F` is
  holomorphic and zero-free on `ball z₀ R` and `‖F‖ ≤ M ‖F(z₀)‖` there, then
  `‖F'/F(z)‖ ≤ 8 R log M/(R - ρ)²` for `|z - z₀| ≤ ρ < R`. (`M ≥ 1` is forced at `z₀`.) Proof:
  `Re H = log ‖F‖ - log ‖F(z₀)‖ ≤ log M`, L4 with `A = log M + t` for every `t > 0`, and `t → 0`.

The rest of `LandauLemmaStatement` is in `LandauLemma.lean` (run 51, `landauLemma_holds`): with
`F = f/∏_{ρ∈Z}(z - ρ)^{m_ρ}`, zero-free on `|z - z₀| ≤ (1 - δ) r`, the maximum principle on
`|z - z₀| = r` and `|z - ρ| ≥ δ r` there give `‖F‖ ≤ M ((1 - δ)/δ)^N ‖F(z₀)‖` with
`N = ∑ m_ρ ≤ log M / log(1/(1 - δ))` by Jensen, and `F'/F = f'/f - ∑ m_ρ/(z - ρ)`. Classical
(Titchmarsh, *The Theory of the Riemann Zeta-Function*, §3.9; Montgomery–Vaughan Lemma 6.3), only
formalized. Nothing here bears on `AvgPairHyp η`.
-/

namespace MPCClean

/-- **L4: Borel–Carathéodory then Cauchy.** If `h` is holomorphic on `ball z₀ R`, `h z₀ = 0` and
`Re h ≤ A` on `ball z₀ R` with `A > 0`, then `‖deriv h z‖ ≤ 8 A R/(R - ρ)²` for `0 ≤ ρ < R` and
`z ∈ closedBall z₀ ρ`. -/
theorem norm_deriv_le_of_re_le {h : ℂ → ℂ} {z₀ : ℂ} {R ρ A : ℝ} (hA : 0 < A) (hρ : 0 ≤ ρ)
    (hρR : ρ < R) (hh : DifferentiableOn ℂ h (Metric.ball z₀ R))
    (hre : ∀ z ∈ Metric.ball z₀ R, (h z).re ≤ A) (h0 : h z₀ = 0) {z : ℂ}
    (hz : z ∈ Metric.closedBall z₀ ρ) :
    ‖deriv h z‖ ≤ 8 * A * R / (R - ρ) ^ 2 := by
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  have hd : 0 < R - ρ := by linarith
  set s : ℝ := (R - ρ) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set R₁ : ℝ := (R + ρ) / 2 with hR₁
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; linarith
  have hRR₁ : R - R₁ = s := by rw [hR₁, hs]; ring
  have hR₁R : R₁ < R := by rw [hR₁]; linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  -- the translate `g w = h (w + z₀)` on `ball 0 R`
  set g : ℂ → ℂ := fun w => h (w + z₀) with hg
  have hmaps : Set.MapsTo (fun w : ℂ => w + z₀) (Metric.ball 0 R) (Metric.ball z₀ R) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    show w + z₀ ∈ Metric.ball z₀ R
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hw
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    hh.comp (differentiableOn_id.add_const z₀) hmaps
  have hgre : Set.MapsTo g (Metric.ball 0 R) {w : ℂ | w.re ≤ A} := fun w hw =>
    show (h (w + z₀)).re ≤ A from hre (w + z₀) (hmaps hw)
  have hg0 : g 0 = 0 := by
    show h (0 + z₀) = 0
    rw [zero_add]
    exact h0
  -- Borel–Carathéodory on the circle of radius `s` about `z`
  have hsph : ∀ u ∈ Metric.sphere z s, ‖h u‖ ≤ 2 * A * R₁ / s := by
    intro u hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have htri := norm_sub_le_norm_sub_add_norm_sub u z z₀
    have ht : ‖u - z₀‖ ≤ R₁ := by
      rw [hR₁]
      rw [hs] at hu
      linarith
    have htR : ‖u - z₀‖ < R := by linarith
    have hmem : u - z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact htR
    have hbc := Complex.borelCaratheodory_zero hA hgd hgre hR hmem hg0
    have hgu : g (u - z₀) = h u := by
      show h (u - z₀ + z₀) = h u
      rw [sub_add_cancel]
    rw [hgu] at hbc
    have hRt : 0 < R - ‖u - z₀‖ := by linarith
    calc ‖h u‖ ≤ 2 * A * ‖u - z₀‖ / (R - ‖u - z₀‖) := hbc
      _ ≤ 2 * A * R₁ / (R - ‖u - z₀‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by linarith)) hRt.le
      _ ≤ 2 * A * R₁ / (R - R₁) :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) hR₁0) (by rw [hRR₁]; exact hs0)
            (by linarith)
      _ = 2 * A * R₁ / s := by rw [hRR₁]
  -- Cauchy's estimate on that circle
  have hsub : Metric.closedBall z s ⊆ Metric.ball z₀ R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub u z z₀
    rw [hs] at hu
    linarith
  have hdc : DiffContOnCl ℂ h (Metric.ball z s) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hs0.ne']
    exact hh.mono hsub
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs0 hdc hsph
  have hfin : 2 * A * R₁ / s / s = 4 * A * (R + ρ) / (R - ρ) ^ 2 := by
    rw [hR₁, hs, div_div, div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne'
      (pow_pos hd 2).ne']
    ring
  calc ‖deriv h z‖ ≤ 2 * A * R₁ / s / s := hcauchy
    _ = 4 * A * (R + ρ) / (R - ρ) ^ 2 := hfin
    _ ≤ 8 * A * R / (R - ρ) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith [mul_pos hA hd]) (sq_nonneg _)

/-- **L3: a holomorphic logarithm on a disc.** If `F` is holomorphic and zero-free on
`ball z₀ R`, `R > 0`, there is `H` holomorphic on the ball with `H z₀ = 0`,
`F z = F z₀ * exp (H z)` and `deriv H z = logDeriv F z` on the ball. -/
theorem exists_log_ball {F : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball z₀ R)) (hF0 : ∀ z ∈ Metric.ball z₀ R, F z ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball z₀ R) ∧ H z₀ = 0 ∧
      (∀ z ∈ Metric.ball z₀ R, F z = F z₀ * Complex.exp (H z)) ∧
      (∀ z ∈ Metric.ball z₀ R, deriv H z = logDeriv F z) := by
  have hUo : IsOpen (Metric.ball z₀ R) := Metric.isOpen_ball
  have hz₀ : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hFa : AnalyticOnNhd ℂ F (Metric.ball z₀ R) := hF.analyticOnNhd hUo
  have hF' : DifferentiableOn ℂ (deriv F) (Metric.ball z₀ R) := hFa.deriv.differentiableOn
  have hq : DifferentiableOn ℂ (fun z => deriv F z / F z) (Metric.ball z₀ R) := hF'.div hF hF0
  obtain ⟨G, hG⟩ := hq.isExactOn_ball
  have hHd : ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w => G w - G z₀) (deriv F z / F z) z :=
    fun z hz => (hG z hz).sub_const (G z₀)
  have hHdiff : DifferentiableOn ℂ (fun w => G w - G z₀) (Metric.ball z₀ R) := fun z hz =>
    (hHd z hz).differentiableAt.differentiableWithinAt
  -- `K = F e^{-H}` has derivative `0` on the ball
  have hKd : ∀ z ∈ Metric.ball z₀ R,
      HasDerivAt (fun w => F w * Complex.exp (-(G w - G z₀))) 0 z := by
    intro z hz
    have hFz : HasDerivAt F (deriv F z) z :=
      (hF.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h2 := hFz.mul ((hHd z hz).neg.cexp)
    have hcan : F z * (deriv F z / F z) = deriv F z := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hF0 z hz)]
    exact h2.congr_deriv (by linear_combination (-(Complex.exp (-(G z - G z₀)))) * hcan)
  refine ⟨fun w => G w - G z₀, hHdiff, sub_self _, fun z hz => ?_, fun z hz => ?_⟩
  · -- `K` is constant on the convex ball (mean value inequality with bound `0`)
    have hmv := (convex_ball z₀ R).norm_image_sub_le_of_norm_deriv_le
      (f := fun w => F w * Complex.exp (-(G w - G z₀))) (C := 0)
      (fun w hw => (hKd w hw).differentiableAt)
      (fun w hw => by rw [(hKd w hw).deriv, norm_zero]) hz₀ hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
    have h1 : F z * Complex.exp (-(G z - G z₀)) = F z₀ := by
      simpa only [sub_self, neg_zero, Complex.exp_zero, mul_one] using hmv
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · rw [(hHd z hz).deriv, logDeriv_apply]

/-- **Landau's lemma for zero-free functions.** If `F` is holomorphic and zero-free on `ball z₀ R`
and `‖F z‖ ≤ M ‖F z₀‖` there, then for `0 ≤ ρ < R` and `z ∈ closedBall z₀ ρ`,
`‖logDeriv F z‖ ≤ 8 log M · R/(R - ρ)²`. -/
theorem norm_logDeriv_le_of_zeroFree {F : ℂ → ℂ} {z₀ : ℂ} {R ρ M : ℝ} (hρ : 0 ≤ ρ)
    (hρR : ρ < R) (hF : DifferentiableOn ℂ F (Metric.ball z₀ R))
    (hF0 : ∀ z ∈ Metric.ball z₀ R, F z ≠ 0) (hM : ∀ z ∈ Metric.ball z₀ R, ‖F z‖ ≤ M * ‖F z₀‖)
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ ρ) :
    ‖logDeriv F z‖ ≤ 8 * Real.log M * R / (R - ρ) ^ 2 := by
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  have hd : 0 < R - ρ := by linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hFz₀ : 0 < ‖F z₀‖ := norm_pos_iff.mpr (hF0 z₀ hz₀)
  have hM1 : 1 ≤ M := by
    have h := hM z₀ hz₀
    by_contra hlt
    have hlt' : M < 1 := not_le.mp hlt
    nlinarith
  obtain ⟨H, hHd, hH0, hHF, hHderiv⟩ := exists_log_ball hR hF hF0
  have hzR : z ∈ Metric.ball z₀ R := Metric.closedBall_subset_ball hρR hz
  have hre : ∀ w ∈ Metric.ball z₀ R, (H w).re ≤ Real.log M := by
    intro w hw
    have h1 : ‖F w‖ = ‖F z₀‖ * Real.exp (H w).re := by
      rw [hHF w hw, norm_mul, Complex.norm_exp]
    have h2 : ‖F z₀‖ * Real.exp (H w).re ≤ M * ‖F z₀‖ := by
      rw [← h1]
      exact hM w hw
    have h3 : Real.exp (H w).re ≤ M :=
      le_of_mul_le_mul_left (by linarith : ‖F z₀‖ * Real.exp (H w).re ≤ ‖F z₀‖ * M) hFz₀
    calc (H w).re = Real.log (Real.exp (H w).re) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) h3
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  rw [← hHderiv z hzR]
  apply le_of_forall_pos_le_add
  intro ε hε
  set B : ℝ := 8 * R / (R - ρ) ^ 2 with hB
  have hB0 : 0 < B := div_pos (by linarith) (pow_pos hd 2)
  set t : ℝ := ε / B with ht
  have ht0 : 0 < t := div_pos hε hB0
  have htB : t * B = ε := div_mul_cancel₀ ε hB0.ne'
  have hbound := norm_deriv_le_of_re_le (by linarith : 0 < Real.log M + t) hρ hρR hHd
    (fun w hw => (hre w hw).trans (by linarith)) hH0 hz
  have heq : 8 * (Real.log M + t) * R / (R - ρ) ^ 2 =
      8 * Real.log M * R / (R - ρ) ^ 2 + t * B := by
    rw [hB]
    ring
  linarith

end MPCClean

#print axioms MPCClean.norm_deriv_le_of_re_le
#print axioms MPCClean.exists_log_ball
#print axioms MPCClean.norm_logDeriv_le_of_zeroFree
