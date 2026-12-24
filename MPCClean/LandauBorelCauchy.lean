import Mathlib

/-!
# Angle 13 step 40, second part (run 50): L4 of Landau's lemma, Borel–Carathéodory then Cauchy

`LandauLemmaStatement` (stated in `PsiOneHorizontal.lean`, run 49; Montgomery–Vaughan,
*Multiplicative Number Theory I*, Lemma 6.3) is the last stated input of Ingham's formula for `ψ₁`
(`psiOneExplicit_of_landau`, `PsiOneLimit.lean`). Its proof has one analytic core, proved here:

* **L4** (`norm_deriv_le_of_re_le`). If `h` is holomorphic on `ball z₀ R`, `h z₀ = 0` and
  `Re h ≤ A` there with `A > 0`, then for `0 ≤ ρ < R` and `|z - z₀| ≤ ρ`,
  `‖h'(z)‖ ≤ 8 A R/(R - ρ)²`. Proof: Mathlib's `Complex.borelCaratheodory_zero` on the translate
  `w ↦ h(w + z₀)` gives `‖h(u)‖ ≤ 2A‖u - z₀‖/(R - ‖u - z₀‖) ≤ 2A R₁/(R - R₁)` for
  `‖u - z₀‖ ≤ R₁ = (R + ρ)/2`, and Cauchy's estimate
  (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the circle of radius `s = (R - ρ)/2`
  about `z`, which lies in `closedBall z₀ R₁`, gives `‖h'(z)‖ ≤ 2A R₁/s² = 4A(R + ρ)/(R - ρ)²`.

Planned use (unverified, see the run notes): with `F = f/∏_{ρ∈Z}(z - ρ)^{m_ρ}` zero-free on
`|z - z₀| ≤ (1 - δ) r`, `h = log(F/F(z₀))` has `Re h ≤ log M + N log((1 - δ)/δ)`, where
`N = ∑ m_ρ ≤ log M / log(1/(1 - δ))` by Jensen, and `h' = f'/f - ∑ m_ρ/(z - ρ)`. Classical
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

end MPCClean

#print axioms MPCClean.norm_deriv_le_of_re_le
