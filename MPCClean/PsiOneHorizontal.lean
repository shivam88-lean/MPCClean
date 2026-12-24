import Mathlib
import MPCClean.DigammaBound
import MPCClean.GoodHeights

/-!
# Angle 13 step 39 (run 49): M4, the horizontal edges `σ ± iT`, `-1/2 ≤ σ ≤ 2`

`PsiOneZeros.lean` (run 46) proves the explicit formula for `ψ₁` at height `T` under RH, with the
edges of `[-1/2, 2] × [-T, T]` other than `Re s = 2` kept in `perronEdges x (-1/2) T`. The left edge
is bounded uniformly in `T` (`leftEdge_scaled_holds`, runs 47–48). This file bounds the two
horizontal edges at good heights. Write `s = σ + iT`, `ψ = Complex.digamma`.

* **M4b, the right part** (no hypothesis about ζ). For `1 < c ≤ Re w`,
  `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n) n^{-c}` (`vmSum c`; `norm_logDeriv_zeta_le_of_le_re`), generalizing run 47's
  `norm_logDeriv_zeta_le_of_re` (which has `Re w = 3/2` only).
* **M4a, the reflection** (no hypothesis about ζ). `‖tan(πs/2)‖ ≤ 2` for `|Im s| ≥ 1`
  (`norm_tan_pi_mul_div_two_le`; from `|sin(a + ib)|² = sin² a + sinh² b`,
  `|cos(a + ib)|² = cos² a + sinh² b` and `sinh² b ≥ 1` for `|b| ≥ 1`);
  `‖ψ(s)‖ ≤ C log(|Im s| + 2) + 2` for `-1 ≤ Re s ≤ 1`, `|Im s| ≥ 1` (`digamma_bound_mid`, from
  run 48's strip bound and one or two recurrence steps); so, by Mathlib's
  `logDeriv_riemannZeta_one_sub`, for `-1 ≤ Re s ≤ 1`, `|Im s| ≥ 1`, `ζ(s) ≠ 0`:
  `‖ζ'/ζ(s)‖ ≤ ‖ζ'/ζ(1 - s)‖ + C log(|Im s| + 2) + ‖log 2π‖ + 2 + π`
  (`norm_logDeriv_zeta_reflect`).
* **Landau's lemma, stated** (`LandauLemmaStatement`; Montgomery–Vaughan, *Multiplicative Number
  Theory I*, Lemma 6.3, which is stated on the unit disc with radii `r < R < 1`; here `R = 1 - δ`,
  `r = 1 - 2δ`, translated and scaled): for `f` analytic on `|z - z₀| ≤ r` with `f(z₀) ≠ 0` and
  `‖f‖ ≤ M ‖f(z₀)‖` there, and `0 < δ < 1/2`, `‖f'/f(z) - ∑_ρ m_ρ/(z - ρ)‖ ≤ C(r, δ) log M` for
  `|z - z₀| ≤ (1 - 2δ) r`, `f(z) ≠ 0`, the sum over the zeros `ρ` in `|ρ - z₀| ≤ (1 - δ) r` with
  multiplicity `m_ρ`. Proved in `LandauLemma.lean` (run 51). Mathlib v4.36.0 has the inputs
  of the classical proof (`Complex.borelCaratheodory`, `DifferentiableOn.isExactOn_ball`,
  `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, Jensen's formula).
* **M4c, the middle** (`norm_logDeriv_zeta_middle`, under RH and `LandauLemmaStatement`).
  Landau's lemma on the disc of radius `7/4` about `2 + iT` (`landauCenter`) with `δ = 1/14`: the
  disc lies in `1/4 ≤ Re z ≤ 15/4`, `|Im z| ≥ |T| - 7/4`, where `‖ζ‖ ≤ 10(|T| + 4)` (run 33's
  strip bound), and
  `‖ζ(2 + iT)‖ ≥ 2 - π²/6`, so `M = 10(|T| + 4)/(2 - π²/6) ≤ (|T| + 2)⁴` for `|T| ≥ 4`. Under RH the
  zeros within `13/8` of `2 + iT` are `1/2 + iγ`; if `|T - γ| ≥ ε` for every such `γ`, each term is
  at most `m_ρ/ε`, and Jensen's inequality (run 32's `jensen_count`, radii `13/8 < 7/4`) bounds
  `∑ m_ρ ≤ 4 log(|T| + 2)/log(14/13)`. Result: for `|T| ≥ 4`, `1/2 ≤ σ ≤ 3/2`,
  `‖ζ'/ζ(σ + iT)‖ ≤ K (1 + 1/ε) log(|T| + 2)`.
* **M4, the whole edge** (`norm_logDeriv_zeta_horiz`): the same bound for `-1/2 ≤ σ ≤ 2`, from
  M4b on `[3/2, 2]`, M4c on `[1/2, 3/2]` and M4a with M4c at `1 - s = (1 - σ) - iT` on `[-1/2, 1/2)`
  (zeros are symmetric under conjugation, `good_neg`).
* **The edges** (`horizEdges_le`): for `x ≥ 1`, `T ≥ 4`, both horizontal edges together are at most
  `5K (1 + 1/ε) log(T + 2) x²/T²`; with the left edge, `‖(x/2π) perronEdges x (-1/2) T‖ ≤
  K₁ x + K₂ (1 + 1/ε) log(T + 2) x³/T²` (`perronEdges_scaled_le`), and at the good heights of
  `exists_good_height` (`ε = c/log(T₀ + 3)`), `≤ K₁ x + K₂ (1 + log(T₀ + 3)/c) log(T₀ + 3) x³/T₀²`
  (`perronEdges_good_height`), which tends to `K₁ x` as `T₀ → ∞`. This is the edge input of M6.

RH enters twice: the good-height hypothesis only sees critical-line ordinates, so the zeros near
`σ + iT` must be on the critical line, and the reflection needs `ζ(s) ≠ 0` for `Re s < 1/2`. The
classical edge bound is unconditional; this form is enough here because the explicit formula is
used under RH anyway, but it cannot be reused without RH.

Everything here is classical (Titchmarsh, *The Theory of the Riemann Zeta-Function*, Thm 9.6(A);
Davenport, *Multiplicative Number Theory*, chs. 15 and 17, where the zero sum comes from the
Hadamard product; Montgomery–Vaughan Lemma 6.3 and §12.1; Ingham ch. IV), only formalized. The one
stated input is Landau's lemma. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## M4b: the right part -/

/-- `vmSum c = ∑ Λ(n) n^{-c}`. -/
noncomputable def vmSum (c : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖

theorem vmSum_nonneg (c : ℝ) : 0 ≤ vmSum c := tsum_nonneg fun _ => norm_nonneg _

theorem summable_vmSum {c : ℝ} (hc : 1 < c) :
    Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖ :=
  summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))

/-- The norm of an `L`-series term of `Λ` at `w` is at most its norm at `c` when `c ≤ Re w`. -/
theorem norm_term_vonMangoldt_le {w : ℂ} {c : ℝ} (hw : c ≤ w.re) (n : ℕ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ ≤
      ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · simp only [LSeries.term_def, hn.ne', ↓reduceIte, norm_div,
      Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ^ c ≤ (n : ℝ) ^ w.re := Real.rpow_le_rpow_of_exponent_le hn1 hw
    have h0 : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
    exact div_le_div_of_nonneg_left (norm_nonneg _) h0 h1

/-- **M4b.** For `1 < c ≤ Re w`, `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n) n^{-c}`. -/
theorem norm_logDeriv_zeta_le_of_le_re {w : ℂ} {c : ℝ} (hc : 1 < c) (hw : c ≤ w.re) :
    ‖logDeriv riemannZeta w‖ ≤ vmSum c := by
  have h1 : 1 < w.re := lt_of_lt_of_le hc hw
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  have hlog : logDeriv riemannZeta w = -LSeries (fun n => (Λ n : ℂ)) w := by
    rw [hL, logDeriv_apply]
    ring
  have hs : Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_vonMangoldt_le hw)
      (summable_vmSum hc)
  rw [hlog, norm_neg]
  calc ‖LSeries (fun n => (Λ n : ℂ)) w‖
      = ‖∑' n : ℕ, LSeries.term (fun n => (Λ n : ℂ)) w n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ vmSum c := hasSum_le (norm_term_vonMangoldt_le hw) hs.hasSum (summable_vmSum hc).hasSum

/-! ## M4a: the reflection -/

/-- `sinh² b ≥ 1` when `|b| ≥ 1`. -/
theorem one_le_sinh_sq {b : ℝ} (hb : 1 ≤ |b|) : 1 ≤ Real.sinh b ^ 2 := by
  have h1 : |b| ≤ Real.sinh |b| := Real.self_le_sinh_iff.mpr (abs_nonneg b)
  have h2 : Real.sinh b ^ 2 = Real.sinh |b| ^ 2 := by
    rcases abs_choice b with h | h
    · rw [h]
    · rw [h, Real.sinh_neg, neg_sq]
  rw [h2]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb), sq_nonneg (Real.sinh |b| - |b|),
    sq_nonneg (|b| - 1)]

/-- `‖tan(a + ib)‖ ≤ 2` when `|b| ≥ 1`:
`|sin|² = sin² a + sinh² b ≤ 4 (cos² a + sinh² b) = 4 |cos|²` (in fact `‖tan‖ ≤ √2`). -/
theorem norm_tan_add_mul_I_le_two (a b : ℝ) (hb : 1 ≤ |b|) :
    ‖Complex.tan ((a : ℂ) + (b : ℂ) * I)‖ ≤ 2 := by
  have hsh := one_le_sinh_sq hb
  have hcosh : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
  have hsc : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  rw [Complex.tan_eq_sin_div_cos, norm_div, Complex.sin_add_mul_I, Complex.cos_add_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have e1 : (Real.sin a : ℂ) * (Real.cosh b : ℂ) + (Real.cos a : ℂ) * (Real.sinh b : ℂ) * I =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : (Real.cos a : ℂ) * (Real.cosh b : ℂ) - (Real.sin a : ℂ) * (Real.sinh b : ℂ) * I =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) + ((-(Real.sin a * Real.sinh b) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e1, e2, Complex.norm_add_mul_I, Complex.norm_add_mul_I]
  have hS : (Real.sin a * Real.cosh b) ^ 2 + (Real.cos a * Real.sinh b) ^ 2 =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    linear_combination (Real.sin a ^ 2) * hcosh + (Real.sinh b ^ 2) * hsc
  have hC : (Real.cos a * Real.cosh b) ^ 2 + (-(Real.sin a * Real.sinh b)) ^ 2 =
      Real.cos a ^ 2 + Real.sinh b ^ 2 := by
    linear_combination (Real.cos a ^ 2) * hcosh + (Real.sinh b ^ 2) * hsc
  rw [hS, hC]
  have hCpos : 0 < Real.cos a ^ 2 + Real.sinh b ^ 2 := by nlinarith [sq_nonneg (Real.cos a)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hCpos)]
  have h4 : Real.sin a ^ 2 + Real.sinh b ^ 2 ≤ 2 ^ 2 * (Real.cos a ^ 2 + Real.sinh b ^ 2) := by
    nlinarith [Real.sin_sq_le_one a, sq_nonneg (Real.cos a)]
  calc Real.sqrt (Real.sin a ^ 2 + Real.sinh b ^ 2)
      ≤ Real.sqrt (2 ^ 2 * (Real.cos a ^ 2 + Real.sinh b ^ 2)) := Real.sqrt_le_sqrt h4
    _ = 2 * Real.sqrt (Real.cos a ^ 2 + Real.sinh b ^ 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- **The tangent off the real axis.** `‖tan(πs/2)‖ ≤ 2` when `|Im s| ≥ 1`. -/
theorem norm_tan_pi_mul_div_two_le {s : ℂ} (hs : 1 ≤ |s.im|) :
    ‖Complex.tan (↑π * s / 2)‖ ≤ 2 := by
  have hz : (↑π * s / 2 : ℂ) = ((π * s.re / 2 : ℝ) : ℂ) + ((π * s.im / 2 : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast
    ring
  rw [hz]
  refine norm_tan_add_mul_I_le_two _ _ ?_
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [Real.pi_gt_three, abs_nonneg s.im]

theorem ne_neg_natCast_of_im {s : ℂ} (hs : 1 ≤ |s.im|) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m h
  have h2 := congrArg Complex.im h
  rw [Complex.neg_im, Complex.natCast_im, neg_zero] at h2
  rw [h2, abs_zero] at hs
  norm_num at hs

/-- `‖s⁻¹‖ ≤ 1` when `|Im s| ≥ 1`. -/
theorem norm_inv_le_one_of_im {s : ℂ} (hs : 1 ≤ |s.im|) : ‖s⁻¹‖ ≤ 1 := by
  have h1 : 1 ≤ ‖s‖ := hs.trans (Complex.abs_im_le_norm s)
  have hpos : 0 < ‖s‖ := by linarith
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

/-- **The digamma bound on `-1 ≤ Re s ≤ 1`, off the real axis**, from run 48's strip bound by
`ψ(s) = ψ(s + 1) - 1/s` (for `0 ≤ Re s`) or `ψ(s) = ψ(s + 2) - 1/s - 1/(s + 1)` (for `Re s < 0`). -/
theorem digamma_bound_mid : ∃ C : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
    ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2) + 2 := by
  obtain ⟨C, hC⟩ := digammaStripBound_holds
  refine ⟨C, fun s h1 h2 hs => ?_⟩
  have hs1 : 1 ≤ |(s + 1).im| := by rwa [Complex.add_im, Complex.one_im, add_zero]
  have ha1 := Complex.digamma_apply_add_one s (ne_neg_natCast_of_im hs)
  have hi0 := norm_inv_le_one_of_im hs
  have hi1 := norm_inv_le_one_of_im hs1
  by_cases h0 : 0 ≤ s.re
  · have hw := hC (s + 1) (by rw [Complex.add_re, Complex.one_re]; linarith)
      (by rw [Complex.add_re, Complex.one_re]; linarith)
    rw [Complex.add_im, Complex.one_im, add_zero] at hw
    have e : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
      linear_combination -ha1
    rw [e]
    have a1 := norm_sub_le (Complex.digamma (s + 1)) s⁻¹
    linarith
  · replace h0 : s.re < 0 := not_le.mp h0
    have ha2 := Complex.digamma_apply_add_one (s + 1) (ne_neg_natCast_of_im hs1)
    have hw := hC (s + 1 + 1)
      (by rw [Complex.add_re, Complex.add_re, Complex.one_re]; linarith)
      (by rw [Complex.add_re, Complex.add_re, Complex.one_re]; linarith)
    rw [Complex.add_im, Complex.add_im, Complex.one_im, add_zero, add_zero] at hw
    have e : Complex.digamma s = Complex.digamma (s + 1 + 1) - s⁻¹ - (s + 1)⁻¹ := by
      linear_combination -ha1 - ha2
    rw [e]
    have a1 := norm_sub_le (Complex.digamma (s + 1 + 1) - s⁻¹) (s + 1)⁻¹
    have a2 := norm_sub_le (Complex.digamma (s + 1 + 1)) s⁻¹
    linarith

/-- **M4a, the reflection.** For `-1 ≤ Re s ≤ 1`, `|Im s| ≥ 1` and `ζ(s) ≠ 0`,
`‖ζ'/ζ(s)‖ ≤ ‖ζ'/ζ(1 - s)‖ + C log(|Im s| + 2) + (‖log 2π‖ + 2 + π)`. -/
theorem norm_logDeriv_zeta_reflect : ∃ C : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
    riemannZeta s ≠ 0 →
    ‖logDeriv riemannZeta s‖ ≤ ‖logDeriv riemannZeta (1 - s)‖ + C * Real.log (|s.im| + 2) +
      (‖Complex.log (2 * π)‖ + 2 + π) := by
  obtain ⟨C, hC⟩ := digamma_bound_mid
  refine ⟨C, fun s h1 h2 hs hz => ?_⟩
  have hint : ∀ n : ℤ, s ≠ n := by
    intro n h
    have h3 := congrArg Complex.im h
    rw [Complex.intCast_im] at h3
    rw [h3, abs_zero] at hs
    norm_num at hs
  rw [logDeriv_riemannZeta_one_sub hint hz]
  have hψ := hC s h1 h2 hs
  have htan : ‖(↑π / 2 : ℂ) * Complex.tan (↑π * s / 2)‖ ≤ π := by
    rw [norm_mul]
    have e : (↑π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_tan_pi_mul_div_two_le hs
    have h4 : 0 < π / 2 := by positivity
    nlinarith
  have h4 := norm_four_le (logDeriv riemannZeta (1 - s)) (Complex.log (2 * ↑π))
    (Complex.digamma s) ((↑π / 2 : ℂ) * Complex.tan (↑π * s / 2))
  linarith

/-! ## Landau's lemma, stated -/

/-- **Landau's lemma, stated** (Montgomery–Vaughan, *Multiplicative Number Theory I*, Lemma 6.3, on
the unit disc with radii `r < R < 1`, here `R = 1 - δ`, `r = 1 - 2δ`; Titchmarsh's §3.9 Lemma α is
the same lemma with other radii and the hypothesis `|f/f(z₀)| < e^M`). For
`0 < r`, `0 < δ < 1/2` there is `C` such that: if `f` is analytic on a neighbourhood of
`|z - z₀| ≤ r`, `f(z₀) ≠ 0`, `‖f(z)‖ ≤ M ‖f(z₀)‖` on that disc, and `Z` is the set of zeros of `f`
in `|ρ - z₀| ≤ (1 - δ) r`, then for `|z - z₀| ≤ (1 - 2δ) r` with `f(z) ≠ 0`,
`‖f'/f(z) - ∑_{ρ∈Z} m_ρ/(z - ρ)‖ ≤ C log M`, `m_ρ` the order of the zero. (`M ≥ 1` is forced by
`z = z₀`.) The classical proof: divide `f` by the Blaschke factors of `Z` (modulus `1` on
`|z - z₀| = r`), apply Borel–Carathéodory to `log` of the quotient on `|z - z₀| < (1 - δ) r` and
Cauchy's estimate; the Blaschke correction terms are `O_δ(log M / r)` by Jensen. Proved in
`LandauLemma.lean` (run 51, `landauLemma_holds`) by dividing by `∏ (z - ρ)^{m_ρ}` instead. -/
def LandauLemmaStatement : Prop :=
  ∀ r δ : ℝ, 0 < r → 0 < δ → δ < 1 / 2 → ∃ C : ℝ,
    ∀ (f : ℂ → ℂ) (z₀ : ℂ) (M : ℝ) (Z : Finset ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall z₀ r) → f z₀ ≠ 0 →
      (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M * ‖f z₀‖) →
      (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ Metric.closedBall z₀ ((1 - δ) * r) ∧ f ρ = 0) →
      ∀ z ∈ Metric.closedBall z₀ ((1 - 2 * δ) * r), f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤ C * Real.log M

/-! ## M4c: the middle, from Landau's lemma under RH -/

/-- The centre `2 + iT` of Landau's disc. -/
noncomputable def landauCenter (T : ℝ) : ℂ := ⟨2, T⟩

theorem landauCenter_re (T : ℝ) : (landauCenter T).re = 2 := rfl

theorem landauCenter_im (T : ℝ) : (landauCenter T).im = T := rfl

/-- The closed disc of radius `r` about `2 + iT` lies in `2 - r ≤ Re z ≤ 2 + r`,
`|T| - r ≤ |Im z| ≤ |T| + r`. -/
theorem closedBall_landauCenter_bounds {T r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (landauCenter T) r) :
    2 - r ≤ z.re ∧ z.re ≤ 2 + r ∧ |T| - r ≤ |z.im| ∧ |z.im| ≤ |T| + r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre := (Complex.abs_re_le_norm (z - landauCenter T)).trans hz
  have him := (Complex.abs_im_le_norm (z - landauCenter T)).trans hz
  rw [Complex.sub_re, landauCenter_re] at hre
  rw [Complex.sub_im, landauCenter_im] at him
  rw [abs_le] at hre
  have h1 := abs_sub_abs_le_abs_sub z.im T
  have h2 := abs_sub_abs_le_abs_sub T z.im
  rw [abs_sub_comm] at h2
  exact ⟨by linarith [hre.1], by linarith [hre.2], by linarith, by linarith⟩

/-- For `|T| ≥ 4` the closed disc of radius `7/4` about `2 + iT` avoids the pole `s = 1`. -/
theorem closedBall_landauCenter_subset {T : ℝ} (hT : 4 ≤ |T|) :
    Metric.closedBall (landauCenter T) (7 / 4) ⊆ ({1}ᶜ : Set ℂ) := by
  intro z hz
  obtain ⟨-, -, h3, -⟩ := closedBall_landauCenter_bounds hz
  rw [Set.mem_compl_singleton_iff]
  intro h
  rw [h, Complex.one_im, abs_zero] at h3
  linarith

/-- On the disc of radius `7/4` about `2 + iT`, `|T| ≥ 4`: `‖ζ(z)‖ ≤ 10(|T| + 4)`. -/
theorem norm_riemannZeta_le_landau {T : ℝ} (hT : 4 ≤ |T|) {z : ℂ}
    (hz : z ∈ Metric.closedBall (landauCenter T) (7 / 4)) :
    ‖riemannZeta z‖ ≤ 10 * (|T| + 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := closedBall_landauCenter_bounds hz
  have h := norm_riemannZeta_le_strip (s := z) (by linarith) (by linarith) (by linarith)
  linarith

/-- `2 - π²/6 ≥ 1/3`. -/
theorem two_sub_pi_sq_div_six_ge_third : (1 : ℝ) / 3 ≤ 2 - Real.pi ^ 2 / 6 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- `log(10(|T| + 4)/(2 - π²/6)) ≤ 4 log(|T| + 2)` for `|T| ≥ 4`. -/
theorem log_landauM_le {T : ℝ} (hT : 4 ≤ |T|) :
    Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) ≤ 4 * Real.log (|T| + 2) := by
  have hm₀pos := two_sub_pi_sq_div_six_pos
  have hm₀ge := two_sub_pi_sq_div_six_ge_third
  have hMxpos : 0 < 10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) :=
    div_pos (by linarith [abs_nonneg T]) hm₀pos
  have hMx_le : 10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) ≤ (|T| + 2) ^ 4 := by
    rw [div_le_iff₀ hm₀pos]
    have hu6 : (6 : ℝ) ≤ |T| + 2 := by linarith
    have hu0 : (0 : ℝ) ≤ |T| + 2 := by linarith
    have hA0 : (0 : ℝ) ≤ (|T| + 2) ^ 4 := by positivity
    have b : (6 : ℝ) ^ 3 ≤ (|T| + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hu6 3
    have b2 := mul_le_mul_of_nonneg_left b hu0
    have b3 : (|T| + 2) ^ 4 = (|T| + 2) * (|T| + 2) ^ 3 := by ring
    have b4 := mul_le_mul_of_nonneg_left hm₀ge hA0
    nlinarith [abs_nonneg T]
  have h := Real.log_le_log hMxpos hMx_le
  rw [Real.log_pow] at h
  push_cast at h
  exact h

/-- **M4c, the middle**, under RH and `LandauLemmaStatement`. There is `K ≥ 0` such that for
`|T| ≥ 4`, `ε > 0` with `|T - γ| ≥ ε` for every `γ` with `ζ(1/2 + iγ) = 0`, and `1/2 ≤ σ ≤ 3/2`,
`‖ζ'/ζ(σ + iT)‖ ≤ K (1 + 1/ε) log(|T| + 2)`. -/
theorem norm_logDeriv_zeta_middle (hL : LandauLemmaStatement) (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ε σ : ℝ, 4 ≤ |T| → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        K * (1 + 1 / ε) * Real.log (|T| + 2) := by
  obtain ⟨C, hC⟩ := hL (7 / 4) (1 / 14) (by norm_num) (by norm_num) (by norm_num)
  have hL₀pos : 0 < Real.log ((7 / 4) / ((1 - 1 / 14) * (7 / 4))) := Real.log_pos (by norm_num)
  refine ⟨4 * max (max C 0) (1 / Real.log ((7 / 4) / ((1 - 1 / 14) * (7 / 4)))),
    mul_nonneg (by norm_num) ((le_max_right C 0).trans (le_max_left _ _)),
    fun T ε σ hT hε hgood hσ1 hσ2 => ?_⟩
  have hTne : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    linarith
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (landauCenter T) (7 / 4)) :=
    riemannZeta_analyticOnNhd.mono (closedBall_landauCenter_subset hT)
  have hm₀pos := two_sub_pi_sq_div_six_pos
  have hm₀le := two_sub_pi_sq_div_six_le_one
  have hzc : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (landauCenter T)‖ :=
    norm_riemannZeta_ge_of_re_eq_two (landauCenter_re T)
  have hfc : riemannZeta (landauCenter T) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hzc
    linarith
  have hM₁pos : (0 : ℝ) < 10 * (|T| + 4) := by linarith [abs_nonneg T]
  have hMpos : 0 < 10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) := div_pos hM₁pos hm₀pos
  have hM1 : 1 ≤ 10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) := by
    rw [le_div_iff₀ hm₀pos]
    linarith [abs_nonneg T]
  have hbound : ∀ z ∈ Metric.closedBall (landauCenter T) (7 / 4),
      ‖riemannZeta z‖ ≤
        10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) * ‖riemannZeta (landauCenter T)‖ := by
    intro z hz
    have h1 := norm_riemannZeta_le_landau hT hz
    have h2 : 10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6) * (2 - Real.pi ^ 2 / 6) = 10 * (|T| + 4) :=
      div_mul_cancel₀ _ hm₀pos.ne'
    have h3 := mul_le_mul_of_nonneg_left hzc hMpos.le
    linarith
  -- the zeros in the disc of radius `13/8`
  have hfin : (Metric.closedBall (landauCenter T) ((1 - 1 / 14) * (7 / 4)) ∩
      riemannZetaZeros).Finite := (isCompact_closedBall _ _).inter_riemannZetaZeros_finite
  have hZmem : ∀ ρ : ℂ, ρ ∈ hfin.toFinset ↔
      ρ ∈ Metric.closedBall (landauCenter T) ((1 - 1 / 14) * (7 / 4)) ∧ riemannZeta ρ = 0 := by
    intro ρ
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]
  -- the point `s = σ + iT`
  have hsre : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
  have hsim : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
  have hsdef : ((σ : ℂ) + (T : ℂ) * I) - landauCenter T = ((σ - 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, hsre, landauCenter_re, Complex.ofReal_re]
    · rw [Complex.sub_im, hsim, landauCenter_im, Complex.ofReal_im, sub_self]
  have hr32 : (1 - 2 * (1 / 14 : ℝ)) * (7 / 4) = 3 / 2 := by norm_num
  have hs_ball : ((σ : ℂ) + (T : ℂ) * I) ∈
      Metric.closedBall (landauCenter T) ((1 - 2 * (1 / 14)) * (7 / 4)) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hsdef, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith : σ - 2 ≤ 0), hr32]
    linarith
  have hζs : riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro hz
    have htriv : ¬∃ n : ℕ, ((σ : ℂ) + (T : ℂ) * I) = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have h2 := congrArg Complex.re hn
      have h3 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hsre, h3] at h2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs1 : ((σ : ℂ) + (T : ℂ) * I) ≠ 1 := by
      intro h1
      have h2 := congrArg Complex.im h1
      rw [hsim, Complex.one_im] at h2
      exact hTne h2
    have hhalf := hRH _ hz htriv hs1
    rw [hsre] at hhalf
    have hcrit : ((σ : ℂ) + (T : ℂ) * I) = critPt T := by
      apply Complex.ext
      · rw [critPt_re, hsre, hhalf]
      · rw [critPt_im, hsim]
    have hz' : riemannZeta (critPt T) = 0 := by
      rw [← hcrit]
      exact hz
    have h4 := hgood T hz'
    rw [sub_self, abs_zero] at h4
    linarith
  -- under RH the zeros in the disc are on the critical line, at distance `≥ ε` from `s`
  have hdist : ∀ ρ ∈ hfin.toFinset, ε ≤ ‖((σ : ℂ) + (T : ℂ) * I) - ρ‖ := by
    intro ρ hρ
    obtain ⟨hρball, hρz⟩ := (hZmem ρ).mp hρ
    have hρball' : ρ ∈ Metric.closedBall (landauCenter T) (7 / 4) :=
      Metric.closedBall_subset_closedBall (by norm_num) hρball
    obtain ⟨h1, -, -, -⟩ := closedBall_landauCenter_bounds hρball'
    have htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have h2 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hn, h2] at h1
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hρ1 : ρ ≠ 1 := Set.mem_compl_singleton_iff.mp (closedBall_landauCenter_subset hT hρball')
    have hhalf : ρ.re = 1 / 2 := hRH ρ hρz htriv hρ1
    have hcrit : ρ = critPt ρ.im := by
      apply Complex.ext
      · rw [critPt_re, hhalf]
      · rw [critPt_im]
    have hz' : riemannZeta (critPt ρ.im) = 0 := by
      rw [← hcrit]
      exact hρz
    have h5 := hgood ρ.im hz'
    have h6 : |T - ρ.im| ≤ ‖((σ : ℂ) + (T : ℂ) * I) - ρ‖ := by
      have h7 := Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * I) - ρ)
      rwa [Complex.sub_im, hsim] at h7
    linarith
  -- Jensen: the number of zeros in the disc of radius `13/8`
  have hsphere : ∀ z ∈ Metric.sphere (landauCenter T) (7 / 4), ‖riemannZeta z‖ ≤ 10 * (|T| + 4) :=
    fun z hz => norm_riemannZeta_le_landau hT (Metric.sphere_subset_closedBall hz)
  have hJ := jensen_count (by norm_num : (0 : ℝ) < (1 - 1 / 14) * (7 / 4))
    (by norm_num : (1 - 1 / 14) * (7 / 4) < (7 / 4 : ℝ)) hf hfc (by linarith [abs_nonneg T])
    hsphere hfin.toFinset (fun z hz => ((hZmem z).mp hz).1)
  have hlogM := log_landauM_le hT
  have hsumord : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      4 * Real.log (|T| + 2) / Real.log ((7 / 4) / ((1 - 1 / 14) * (7 / 4))) := by
    rw [le_div_iff₀ hL₀pos]
    have hlogc := Real.log_le_log hm₀pos hzc
    have hdiv := Real.log_div hM₁pos.ne' hm₀pos.ne'
    linarith
  -- the zero sum
  have hsumnorm : ‖∑ ρ ∈ hfin.toFinset,
      (analyticOrderNatAt riemannZeta ρ : ℂ) / (((σ : ℂ) + (T : ℂ) * I) - ρ)‖ ≤
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) / ε := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hε (hdist ρ hρ)
  -- Landau's lemma
  have hLan := hC riemannZeta (landauCenter T) (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6))
    hfin.toFinset hf hfc hbound hZmem _ hs_ball hζs
  -- assembly
  set L₀ : ℝ := Real.log ((7 / 4) / ((1 - 1 / 14) * (7 / 4))) with hL₀
  set ℓ : ℝ := Real.log (|T| + 2) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith [abs_nonneg T])
  have hlogM0 : 0 ≤ Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) := Real.log_nonneg hM1
  have hK₀a : max C 0 ≤ max (max C 0) (1 / L₀) := le_max_left _ _
  have hK₀b : 1 / L₀ ≤ max (max C 0) (1 / L₀) := le_max_right _ _
  have he0 : 0 < 1 / ε := one_div_pos.mpr hε
  have hA : C * Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) ≤
      4 * max (max C 0) (1 / L₀) * ℓ := by
    have a1 : C * Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) ≤
        max C 0 * Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlogM0
    have a2 : max C 0 * Real.log (10 * (|T| + 4) / (2 - Real.pi ^ 2 / 6)) ≤ max C 0 * (4 * ℓ) :=
      mul_le_mul_of_nonneg_left hlogM (le_max_right _ _)
    have a3 : max C 0 * (4 * ℓ) ≤ 4 * max (max C 0) (1 / L₀) * ℓ := by
      have a4 := mul_le_mul_of_nonneg_right hK₀a hℓ0
      nlinarith
    linarith
  have hB : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) / ε ≤
      4 * max (max C 0) (1 / L₀) * (1 / ε) * ℓ := by
    have b1 : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) / ε ≤
        4 * ℓ / L₀ / ε := div_le_div_of_nonneg_right hsumord hε.le
    have b2 : 4 * ℓ / L₀ / ε = 4 * (1 / L₀) * (1 / ε) * ℓ := by ring
    have b3 : 4 * (1 / L₀) * (1 / ε) * ℓ ≤ 4 * max (max C 0) (1 / L₀) * (1 / ε) * ℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK₀b (by norm_num)) he0.le) hℓ0
    linarith
  have htri := norm_add_le (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) -
      ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) / (((σ : ℂ) + (T : ℂ) * I) - ρ))
    (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) / (((σ : ℂ) + (T : ℂ) * I) - ρ))
  rw [sub_add_cancel] at htri
  have hexp : 4 * max (max C 0) (1 / L₀) * (1 + 1 / ε) * ℓ =
      4 * max (max C 0) (1 / L₀) * ℓ + 4 * max (max C 0) (1 / L₀) * (1 / ε) * ℓ := by ring
  rw [hexp]
  linarith

/-! ## M4: the whole horizontal edge -/

/-- Zeros on the critical line are symmetric: a height `ε`-far from every ordinate gives `-T`
`ε`-far from every ordinate. -/
theorem good_neg {T ε : ℝ} (h : ∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) :
    ∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |-T - γ| := by
  intro γ hγ
  have h1 : riemannZeta (critPt (-γ)) = 0 := by
    rw [← conj_critPt, zeta_conj', hγ, map_zero]
  have h2 := h (-γ) h1
  have e : |-T - γ| = |T - -γ| := by
    rw [show -T - γ = -(T - -γ) by ring, abs_neg]
  rw [e]
  exact h2

/-- **M4**, under RH and `LandauLemmaStatement`: there is `K ≥ 0` such that for `|T| ≥ 4`,
`ε > 0` with `|T - γ| ≥ ε` for every ordinate `γ`, and `-1/2 ≤ σ ≤ 2`,
`‖ζ'/ζ(σ + iT)‖ ≤ K (1 + 1/ε) log(|T| + 2)`. -/
theorem norm_logDeriv_zeta_horiz (hL : LandauLemmaStatement) (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ε σ : ℝ, 4 ≤ |T| → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      -1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        K * (1 + 1 / ε) * Real.log (|T| + 2) := by
  obtain ⟨Km, hKm0, hKm⟩ := norm_logDeriv_zeta_middle hL hRH
  obtain ⟨Cr, hCr⟩ := norm_logDeriv_zeta_reflect
  have hD0 : 0 ≤ ‖Complex.log (2 * π)‖ + 2 + π := by
    have := norm_nonneg (Complex.log (2 * π))
    have := Real.pi_pos
    linarith
  have hv0 := vmSum_nonneg (3 / 2)
  have hCr0 := le_max_right Cr 0
  refine ⟨Km + max Cr 0 + (‖Complex.log (2 * π)‖ + 2 + π) + vmSum (3 / 2), by linarith,
    fun T ε σ hT hε hgood hσ1 hσ2 => ?_⟩
  have hℓ1 : 1 ≤ Real.log (|T| + 2) := by
    have he := Real.exp_one_lt_d9
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ |T| + 2 by linarith)
    rw [Real.log_exp] at h
    exact h
  have he1 : 1 ≤ 1 + 1 / ε := by
    have := one_div_pos.mpr hε
    linarith
  have hP1 : 1 ≤ (1 + 1 / ε) * Real.log (|T| + 2) := by nlinarith
  have hPℓ : Real.log (|T| + 2) ≤ (1 + 1 / ε) * Real.log (|T| + 2) := by nlinarith
  have hP0 : 0 ≤ (1 + 1 / ε) * Real.log (|T| + 2) := by linarith
  have hsre : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
  have hsim : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
  have hexp : (Km + max Cr 0 + (‖Complex.log (2 * π)‖ + 2 + π) + vmSum (3 / 2)) * (1 + 1 / ε) *
      Real.log (|T| + 2) = Km * ((1 + 1 / ε) * Real.log (|T| + 2)) +
      max Cr 0 * ((1 + 1 / ε) * Real.log (|T| + 2)) +
      (‖Complex.log (2 * π)‖ + 2 + π) * ((1 + 1 / ε) * Real.log (|T| + 2)) +
      vmSum (3 / 2) * ((1 + 1 / ε) * Real.log (|T| + 2)) := by ring
  have hKmP : 0 ≤ Km * ((1 + 1 / ε) * Real.log (|T| + 2)) := mul_nonneg hKm0 hP0
  have hCrP : 0 ≤ max Cr 0 * ((1 + 1 / ε) * Real.log (|T| + 2)) := mul_nonneg hCr0 hP0
  have hDP : ‖Complex.log (2 * π)‖ + 2 + π ≤
      (‖Complex.log (2 * π)‖ + 2 + π) * ((1 + 1 / ε) * Real.log (|T| + 2)) :=
    le_mul_of_one_le_right hD0 hP1
  have hvP : vmSum (3 / 2) ≤ vmSum (3 / 2) * ((1 + 1 / ε) * Real.log (|T| + 2)) :=
    le_mul_of_one_le_right hv0 hP1
  rw [hexp]
  rcases le_or_gt (3 / 2) σ with h32 | h32
  · -- the right part
    have hb := norm_logDeriv_zeta_le_of_le_re (by norm_num : (1 : ℝ) < 3 / 2)
      (by rw [hsre]; exact h32)
    linarith
  rcases le_or_gt (1 / 2) σ with h12 | h12
  · -- the middle
    have hb := hKm T ε σ hT hε hgood h12 h32.le
    have hb' : Km * (1 + 1 / ε) * Real.log (|T| + 2) =
        Km * ((1 + 1 / ε) * Real.log (|T| + 2)) := by ring
    rw [hb'] at hb
    have hDP0 : 0 ≤ (‖Complex.log (2 * π)‖ + 2 + π) * ((1 + 1 / ε) * Real.log (|T| + 2)) :=
      mul_nonneg hD0 hP0
    have hvP0 : 0 ≤ vmSum (3 / 2) * ((1 + 1 / ε) * Real.log (|T| + 2)) := mul_nonneg hv0 hP0
    linarith
  · -- the reflection
    have hTne : T ≠ 0 := by
      intro h
      rw [h, abs_zero] at hT
      linarith
    have hζs : riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := by
      intro hz
      have htriv : ¬∃ n : ℕ, ((σ : ℂ) + (T : ℂ) * I) = -2 * (n + 1) := by
        rintro ⟨n, hn⟩
        have h2 := congrArg Complex.re hn
        have h3 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        rw [hsre, h3] at h2
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hs1 : ((σ : ℂ) + (T : ℂ) * I) ≠ 1 := by
        intro h1
        have h2 := congrArg Complex.im h1
        rw [hsim, Complex.one_im] at h2
        exact hTne h2
      have hhalf := hRH _ hz htriv hs1
      rw [hsre] at hhalf
      linarith
    have hT1 : 1 ≤ |((σ : ℂ) + (T : ℂ) * I).im| := by
      rw [hsim]
      linarith
    have hr := hCr _ (by rw [hsre]; linarith) (by rw [hsre]; linarith) hT1 hζs
    rw [hsim] at hr
    have e1 : (1 : ℂ) - ((σ : ℂ) + (T : ℂ) * I) = ((1 - σ : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e1] at hr
    have hm := hKm (-T) ε (1 - σ) (by rwa [abs_neg]) hε (good_neg hgood) (by linarith)
      (by linarith)
    rw [abs_neg] at hm
    have hm' : Km * (1 + 1 / ε) * Real.log (|T| + 2) =
        Km * ((1 + 1 / ε) * Real.log (|T| + 2)) := by ring
    rw [hm'] at hm
    have hCrl : Cr * Real.log (|T| + 2) ≤ max Cr 0 * ((1 + 1 / ε) * Real.log (|T| + 2)) := by
      have c1 : Cr * Real.log (|T| + 2) ≤ max Cr 0 * Real.log (|T| + 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have c2 : max Cr 0 * Real.log (|T| + 2) ≤
          max Cr 0 * ((1 + 1 / ε) * Real.log (|T| + 2)) :=
        mul_le_mul_of_nonneg_left hPℓ hCr0
      linarith
    have hvP0 : 0 ≤ vmSum (3 / 2) * ((1 + 1 / ε) * Real.log (|T| + 2)) := mul_nonneg hv0 hP0
    linarith

/-! ## The horizontal edges of the contour -/

/-- `‖h_x(s)‖ ≤ B x²/T²` when `x ≥ 1`, `Re s ≤ 2`, `Im s = T ≠ 0` and `‖ζ'/ζ(s)‖ ≤ B`. -/
theorem norm_perronH_le_of {x : ℝ} {s : ℂ} {T B : ℝ} (hx : 1 ≤ x) (hre : s.re ≤ 2)
    (him : s.im = T) (hT : 0 < |T|) (hld : ‖logDeriv riemannZeta s‖ ≤ B) :
    ‖perronH x s‖ ≤ B * x ^ 2 / T ^ 2 := by
  have e : -deriv riemannZeta s / riemannZeta s = -logDeriv riemannZeta s := by
    rw [logDeriv_apply, neg_div]
  have hx0 : 0 < x := by linarith
  have hcpow : ‖(x : ℂ) ^ s‖ ≤ x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hre
      _ = x ^ 2 := Real.rpow_two x
  have hden : T ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul]
    have h1 : |T| ≤ ‖s‖ := by
      rw [← him]
      exact Complex.abs_im_le_norm s
    have h2 : |T| ≤ ‖s + 1‖ := by
      have h3 := Complex.abs_im_le_norm (s + 1)
      rwa [Complex.add_im, Complex.one_im, add_zero, him] at h3
    have h4 : T ^ 2 = |T| * |T| := by rw [← sq_abs, sq]
    rw [h4]
    exact mul_le_mul h1 h2 (abs_nonneg T) (norm_nonneg _)
  have hT2 : 0 < T ^ 2 := by
    rw [← sq_abs]
    exact pow_pos hT 2
  have hq : ‖(x : ℂ) ^ s / (s * (s + 1))‖ ≤ x ^ 2 / T ^ 2 := by
    rw [norm_div]
    calc ‖(x : ℂ) ^ s‖ / ‖s * (s + 1)‖ ≤ x ^ 2 / ‖s * (s + 1)‖ :=
          div_le_div_of_nonneg_right hcpow (norm_nonneg _)
      _ ≤ x ^ 2 / T ^ 2 := div_le_div_of_nonneg_left (by positivity) hT2 hden
  rw [perronH, e, norm_mul, norm_neg]
  calc ‖logDeriv riemannZeta s‖ * ‖(x : ℂ) ^ s / (s * (s + 1))‖
      ≤ B * (x ^ 2 / T ^ 2) := mul_le_mul hld hq (norm_nonneg _) ((norm_nonneg _).trans hld)
    _ = B * x ^ 2 / T ^ 2 := by ring

/-- **The horizontal edges at an `ε`-good height**, under RH and `LandauLemmaStatement`: for
`x ≥ 1`, `T ≥ 4` and `ε > 0` with `|T - γ| ≥ ε` for every ordinate `γ`,
`‖i (∫_{-1/2}^{2} h_x(σ - iT) dσ - ∫_{-1/2}^{2} h_x(σ + iT) dσ)‖ ≤
5K (1 + 1/ε) log(T + 2) x²/T²`. -/
theorem horizEdges_le (hL : LandauLemmaStatement) (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x T ε : ℝ, 1 ≤ x → 4 ≤ T → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      ‖I * ((∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          ∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + (T : ℂ) * I))‖ ≤
        5 * K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := norm_logDeriv_zeta_horiz hL hRH
  refine ⟨K, hK0, fun x T ε hx hT hε hgood => ?_⟩
  have hTabs : |T| = T := abs_of_pos (by linarith)
  have hTnabs : |-T| = T := by rw [abs_neg, hTabs]
  have hbot : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) 2, ‖perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hld := hK (-T) ε σ (by rw [hTnabs]; exact hT) hε (good_neg hgood) hσ.1.le hσ.2
    rw [hTnabs] at hld
    have h := norm_perronH_le_of (T := -T) hx (by simpa using hσ.2) (by simp)
      (by rw [hTnabs]; linarith) hld
    rwa [neg_sq] at h
  have htop : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) 2, ‖perronH x ((σ : ℂ) + (T : ℂ) * I)‖ ≤
      K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hld := hK T ε σ (by rw [hTabs]; exact hT) hε hgood hσ.1.le hσ.2
    rw [hTabs] at hld
    exact norm_perronH_le_of (T := T) hx (by simpa using hσ.2) (by simp)
      (by rw [hTabs]; linarith) hld
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbot
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const htop
  have hlen : |(2 : ℝ) - (-1 / 2)| = 5 / 2 := by norm_num
  rw [hlen] at h1 h2
  rw [norm_mul, Complex.norm_I, one_mul]
  have h3 := norm_sub_le (∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
    (∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + (T : ℂ) * I))
  have hB5 : 5 * K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 =
      K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 * (5 / 2) +
      K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2 * (5 / 2) := by ring
  rw [hB5]
  linarith

/-- **The three edges at an `ε`-good height**, under RH and `LandauLemmaStatement`, with the factor
`x/2π` of the explicit formula: for `x ≥ 1`, `T ≥ 4`,
`‖(x/2π) perronEdges x (-1/2) T‖ ≤ K₁ x + K₂ (1 + 1/ε) log(T + 2) x³/T²`. -/
theorem perronEdges_scaled_le (hL : LandauLemmaStatement) (hRH : RiemannHypothesis) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ x T ε : ℝ, 1 ≤ x → 4 ≤ T → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      ‖(x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T‖ ≤
        K₁ * x + K₂ * (1 + 1 / ε) * Real.log (T + 2) * x ^ 3 / T ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := leftEdge_scaled_holds
  obtain ⟨K, hK0, hK⟩ := horizEdges_le hL hRH
  have hpi := Real.pi_pos
  refine ⟨K₁, 5 * K / (2 * π), div_nonneg (by linarith) (by linarith),
    fun x T ε hx hT hε hgood => ?_⟩
  have hl := hK₁ x hx T
  have hh := hK x T ε hx hT hε hgood
  have hxc : (x : ℂ) / (2 * π) = ((x / (2 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  have hxn : ‖(x : ℂ) / (2 * π)‖ = x / (2 * π) := by
    rw [hxc, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ 2 * π))]
  unfold perronEdges
  rw [mul_add]
  have h3 := norm_add_le ((x : ℂ) / (2 * π) *
      (I * ((∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + (T : ℂ) * I))))
    ((x : ℂ) / (2 * π) * ∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
  have h4 : ‖(x : ℂ) / (2 * π) *
      (I * ((∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + (T : ℂ) * I)))‖ ≤
      x / (2 * π) * (5 * K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2) := by
    rw [norm_mul, hxn]
    exact mul_le_mul_of_nonneg_left hh
      (div_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ 2 * π))
  have h5 : x / (2 * π) * (5 * K * (1 + 1 / ε) * Real.log (T + 2) * x ^ 2 / T ^ 2) =
      5 * K / (2 * π) * (1 + 1 / ε) * Real.log (T + 2) * x ^ 3 / T ^ 2 := by
    ring
  rw [h5] at h4
  have hl' : ‖(x : ℂ) / (2 * π) *
      ∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ K₁ * x := hl
  linarith

/-- **The three edges at the good heights of `exists_good_height`**, under RH and
`LandauLemmaStatement`: there are `K₁`, `K₂ ≥ 0`, `c > 0` such that for `x ≥ 1` and `T₀ ≥ 4` some
`T ∈ [T₀, T₀ + 1]` has `ζ(1/2 + iT) ≠ 0` and
`‖(x/2π) perronEdges x (-1/2) T‖ ≤ K₁ x + K₂ (1 + log(T₀ + 3)/c) log(T₀ + 3) x³/T₀²`. -/
theorem perronEdges_good_height (hL : LandauLemmaStatement) (hRH : RiemannHypothesis) :
    ∃ K₁ K₂ c : ℝ, 0 ≤ K₂ ∧ 0 < c ∧ ∀ x T₀ : ℝ, 1 ≤ x → 4 ≤ T₀ →
      ∃ T ∈ Set.Icc T₀ (T₀ + 1), riemannZeta (critPt T) ≠ 0 ∧
        ‖(x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T‖ ≤
          K₁ * x + K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T₀ ^ 2 := by
  obtain ⟨K₁, K₂, hK₂, hE⟩ := perronEdges_scaled_le hL hRH
  obtain ⟨c, hc, hgood⟩ := exists_good_height
  refine ⟨K₁, K₂, c, hK₂, hc, fun x T₀ hx hT₀ => ?_⟩
  obtain ⟨T, hT, hfar⟩ := hgood T₀ (by linarith)
  have hlog : 0 < Real.log (T₀ + 3) := Real.log_pos (by linarith)
  have hε : 0 < c / Real.log (T₀ + 3) := div_pos hc hlog
  refine ⟨T, hT, good_height_ne_zero hc (by linarith) hfar, ?_⟩
  have h := hE x T (c / Real.log (T₀ + 3)) hx (by linarith [hT.1]) hε hfar
  rw [one_div_div] at h
  refine h.trans ?_
  have hT0pos : 0 < T₀ := by linarith
  have hlT : Real.log (T + 2) ≤ Real.log (T₀ + 3) :=
    Real.log_le_log (by linarith [hT.1]) (by linarith [hT.2])
  have hq0 : 0 ≤ Real.log (T₀ + 3) / c := div_nonneg hlog.le hc.le
  have hA : 0 ≤ K₂ * (1 + Real.log (T₀ + 3) / c) := mul_nonneg hK₂ (by linarith)
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg (by linarith) 3
  have hT₀2 : 0 < T₀ ^ 2 := pow_pos hT0pos 2
  have hTT : T₀ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hT0pos.le hT.1 2
  have hnum : 0 ≤ K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 :=
    mul_nonneg (mul_nonneg hA hlog.le) hx3
  have s1 : K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T + 2) * x ^ 3 / T ^ 2 ≤
      K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlT hA) hx3) (sq_nonneg T)
  have s2 : K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T ^ 2 ≤
      K₂ * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T₀ ^ 2 :=
    div_le_div_of_nonneg_left hnum hT₀2 hTT
  linarith

end MPCClean

#print axioms MPCClean.vmSum
#print axioms MPCClean.vmSum_nonneg
#print axioms MPCClean.summable_vmSum
#print axioms MPCClean.norm_term_vonMangoldt_le
#print axioms MPCClean.norm_logDeriv_zeta_le_of_le_re
#print axioms MPCClean.one_le_sinh_sq
#print axioms MPCClean.norm_tan_add_mul_I_le_two
#print axioms MPCClean.norm_tan_pi_mul_div_two_le
#print axioms MPCClean.ne_neg_natCast_of_im
#print axioms MPCClean.norm_inv_le_one_of_im
#print axioms MPCClean.digamma_bound_mid
#print axioms MPCClean.norm_logDeriv_zeta_reflect
#print axioms MPCClean.LandauLemmaStatement
#print axioms MPCClean.landauCenter
#print axioms MPCClean.closedBall_landauCenter_bounds
#print axioms MPCClean.closedBall_landauCenter_subset
#print axioms MPCClean.norm_riemannZeta_le_landau
#print axioms MPCClean.two_sub_pi_sq_div_six_ge_third
#print axioms MPCClean.log_landauM_le
#print axioms MPCClean.norm_logDeriv_zeta_middle
#print axioms MPCClean.good_neg
#print axioms MPCClean.norm_logDeriv_zeta_horiz
#print axioms MPCClean.norm_perronH_le_of
#print axioms MPCClean.horizEdges_le
#print axioms MPCClean.perronEdges_scaled_le
#print axioms MPCClean.perronEdges_good_height
