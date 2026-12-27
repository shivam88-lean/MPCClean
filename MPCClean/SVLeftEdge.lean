import Mathlib
import MPCClean.PsiOneExact

/-!
# Angle 13 step 50, SV2d (run 59): the left-edge part `D±R` of the Saffari–Vaughan route

Run 58's exact formula (`psiOne_exact_re`, under RH) is `ψ₁(x) = x²/2 - κx - Z(x) + R(x)` with
`R = psiOneLeftR`, `R(x) = Re((x/2π) ∫_ℝ h_x(-1/2 + iτ) dτ)`. This file bounds the four-point
differences `svDplus R δ ε y` and `svDminus R δ ε y` of `SVSmooth.lean`, with no hypothesis about ζ:

* With `g(τ) = h_1(-1/2 + iτ) = (-ζ'/ζ)(s)/(s(s+1))` at `s = -1/2 + iτ` (`svLeftG`) and
  `ρ = s + 1 = 1/2 + iτ` (`leftPt_add_one`): `x h_x(s) = g(τ) x^ρ` for `x > 0`
  (`ofReal_mul_perronH_leftPt`), so `R(x) = Re(∫ g(τ) x^ρ dτ)/(2π)` (`psiOneLeftR_eq`), and the
  integrand is integrable (`integrable_svLeftI`, from run 48's `leftEdge_holds`).
* `D₊R(y) = Re(∫ g(τ) y^ρ e⁺(τ) dτ)/(2πεy)` with `e⁺(τ) = (1+δ+ε)^ρ - (1+δ)^ρ - 1 + (1-ε)^ρ`
  (`svEPlus`, `svDplus_leftR_eq`); likewise `D₋R` with
  `e⁻(τ) = (1+δ)^ρ - (1+δ-ε)^ρ - (1+ε)^ρ + 1` (`svEMinus`, `svDminus_leftR_eq`).
* For `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`: `‖e±(τ)‖ ≤ 4ε(1 + |τ|)` (from run 58's `norm_cpow_crit_sub_le`)
  and `‖e±(τ)‖ ≤ 8` (`norm_svEPlus_le_A`, `_B`, `norm_svEMinus_le_A`, `_B`); `‖y^ρ‖ = √y`; and
  `‖g(τ)‖ ≤ M (1 + |τ|)^{-3/2}` (`norm_svLeftG_le`, run 47's majorant at `x = 1`).
* The kernel `k_ε(t) = 4 t^{-1/2}` for `t ≤ 1/ε` and `(8/ε) t^{-3/2}` for `t > 1/ε` (`svKer`)
  dominates `(1 + t)^{-3/2} min(4ε(1 + t), 8)/ε` for `t > 0` (`svKer_bound`), and
  `∫_ℝ k_ε(|τ|) dτ = 48/√ε` (`svKer_abs`; on `(0, ∞)` it is `8/√ε + 16/√ε`, `svKer_integral`).
  Splitting at `1 + |τ| ≈ 1/ε` is needed: interpolating `min(a, b) ≤ a^θ b^{1-θ}` with `θ < 1/2`
  loses the factor `ε^{-(1/2-θ)}` (run 59 review).
* **SV2d**: `|D±R(y)| ≤ C/√(εy)` with `C = 24M/π` depending on nothing (`abs_svDplus_leftR_le`,
  `abs_svDminus_leftR_le`). On a block, with `ε = √(δ/Y)`, `0 < δ ≤ 1`, `Y ≥ 4`, `δY ≥ 1` and
  `y ≥ Y`: `(D±R(y))² ≤ C² δY` (`sq_svDplus_leftR_block`, `sq_svDminus_leftR_block`), so the
  block mean square of the `R` part is at most `C² δY²`, the size SV4 needs.

Classical (Ingham, *The Distribution of Prime Numbers*, ch. IV; Saffari–Vaughan 1977, Part II §6),
only formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory Set
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## The left-edge integrand -/

/-- `g(τ) = h_1(-1/2 + iτ) = (-ζ'/ζ)(s)/(s(s+1))` at `s = -1/2 + iτ`. -/
noncomputable def svLeftG (τ : ℝ) : ℂ := perronH 1 (leftPt τ)

/-- `g(τ) x^{1/2+iτ}`. -/
noncomputable def svLeftI (x τ : ℝ) : ℂ := svLeftG τ * (x : ℂ) ^ (critPt τ)

theorem leftPt_add_one (τ : ℝ) : leftPt τ + 1 = critPt τ := by
  simp only [leftPt, critPt]
  push_cast
  ring

/-- `x h_x(s) = g(τ) x^{s+1}` at `s = -1/2 + iτ`, for `x > 0`. -/
theorem ofReal_mul_perronH_leftPt {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    (x : ℂ) * perronH x (leftPt τ) = svLeftI x τ := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hc : (x : ℂ) ^ (critPt τ) = (x : ℂ) ^ (leftPt τ) * (x : ℂ) := by
    rw [← leftPt_add_one, Complex.cpow_add _ _ hx0, Complex.cpow_one]
  unfold svLeftI svLeftG perronH
  rw [hc, Complex.ofReal_one, Complex.one_cpow]
  ring

theorem integrable_svLeftI {x : ℝ} (hx : 0 < x) : Integrable (svLeftI x) := by
  obtain ⟨K, hK⟩ := leftEdge_holds
  have h := ((hK x hx).1).const_mul (x : ℂ)
  refine h.congr (Eventually.of_forall fun τ => ?_)
  exact ofReal_mul_perronH_leftPt hx τ

/-- `R(x) = Re(∫ g(τ) x^{1/2+iτ} dτ)/(2π)` for `x > 0`. -/
theorem psiOneLeftR_eq {x : ℝ} (hx : 0 < x) :
    psiOneLeftR x = (∫ τ : ℝ, svLeftI x τ).re / (2 * π) := by
  have e : (∫ τ : ℝ, svLeftI x τ) = (x : ℂ) * ∫ y : ℝ, perronH x (leftPt y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    exact (ofReal_mul_perronH_leftPt hx τ).symm
  have h : (x : ℂ) / (2 * π) * ∫ y : ℝ, perronH x (leftPt y) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ τ : ℝ, svLeftI x τ := by
    rw [e]
    push_cast
    ring
  unfold psiOneLeftR
  rw [h, Complex.re_ofReal_mul]
  ring

/-! ## The four-point combinations -/

/-- `e⁺(τ) = (1+δ+ε)^ρ - (1+δ)^ρ - 1 + (1-ε)^ρ`, `ρ = 1/2 + iτ`. -/
noncomputable def svEPlus (δ ε τ : ℝ) : ℂ :=
  ((1 + δ + ε : ℝ) : ℂ) ^ (critPt τ) - ((1 + δ : ℝ) : ℂ) ^ (critPt τ) - 1 +
    ((1 - ε : ℝ) : ℂ) ^ (critPt τ)

/-- `e⁻(τ) = (1+δ)^ρ - (1+δ-ε)^ρ - (1+ε)^ρ + 1`, `ρ = 1/2 + iτ`. -/
noncomputable def svEMinus (δ ε τ : ℝ) : ℂ :=
  ((1 + δ : ℝ) : ℂ) ^ (critPt τ) - ((1 + δ - ε : ℝ) : ℂ) ^ (critPt τ) -
    ((1 + ε : ℝ) : ℂ) ^ (critPt τ) + 1

/-- `(uy)^ρ = y^ρ u^ρ` for `u ≥ 0`, `y > 0`. -/
theorem cpow_mul_split {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) (τ : ℝ) :
    (((u * y : ℝ)) : ℂ) ^ (critPt τ) = (y : ℂ) ^ (critPt τ) * (u : ℂ) ^ (critPt τ) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu hy.le, mul_comm]

/-- **`D₊R` as one integral**: `svDplus R δ ε y = Re(∫ g(τ) y^ρ e⁺(τ) dτ)/(2πεy)`. -/
theorem svDplus_leftR_eq {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hy : 0 < y) :
    svDplus psiOneLeftR δ ε y =
      (∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * svEPlus δ ε τ)).re / (2 * π * (ε * y)) := by
  have p1 : 0 < (1 + δ + ε) * y := mul_pos (by linarith) hy
  have p2 : 0 < (1 + δ) * y := mul_pos (by linarith) hy
  have p4 : 0 < (1 - ε) * y := mul_pos (by linarith) hy
  have i1 := integrable_svLeftI p1
  have i2 := integrable_svLeftI p2
  have i3 := integrable_svLeftI hy
  have i4 := integrable_svLeftI p4
  have i12 : Integrable (fun τ => svLeftI ((1 + δ + ε) * y) τ - svLeftI ((1 + δ) * y) τ) :=
    i1.sub i2
  have i123 : Integrable (fun τ => svLeftI ((1 + δ + ε) * y) τ - svLeftI ((1 + δ) * y) τ -
      svLeftI y τ) := i12.sub i3
  have e : (∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * svEPlus δ ε τ)) =
      (∫ τ : ℝ, svLeftI ((1 + δ + ε) * y) τ) - (∫ τ : ℝ, svLeftI ((1 + δ) * y) τ) -
        (∫ τ : ℝ, svLeftI y τ) + ∫ τ : ℝ, svLeftI ((1 - ε) * y) τ := by
    rw [← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [svLeftI]
    rw [cpow_mul_split (u := 1 + δ + ε) (by linarith) hy τ,
      cpow_mul_split (u := 1 + δ) (by linarith) hy τ, cpow_mul_split (u := 1 - ε) (by linarith) hy τ]
    unfold svEPlus
    ring
  unfold svDplus
  rw [psiOneLeftR_eq p1, psiOneLeftR_eq p2, psiOneLeftR_eq hy, psiOneLeftR_eq p4, e]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- **`D₋R` as one integral**: `svDminus R δ ε y = Re(∫ g(τ) y^ρ e⁻(τ) dτ)/(2πεy)`. -/
theorem svDminus_leftR_eq {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hy : 0 < y) :
    svDminus psiOneLeftR δ ε y =
      (∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * svEMinus δ ε τ)).re / (2 * π * (ε * y)) := by
  have p1 : 0 < (1 + δ) * y := mul_pos (by linarith) hy
  have p2 : 0 < (1 + δ - ε) * y := mul_pos (by linarith) hy
  have p3 : 0 < (1 + ε) * y := mul_pos (by linarith) hy
  have i1 := integrable_svLeftI p1
  have i2 := integrable_svLeftI p2
  have i3 := integrable_svLeftI p3
  have i4 := integrable_svLeftI hy
  have i12 : Integrable (fun τ => svLeftI ((1 + δ) * y) τ - svLeftI ((1 + δ - ε) * y) τ) :=
    i1.sub i2
  have i123 : Integrable (fun τ => svLeftI ((1 + δ) * y) τ - svLeftI ((1 + δ - ε) * y) τ -
      svLeftI ((1 + ε) * y) τ) := i12.sub i3
  have e : (∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * svEMinus δ ε τ)) =
      (∫ τ : ℝ, svLeftI ((1 + δ) * y) τ) - (∫ τ : ℝ, svLeftI ((1 + δ - ε) * y) τ) -
        (∫ τ : ℝ, svLeftI ((1 + ε) * y) τ) + ∫ τ : ℝ, svLeftI y τ := by
    rw [← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [svLeftI]
    rw [cpow_mul_split (u := 1 + δ) (by linarith) hy τ,
      cpow_mul_split (u := 1 + δ - ε) (by linarith) hy τ,
      cpow_mul_split (u := 1 + ε) (by linarith) hy τ]
    unfold svEMinus
    ring
  unfold svDminus
  rw [psiOneLeftR_eq p1, psiOneLeftR_eq p2, psiOneLeftR_eq p3, psiOneLeftR_eq hy, e]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-! ## Pointwise bounds -/

theorem norm_critPt_le (τ : ℝ) : ‖critPt τ‖ ≤ 1 + |τ| := by
  have h := Complex.norm_le_abs_re_add_abs_im (critPt τ)
  rw [critPt_re, critPt_im, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  linarith

/-- `‖e⁺(τ)‖ ≤ 4ε(1 + |τ|)` for `δ ≥ 0`, `0 < ε ≤ 1/2`. -/
theorem norm_svEPlus_le_A (τ : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖svEPlus δ ε τ‖ ≤ 4 * ε * (1 + |τ|) := by
  have h1 := norm_cpow_crit_sub_le τ (A := 1 + δ) (B := 1 + δ + ε) (by linarith) (by linarith)
  have h2 := norm_cpow_crit_sub_le τ (A := 1 - ε) (B := 1) (by linarith) (by linarith)
  have hn := norm_critPt_le τ
  have e : svEPlus δ ε τ =
      (((1 + δ + ε : ℝ) : ℂ) ^ (critPt τ) - ((1 + δ : ℝ) : ℂ) ^ (critPt τ)) -
        (((1 : ℝ) : ℂ) ^ (critPt τ) - ((1 - ε : ℝ) : ℂ) ^ (critPt τ)) := by
    unfold svEPlus
    rw [Complex.ofReal_one, Complex.one_cpow]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hε' : 0 ≤ 4 * ε := by linarith
  calc _ ≤ 2 * ‖critPt τ‖ * (1 + δ + ε - (1 + δ)) + 2 * ‖critPt τ‖ * (1 - (1 - ε)) :=
        add_le_add h1 h2
    _ = 4 * ε * ‖critPt τ‖ := by ring
    _ ≤ 4 * ε * (1 + |τ|) := mul_le_mul_of_nonneg_left hn hε'

/-- `‖e⁻(τ)‖ ≤ 4ε(1 + |τ|)` for `δ ≥ 0`, `0 < ε ≤ 1/2`. -/
theorem norm_svEMinus_le_A (τ : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖svEMinus δ ε τ‖ ≤ 4 * ε * (1 + |τ|) := by
  have h1 := norm_cpow_crit_sub_le τ (A := 1 + δ - ε) (B := 1 + δ) (by linarith) (by linarith)
  have h2 := norm_cpow_crit_sub_le τ (A := 1) (B := 1 + ε) (by norm_num) (by linarith)
  have hn := norm_critPt_le τ
  have e : svEMinus δ ε τ =
      (((1 + δ : ℝ) : ℂ) ^ (critPt τ) - ((1 + δ - ε : ℝ) : ℂ) ^ (critPt τ)) -
        (((1 + ε : ℝ) : ℂ) ^ (critPt τ) - ((1 : ℝ) : ℂ) ^ (critPt τ)) := by
    unfold svEMinus
    rw [Complex.ofReal_one, Complex.one_cpow]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hε' : 0 ≤ 4 * ε := by linarith
  calc _ ≤ 2 * ‖critPt τ‖ * (1 + δ - (1 + δ - ε)) + 2 * ‖critPt τ‖ * (1 + ε - 1) :=
        add_le_add h1 h2
    _ = 4 * ε * ‖critPt τ‖ := by ring
    _ ≤ 4 * ε * (1 + |τ|) := mul_le_mul_of_nonneg_left hn hε'

/-- `‖e⁺(τ)‖ ≤ 8` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svEPlus_le_B (τ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svEPlus δ ε τ‖ ≤ 8 := by
  have a1 := norm_cpow_crit_le_two τ (t := 1 + δ + ε) (by linarith) (by linarith)
  have a2 := norm_cpow_crit_le_two τ (t := 1 + δ) (by linarith) (by linarith)
  have a4 := norm_cpow_crit_le_two τ (t := 1 - ε) (by linarith) (by linarith)
  have b : ‖svEPlus δ ε τ‖ ≤ ‖((1 + δ + ε : ℝ) : ℂ) ^ (critPt τ)‖ +
      ‖((1 + δ : ℝ) : ℂ) ^ (critPt τ)‖ + ‖(1 : ℂ)‖ + ‖((1 - ε : ℝ) : ℂ) ^ (critPt τ)‖ := by
    unfold svEPlus
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  rw [norm_one] at b
  linarith

/-- `‖e⁻(τ)‖ ≤ 8` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svEMinus_le_B (τ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svEMinus δ ε τ‖ ≤ 8 := by
  have a1 := norm_cpow_crit_le_two τ (t := 1 + δ) (by linarith) (by linarith)
  have a2 := norm_cpow_crit_le_two τ (t := 1 + δ - ε) (by linarith) (by linarith)
  have a3 := norm_cpow_crit_le_two τ (t := 1 + ε) (by linarith) (by linarith)
  have b : ‖svEMinus δ ε τ‖ ≤ ‖((1 + δ : ℝ) : ℂ) ^ (critPt τ)‖ +
      ‖((1 + δ - ε : ℝ) : ℂ) ^ (critPt τ)‖ + ‖((1 + ε : ℝ) : ℂ) ^ (critPt τ)‖ + ‖(1 : ℂ)‖ := by
    unfold svEMinus
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  rw [norm_one] at b
  linarith

/-- `‖g(τ)‖ ≤ M (1 + |τ|)^{-3/2}`: run 47's majorant at `x = 1`, with no stated input. -/
theorem norm_svLeftG_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, ‖svLeftG τ‖ ≤ M * (1 + |τ|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, -, hC⟩ :=
    norm_perronH_leftPt_le_majorant (digammaLeftBound_of_strip digammaStripBound_holds)
  refine ⟨max (8 * (leftConst + 4 * C)) 0, le_max_right _ _, fun τ => ?_⟩
  have h := hC 1 one_pos τ
  rw [Real.one_rpow, mul_one] at h
  have hr : 0 ≤ (1 + |τ|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-! ## The kernel -/

/-- `k_ε(t) = 4 t^{-1/2}` for `t ≤ 1/ε` and `(8/ε) t^{-3/2}` for `t > 1/ε`. -/
noncomputable def svKer (ε t : ℝ) : ℝ :=
  if t ≤ 1 / ε then 4 * t ^ (-(1 / 2) : ℝ) else 8 / ε * t ^ (-(3 / 2) : ℝ)

/-- **The kernel bound.** For `t > 0`, `0 ≤ A ≤ M(1 + t)^{-3/2}` and `0 ≤ B ≤ min(4ε(1 + t), 8)`:
`AB ≤ Mε k_ε(t)`. -/
theorem svKer_bound {M ε t A B : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : A ≤ M * (1 + t) ^ (-(3 / 2) : ℝ)) (hB0 : 0 ≤ B) (hB1 : B ≤ 4 * ε * (1 + t))
    (hB2 : B ≤ 8) : A * B ≤ M * ε * svKer ε t := by
  have hu : 0 < 1 + t := by linarith
  have hr : 0 ≤ (1 + t) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hu.le _
  have hMr : 0 ≤ M * (1 + t) ^ (-(3 / 2) : ℝ) := mul_nonneg hM hr
  unfold svKer
  split_ifs with h
  · have e : (1 + t) ^ (-(3 / 2) : ℝ) * (1 + t) = (1 + t) ^ (-(1 / 2) : ℝ) := by
      rw [show (-(1 / 2) : ℝ) = -(3 / 2) + 1 by norm_num, Real.rpow_add hu, Real.rpow_one]
    have m : (1 + t) ^ (-(1 / 2) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
    have hc : 0 ≤ 4 * M * ε := mul_nonneg (mul_nonneg (by norm_num) hM) hε.le
    calc A * B ≤ (M * (1 + t) ^ (-(3 / 2) : ℝ)) * (4 * ε * (1 + t)) := mul_le_mul hA hB1 hB0 hMr
      _ = 4 * M * ε * ((1 + t) ^ (-(3 / 2) : ℝ) * (1 + t)) := by ring
      _ = 4 * M * ε * (1 + t) ^ (-(1 / 2) : ℝ) := by rw [e]
      _ ≤ 4 * M * ε * t ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left m hc
      _ = M * ε * (4 * t ^ (-(1 / 2) : ℝ)) := by ring
  · have m : (1 + t) ^ (-(3 / 2) : ℝ) ≤ t ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
    calc A * B ≤ (M * (1 + t) ^ (-(3 / 2) : ℝ)) * 8 := mul_le_mul hA hB2 hB0 hMr
      _ ≤ (M * t ^ (-(3 / 2) : ℝ)) * 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m hM) (by norm_num)
      _ = M * ε * (8 / ε * t ^ (-(3 / 2) : ℝ)) := by
        rw [show M * ε * (8 / ε * t ^ (-(3 / 2) : ℝ)) =
          M * t ^ (-(3 / 2) : ℝ) * 8 * (ε / ε) by ring, div_self hε.ne', mul_one]

theorem svKer_integrableOn_Ioc {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (svKer ε) (Ioc 0 (1 / ε)) := by
  have hE : (0 : ℝ) ≤ 1 / ε := (one_div_pos.mpr hε).le
  have h : IntervalIntegrable (fun t : ℝ => 4 * t ^ (-(1 / 2) : ℝ)) volume 0 (1 / ε) :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul 4
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hE] at h
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
  simp only [svKer, if_pos ht.2]

theorem svKer_integrableOn_Ioi {ε : ℝ} (hε : 0 < ε) : IntegrableOn (svKer ε) (Ioi (1 / ε)) := by
  have hE : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
  have h : IntegrableOn (fun t : ℝ => 8 / ε * t ^ (-(3 / 2) : ℝ)) (Ioi (1 / ε)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hE) (8 / ε)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [svKer, if_neg (not_le.mpr (mem_Ioi.mp ht))]

/-- `∫_0^∞ k_ε = 8/√ε + 16/√ε = 24/√ε`. -/
theorem svKer_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), svKer ε t = 24 / Real.sqrt ε := by
  have hE : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
  have h1 := svKer_integrableOn_Ioc hε
  have h2 := svKer_integrableOn_Ioi hε
  rw [← intervalIntegral.integral_interval_add_Ioi'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hE.le).mpr h1) h2]
  have e1 : ∫ t in (0 : ℝ)..(1 / ε), svKer ε t =
      ∫ t in (0 : ℝ)..(1 / ε), 4 * t ^ (-(1 / 2) : ℝ) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hE.le] at ht
    simp only [svKer, if_pos ht.2]
  have e2 : ∫ t in Ioi (1 / ε), svKer ε t = ∫ t in Ioi (1 / ε), 8 / ε * t ^ (-(3 / 2) : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [svKer, if_neg (not_le.mpr (mem_Ioi.mp ht))]
  rw [e1, e2, intervalIntegral.integral_const_mul, integral_const_mul,
    integral_rpow (r := -(1 / 2)) (Or.inl (by norm_num)),
    integral_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hE]
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.div_rpow zero_le_one hε.le,
    Real.div_rpow zero_le_one hε.le, Real.one_rpow, Real.one_rpow, Real.rpow_neg hε.le,
    ← Real.sqrt_eq_rpow]
  have hss := Real.mul_self_sqrt hε.le
  have hs := Real.sqrt_pos.mpr hε
  generalize Real.sqrt ε = s at hss hs ⊢
  rw [← hss]
  have hs0 : s ≠ 0 := hs.ne'
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- `f(|x|)` is integrable on `ℝ` when `f` is integrable on `(0, ∞)` (the integrability half of
Mathlib's `integral_comp_abs`, whose proof this follows). -/
theorem integrable_comp_abs_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x : ℝ => f |x|) := by
  have hf' : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by simp only [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf'
  have h := int_Iic.union hf'
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- `τ ↦ k_ε(|τ|)` is integrable and `∫_ℝ k_ε(|τ|) dτ = 48/√ε`. -/
theorem svKer_abs {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun τ : ℝ => svKer ε |τ|) ∧ ∫ τ : ℝ, svKer ε |τ| = 48 / Real.sqrt ε := by
  have hI : IntegrableOn (svKer ε) (Ioi 0) := by
    have h := (svKer_integrableOn_Ioc hε).union (svKer_integrableOn_Ioi hε)
    rwa [Ioc_union_Ioi_eq_Ioi (one_div_pos.mpr hε).le] at h
  refine ⟨integrable_comp_abs_of_integrableOn hI, ?_⟩
  rw [integral_comp_abs (f := svKer ε), svKer_integral hε]
  ring

/-! ## SV2d -/

/-- **The generic left-edge bound.** If `‖g(τ)‖ ≤ M(1 + |τ|)^{-3/2}` and
`‖e(τ)‖ ≤ min(4ε(1 + |τ|), 8)`, then `|Re(∫ g(τ) y^ρ e(τ) dτ)/(2πεy)| ≤ (24M/π)/√(εy)`. -/
theorem abs_leftR_four_le {M ε y : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ τ : ℝ, ‖svLeftG τ‖ ≤ M * (1 + |τ|) ^ (-(3 / 2) : ℝ)) (hε0 : 0 < ε) (hy : 0 < y)
    {e : ℝ → ℂ} (he1 : ∀ τ, ‖e τ‖ ≤ 4 * ε * (1 + |τ|)) (he2 : ∀ τ, ‖e τ‖ ≤ 8) :
    |(∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * e τ)).re / (2 * π * (ε * y))| ≤
      24 * M / π / Real.sqrt (ε * y) := by
  obtain ⟨hKi, hKv⟩ := svKer_abs hε0
  have hny : ∀ τ : ℝ, ‖(y : ℂ) ^ (critPt τ)‖ = Real.sqrt y := fun τ => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, critPt_re, ← Real.sqrt_eq_rpow]
  have hpt : ∀ᵐ τ : ℝ, ‖svLeftG τ * ((y : ℂ) ^ (critPt τ) * e τ)‖ ≤
      M * Real.sqrt y * ε * svKer ε |τ| := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with τ hτ
    have ht : 0 < |τ| := abs_pos.mpr hτ
    have hk := svKer_bound hM0 hε0 ht (norm_nonneg _) (hM τ) (norm_nonneg _) (he1 τ) (he2 τ)
    rw [norm_mul, norm_mul, hny]
    calc ‖svLeftG τ‖ * (Real.sqrt y * ‖e τ‖) = Real.sqrt y * (‖svLeftG τ‖ * ‖e τ‖) := by ring
      _ ≤ Real.sqrt y * (M * ε * svKer ε |τ|) :=
        mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg y)
      _ = M * Real.sqrt y * ε * svKer ε |τ| := by ring
  have hmono := integral_mono_of_nonneg
    (f := fun τ : ℝ => ‖svLeftG τ * ((y : ℂ) ^ (critPt τ) * e τ)‖)
    (g := fun τ : ℝ => M * Real.sqrt y * ε * svKer ε |τ|)
    (Eventually.of_forall fun τ => norm_nonneg _) (hKi.const_mul (M * Real.sqrt y * ε)) hpt
  have hval : ∫ τ : ℝ, M * Real.sqrt y * ε * svKer ε |τ| =
      M * Real.sqrt y * ε * (48 / Real.sqrt ε) := by
    rw [integral_const_mul, hKv]
  have key : |(∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * e τ)).re| ≤
      M * Real.sqrt y * ε * (48 / Real.sqrt ε) :=
    (Complex.abs_re_le_norm _).trans
      ((norm_integral_le_integral_norm _).trans (hmono.trans_eq hval))
  have hpos : 0 < 2 * π * (ε * y) := mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε0 hy)
  rw [abs_div, abs_of_pos hpos]
  calc |(∫ τ : ℝ, svLeftG τ * ((y : ℂ) ^ (critPt τ) * e τ)).re| / (2 * π * (ε * y))
      ≤ M * Real.sqrt y * ε * (48 / Real.sqrt ε) / (2 * π * (ε * y)) :=
        div_le_div_of_nonneg_right key hpos.le
    _ = 24 * M / π / Real.sqrt (ε * y) := by
      rw [Real.sqrt_mul hε0.le]
      have hεa := Real.mul_self_sqrt hε0.le
      have hyb := Real.mul_self_sqrt hy.le
      have ha := Real.sqrt_pos.mpr hε0
      have hb := Real.sqrt_pos.mpr hy
      generalize Real.sqrt ε = a at hεa ha ⊢
      generalize Real.sqrt y = b at hyb hb ⊢
      rw [← hεa, ← hyb]
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      have hpi : π ≠ 0 := Real.pi_ne_zero
      first
        | (field_simp; done)
        | (field_simp; ring)

/-- **SV2d for `D₊`** (no hypothesis about ζ): `|D₊R(y)| ≤ C/√(εy)` for `0 ≤ δ ≤ 1`,
`0 < ε ≤ 1/2`, `y > 0`, with `C` depending on nothing. -/
theorem abs_svDplus_leftR_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ε y : ℝ, 0 ≤ δ → δ ≤ 1 → 0 < ε →
    ε ≤ 1 / 2 → 0 < y → |svDplus psiOneLeftR δ ε y| ≤ C / Real.sqrt (ε * y) := by
  obtain ⟨M, hM0, hM⟩ := norm_svLeftG_le
  refine ⟨24 * M / π, div_nonneg (mul_nonneg (by norm_num) hM0) Real.pi_pos.le,
    fun δ ε y hδ0 hδ1 hε0 hε1 hy => ?_⟩
  rw [svDplus_leftR_eq hδ0 hε0 hε1 hy]
  exact abs_leftR_four_le hM0 hM hε0 hy (fun τ => norm_svEPlus_le_A τ hδ0 hε0 hε1)
    (fun τ => norm_svEPlus_le_B τ hδ0 hδ1 hε0 hε1)

/-- **SV2d for `D₋`** (no hypothesis about ζ): `|D₋R(y)| ≤ C/√(εy)`. -/
theorem abs_svDminus_leftR_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ε y : ℝ, 0 ≤ δ → δ ≤ 1 → 0 < ε →
    ε ≤ 1 / 2 → 0 < y → |svDminus psiOneLeftR δ ε y| ≤ C / Real.sqrt (ε * y) := by
  obtain ⟨M, hM0, hM⟩ := norm_svLeftG_le
  refine ⟨24 * M / π, div_nonneg (mul_nonneg (by norm_num) hM0) Real.pi_pos.le,
    fun δ ε y hδ0 hδ1 hε0 hε1 hy => ?_⟩
  rw [svDminus_leftR_eq hδ0 hε0 hε1 hy]
  exact abs_leftR_four_le hM0 hM hε0 hy (fun τ => norm_svEMinus_le_A τ hδ0 hε0 hε1)
    (fun τ => norm_svEMinus_le_B τ hδ0 hδ1 hε0 hε1)

/-! ## The block form -/

/-- `ε = √(δ/Y)` lies in `(0, 1/2]` for `0 < δ ≤ 1`, `Y ≥ 4`. -/
theorem sqrt_div_mem {δ Y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hY : 4 ≤ Y) :
    0 < Real.sqrt (δ / Y) ∧ Real.sqrt (δ / Y) ≤ 1 / 2 := by
  have hY0 : 0 < Y := by linarith
  have hq : 0 < δ / Y := div_pos hδ0 hY0
  refine ⟨Real.sqrt_pos.mpr hq, ?_⟩
  have h2 : Real.sqrt (δ / Y) ^ 2 = δ / Y := Real.sq_sqrt hq.le
  have h4 : δ / Y ≤ 1 / 4 := by
    rw [div_le_iff₀ hY0]
    linarith
  nlinarith [Real.sqrt_nonneg (δ / Y)]

/-- **From the pointwise bound to the block bound.** With `ε = √(δ/Y)`, `δ > 0`, `Y ≥ 4`, `δY ≥ 1`
and `y ≥ Y`: `|D| ≤ C/√(εy)` gives `D² ≤ C² δY`. -/
theorem sq_le_block_of_abs_le {C D δ Y y : ℝ} (hδ0 : 0 < δ) (hY : 4 ≤ Y) (hδY : 1 ≤ δ * Y)
    (hYy : Y ≤ y) (h : |D| ≤ C / Real.sqrt (Real.sqrt (δ / Y) * y)) : D ^ 2 ≤ C ^ 2 * (δ * Y) := by
  have hY0 : 0 < Y := by linarith
  have hy : 0 < y := by linarith
  have hq : 0 < δ / Y := div_pos hδ0 hY0
  have hε0 : 0 < Real.sqrt (δ / Y) := Real.sqrt_pos.mpr hq
  have hε2 : Real.sqrt (δ / Y) ^ 2 = δ / Y := Real.sq_sqrt hq.le
  generalize Real.sqrt (δ / Y) = ε at hε0 hε2 h
  have hεy : 0 < ε * y := mul_pos hε0 hy
  have hD : D ^ 2 ≤ C ^ 2 / (ε * y) := by
    have h0 : 0 ≤ |D| := abs_nonneg D
    calc D ^ 2 = |D| ^ 2 := (sq_abs D).symm
      _ ≤ (C / Real.sqrt (ε * y)) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = C ^ 2 / (ε * y) := by rw [div_pow, Real.sq_sqrt hεy.le]
  have hYne : Y ≠ 0 := hY0.ne'
  have hεY : (ε * Y) ^ 2 = δ * Y := by
    rw [mul_pow, hε2]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hεY0 : 0 < ε * Y := mul_pos hε0 hY0
  have h1 : 1 ≤ ε * Y := by nlinarith
  have h3 : 1 ≤ ε * y := h1.trans (mul_le_mul_of_nonneg_left hYy hε0.le)
  have h2 : 1 ≤ (δ * Y) * (ε * y) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (δ * Y) * (ε * y) := mul_le_mul hδY h3 zero_le_one (by linarith)
  calc D ^ 2 ≤ C ^ 2 / (ε * y) := hD
    _ ≤ C ^ 2 * (δ * Y) := by
      rw [div_le_iff₀ hεy]
      calc C ^ 2 = C ^ 2 * 1 := (mul_one _).symm
        _ ≤ C ^ 2 * ((δ * Y) * (ε * y)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
        _ = C ^ 2 * (δ * Y) * (ε * y) := by ring

/-- **SV2d on a block, `D₊`**: with `ε = √(δ/Y)`, `0 < δ ≤ 1`, `Y ≥ 4`, `δY ≥ 1` and `y ≥ Y`,
`(D₊R(y))² ≤ C δY`. -/
theorem sq_svDplus_leftR_block : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ Y y : ℝ, 0 < δ → δ ≤ 1 → 4 ≤ Y →
    1 ≤ δ * Y → Y ≤ y → svDplus psiOneLeftR δ (Real.sqrt (δ / Y)) y ^ 2 ≤ C * (δ * Y) := by
  obtain ⟨C, hC0, hC⟩ := abs_svDplus_leftR_le
  refine ⟨C ^ 2, sq_nonneg C, fun δ Y y hδ0 hδ1 hY hδY hYy => ?_⟩
  obtain ⟨hε0, hε1⟩ := sqrt_div_mem hδ0 hδ1 hY
  exact sq_le_block_of_abs_le hδ0 hY hδY hYy
    (hC δ _ y hδ0.le hδ1 hε0 hε1 (by linarith))

/-- **SV2d on a block, `D₋`**: `(D₋R(y))² ≤ C δY` under the same hypotheses. -/
theorem sq_svDminus_leftR_block : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ Y y : ℝ, 0 < δ → δ ≤ 1 → 4 ≤ Y →
    1 ≤ δ * Y → Y ≤ y → svDminus psiOneLeftR δ (Real.sqrt (δ / Y)) y ^ 2 ≤ C * (δ * Y) := by
  obtain ⟨C, hC0, hC⟩ := abs_svDminus_leftR_le
  refine ⟨C ^ 2, sq_nonneg C, fun δ Y y hδ0 hδ1 hY hδY hYy => ?_⟩
  obtain ⟨hε0, hε1⟩ := sqrt_div_mem hδ0 hδ1 hY
  exact sq_le_block_of_abs_le hδ0 hY hδY hYy
    (hC δ _ y hδ0.le hδ1 hε0 hε1 (by linarith))

end MPCClean

#print axioms MPCClean.leftPt_add_one
#print axioms MPCClean.ofReal_mul_perronH_leftPt
#print axioms MPCClean.integrable_svLeftI
#print axioms MPCClean.psiOneLeftR_eq
#print axioms MPCClean.cpow_mul_split
#print axioms MPCClean.svDplus_leftR_eq
#print axioms MPCClean.svDminus_leftR_eq
#print axioms MPCClean.norm_critPt_le
#print axioms MPCClean.norm_svEPlus_le_A
#print axioms MPCClean.norm_svEMinus_le_A
#print axioms MPCClean.norm_svEPlus_le_B
#print axioms MPCClean.norm_svEMinus_le_B
#print axioms MPCClean.norm_svLeftG_le
#print axioms MPCClean.svKer_bound
#print axioms MPCClean.svKer_integrableOn_Ioc
#print axioms MPCClean.svKer_integrableOn_Ioi
#print axioms MPCClean.svKer_integral
#print axioms MPCClean.integrable_comp_abs_of_integrableOn
#print axioms MPCClean.svKer_abs
#print axioms MPCClean.abs_leftR_four_le
#print axioms MPCClean.abs_svDplus_leftR_le
#print axioms MPCClean.abs_svDminus_leftR_le
#print axioms MPCClean.sqrt_div_mem
#print axioms MPCClean.sq_le_block_of_abs_le
#print axioms MPCClean.sq_svDplus_leftR_block
#print axioms MPCClean.sq_svDminus_leftR_block
