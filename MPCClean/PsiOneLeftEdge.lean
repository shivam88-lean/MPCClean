import Mathlib
import MPCClean.PsiOneZeros

/-!
# Angle 13 step 37 (run 47): M5, the left edge `Re s = -1/2`

`PsiOneZeros.lean` (run 46) proves the explicit formula for `ψ₁` at height `T` under RH with the
three remaining edges of `[-1/2, 2] × [-T, T]` kept exactly in `perronEdges x (-1/2) T`. Its last
summand is the left edge `∫_{-T}^{T} h_x(-1/2 + iy) dy`, with
`h_x(s) = (-ζ'/ζ)(s) x^s/(s(s + 1))` (`perronH`). This file bounds it, uniformly in `T`.

Write `s_y = -1/2 + iy` (`leftPt`). With no hypothesis about ζ:

* **L1, no zeros on the line.** `ζ(s_y) ≠ 0` (`riemannZeta_leftPt_ne_zero`), from Mathlib's
  `riemannZeta_eq_zero_iff_of_re_nonpos`: for `Re s ≤ 0` the zeros of ζ are `-2, -4, …`.
* **L2, the tangent.** `‖tan(π s_y/2)‖ ≤ 1` (`norm_tan_leftPt_le`); in fact `|sin z| = |cos z|` for
  `Re z = -π/4` (`norm_sin_eq_norm_cos_of_sq_eq`), since
  `|sin(a + ib)|² = sin²a cosh²b + cos²a sinh²b`.
* **L3, the reflected term.** For `Re w = 3/2`, `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n) n^{-3/2}` (`leftSum`;
  `norm_logDeriv_zeta_le_of_re`), from `-ζ'/ζ = L(Λ, ·)` on `Re w > 1`.
* **The functional equation.** Mathlib's `logDeriv_riemannZeta_one_sub` gives
  `ζ'/ζ(s) = -ζ'/ζ(1 - s) + log 2π - ψ(s) + (π/2) tan(πs/2)` with `ψ = Complex.digamma`, so
  `‖ζ'/ζ(s_y)‖ ≤ leftSum + ‖log 2π‖ + ‖ψ(s_y)‖ + π/2` (`norm_logDeriv_zeta_leftPt_le`).
* **The integrand.** `‖h_x(s_y)‖ = ‖ζ'/ζ(s_y)‖ x^{-1/2}/(1/4 + y²)` for `x > 0`
  (`norm_perronH_leftPt`), and `y ↦ h_x(s_y)` is continuous (`continuous_perronH_leftPt`).

**L4, the digamma bound, is stated here** (and proved in `DigammaBound.lean`, run 48,
`digammaStripBound_holds`), on the strip `1 ≤ Re s ≤ 2`
(`DigammaStripBoundStatement`): there is `C` with `‖ψ(s)‖ ≤ C log(|Im s| + 2)` there. It is
classical: `ψ(s) = log s + O(1/|s|)` for `|arg s| ≤ π - δ` (Abramowitz–Stegun 6.3.18; the series
`ψ(s) = -γ + ∑_{n≥0} (1/(n + 1) - 1/(n + s))`, Whittaker–Watson §12.16, A&S 6.3.16, gives it
directly), and `ψ` is continuous on the closed strip, which avoids the poles `0, -1, -2, …`.
Numerically (mpmath, run 47) the ratio `‖ψ(s)‖/log(|Im s| + 2)` on the strip peaks at about `1.122`
(at `s = 1 + 5i`). Mathlib v4.36.0 has `Complex.digamma = logDeriv Complex.Gamma` with the
recurrence, the reflection and the duplication formula, but no series and no growth bound.
The bound on the line, `DigammaLeftBoundStatement` (`‖ψ(-1/2 + iy)‖ ≤ C log(|y| + 2)`), follows
from it by `ψ(s) = ψ(s + 2) - 1/s - 1/(s + 1)` (`digammaLeftBound_of_strip`); numerically its best
constant is about `2.672`, near `|y| = 0.47`. M4 (the horizontal edges) needs the strip form
too; `PsiOneHorizontal.lean` (run 49) uses it there (`digamma_bound_mid`).

* **L5, assembly from L4** (`leftEdge_of_digamma`): under `DigammaLeftBoundStatement` there is
  `K` such that for every `x > 0`, `y ↦ h_x(s_y)` is integrable on `ℝ`,
  `∫_ℝ ‖h_x(s_y)‖ dy ≤ K x^{-1/2}`, and `‖∫_{-T}^{T} h_x(s_y) dy‖ ≤ K x^{-1/2}` for every `T`.
  The majorant is `8 (leftConst + 4C) x^{-1/2} (1 + |y|)^{-3/2}` (`majorant_le`, with Mathlib's
  `integrable_one_add_norm`).

This is the left-edge input of M6 (run 46's plan): with the factor `x/2π` of the explicit formula
the left edge is at most `(K/2π) √x`, uniformly in `T`; `leftEdge_scaled_of_digamma` exports the
weaker `≤ K' x` for `x ≥ 1`, which is what M6 uses (`leftEdge_scaled_of_strip` from the strip
form). Everything here is classical (Davenport, *Multiplicative Number Theory*, ch. 17; Ingham
ch. IV), only formalized. Nothing here bears on
`AvgPairHyp η`.
-/

open MeasureTheory Filter
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The line `Re s = -1/2` -/

/-- The point `s_y = -1/2 + iy` of the left edge, written as `perronEdges x (-1/2) T` writes it. -/
noncomputable def leftPt (y : ℝ) : ℂ := ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I

theorem leftPt_re (y : ℝ) : (leftPt y).re = -1 / 2 := by
  simp only [leftPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem leftPt_im (y : ℝ) : (leftPt y).im = y := by
  simp only [leftPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

theorem continuous_leftPt : Continuous leftPt :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The left-edge summand of `perronEdges x (-1/2) T` is `∫_{-T}^{T} h_x(s_y) dy`. -/
theorem leftEdge_eq (x T : ℝ) :
    (∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (-T)..T, perronH x (leftPt y) := rfl

/-! ## L1: no zeros on the line -/

/-- **L1.** `ζ(-1/2 + iy) ≠ 0`: for `Re s ≤ 0` the only zeros are `-2(n + 1)`. -/
theorem riemannZeta_leftPt_ne_zero (y : ℝ) : riemannZeta (leftPt y) ≠ 0 := by
  intro h
  have hre : (leftPt y).re ≤ 0 := by
    rw [leftPt_re]
    norm_num
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre).mp h
  have e : (-2 * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 := congrArg Complex.re hn
  rw [leftPt_re, e, Complex.ofReal_re] at h2
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `s_y` is never an integer (its real part is `-1/2`). -/
theorem leftPt_ne_intCast (y : ℝ) : ∀ n : ℤ, leftPt y ≠ n := by
  intro n h
  have h2 := congrArg Complex.re h
  rw [leftPt_re, Complex.intCast_re] at h2
  have h3 : ((2 * n : ℤ) : ℝ) = -1 := by
    push_cast
    linarith
  have h4 : 2 * n = -1 := by exact_mod_cast h3
  omega

theorem leftPt_ne_one (y : ℝ) : leftPt y ≠ 1 := by
  intro h
  have h2 := congrArg Complex.re h
  rw [leftPt_re, Complex.one_re] at h2
  norm_num at h2

theorem leftPt_ne_zero (y : ℝ) : leftPt y ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  rw [leftPt_re, Complex.zero_re] at h2
  norm_num at h2

theorem leftPt_add_one_ne_zero (y : ℝ) : leftPt y + 1 ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, leftPt_re, Complex.one_re, Complex.zero_re] at h2
  norm_num at h2

/-! ## L2: the tangent -/

/-- `|sin(a + ib)| = |cos(a + ib)|` when `sin² a = cos² a`. -/
theorem norm_sin_eq_norm_cos_of_sq_eq {a b : ℝ} (h : Real.sin a ^ 2 = Real.cos a ^ 2) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ = ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ := by
  rw [Complex.sin_add_mul_I, Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have e1 : (Real.sin a : ℂ) * (Real.cosh b : ℂ) + (Real.cos a : ℂ) * (Real.sinh b : ℂ) * I =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : (Real.cos a : ℂ) * (Real.cosh b : ℂ) - (Real.sin a : ℂ) * (Real.sinh b : ℂ) * I =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) + ((-(Real.sin a * Real.sinh b) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e1, e2, Complex.norm_add_mul_I, Complex.norm_add_mul_I]
  congr 1
  linear_combination (Real.cosh b ^ 2 - Real.sinh b ^ 2) * h

/-- **L2.** `‖tan(π s_y/2)‖ ≤ 1`; in fact `= 1`, since `cos` has no zeros on this line. -/
theorem norm_tan_leftPt_le (y : ℝ) : ‖Complex.tan (↑π * leftPt y / 2)‖ ≤ 1 := by
  have hz : (↑π * leftPt y / 2 : ℂ) = ((-(π / 4) : ℝ) : ℂ) + ((π * y / 2 : ℝ) : ℂ) * I := by
    simp only [leftPt]
    push_cast
    ring
  have hsq : Real.sin (-(π / 4)) ^ 2 = Real.cos (-(π / 4)) ^ 2 := by
    rw [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four, neg_sq]
  rw [hz, Complex.tan_eq_sin_div_cos, norm_div, norm_sin_eq_norm_cos_of_sq_eq hsq]
  exact div_self_le_one _

/-! ## L3: the reflected term on `Re w = 3/2` -/

/-- `leftSum = ∑ Λ(n) n^{-3/2}` (numerically `1.50523…`, which is `-ζ'(3/2)/ζ(3/2)`; not used). -/
noncomputable def leftSum : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (3 / 2 : ℂ) n‖

theorem leftSum_nonneg : 0 ≤ leftSum := tsum_nonneg fun _ => norm_nonneg _

theorem summable_leftSum :
    Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) (3 / 2 : ℂ) n‖ :=
  summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))

/-- The norm of an `L`-series term depends only on `Re w`. -/
theorem norm_term_vonMangoldt_of_re {w : ℂ} (hw : w.re = 3 / 2) (n : ℕ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ =
      ‖LSeries.term (fun n => (Λ n : ℂ)) (3 / 2 : ℂ) n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    simp only [LSeries.term_def, hn.ne', ↓reduceIte, norm_div,
      Complex.norm_natCast_cpow_of_pos hn, hw, h32]

/-- **L3.** For `Re w = 3/2`, `‖ζ'/ζ(w)‖ ≤ leftSum`. -/
theorem norm_logDeriv_zeta_le_of_re {w : ℂ} (hw : w.re = 3 / 2) :
    ‖logDeriv riemannZeta w‖ ≤ leftSum := by
  have h1 : 1 < w.re := by
    rw [hw]
    norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  have hlog : logDeriv riemannZeta w = -LSeries (fun n => (Λ n : ℂ)) w := by
    rw [hL, logDeriv_apply]
    ring
  have hs : Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ := by
    simp_rw [norm_term_vonMangoldt_of_re hw]
    exact summable_leftSum
  rw [hlog, norm_neg]
  calc ‖LSeries (fun n => (Λ n : ℂ)) w‖
      = ‖∑' n : ℕ, LSeries.term (fun n => (Λ n : ℂ)) w n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ := norm_tsum_le_tsum_norm hs
    _ = leftSum := by
        simp_rw [norm_term_vonMangoldt_of_re hw]
        rfl

/-! ## The functional equation on the line -/

theorem norm_four_le (a b c d : ℂ) : ‖-a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (-a + b - c) d
  have h2 := norm_sub_le (-a + b) c
  have h3 := norm_add_le (-a) b
  rw [norm_neg] at h3
  linarith

/-- The constant part of the bound for `ζ'/ζ` on the line: `leftSum + ‖log 2π‖ + π/2`. -/
noncomputable def leftConst : ℝ := leftSum + ‖Complex.log (2 * π)‖ + π / 2

theorem leftConst_nonneg : 0 ≤ leftConst := by
  have := leftSum_nonneg
  have := norm_nonneg (Complex.log (2 * π))
  have := Real.pi_pos
  unfold leftConst
  linarith

/-- **The functional equation on the line.** `‖ζ'/ζ(s_y)‖ ≤ leftConst + ‖ψ(s_y)‖`. -/
theorem norm_logDeriv_zeta_leftPt_le (y : ℝ) :
    ‖logDeriv riemannZeta (leftPt y)‖ ≤ leftConst + ‖Complex.digamma (leftPt y)‖ := by
  rw [logDeriv_riemannZeta_one_sub (leftPt_ne_intCast y) (riemannZeta_leftPt_ne_zero y)]
  have hw : (1 - leftPt y).re = 3 / 2 := by
    rw [Complex.sub_re, Complex.one_re, leftPt_re]
    norm_num
  have h1 := norm_logDeriv_zeta_le_of_re hw
  have h2 : ‖(↑π / 2 : ℂ) * Complex.tan (↑π * leftPt y / 2)‖ ≤ π / 2 := by
    rw [norm_mul]
    have e : (↑π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_tan_leftPt_le y
    have h4 : 0 < π / 2 := by positivity
    nlinarith
  have h4 := norm_four_le (logDeriv riemannZeta (1 - leftPt y)) (Complex.log (2 * ↑π))
    (Complex.digamma (leftPt y)) ((↑π / 2 : ℂ) * Complex.tan (↑π * leftPt y / 2))
  unfold leftConst
  linarith

/-! ## The integrand on the line -/

theorem norm_cpow_leftPt {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖(x : ℂ) ^ leftPt y‖ = x ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, leftPt_re]

/-- `‖s_y (s_y + 1)‖ = 1/4 + y²`. -/
theorem norm_leftPt_mul (y : ℝ) : ‖leftPt y * (leftPt y + 1)‖ = 1 / 4 + y ^ 2 := by
  have e1 : leftPt y + 1 = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
    simp only [leftPt]
    push_cast
    ring
  rw [norm_mul, e1, leftPt, Complex.norm_add_mul_I, Complex.norm_add_mul_I]
  have h1 : (-1 / 2 : ℝ) ^ 2 + y ^ 2 = 1 / 4 + y ^ 2 := by norm_num
  have h2 : (1 / 2 : ℝ) ^ 2 + y ^ 2 = 1 / 4 + y ^ 2 := by norm_num
  rw [h1, h2, Real.mul_self_sqrt (by positivity)]

/-- `‖h_x(s_y)‖ = ‖ζ'/ζ(s_y)‖ x^{-1/2}/(1/4 + y²)` for `x > 0`. -/
theorem norm_perronH_leftPt {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖perronH x (leftPt y)‖ =
      ‖logDeriv riemannZeta (leftPt y)‖ * x ^ (-1 / 2 : ℝ) / (1 / 4 + y ^ 2) := by
  have e : -deriv riemannZeta (leftPt y) / riemannZeta (leftPt y) =
      -logDeriv riemannZeta (leftPt y) := by
    rw [logDeriv_apply, neg_div]
  rw [perronH, e, norm_mul, norm_neg, norm_div, norm_cpow_leftPt hx, norm_leftPt_mul]
  ring

/-- `‖h_x(s_y)‖ ≤ (leftConst + ‖ψ(s_y)‖) x^{-1/2}/(1/4 + y²)`. -/
theorem norm_perronH_leftPt_le {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖perronH x (leftPt y)‖ ≤
      (leftConst + ‖Complex.digamma (leftPt y)‖) * x ^ (-1 / 2 : ℝ) / (1 / 4 + y ^ 2) := by
  rw [norm_perronH_leftPt hx]
  have h := norm_logDeriv_zeta_leftPt_le y
  have hx' : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
  gcongr

/-- `y ↦ h_x(s_y)` is continuous for `x > 0`. -/
theorem continuous_perronH_leftPt {x : ℝ} (hx : 0 < x) :
    Continuous fun y : ℝ => perronH x (leftPt y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hd := differentiableAt_perronH hx (leftPt_ne_one y) (leftPt_ne_zero y)
    (leftPt_add_one_ne_zero y) (riemannZeta_leftPt_ne_zero y)
  exact hd.continuousAt.comp continuous_leftPt.continuousAt

/-! ## L4 (stated) and L5, the assembly -/

/-- **L4, stated here.** There is `C` with `‖ψ(-1/2 + iy)‖ ≤ C log(|y| + 2)` for all
real `y`, `ψ = Complex.digamma`. Classical (Whittaker–Watson §12.16; Abramowitz–Stegun 6.3.16 and
6.3.18); here it is derived from `DigammaStripBoundStatement` (`digammaLeftBound_of_strip`), and
`DigammaBound.lean` (run 48) proves it (`digammaLeftBound_holds`). -/
def DigammaLeftBoundStatement : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, ‖Complex.digamma (leftPt y)‖ ≤ C * Real.log (|y| + 2)

/-- **L4, stated here, proved in `DigammaBound.lean` (run 48, `digammaStripBound_holds`): the
digamma bound on the strip `1 ≤ Re s ≤ 2`.** There is `C`
with `‖ψ(s)‖ ≤ C log(|Im s| + 2)` for `1 ≤ Re s ≤ 2`, `ψ = Complex.digamma = logDeriv Γ`.
Classical: the series `ψ(s) = -γ + ∑_{n≥0} (1/(n + 1) - 1/(n + s))` (Whittaker–Watson §12.16;
Abramowitz–Stegun 6.3.16) or the expansion `ψ(s) = log s + O(1/|s|)` (A&S 6.3.18). -/
def DigammaStripBoundStatement : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2)

theorem leftPt_ne_neg_natCast (y : ℝ) : ∀ m : ℕ, leftPt y ≠ -(m : ℂ) := by
  intro m h
  have h2 := congrArg Complex.re h
  rw [leftPt_re, Complex.neg_re, Complex.natCast_re] at h2
  have h3 : ((2 * m : ℕ) : ℝ) = 1 := by
    push_cast
    linarith
  have h4 : 2 * m = 1 := by exact_mod_cast h3
  omega

theorem leftPt_add_one_ne_neg_natCast (y : ℝ) : ∀ m : ℕ, leftPt y + 1 ≠ -(m : ℂ) := by
  intro m h
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, leftPt_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h2
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- `‖s⁻¹‖ ≤ 2` when `|Re s| ≥ 1/2`. -/
theorem norm_inv_le_two {s : ℂ} (hs : 1 / 2 ≤ |s.re|) : ‖s⁻¹‖ ≤ 2 := by
  have h1 : 1 / 2 ≤ ‖s‖ := hs.trans (Complex.abs_re_le_norm s)
  have hpos : 0 < ‖s‖ := by linarith
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

/-- **The line from the strip.** `DigammaStripBoundStatement` gives `DigammaLeftBoundStatement`, by
`ψ(s) = ψ(s + 2) - 1/s - 1/(s + 1)` (Mathlib's `digamma_apply_add_one`, twice) at `s = -1/2 + iy`,
`Re(s + 2) = 3/2`, and `‖1/s‖, ‖1/(s + 1)‖ ≤ 2 ≤ (2/log 2) log(|y| + 2)`. -/
theorem digammaLeftBound_of_strip (h : DigammaStripBoundStatement) : DigammaLeftBoundStatement := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 4 / Real.log 2, fun y => ?_⟩
  have h1 := Complex.digamma_apply_add_one (leftPt y) (leftPt_ne_neg_natCast y)
  have h2 := Complex.digamma_apply_add_one (leftPt y + 1) (leftPt_add_one_ne_neg_natCast y)
  have e : Complex.digamma (leftPt y) =
      Complex.digamma (leftPt y + 1 + 1) - (leftPt y)⁻¹ - (leftPt y + 1)⁻¹ := by
    linear_combination -h1 - h2
  have hre : (leftPt y + 1 + 1).re = 3 / 2 := by
    rw [Complex.add_re, Complex.add_re, leftPt_re, Complex.one_re]
    norm_num
  have him : (leftPt y + 1 + 1).im = y := by
    rw [Complex.add_im, Complex.add_im, leftPt_im, Complex.one_im]
    ring
  have hw := hC (leftPt y + 1 + 1) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him] at hw
  have hi1 : ‖(leftPt y)⁻¹‖ ≤ 2 := norm_inv_le_two (by
    rw [leftPt_re, abs_of_neg (by norm_num)]
    norm_num)
  have hi2 : ‖(leftPt y + 1)⁻¹‖ ≤ 2 := norm_inv_le_two (by
    rw [Complex.add_re, leftPt_re, Complex.one_re, abs_of_pos (by norm_num)]
    norm_num)
  have hψs : ‖Complex.digamma (leftPt y)‖ ≤
      ‖Complex.digamma (leftPt y + 1 + 1)‖ + ‖(leftPt y)⁻¹‖ + ‖(leftPt y + 1)⁻¹‖ := by
    rw [e]
    have a1 := norm_sub_le (Complex.digamma (leftPt y + 1 + 1) - (leftPt y)⁻¹) (leftPt y + 1)⁻¹
    have a2 := norm_sub_le (Complex.digamma (leftPt y + 1 + 1)) (leftPt y)⁻¹
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (|y| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
  have h4 : 4 ≤ 4 / Real.log 2 * Real.log (|y| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hexp : (C + 4 / Real.log 2) * Real.log (|y| + 2) =
      C * Real.log (|y| + 2) + 4 / Real.log 2 * Real.log (|y| + 2) := by ring
  rw [hexp]
  linarith

/-- `log(|y| + 2) ≤ 4 (1 + |y|)^{1/2}`. -/
theorem log_abs_add_two_le (y : ℝ) : Real.log (|y| + 2) ≤ 4 * (1 + |y|) ^ (1 / 2 : ℝ) := by
  have h0 : 0 ≤ |y| + 2 := by positivity
  have h1 := Real.log_le_rpow_div h0 (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : (|y| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |y|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow h0 (by linarith [abs_nonneg y]) (by norm_num)
  have h3 : (2 * (1 + |y|)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h5 : 0 ≤ (1 + |y|) ^ (1 / 2 : ℝ) := by positivity
  have h6 : (|y| + 2) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (|y| + 2) ^ (1 / 2 : ℝ) := by ring
  rw [h6] at h1
  rw [h3] at h2
  have h7 := mul_le_mul_of_nonneg_right h4 h5
  linarith

/-- The majorant: for `a, C ≥ 0`,
`(a + C log(|y| + 2))/(1/4 + y²) ≤ 8 (a + 4C) (1 + |y|)^{-3/2}`. -/
theorem majorant_le {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (y : ℝ) :
    (a + C * Real.log (|y| + 2)) / (1 / 4 + y ^ 2) ≤
      8 * (a + 4 * C) * (1 + |y|) ^ (-(3 / 2) : ℝ) := by
  have hu0 : 0 < 1 + |y| := by positivity
  have hu1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hU1 : 1 ≤ (1 + |y|) ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hlog := log_abs_add_two_le y
  have hnum : a + C * Real.log (|y| + 2) ≤ (a + 4 * C) * (1 + |y|) ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hC
    have h2 := mul_le_mul_of_nonneg_left hU1 ha
    nlinarith
  have hden : (1 + |y|) ^ 2 ≤ 8 * (1 / 4 + y ^ 2) := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, sq_nonneg y]
  have hinv : 1 / (1 / 4 + y ^ 2) ≤ 8 / (1 + |y|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow : (1 + |y|) ^ (-(3 / 2) : ℝ) = (1 + |y|) ^ (1 / 2 : ℝ) / (1 + |y|) ^ 2 := by
    rw [show (-(3 / 2) : ℝ) = 1 / 2 - ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_sub_natCast hu0.ne']
  have hb : 0 ≤ (a + 4 * C) * (1 + |y|) ^ (1 / 2 : ℝ) :=
    mul_nonneg (by linarith) (by positivity)
  calc (a + C * Real.log (|y| + 2)) / (1 / 4 + y ^ 2)
      = (a + C * Real.log (|y| + 2)) * (1 / (1 / 4 + y ^ 2)) := by ring
    _ ≤ ((a + 4 * C) * (1 + |y|) ^ (1 / 2 : ℝ)) * (8 / (1 + |y|) ^ 2) :=
        mul_le_mul hnum hinv (by positivity) hb
    _ = 8 * (a + 4 * C) * ((1 + |y|) ^ (1 / 2 : ℝ) / (1 + |y|) ^ 2) := by ring
    _ = 8 * (a + 4 * C) * (1 + |y|) ^ (-(3 / 2) : ℝ) := by rw [hpow]

theorem integrable_rpow_majorant : Integrable fun y : ℝ => (1 + |y|) ^ (-(3 / 2) : ℝ) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)
  simpa [Real.norm_eq_abs] using h

/-- **L5 from L4, pointwise.** Under `DigammaLeftBoundStatement` there is `C ≥ 0` with
`‖h_x(s_y)‖ ≤ 8 (leftConst + 4C) x^{-1/2} (1 + |y|)^{-3/2}` for all `x > 0` and `y`. -/
theorem norm_perronH_leftPt_le_majorant (hψ : DigammaLeftBoundStatement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ y : ℝ, ‖perronH x (leftPt y)‖ ≤
      8 * (leftConst + 4 * C) * x ^ (-1 / 2 : ℝ) * (1 + |y|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := hψ
  refine ⟨max C 0, le_max_right _ _, fun x hx y => ?_⟩
  have hlog0 : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
  have hψy : ‖Complex.digamma (leftPt y)‖ ≤ max C 0 * Real.log (|y| + 2) :=
    (hC y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
  have hx' : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
  have hd : 0 < 1 / 4 + y ^ 2 := by positivity
  have hm := majorant_le leftConst_nonneg (le_max_right C 0) y
  calc ‖perronH x (leftPt y)‖
      ≤ (leftConst + ‖Complex.digamma (leftPt y)‖) * x ^ (-1 / 2 : ℝ) / (1 / 4 + y ^ 2) :=
        norm_perronH_leftPt_le hx y
    _ ≤ (leftConst + max C 0 * Real.log (|y| + 2)) * x ^ (-1 / 2 : ℝ) / (1 / 4 + y ^ 2) := by
        gcongr
    _ = x ^ (-1 / 2 : ℝ) * ((leftConst + max C 0 * Real.log (|y| + 2)) / (1 / 4 + y ^ 2)) := by
        ring
    _ ≤ x ^ (-1 / 2 : ℝ) * (8 * (leftConst + 4 * max C 0) * (1 + |y|) ^ (-(3 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm hx'
    _ = 8 * (leftConst + 4 * max C 0) * x ^ (-1 / 2 : ℝ) * (1 + |y|) ^ (-(3 / 2) : ℝ) := by
        ring

/-- `‖∫_a^b f‖ ≤ ∫_ℝ ‖f‖` for integrable `f`, whatever the order of `a` and `b`. -/
theorem norm_intervalIntegral_le_integral_norm {f : ℝ → ℂ} (hf : Integrable f) (a b : ℝ) :
    ‖∫ y in a..b, f y‖ ≤ ∫ y, ‖f y‖ := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf.norm (ae_of_all _ fun y => norm_nonneg _))
  · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hab]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf.norm (ae_of_all _ fun y => norm_nonneg _))

/-- **L5, assembly from L4.** Under `DigammaLeftBoundStatement` there is `K` such that for every
`x > 0`: `y ↦ h_x(-1/2 + iy)` is integrable on `ℝ`, `∫_ℝ ‖h_x(-1/2 + iy)‖ dy ≤ K x^{-1/2}`, and
`‖∫_{-T}^{T} h_x(-1/2 + iy) dy‖ ≤ K x^{-1/2}` for every real `T`. -/
theorem leftEdge_of_digamma (hψ : DigammaLeftBoundStatement) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ => perronH x (leftPt y)) ∧
      ∫ y : ℝ, ‖perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) ∧
      ∀ T : ℝ, ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_perronH_leftPt_le_majorant hψ
  set M : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(3 / 2) : ℝ) with hM
  refine ⟨8 * (leftConst + 4 * C) * M, fun x hx => ?_⟩
  have hg : Integrable fun y : ℝ =>
      8 * (leftConst + 4 * C) * x ^ (-1 / 2 : ℝ) * (1 + |y|) ^ (-(3 / 2) : ℝ) :=
    integrable_rpow_majorant.const_mul _
  have hf : Integrable fun y : ℝ => perronH x (leftPt y) :=
    hg.mono' (continuous_perronH_leftPt hx).aestronglyMeasurable (ae_of_all _ (hC x hx))
  have hint : ∫ y : ℝ, ‖perronH x (leftPt y)‖ ≤ 8 * (leftConst + 4 * C) * M * x ^ (-1 / 2 : ℝ) := by
    calc ∫ y : ℝ, ‖perronH x (leftPt y)‖
        ≤ ∫ y : ℝ, 8 * (leftConst + 4 * C) * x ^ (-1 / 2 : ℝ) * (1 + |y|) ^ (-(3 / 2) : ℝ) :=
          integral_mono hf.norm hg (hC x hx)
      _ = 8 * (leftConst + 4 * C) * M * x ^ (-1 / 2 : ℝ) := by
          rw [integral_const_mul, hM]
          ring
  exact ⟨hf, hint, fun T => (norm_intervalIntegral_le_integral_norm hf (-T) T).trans hint⟩

/-- The left edge with the factor `x/2π` of the explicit formula: under
`DigammaLeftBoundStatement` there is `K'` with `‖(x/2π) ∫_{-T}^{T} h_x(-1/2 + iy) dy‖ ≤ K' x` for
all `x ≥ 1` and all `T` (the proof passes through `(K/2π)√x`). This is the left-edge input of M6. -/
theorem leftEdge_scaled_of_digamma (hψ : DigammaLeftBoundStatement) :
    ∃ K' : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ T : ℝ,
      ‖(x : ℂ) / (2 * π) * ∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        K' * x := by
  obtain ⟨K, hK⟩ := leftEdge_of_digamma hψ
  refine ⟨max K 0 / (2 * π), fun x hx T => ?_⟩
  have hx0 : 0 < x := by linarith
  have hb := (hK x hx0).2.2 T
  rw [leftEdge_eq]
  have hxpow : x ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hxpow0 : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hb' : ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖ ≤ max K 0 := by
    calc ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) := hb
      _ ≤ max K 0 * x ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hxpow0
      _ ≤ max K 0 * 1 := mul_le_mul_of_nonneg_left hxpow (le_max_right _ _)
      _ = max K 0 := mul_one _
  have hnorm : ‖(x : ℂ) / (2 * π)‖ = x / (2 * π) := by
    have e : (x : ℂ) / (2 * π) = ((x / (2 * π) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hnorm]
  have hpi : 0 < 2 * π := by positivity
  calc x / (2 * π) * ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖
      ≤ x / (2 * π) * max K 0 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = max K 0 / (2 * π) * x := by ring

/-- **L5 from the strip form of L4.** -/
theorem leftEdge_of_strip (h : DigammaStripBoundStatement) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ => perronH x (leftPt y)) ∧
      ∫ y : ℝ, ‖perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) ∧
      ∀ T : ℝ, ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) :=
  leftEdge_of_digamma (digammaLeftBound_of_strip h)

/-- The left-edge input of M6 from the strip form of L4. -/
theorem leftEdge_scaled_of_strip (h : DigammaStripBoundStatement) :
    ∃ K' : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ T : ℝ,
      ‖(x : ℂ) / (2 * π) * ∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        K' * x :=
  leftEdge_scaled_of_digamma (digammaLeftBound_of_strip h)

end MPCClean

#print axioms MPCClean.riemannZeta_leftPt_ne_zero
#print axioms MPCClean.leftPt_ne_intCast
#print axioms MPCClean.norm_sin_eq_norm_cos_of_sq_eq
#print axioms MPCClean.norm_tan_leftPt_le
#print axioms MPCClean.norm_term_vonMangoldt_of_re
#print axioms MPCClean.norm_logDeriv_zeta_le_of_re
#print axioms MPCClean.norm_logDeriv_zeta_leftPt_le
#print axioms MPCClean.norm_leftPt_mul
#print axioms MPCClean.norm_perronH_leftPt
#print axioms MPCClean.norm_perronH_leftPt_le
#print axioms MPCClean.continuous_perronH_leftPt
#print axioms MPCClean.leftPt_ne_neg_natCast
#print axioms MPCClean.leftPt_add_one_ne_neg_natCast
#print axioms MPCClean.norm_inv_le_two
#print axioms MPCClean.digammaLeftBound_of_strip
#print axioms MPCClean.log_abs_add_two_le
#print axioms MPCClean.majorant_le
#print axioms MPCClean.integrable_rpow_majorant
#print axioms MPCClean.norm_perronH_leftPt_le_majorant
#print axioms MPCClean.norm_intervalIntegral_le_integral_norm
#print axioms MPCClean.leftEdge_of_digamma
#print axioms MPCClean.leftEdge_scaled_of_digamma
#print axioms MPCClean.leftEdge_of_strip
#print axioms MPCClean.leftEdge_scaled_of_strip
