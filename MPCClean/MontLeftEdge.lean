import Mathlib
import MPCClean.MontPerron
import MPCClean.PsiOneHorizontal

/-!
# Angle 13 step 43 (run 53): E4(ii), the left edge for Montgomery's explicit-formula lemma

`MontPerron.lean` (run 52) proves the Perron identity for Montgomery's weight on `Re s = 5/4`.
The contour shift behind `ExplicitFormulaLemmaStatement` moves that line to the left. Run 52's
review showed the left line must go to `Re s → -∞`: the statement's error is uniform in `t`,
`x = 1` included, and a fixed left line leaves `O(x^{-σ} log(|t| + 2))`. This file bounds the
left edge on the lines `Re s = σ_k = -(2k + 1)`, uniformly in the height `T`, and shows that the
bound tends to `0` as `k → ∞` for every fixed `x ≥ 1` and real `t`. No hypothesis about ζ is used.

Notation: `K(s) = 2/((s + 1/2)(3/2 - s))` (`montK`), `h(s) = (-ζ'/ζ)(s + it) x^s K(s)` (`montH`),
`s_k(y) = σ_k + iy` (`montLeftPt`). On `Re s = 5/4`, `montH` is run 52's integrand
(`montH_line`, `mont_perron_montH`).

* **Digamma at large real part.** `ψ(u + n) = ψ(u) + ∑_{j<n} (u + j)⁻¹` for `Re u > 0`
  (`digamma_add_nat`, from Mathlib's `Complex.digamma_apply_add_one`), so
  `‖ψ(u + n)‖ ≤ ‖ψ(u)‖ + H_n` for `Re u ≥ 1` (`norm_digamma_add_nat_le`).
* **`ζ'/ζ` on `Re w = σ_k`.** `ζ(w) ≠ 0` there (odd negative real part;
  `riemannZeta_montLeftPt_ne_zero`). For `Im w = τ ≠ 0`, Mathlib's `logDeriv_riemannZeta_one_sub`
  at `1 - w = 2k + 2 - iτ` gives
  `ζ'/ζ(w) = -ζ'/ζ(1 - w) + log 2π - ψ(1 - w) + (π/2) tan(π(1 - w)/2)`
  (`logDeriv_zeta_montLeftPt_eq`). Here `‖tan(π(1 - w)/2)‖ ≤ 1`, since `π(1 - w)/2 = (k + 1)π - iπτ/2`
  and `‖tan(a + ib)‖ ≤ 1` when `sin a = 0` (`norm_tan_add_mul_I_le_one`); `‖ζ'/ζ(1 - w)‖ ≤ ∑ Λ(n) n^{-2}`;
  and `ψ(1 - w) = ψ((2 - iτ) + 2k)`. With run 48's strip bound `‖ψ(u)‖ ≤ C log(|Im u| + 2)` on
  `1 ≤ Re u ≤ 2`: `‖ζ'/ζ(σ_k + iτ)‖ ≤ montLeftConst + H_{2k} + C log(|τ| + 2)`, and by continuity
  this holds at `τ = 0` too (`norm_negLogDeriv_montLeftPt_le`). The form with `ψ(w)` and
  `tan(πw/2)` would not do: both have poles at the real point `w = -(2k + 1)`.
* **`K` on the line.** `‖K(σ_k + iy)‖ ≤ 2/(a² + y²)`, `a = 2k + 1/2` (`norm_montK_left_le`).
* **The edge.** With `log(|y + t| + 2) ≤ log(|t| + 2) + log(|y| + 2)` and
  `log(|y| + 2) ≤ log(a + 2) + log(|y/a| + 2)`, the integrand is at most
  `x^{σ_k} (2/a²) G(y/a)` with `G(u) = (E + C log(|u| + 2))/(1 + u²)` (`cauchyG`), and
  `∫_ℝ G(y/a) dy = a (Eπ + C L₀)`, `L₀ = ∫ log(|u| + 2)/(1 + u²) du` (`logCauchyInt`), by Mathlib's
  `Measure.integral_comp_div`. So `y ↦ h(σ_k + iy)` is integrable and
  `∫_ℝ ‖h(σ_k + iy)‖ dy ≤ x^{σ_k} (2/a) (Eπ + C L₀)` (`montLeftEdge_le`); for `k ≥ 1`,
  `≤ montLeftBound C x t k = x^{σ_k} (2/a)((c + 1 + C log(|t| + 2) + (1 + C) log(2k + 3))π + C L₀)`
  (`montLeftEdge_bound`).
* **The limit.** For `x ≥ 1`, `montLeftBound C x t k → 0` as `k → ∞` (`tendsto_montLeftBound`),
  since `x^{σ_k} ≤ 1` and `log(2k + 3)/(2k + 1/2) → 0`. Hence every truncation
  `‖∫_{-T}^{T} h(σ_k + iy) dy‖` is at most `montLeftBound C x t k`, uniformly in `T`
  (`montLeftEdge_tendsto`), and for `ε > 0` there is `K` with `‖∫_{-T}^{T} h(σ_k + iy) dy‖ ≤ ε`
  for all `k ≥ K` and all `T` (`montLeftEdge_small`).

Still missing for `ExplicitFormulaLemmaStatement`: the residues on `[σ_k, 5/4] × [-T, T]` (at
`1 - it`, at `ρ - it`, at the pole `-1/2` of `K`, at the trivial zeros `-2j - it`), the
horizontal edges at good heights, the limits, and `DigammaLogStatement` for the residue at `-1/2`.

Classical (Davenport, *Multiplicative Number Theory*, chs. 12 and 17; Montgomery 1973; DLMF 5.5.2
for the recurrence), only formalized here. Nothing here bears on `AvgPairHyp η`.
-/

open Finset MeasureTheory Filter Topology
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Digamma at large real part -/

/-- `ψ(u + n) = ψ(u) + ∑_{j<n} (u + j)⁻¹` for `Re u > 0`. -/
theorem digamma_add_nat {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    Complex.digamma (u + n) = Complex.digamma u + ∑ j ∈ range n, (u + (j : ℂ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hre : 0 < (u + (n : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have h1 := Complex.digamma_apply_add_one (u + (n : ℂ)) (ne_neg_natCast_of_re_pos hre)
    rw [Nat.cast_succ, ← add_assoc, h1, ih, sum_range_succ]
    ring

/-- `‖(u + j)⁻¹‖ ≤ (j + 1)⁻¹` for `Re u ≥ 1`. -/
theorem norm_inv_add_nat_le {u : ℂ} (hu : 1 ≤ u.re) (j : ℕ) :
    ‖(u + (j : ℂ))⁻¹‖ ≤ ((j : ℝ) + 1)⁻¹ := by
  have hre : (j : ℝ) + 1 ≤ (u + (j : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  have hnorm : (j : ℝ) + 1 ≤ ‖u + (j : ℂ)‖ :=
    hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_inv]
  exact inv_anti₀ hpos hnorm

/-- `H_n = ∑_{j<n} (j + 1)⁻¹` in `ℝ`. -/
theorem harmonic_eq_sum_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    first
      | (rw [harmonic_succ]; push_cast; done)
      | (rw [harmonic_succ]; push_cast; ring)
      | (simp [harmonic, sum_range_succ])

/-- `‖ψ(u + n)‖ ≤ ‖ψ(u)‖ + H_n` for `Re u ≥ 1`. -/
theorem norm_digamma_add_nat_le {u : ℂ} (hu : 1 ≤ u.re) (n : ℕ) :
    ‖Complex.digamma (u + n)‖ ≤ ‖Complex.digamma u‖ + (harmonic n : ℝ) := by
  have hu0 : 0 < u.re := by linarith
  rw [digamma_add_nat hu0 n, harmonic_eq_sum_real]
  have h1 : ‖∑ j ∈ range n, (u + (j : ℂ))⁻¹‖ ≤ ∑ j ∈ range n, ‖(u + (j : ℂ))⁻¹‖ :=
    norm_sum_le _ _
  have h2 : ∑ j ∈ range n, ‖(u + (j : ℂ))⁻¹‖ ≤ ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ :=
    sum_le_sum fun j _ => norm_inv_add_nat_le hu j
  exact (norm_add_le _ _).trans (add_le_add_left (h1.trans h2) _)

/-- Run 48's strip bound with a nonnegative constant. -/
theorem digammaStrip_nonneg : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 →
    ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC⟩ := digammaStripBound_holds
  refine ⟨max C 0, le_max_right _ _, fun s h1 h2 => ?_⟩
  have hl : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  exact (hC s h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)

/-! ## The line `Re s = -(2k + 1)` -/

/-- The point `σ_k + iy` of the left line, `σ_k = -(2k + 1)`. -/
noncomputable def montLeftPt (k : ℕ) (y : ℝ) : ℂ := ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I

theorem montLeftPt_re (k : ℕ) (y : ℝ) : (montLeftPt k y).re = -(2 * (k : ℝ) + 1) := by
  simp only [montLeftPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem montLeftPt_im (k : ℕ) (y : ℝ) : (montLeftPt k y).im = y := by
  simp only [montLeftPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

theorem montLeftPt_add (k : ℕ) (y t : ℝ) :
    montLeftPt k y + (t : ℂ) * I = montLeftPt k (y + t) := by
  simp only [montLeftPt]
  push_cast
  ring

theorem continuous_montLeftPt (k : ℕ) : Continuous (montLeftPt k) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem montLeftPt_ne_one (k : ℕ) (y : ℝ) : montLeftPt k y ≠ 1 := by
  intro h
  have h2 := congrArg Complex.re h
  rw [montLeftPt_re, Complex.one_re] at h2
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

/-- `ζ(σ_k + iτ) ≠ 0`: for `Re s ≤ 0` the zeros are `-2(n + 1)`, and `σ_k` is odd. -/
theorem riemannZeta_montLeftPt_ne_zero (k : ℕ) (τ : ℝ) : riemannZeta (montLeftPt k τ) ≠ 0 := by
  intro h
  have hre : (montLeftPt k τ).re ≤ 0 := by
    rw [montLeftPt_re]
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre).mp h
  have e : (-2 * ((n : ℂ) + 1)) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 := congrArg Complex.re hn
  rw [montLeftPt_re, e, Complex.ofReal_re] at h2
  have h3 : ((2 * k + 1 : ℕ) : ℝ) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h4 : 2 * k + 1 = 2 * n + 2 := by exact_mod_cast h3
  omega

theorem one_sub_montLeftPt_re (k : ℕ) (τ : ℝ) :
    (1 - montLeftPt k τ).re = 2 * (k : ℝ) + 2 := by
  rw [Complex.sub_re, Complex.one_re, montLeftPt_re]
  ring

theorem one_sub_montLeftPt_ne_intCast (k : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∀ n : ℤ, 1 - montLeftPt k τ ≠ n := by
  intro n h
  have h2 := congrArg Complex.im h
  rw [Complex.sub_im, Complex.one_im, montLeftPt_im, Complex.intCast_im] at h2
  exact hτ (by linarith)

theorem riemannZeta_one_sub_montLeftPt_ne_zero (k : ℕ) (τ : ℝ) :
    riemannZeta (1 - montLeftPt k τ) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  rw [one_sub_montLeftPt_re]
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

/-! ## The tangent and the functional equation -/

/-- `‖tan(a + ib)‖ ≤ 1` when `sin a = 0`: then `|sin(a + ib)|² = sinh² b` and
`|cos(a + ib)|² = 1 + sinh² b`. -/
theorem norm_tan_add_mul_I_le_one {a : ℝ} (ha : Real.sin a = 0) (b : ℝ) :
    ‖Complex.tan ((a : ℂ) + (b : ℂ) * I)‖ ≤ 1 := by
  have hcosh : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
  have hsc : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  have hcos2 : Real.cos a ^ 2 = 1 := by linear_combination hsc - Real.sin a * ha
  have hs2 : Real.sin a ^ 2 = 0 := by simp [ha]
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
  have hCpos : 0 < Real.cos a ^ 2 + Real.sinh b ^ 2 := by
    linarith [sq_nonneg (Real.sinh b)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hCpos), one_mul]
  apply Real.sqrt_le_sqrt
  linarith

/-- `‖tan(π(1 - s_k(τ))/2)‖ ≤ 1`: `π(1 - s_k(τ))/2 = (k + 1)π - iπτ/2`. -/
theorem norm_tan_one_sub_montLeftPt_le (k : ℕ) (τ : ℝ) :
    ‖Complex.tan (↑π * (1 - montLeftPt k τ) / 2)‖ ≤ 1 := by
  have hz : (↑π * (1 - montLeftPt k τ) / 2 : ℂ) =
      ((((k : ℝ) + 1) * π : ℝ) : ℂ) + ((-(π * τ / 2) : ℝ) : ℂ) * I := by
    simp only [montLeftPt]
    push_cast
    ring
  have hsin : Real.sin (((k : ℝ) + 1) * π) = 0 := by
    have h := Real.sin_nat_mul_pi (k + 1)
    push_cast at h
    exact h
  rw [hz]
  exact norm_tan_add_mul_I_le_one hsin _

/-- **The functional equation on the left line**, for `τ ≠ 0`: Mathlib's
`logDeriv_riemannZeta_one_sub` at `1 - w`, `w = s_k(τ)`. -/
theorem logDeriv_zeta_montLeftPt_eq (k : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    logDeriv riemannZeta (montLeftPt k τ) =
      -logDeriv riemannZeta (1 - montLeftPt k τ) + Complex.log (2 * ↑π) -
        Complex.digamma (1 - montLeftPt k τ) +
        (↑π / 2 : ℂ) * Complex.tan (↑π * (1 - montLeftPt k τ) / 2) := by
  have h := logDeriv_riemannZeta_one_sub (one_sub_montLeftPt_ne_intCast k hτ)
    (riemannZeta_one_sub_montLeftPt_ne_zero k τ)
  rw [sub_sub_cancel] at h
  linear_combination h

/-- The constant of the left-line bound, `∑ Λ(n) n^{-2} + ‖log 2π‖ + π/2`. -/
noncomputable def montLeftConst : ℝ := vmSum 2 + ‖Complex.log (2 * π)‖ + π / 2

theorem montLeftConst_nonneg : 0 ≤ montLeftConst := by
  have := vmSum_nonneg 2
  have := norm_nonneg (Complex.log (2 * π))
  have := Real.pi_pos
  unfold montLeftConst
  linarith

/-- **`ζ'/ζ` on the left line, off the real axis.** Under the strip bound with constant `C`, for
`τ ≠ 0`, `‖ζ'/ζ(s_k(τ))‖ ≤ montLeftConst + H_{2k} + C log(|τ| + 2)`. -/
theorem norm_logDeriv_zeta_montLeftPt_le_of_ne (C : ℝ)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    (k : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    ‖logDeriv riemannZeta (montLeftPt k τ)‖ ≤
      montLeftConst + (harmonic (2 * k) : ℝ) + C * Real.log (|τ| + 2) := by
  rw [logDeriv_zeta_montLeftPt_eq k hτ]
  have h1 : ‖logDeriv riemannZeta (1 - montLeftPt k τ)‖ ≤ vmSum 2 :=
    norm_logDeriv_zeta_le_of_le_re (by norm_num) (by
      rw [one_sub_montLeftPt_re]
      have := Nat.cast_nonneg (α := ℝ) k
      linarith)
  have hu : (1 - montLeftPt k τ) =
      (((2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I) + ((2 * k : ℕ) : ℂ) := by
    simp only [montLeftPt]
    push_cast
    ring
  have hure : (((2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I).re = 2 := by simp
  have huim : (((2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I).im = -τ := by simp
  have hψ : ‖Complex.digamma (1 - montLeftPt k τ)‖ ≤
      C * Real.log (|τ| + 2) + (harmonic (2 * k) : ℝ) := by
    rw [hu]
    have h2 := norm_digamma_add_nat_le (u := ((2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I)
      (by linarith [hure]) (2 * k)
    have h3 := hC (((2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I) (by linarith [hure]) hure.le
    rw [huim, abs_neg] at h3
    linarith
  have htan : ‖(↑π / 2 : ℂ) * Complex.tan (↑π * (1 - montLeftPt k τ) / 2)‖ ≤ π / 2 := by
    rw [norm_mul]
    have e : (↑π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_tan_one_sub_montLeftPt_le k τ
    have h4 : 0 < π / 2 := by positivity
    nlinarith
  have h4 := norm_four_le (logDeriv riemannZeta (1 - montLeftPt k τ)) (Complex.log (2 * ↑π))
    (Complex.digamma (1 - montLeftPt k τ))
    ((↑π / 2 : ℂ) * Complex.tan (↑π * (1 - montLeftPt k τ) / 2))
  unfold montLeftConst
  linarith

theorem norm_negLogDeriv_eq (s : ℂ) :
    ‖-deriv riemannZeta s / riemannZeta s‖ = ‖logDeriv riemannZeta s‖ := by
  rw [logDeriv_apply, neg_div, norm_neg]

theorem continuous_negLogDeriv_montLeftPt (k : ℕ) :
    Continuous fun τ : ℝ =>
      -deriv riemannZeta (montLeftPt k τ) / riemannZeta (montLeftPt k τ) := by
  refine continuous_iff_continuousAt.mpr fun τ => ?_
  have hd := differentiableAt_negLogDeriv_zeta (montLeftPt_ne_one k τ)
    (riemannZeta_montLeftPt_ne_zero k τ)
  exact hd.continuousAt.comp (continuous_montLeftPt k).continuousAt

/-- **`ζ'/ζ` on the left line**, every `τ`: the bound of
`norm_logDeriv_zeta_montLeftPt_le_of_ne` extends to `τ = 0` by continuity. -/
theorem norm_negLogDeriv_montLeftPt_le (C : ℝ)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    (k : ℕ) (τ : ℝ) :
    ‖-deriv riemannZeta (montLeftPt k τ) / riemannZeta (montLeftPt k τ)‖ ≤
      montLeftConst + (harmonic (2 * k) : ℝ) + C * Real.log (|τ| + 2) := by
  have hcf : Continuous fun τ : ℝ =>
      ‖-deriv riemannZeta (montLeftPt k τ) / riemannZeta (montLeftPt k τ)‖ :=
    (continuous_negLogDeriv_montLeftPt k).norm
  have hlogc : Continuous fun τ : ℝ => Real.log (|τ| + 2) :=
    (continuous_abs.add continuous_const).log fun τ => by positivity
  have hcg : Continuous fun τ : ℝ =>
      montLeftConst + (harmonic (2 * k) : ℝ) + C * Real.log (|τ| + 2) :=
    continuous_const.add (continuous_const.mul hlogc)
  have hcl := isClosed_le hcf hcg
  have hsub : ({0}ᶜ : Set ℝ) ⊆ {τ | ‖-deriv riemannZeta (montLeftPt k τ) /
      riemannZeta (montLeftPt k τ)‖ ≤ montLeftConst + (harmonic (2 * k) : ℝ) +
        C * Real.log (|τ| + 2)} := by
    intro τ hτ
    have hτ' : τ ≠ 0 := by simpa using hτ
    show _ ≤ _
    rw [norm_negLogDeriv_eq]
    exact norm_logDeriv_zeta_montLeftPt_le_of_ne C hC k hτ'
  have hall := hcl.closure_subset_iff.mpr hsub
  rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at hall
  exact hall (Set.mem_univ τ)

/-! ## `K` on the left line -/

theorem montK_left_denom_eq (k : ℕ) (y : ℝ) :
    (montLeftPt k y + 1 / 2) * (3 / 2 - montLeftPt k y) =
      (((-(2 * (k : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I) *
        (((2 * (k : ℝ) + 5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
  simp only [montLeftPt]
  push_cast
  ring

/-- `‖(s + 1/2)(3/2 - s)‖ ≥ (2k + 1/2)² + y²` at `s = s_k(y)`. -/
theorem montK_left_denom_lower (k : ℕ) (y : ℝ) :
    (2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2 ≤
      ‖(montLeftPt k y + 1 / 2) * (3 / 2 - montLeftPt k y)‖ := by
  rw [montK_left_denom_eq, norm_mul]
  have hA := norm_sq_ofReal_add_mul_I (-(2 * (k : ℝ) + 1 / 2)) y
  have hB := norm_sq_ofReal_add_mul_I (2 * (k : ℝ) + 5 / 2) (-y)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hprod : 0 ≤ ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) * (8 * (k : ℝ) + 6) :=
    mul_nonneg (by positivity) (by positivity)
  have hsq : ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) ^ 2 ≤
      (‖((-(2 * (k : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I‖ *
        ‖((2 * (k : ℝ) + 5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I‖) ^ 2 := by
    rw [mul_pow ‖((-(2 * (k : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I‖
      ‖((2 * (k : ℝ) + 5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I‖, hA, hB]
    nlinarith [hprod]
  nlinarith [hsq, mul_nonneg (norm_nonneg (((-(2 * (k : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I))
    (norm_nonneg (((2 * (k : ℝ) + 5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)), sq_nonneg y,
    sq_nonneg (2 * (k : ℝ) + 1 / 2)]

theorem montK_left_denom_ne_zero (k : ℕ) (y : ℝ) :
    (montLeftPt k y + 1 / 2) * (3 / 2 - montLeftPt k y) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (montK_left_denom_lower k y))

/-- `‖K(s_k(y))‖ ≤ 2/((2k + 1/2)² + y²)`. -/
theorem norm_montK_left_le (k : ℕ) (y : ℝ) :
    ‖montK (montLeftPt k y)‖ ≤ 2 / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2) := by
  have h := montK_left_denom_lower k y
  have hpos : 0 < (2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2 := by positivity
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [montK, norm_div, h2]
  exact div_le_div_of_nonneg_left (by norm_num) hpos h

theorem continuous_montK_left (k : ℕ) : Continuous fun y : ℝ => montK (montLeftPt k y) := by
  have hc := continuous_montLeftPt k
  have hd : Continuous fun y : ℝ => (montLeftPt k y + 1 / 2) * (3 / 2 - montLeftPt k y) :=
    (hc.add continuous_const).mul (continuous_const.sub hc)
  have h := hd.inv₀ (montK_left_denom_ne_zero k)
  have heq : (fun y : ℝ => montK (montLeftPt k y)) = fun y : ℝ =>
      2 * ((montLeftPt k y + 1 / 2) * (3 / 2 - montLeftPt k y))⁻¹ := by
    funext y
    rw [montK, div_eq_mul_inv]
  rw [heq]
  exact continuous_const.mul h

/-! ## Montgomery's Perron integrand -/

/-- Montgomery's Perron integrand `h(s) = (-ζ'/ζ)(s + it) x^s K(s)`. -/
noncomputable def montH (x t : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta (s + (t : ℂ) * I) / riemannZeta (s + (t : ℂ) * I)) *
    ((x : ℂ) ^ s * montK s)

/-- On `Re s = 5/4`, `montH` is the integrand of run 52's `mont_perron_zeta`. -/
theorem montH_line (x t y : ℝ) :
    montH x t (((5 / 4 : ℝ) : ℂ) + y * I) =
      (-deriv riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) /
          riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I)) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) := by
  have e : ((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I + (t : ℂ) * I =
      ((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [montH, e]

/-- **E2 in terms of `montH`.** `2π ∑ Λ(n) a(n/x) n^{-it} = ∫_ℝ h(5/4 + iy) dy` for `x > 0`. -/
theorem mont_perron_montH {x : ℝ} (hx : 0 < x) (t : ℝ) :
    2 * (π : ℂ) * ∑' n : ℕ, (((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) =
      ∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + y * I) := by
  rw [mont_perron_zeta hx t]
  exact integral_congr_ae (ae_of_all _ fun y => (montH_line x t y).symm)

theorem montH_left_eq (x t : ℝ) (k : ℕ) (y : ℝ) :
    montH x t (montLeftPt k y) =
      (-deriv riemannZeta (montLeftPt k (y + t)) / riemannZeta (montLeftPt k (y + t))) *
        ((x : ℂ) ^ (montLeftPt k y) * montK (montLeftPt k y)) := by
  rw [montH, montLeftPt_add]

theorem continuous_montH_left {x : ℝ} (hx : 0 < x) (t : ℝ) (k : ℕ) :
    Continuous fun y : ℝ => montH x t (montLeftPt k y) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have e : (fun y : ℝ => montH x t (montLeftPt k y)) = fun y : ℝ =>
      (-deriv riemannZeta (montLeftPt k (y + t)) / riemannZeta (montLeftPt k (y + t))) *
        ((x : ℂ) ^ (montLeftPt k y) * montK (montLeftPt k y)) := funext (montH_left_eq x t k)
  rw [e]
  have h1 : Continuous fun y : ℝ =>
      -deriv riemannZeta (montLeftPt k (y + t)) / riemannZeta (montLeftPt k (y + t)) :=
    (continuous_negLogDeriv_montLeftPt k).comp (continuous_id.add continuous_const)
  exact h1.mul (((continuous_montLeftPt k).const_cpow (Or.inl hxc)).mul (continuous_montK_left k))

/-- **The integrand on the left line.** Under the strip bound with constant `C`, for `x > 0`:
`‖h(s_k(y))‖ ≤ x^{σ_k} (montLeftConst + H_{2k} + C log(|y + t| + 2)) · 2/((2k + 1/2)² + y²)`. -/
theorem norm_montH_left_le (C : ℝ)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    {x : ℝ} (hx : 0 < x) (t : ℝ) (k : ℕ) (y : ℝ) :
    ‖montH x t (montLeftPt k y)‖ ≤
      x ^ (-(2 * (k : ℝ) + 1)) * ((montLeftConst + (harmonic (2 * k) : ℝ) +
        C * Real.log (|y + t| + 2)) * (2 / ((2 * (k : ℝ) + 1 / 2) ^ 2 + y ^ 2))) := by
  rw [montH, montLeftPt_add, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    montLeftPt_re]
  have h1 := norm_negLogDeriv_montLeftPt_le C hC k (y + t)
  have h2 := norm_montK_left_le k y
  have hx' : 0 ≤ x ^ (-(2 * (k : ℝ) + 1)) := Real.rpow_nonneg hx.le _
  have hB0 : 0 ≤ montLeftConst + (harmonic (2 * k) : ℝ) + C * Real.log (|y + t| + 2) :=
    (norm_nonneg _).trans h1
  exact le_trans (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hx')
    (mul_nonneg hx' (norm_nonneg _)) hB0) (le_of_eq (by ring))

/-! ## The majorant and its integral -/

/-- `log(|y + t| + 2) ≤ log(|t| + 2) + log(|y| + 2)`. -/
theorem ml_log_abs_add_le (y t : ℝ) :
    Real.log (|y + t| + 2) ≤ Real.log (|t| + 2) + Real.log (|y| + 2) := by
  have h := Real.log_mul (show (|t| + 2 : ℝ) ≠ 0 by positivity)
    (show (|y| + 2 : ℝ) ≠ 0 by positivity)
  rw [← h]
  refine Real.log_le_log (by positivity) ?_
  nlinarith [abs_add_le y t, abs_nonneg y, abs_nonneg t, mul_nonneg (abs_nonneg y) (abs_nonneg t)]

/-- `log(|y| + 2) ≤ log(a + 2) + log(|y/a| + 2)` for `a > 0`. -/
theorem ml_log_abs_scaled_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Real.log (|y| + 2) ≤ Real.log (a + 2) + Real.log (|y / a| + 2) := by
  have h := Real.log_mul (by linarith : (0 : ℝ) < a + 2).ne'
    (show (|y / a| + 2 : ℝ) ≠ 0 by positivity)
  rw [← h]
  refine Real.log_le_log (by positivity) ?_
  rw [abs_div, abs_of_pos ha]
  have ha0 : a ≠ 0 := ha.ne'
  have hya : a * (|y| / a) = |y| := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  nlinarith [hya, abs_nonneg y, div_nonneg (abs_nonneg y) ha.le, ha]

/-- `1 + (y/a)² = (a² + y²)/a²`, so `2/(a² + y²) = (2/a²)(1 + (y/a)²)⁻¹`. -/
theorem ml_two_div_sq_add_sq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    2 / (a ^ 2 + y ^ 2) = 2 / a ^ 2 * (1 + (y / a) ^ 2)⁻¹ := by
  have ha0 : a ≠ 0 := ha.ne'
  have hD : a ^ 2 + y ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg y)).ne'
  have h1 : 1 + (y / a) ^ 2 = (a ^ 2 + y ^ 2) / a ^ 2 := by
    rw [div_pow, add_div, div_self (pow_ne_zero 2 ha0)]
  first
    | (rw [h1, inv_div, div_mul_div_comm, mul_comm (2 : ℝ) (a ^ 2),
        mul_div_mul_left (2 : ℝ) (a ^ 2 + y ^ 2) (pow_ne_zero 2 ha0)]; done)
    | (field_simp; done)
    | (field_simp; ring)

theorem ml_two_div_sq_mul {a : ℝ} (ha : a ≠ 0) : 2 / a ^ 2 * a = 2 / a := by
  first
    | (rw [div_mul_eq_mul_div, sq, mul_div_mul_right _ _ ha]; done)
    | (field_simp; done)
    | (field_simp; ring)

theorem ml_scale_eq {p a q : ℝ} (ha : a ≠ 0) : p * (2 / a ^ 2) * (a * q) = p * (2 / a) * q := by
  rw [← ml_two_div_sq_mul ha]
  ring

/-- The pointwise majorant: for `C ≥ 0`, `a > 0`,
`(B + C log(|y + t| + 2)) · 2/(a² + y²) ≤
 (2/a²)(B + C log(|t| + 2) + C log(a + 2) + C log(|y/a| + 2))(1 + (y/a)²)⁻¹`. -/
theorem montLeft_majorant_le {C B a : ℝ} (hC0 : 0 ≤ C) (ha : 0 < a) (t y : ℝ) :
    (B + C * Real.log (|y + t| + 2)) * (2 / (a ^ 2 + y ^ 2)) ≤
      2 / a ^ 2 * ((B + C * Real.log (|t| + 2) + C * Real.log (a + 2) +
        C * Real.log (|y / a| + 2)) * (1 + (y / a) ^ 2)⁻¹) := by
  have h1 := ml_log_abs_add_le y t
  have h2 := ml_log_abs_scaled_le ha y
  have h3 : Real.log (|y + t| + 2) ≤
      Real.log (|t| + 2) + Real.log (a + 2) + Real.log (|y / a| + 2) := by linarith
  have hnum : B + C * Real.log (|y + t| + 2) ≤
      B + C * Real.log (|t| + 2) + C * Real.log (a + 2) + C * Real.log (|y / a| + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hC0]
  have hpos : 0 ≤ 2 / (a ^ 2 + y ^ 2) := by positivity
  calc (B + C * Real.log (|y + t| + 2)) * (2 / (a ^ 2 + y ^ 2))
      ≤ (B + C * Real.log (|t| + 2) + C * Real.log (a + 2) + C * Real.log (|y / a| + 2)) *
          (2 / (a ^ 2 + y ^ 2)) := mul_le_mul_of_nonneg_right hnum hpos
    _ = 2 / a ^ 2 * ((B + C * Real.log (|t| + 2) + C * Real.log (a + 2) +
          C * Real.log (|y / a| + 2)) * (1 + (y / a) ^ 2)⁻¹) := by
        rw [ml_two_div_sq_add_sq ha y]
        ring

/-- `G(u) = (E + C log(|u| + 2))(1 + u²)⁻¹`. -/
noncomputable def cauchyG (E C u : ℝ) : ℝ := (E + C * Real.log (|u| + 2)) * (1 + u ^ 2)⁻¹

/-- `L₀ = ∫_ℝ log(|u| + 2)(1 + u²)⁻¹ du` (numerically `4.1453`). -/
noncomputable def logCauchyInt : ℝ := ∫ u : ℝ, Real.log (|u| + 2) * (1 + u ^ 2)⁻¹

theorem continuous_logCauchy : Continuous fun u : ℝ => Real.log (|u| + 2) * (1 + u ^ 2)⁻¹ :=
  ((continuous_abs.add continuous_const).log fun u => by positivity).mul
    ((continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity)

theorem integrable_logCauchy : Integrable fun u : ℝ => Real.log (|u| + 2) * (1 + u ^ 2)⁻¹ := by
  refine Integrable.mono' (integrable_rpow_majorant.const_mul 32)
    continuous_logCauchy.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖Real.log (|u| + 2) * (1 + u ^ 2)⁻¹‖ ≤ 32 * (1 + |u|) ^ (-(3 / 2) : ℝ)
  have hl : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
  rw [Real.norm_of_nonneg (mul_nonneg hl (by positivity))]
  have hm := majorant_le (a := 0) (C := 1) le_rfl zero_le_one u
  have h1 : Real.log (|u| + 2) * (1 + u ^ 2)⁻¹ ≤ Real.log (|u| + 2) * (1 / 4 + u ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) hl
  have e : (0 + 1 * Real.log (|u| + 2)) / (1 / 4 + u ^ 2) =
      Real.log (|u| + 2) * (1 / 4 + u ^ 2)⁻¹ := by ring
  have h2 : 8 * (0 + 4 * 1) * (1 + |u|) ^ (-(3 / 2) : ℝ) = 32 * (1 + |u|) ^ (-(3 / 2) : ℝ) := by
    norm_num
  linarith

theorem logCauchyInt_nonneg : 0 ≤ logCauchyInt := by
  unfold logCauchyInt
  refine integral_nonneg fun u => ?_
  show 0 ≤ Real.log (|u| + 2) * (1 + u ^ 2)⁻¹
  exact mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg u])) (by positivity)

theorem cauchyG_eq (E C : ℝ) :
    cauchyG E C = fun u => E * (1 + u ^ 2)⁻¹ + C * (Real.log (|u| + 2) * (1 + u ^ 2)⁻¹) := by
  funext u
  simp only [cauchyG]
  ring

theorem integrable_cauchyG (E C : ℝ) : Integrable (cauchyG E C) := by
  rw [cauchyG_eq]
  exact (integrable_inv_one_add_sq.const_mul E).add (integrable_logCauchy.const_mul C)

theorem integral_cauchyG (E C : ℝ) : ∫ u : ℝ, cauchyG E C u = E * π + C * logCauchyInt := by
  rw [cauchyG_eq, integral_add (integrable_inv_one_add_sq.const_mul E)
    (integrable_logCauchy.const_mul C), integral_const_mul, integral_const_mul,
    integral_univ_inv_one_add_sq]
  rfl

/-- `∫_ℝ c G(y/a) dy = c a (Eπ + C L₀)` for `a > 0` (Mathlib's `Measure.integral_comp_div`). -/
theorem integral_cauchyG_scaled {c E C a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, c * cauchyG E C (y / a) = c * (a * (E * π + C * logCauchyInt)) := by
  rw [integral_const_mul, Measure.integral_comp_div (cauchyG E C) a, abs_of_pos ha, smul_eq_mul,
    integral_cauchyG]

/-! ## The left edge -/

/-- `E_k(t) = montLeftConst + H_{2k} + C log(|t| + 2) + C log(2k + 1/2 + 2)`. -/
noncomputable def montLeftE (C t : ℝ) (k : ℕ) : ℝ :=
  montLeftConst + (harmonic (2 * k) : ℝ) + C * Real.log (|t| + 2) +
    C * Real.log (2 * (k : ℝ) + 1 / 2 + 2)

/-- **The left edge, with the constant of the strip bound.** For `C ≥ 0` as in the strip bound,
`x > 0`, real `t` and every `k`: `y ↦ h(s_k(y))` is integrable on `ℝ` and
`∫_ℝ ‖h(s_k(y))‖ dy ≤ x^{σ_k} (2/(2k + 1/2)) (E_k(t) π + C L₀)`. -/
theorem montLeftEdge_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    {x : ℝ} (hx : 0 < x) (t : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => montH x t (montLeftPt k y)) ∧
      ∫ y, ‖montH x t (montLeftPt k y)‖ ≤
        x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2)) *
          (montLeftE C t k * π + C * logCauchyInt) := by
  have ha : (0 : ℝ) < 2 * (k : ℝ) + 1 / 2 := by positivity
  have hxσ : 0 ≤ x ^ (-(2 * (k : ℝ) + 1)) := Real.rpow_nonneg hx.le _
  have hpt : ∀ y : ℝ, ‖montH x t (montLeftPt k y)‖ ≤
      x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2) *
        cauchyG (montLeftE C t k) C (y / (2 * (k : ℝ) + 1 / 2)) := by
    intro y
    have h1 := norm_montH_left_le C hC hx t k y
    have h2 := montLeft_majorant_le (B := montLeftConst + (harmonic (2 * k) : ℝ)) hC0 ha t y
    have h3 := mul_le_mul_of_nonneg_left h2 hxσ
    exact h1.trans (h3.trans_eq (by rw [cauchyG, montLeftE]; ring))
  have hM : Integrable fun y : ℝ => x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2) *
      cauchyG (montLeftE C t k) C (y / (2 * (k : ℝ) + 1 / 2)) :=
    ((integrable_cauchyG _ C).comp_div ha.ne').const_mul _
  have hint : Integrable fun y : ℝ => montH x t (montLeftPt k y) :=
    hM.mono' (continuous_montH_left hx t k).aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  calc ∫ y, ‖montH x t (montLeftPt k y)‖
      ≤ ∫ y, x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2) *
          cauchyG (montLeftE C t k) C (y / (2 * (k : ℝ) + 1 / 2)) :=
        integral_mono hint.norm hM hpt
    _ = x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2) ^ 2) *
          ((2 * (k : ℝ) + 1 / 2) * (montLeftE C t k * π + C * logCauchyInt)) :=
        integral_cauchyG_scaled ha
    _ = x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2)) *
          (montLeftE C t k * π + C * logCauchyInt) := ml_scale_eq ha.ne'

/-- `E_k(t) ≤ montLeftConst + 1 + C log(|t| + 2) + (1 + C) log(2k + 3)` for `k ≥ 1`, from
`H_n ≤ 1 + log n` (Mathlib's `harmonic_le_one_add_log`). -/
theorem montLeftE_le {C : ℝ} (hC0 : 0 ≤ C) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    montLeftE C t k ≤
      montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3) := by
  unfold montLeftE
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH := harmonic_le_one_add_log (2 * k)
  push_cast at hH
  have hl1 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * (k : ℝ) + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log (2 * (k : ℝ) + 1 / 2 + 2) ≤ Real.log (2 * (k : ℝ) + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl3 := mul_le_mul_of_nonneg_left hl2 hC0
  nlinarith

/-- The explicit left-edge bound
`x^{σ_k} (2/(2k + 1/2)) ((montLeftConst + 1 + C log(|t| + 2) + (1 + C) log(2k + 3)) π + C L₀)`. -/
noncomputable def montLeftBound (C x t : ℝ) (k : ℕ) : ℝ :=
  x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2)) *
    ((montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3)) * π +
      C * logCauchyInt)

/-- **Step 43: the left edge.** There is `C ≥ 0` such that for `x > 0`, real `t` and `k ≥ 1`,
`y ↦ h(s_k(y))` is integrable on `ℝ` and `∫_ℝ ‖h(s_k(y))‖ dy ≤ montLeftBound C x t k`. -/
theorem montLeftEdge_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ t : ℝ, ∀ k : ℕ, 1 ≤ k →
    Integrable (fun y : ℝ => montH x t (montLeftPt k y)) ∧
      ∫ y, ‖montH x t (montLeftPt k y)‖ ≤ montLeftBound C x t k := by
  obtain ⟨C, hC0, hC⟩ := digammaStrip_nonneg
  refine ⟨C, hC0, fun x hx t k hk => ?_⟩
  obtain ⟨hint, hle⟩ := montLeftEdge_le C hC0 hC hx t k
  refine ⟨hint, hle.trans ?_⟩
  unfold montLeftBound
  have hP : 0 ≤ x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2)) :=
    mul_nonneg (Real.rpow_nonneg hx.le _) (by positivity)
  have hE := montLeftE_le hC0 t hk
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hE Real.pi_pos.le) _) hP

/-! ## The limit `k → ∞` -/

theorem ml_tendsto_bound_aux (A B : ℝ) :
    Tendsto (fun k : ℕ => 2 * (A * (2 * (k : ℝ) + 1 / 2)⁻¹ +
      B * (Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1 / 2)))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_mono (fun k => by have := Nat.cast_nonneg (α := ℝ) k; linarith)
      tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1 / 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlin
  have hlin3 : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 3) atTop atTop :=
    tendsto_atTop_mono (fun k => by have := Nat.cast_nonneg (α := ℝ) k; linarith)
      tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1 / 2)) atTop
      (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-5 / 2) 1 one_ne_zero).comp hlin3
    refine h.congr (fun k => ?_)
    simp only [Function.comp_apply, pow_one, one_mul]
    congr 1
    ring
  have h := ((hg.const_mul A).add (hf.const_mul B)).const_mul 2
  rw [show (2 : ℝ) * (A * 0 + B * 0) = 0 by ring] at h
  exact h

theorem montLeftQ_nonneg {C : ℝ} (hC0 : 0 ≤ C) (t : ℝ) (k : ℕ) :
    0 ≤ (montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3)) * π +
      C * logCauchyInt := by
  have hlt : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hk3 : 0 ≤ Real.log (2 * (k : ℝ) + 3) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have h1 := mul_nonneg hC0 hlt
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + C) hk3
  have hc := montLeftConst_nonneg
  refine add_nonneg (mul_nonneg ?_ Real.pi_pos.le) (mul_nonneg hC0 logCauchyInt_nonneg)
  linarith

/-- **The limit.** For `C ≥ 0`, `x ≥ 1` and real `t`, `montLeftBound C x t k → 0` as `k → ∞`. -/
theorem tendsto_montLeftBound {C : ℝ} (hC0 : 0 ≤ C) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Tendsto (fun k : ℕ => montLeftBound C x t k) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => ?_) (fun k => ?_)
    (ml_tendsto_bound_aux ((montLeftConst + 1 + C * Real.log (|t| + 2)) * π + C * logCauchyInt)
      ((1 + C) * π))
  · show 0 ≤ montLeftBound C x t k
    unfold montLeftBound
    have h1 : 0 ≤ x ^ (-(2 * (k : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ 2 / (2 * (k : ℝ) + 1 / 2) := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) (montLeftQ_nonneg hC0 t k)
  · show montLeftBound C x t k ≤ 2 * (((montLeftConst + 1 + C * Real.log (|t| + 2)) * π +
      C * logCauchyInt) * (2 * (k : ℝ) + 1 / 2)⁻¹ + (1 + C) * π *
        (Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1 / 2)))
    have hxσ : x ^ (-(2 * (k : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    have hnn : 0 ≤ 2 / (2 * (k : ℝ) + 1 / 2) *
        ((montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3)) * π +
          C * logCauchyInt) :=
      mul_nonneg (by positivity) (montLeftQ_nonneg hC0 t k)
    calc montLeftBound C x t k
        = x ^ (-(2 * (k : ℝ) + 1)) * (2 / (2 * (k : ℝ) + 1 / 2) *
          ((montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3)) * π +
            C * logCauchyInt)) := by
          unfold montLeftBound
          ring
      _ ≤ 1 * (2 / (2 * (k : ℝ) + 1 / 2) *
          ((montLeftConst + 1 + C * Real.log (|t| + 2) + (1 + C) * Real.log (2 * (k : ℝ) + 3)) * π +
            C * logCauchyInt)) := mul_le_mul_of_nonneg_right hxσ hnn
      _ = 2 * (((montLeftConst + 1 + C * Real.log (|t| + 2)) * π + C * logCauchyInt) *
          (2 * (k : ℝ) + 1 / 2)⁻¹ + (1 + C) * π *
            (Real.log (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1 / 2))) := by
          ring

/-- **The left edge vanishes in the limit, uniformly in `T`.** There is `C ≥ 0` such that for
`x ≥ 1` and real `t`: every truncation `‖∫_{-T}^{T} h(s_k(y)) dy‖` with `k ≥ 1` is at most
`montLeftBound C x t k`, and `montLeftBound C x t k → 0` as `k → ∞`. -/
theorem montLeftEdge_tendsto : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
    (∀ k : ℕ, 1 ≤ k → ∀ T : ℝ,
      ‖∫ y in -T..T, montH x t (montLeftPt k y)‖ ≤ montLeftBound C x t k) ∧
    Tendsto (fun k : ℕ => montLeftBound C x t k) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hb⟩ := montLeftEdge_bound
  refine ⟨C, hC0, fun x hx t => ⟨fun k hk T => ?_, tendsto_montLeftBound hC0 hx t⟩⟩
  obtain ⟨hint, hle⟩ := hb x (by linarith) t k hk
  exact (norm_intervalIntegral_le_integral_norm hint (-T) T).trans hle

/-- **ε-form.** For `x ≥ 1`, real `t` and `ε > 0` there is `K` with
`‖∫_{-T}^{T} h(s_k(y)) dy‖ ≤ ε` for every `k ≥ K` and every `T`. -/
theorem montLeftEdge_small {x : ℝ} (hx : 1 ≤ x) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ T : ℝ,
      ‖∫ y in -T..T, montH x t (montLeftPt k y)‖ ≤ ε := by
  obtain ⟨C, _, h⟩ := montLeftEdge_tendsto
  obtain ⟨hb, hlim⟩ := h x hx t
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max K 1, fun k hk T => ?_⟩
  exact (hb k (le_trans (le_max_right _ _) hk) T).trans (hK k (le_trans (le_max_left _ _) hk)).le

end MPCClean

#print axioms MPCClean.digamma_add_nat
#print axioms MPCClean.norm_inv_add_nat_le
#print axioms MPCClean.harmonic_eq_sum_real
#print axioms MPCClean.norm_digamma_add_nat_le
#print axioms MPCClean.digammaStrip_nonneg
#print axioms MPCClean.montLeftPt_re
#print axioms MPCClean.montLeftPt_im
#print axioms MPCClean.montLeftPt_add
#print axioms MPCClean.continuous_montLeftPt
#print axioms MPCClean.montLeftPt_ne_one
#print axioms MPCClean.riemannZeta_montLeftPt_ne_zero
#print axioms MPCClean.one_sub_montLeftPt_re
#print axioms MPCClean.one_sub_montLeftPt_ne_intCast
#print axioms MPCClean.riemannZeta_one_sub_montLeftPt_ne_zero
#print axioms MPCClean.norm_tan_add_mul_I_le_one
#print axioms MPCClean.norm_tan_one_sub_montLeftPt_le
#print axioms MPCClean.logDeriv_zeta_montLeftPt_eq
#print axioms MPCClean.montLeftConst_nonneg
#print axioms MPCClean.norm_logDeriv_zeta_montLeftPt_le_of_ne
#print axioms MPCClean.norm_negLogDeriv_eq
#print axioms MPCClean.continuous_negLogDeriv_montLeftPt
#print axioms MPCClean.norm_negLogDeriv_montLeftPt_le
#print axioms MPCClean.montK_left_denom_eq
#print axioms MPCClean.montK_left_denom_lower
#print axioms MPCClean.montK_left_denom_ne_zero
#print axioms MPCClean.norm_montK_left_le
#print axioms MPCClean.continuous_montK_left
#print axioms MPCClean.montH_line
#print axioms MPCClean.mont_perron_montH
#print axioms MPCClean.montH_left_eq
#print axioms MPCClean.continuous_montH_left
#print axioms MPCClean.norm_montH_left_le
#print axioms MPCClean.ml_log_abs_add_le
#print axioms MPCClean.ml_log_abs_scaled_le
#print axioms MPCClean.ml_two_div_sq_add_sq
#print axioms MPCClean.ml_two_div_sq_mul
#print axioms MPCClean.ml_scale_eq
#print axioms MPCClean.montLeft_majorant_le
#print axioms MPCClean.continuous_logCauchy
#print axioms MPCClean.integrable_logCauchy
#print axioms MPCClean.logCauchyInt_nonneg
#print axioms MPCClean.cauchyG_eq
#print axioms MPCClean.integrable_cauchyG
#print axioms MPCClean.integral_cauchyG
#print axioms MPCClean.integral_cauchyG_scaled
#print axioms MPCClean.montLeftEdge_le
#print axioms MPCClean.montLeftE_le
#print axioms MPCClean.montLeftEdge_bound
#print axioms MPCClean.ml_tendsto_bound_aux
#print axioms MPCClean.montLeftQ_nonneg
#print axioms MPCClean.tendsto_montLeftBound
#print axioms MPCClean.montLeftEdge_tendsto
#print axioms MPCClean.montLeftEdge_small

#check @MeasureTheory.Measure.integral_comp_div
#check @MeasureTheory.Integrable.comp_div
#check @riemannZeta_ne_zero_of_one_lt_re
#check @dense_compl_singleton
#check @harmonic_succ
#check @mul_div_mul_left
#check @mul_div_mul_right
#check @tendsto_inv_atTop_zero
#check @Real.sin_nat_mul_pi
#check @IsClosed.closure_subset_iff
#check @logDeriv_riemannZeta_one_sub
#check @Filter.Tendsto.congr
