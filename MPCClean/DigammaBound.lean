import Mathlib
import MPCClean.PsiOneLeftEdge

/-!
# Angle 13 step 38 (run 48): the digamma bound on the strip `1 ≤ Re s ≤ 2`

`PsiOneLeftEdge.lean` (run 47) bounds the left edge `Re s = -1/2` of the contour for `ψ₁` from one
stated classical input, `DigammaStripBoundStatement`: there is `C` with
`‖ψ(s)‖ ≤ C log(|Im s| + 2)` for `1 ≤ Re s ≤ 2`, `ψ = Complex.digamma = logDeriv Γ`. This file
proves it (`digammaStripBound_holds`), so the left edge holds with no stated input
(`leftEdge_holds`, `leftEdge_scaled_holds`). Mathlib v4.36.0 has the recurrence, the reflection and
the duplication formula for `ψ`; run 47's name probe found no series and no bound for it.

Write `t_n(s) = 1/(1 + n) - 1/(s + n)` (`digTerm`) and `S(s) = ψ(1) + ∑_{n ≥ 0} t_n(s)`
(`digSeries`). In this order:

* **D1, ψ is increasing on `(0, ∞)`.** For real `x > 0`, `ψ(x) = Γ'(x)/Γ(x)` is real
  (`digamma_ofReal`, by uniqueness of the derivative along the real line and
  `Complex.Gamma_ofReal`); it is the derivative of `log Γ`, which is convex
  (`Real.convexOn_log_Gamma`, proved by Hölder's inequality in Mathlib's Bohr–Mollerup file), so
  its derivative is monotone (`realDigamma_mono`, Mathlib's `ConvexOn.monotoneOn_deriv`).
* **D2, partial sums.** `∑_{n<K} t_n(s) = (ψ(1 + K) - ψ(1)) - (ψ(s + K) - ψ(s))` for `s` off the
  poles (`sum_digTerm`, from Mathlib's `digamma_apply_add_nat`).
* **D3, the series on the reals.** For `1/2 < x ≤ 1` and `K = N + 1`,
  `∑_{n<K} t_n(x) - (ψ(x) - ψ(1)) = ψ(1 + K) - ψ(x + K) ∈ [0, 1/K]` by D1 and
  `ψ(K + 1) = ψ(K) + 1/K` (`partial_err_le`), so `ψ(x) = S(x)` (`digamma_eq_digSeries_real`).
* **D4, the identity.** `‖t_n(s)‖ ≤ 2‖s - 1‖/(1 + n)²` on `Re s > 1/2` (`norm_digTerm_le`), so `S`
  is holomorphic on `{Re s > 1/2, |s| < R}` (`differentiableOn_tsum_digTerm`, Mathlib's
  `differentiableOn_tsum_of_summable_norm`), and so is `ψ` (`differentiableOn_digamma`). They agree
  on reals accumulating at `1`, so by the identity theorem `ψ = S` on `Re s > 1/2`
  (`digamma_eq_digSeries`).
* **D5, the bound.** For `1 ≤ Re s ≤ 2`, `T = |Im s|` and an integer `M` with
  `T + 1 ≤ M ≤ T + 2`: `‖s - 1‖ ≤ 1 + T` and `2‖s + n‖ ≥ (1 + n) + T`, so
  `‖t_n(s)‖ ≤ 6 (1/(1 + n) - 1/(M + 1 + n))` (`norm_digTerm_le_rTerm`). The right side sums to
  `6 H_M` (`tsum_rTerm`, from `ψ(M + 1) - ψ(1) = H_M`), and `H_M ≤ 1 + log M ≤ 1 + log(T + 2)`
  (Mathlib's `harmonic_le_one_add_log`). With `|ψ(1)| = γ < 1`:
  `‖ψ(s)‖ ≤ 7 + 6 log(T + 2) ≤ (7/log 2 + 6) log(T + 2)` (`digammaStripBound_holds`). The
  constants are loose: numerically (mpmath, run 48) the termwise ratio stays below `√2` and
  `‖ψ(s)‖/log(T + 2)` below `1.13` on the strip.

Everything here is classical (the series is DLMF 5.7.6 and Abramowitz–Stegun 6.3.16; the bound
follows from DLMF 5.11.2 or A&S 6.3.18; Artin, *The Gamma Function*, for log-convexity), only
formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## D1: the real digamma function is increasing -/

/-- `log Γ` on the reals. -/
noncomputable def logGammaR (x : ℝ) : ℝ := Real.log (Real.Gamma x)

/-- The real digamma function `Γ'(x)/Γ(x)`. -/
noncomputable def realDigamma (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

theorem ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m h
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

theorem ne_neg_natCast_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m h
  have h2 := congrArg Complex.re h
  rw [Complex.neg_re, Complex.natCast_re] at h2
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

theorem hasDerivAt_logGammaR {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGammaR (realDigamma x) x := by
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma (ne_neg_natCast_of_pos hx)
  exact hd.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem convexOn_logGammaR : ConvexOn ℝ (Set.Ioi 0) logGammaR :=
  Real.convexOn_log_Gamma

theorem realDigamma_eq_deriv {x : ℝ} (hx : 0 < x) : realDigamma x = deriv logGammaR x :=
  (hasDerivAt_logGammaR hx).deriv.symm

/-- **D1.** The real digamma function is increasing on `(0, ∞)`. -/
theorem realDigamma_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    realDigamma a ≤ realDigamma b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [realDigamma_eq_deriv ha, realDigamma_eq_deriv hb]
  exact convexOn_logGammaR.monotoneOn_deriv
    (fun y hy => (hasDerivAt_logGammaR hy).differentiableAt) ha hb hab

/-- At a real point `x > 0`, `Complex.digamma x` is the real digamma value. -/
theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((realDigamma x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) :=
    ne_neg_natCast_of_re_pos (by rw [Complex.ofReal_re]; exact hx)
  have hC : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hne).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    hC.comp_ofReal
  have hR : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (ne_neg_natCast_of_pos hx)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    hR.ofReal_comp
  have hfun : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ) := by
    funext y
    exact Complex.Gamma_ofReal y
  rw [hfun] at h1
  have heq : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, heq, Complex.Gamma_ofReal, realDigamma,
    Complex.ofReal_div]

/-- The recurrence on the reals, `ψ(y + 1) = ψ(y) + 1/y`. -/
theorem realDigamma_add_one {y : ℝ} (hy : 0 < y) :
    realDigamma (y + 1) = realDigamma y + y⁻¹ := by
  have h := Complex.digamma_apply_add_one (y : ℂ)
    (ne_neg_natCast_of_re_pos (by rw [Complex.ofReal_re]; exact hy))
  have e : (y : ℂ) + 1 = ((y + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, digamma_ofReal (x := y + 1) (by linarith), digamma_ofReal hy] at h
  exact_mod_cast h

/-! ## D2: the terms of the series and its partial sums -/

/-- The `n`-th term `1/(1 + n) - 1/(s + n)` of the digamma series. -/
noncomputable def digTerm (n : ℕ) (s : ℂ) : ℂ := (1 + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹

/-- The digamma series `ψ(1) + ∑_{n ≥ 0} (1/(1 + n) - 1/(s + n))`. -/
noncomputable def digSeries (s : ℂ) : ℂ := Complex.digamma 1 + ∑' n : ℕ, digTerm n s

theorem one_add_natCast_ne_zero (n : ℕ) : (1 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast (show (1 + n : ℕ) ≠ 0 by omega)

theorem norm_one_add_natCast (n : ℕ) : ‖(1 : ℂ) + (n : ℂ)‖ = 1 + (n : ℝ) := by
  have e : (1 : ℂ) + (n : ℂ) = ((1 + (n : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem digTerm_eq {n : ℕ} {s : ℂ} (hs : s + (n : ℂ) ≠ 0) :
    digTerm n s = (s - 1) / ((1 + (n : ℂ)) * (s + (n : ℂ))) := by
  unfold digTerm
  rw [inv_sub_inv (one_add_natCast_ne_zero n) hs]
  congr 1
  ring

/-- **D2.** `∑_{n<K} t_n(s) = (ψ(1 + K) - ψ(1)) - (ψ(s + K) - ψ(s))`. -/
theorem sum_digTerm {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (K : ℕ) :
    ∑ n ∈ Finset.range K, digTerm n s =
      (Complex.digamma (1 + (K : ℂ)) - Complex.digamma 1) -
        (Complex.digamma (s + (K : ℂ)) - Complex.digamma s) := by
  have h1 := Complex.digamma_apply_add_nat
    (ne_neg_natCast_of_re_pos (s := 1) (by rw [Complex.one_re]; norm_num)) K
  have h2 := Complex.digamma_apply_add_nat hs K
  simp only [digTerm, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

/-- `‖t_n(s)‖ ≤ 2‖s - 1‖/(1 + n)²` on `Re s > 1/2`. -/
theorem norm_digTerm_le {n : ℕ} {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖digTerm n s‖ ≤ 2 * ‖s - 1‖ * ((1 + (n : ℝ)) ^ 2)⁻¹ := by
  have hre : (s + (n : ℂ)).re = s.re + n := by simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : (1 + (n : ℝ)) / 2 ≤ ‖s + (n : ℂ)‖ := by
    have := (le_abs_self (s + (n : ℂ)).re).trans (Complex.abs_re_le_norm (s + (n : ℂ)))
    rw [hre] at this
    linarith
  have hsn : s + (n : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    linarith
  rw [digTerm_eq hsn, norm_div, norm_mul, norm_one_add_natCast]
  have ha : (0 : ℝ) < 1 + n := by positivity
  calc ‖s - 1‖ / ((1 + (n : ℝ)) * ‖s + (n : ℂ)‖)
      ≤ ‖s - 1‖ / ((1 + (n : ℝ)) * ((1 + (n : ℝ)) / 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hb ha.le)
    _ = 2 * ‖s - 1‖ * ((1 + (n : ℝ)) ^ 2)⁻¹ := by
        rw [show (1 + (n : ℝ)) * ((1 + (n : ℝ)) / 2) = (1 + (n : ℝ)) ^ 2 / 2 by ring,
          div_div_eq_mul_div, div_eq_mul_inv]
        ring

theorem summable_inv_one_add_sq : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine h.congr (fun n => ?_)
  rw [Nat.cast_add, Nat.cast_one, add_comm]

theorem summable_digTerm {s : ℂ} (hs : 1 / 2 < s.re) : Summable (fun n => digTerm n s) := by
  refine Summable.of_norm ?_
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_digTerm_le hs)
    (summable_inv_one_add_sq.mul_left (2 * ‖s - 1‖))

/-! ## D3: the series on the reals -/

/-- **D3, the error of a partial sum.** For `1/2 < x ≤ 1`,
`‖∑_{n ≤ N} t_n(x) - (ψ(x) - ψ(1))‖ ≤ 1/(N + 1)`. -/
theorem partial_err_le {x : ℝ} (hx : 1 / 2 < x) (hx1 : x ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range (N + 1), digTerm n (x : ℂ) -
        (Complex.digamma (x : ℂ) - Complex.digamma 1)‖ ≤ 1 / ((N : ℝ) + 1) := by
  have hx0 : 0 < x := by linarith
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsum := sum_digTerm (ne_neg_natCast_of_re_pos (s := (x : ℂ))
    (by rw [Complex.ofReal_re]; exact hx0)) (N + 1)
  have e1 : (1 : ℂ) + ((N + 1 : ℕ) : ℂ) = ((1 + ((N : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast <;> ring
  have e2 : (x : ℂ) + ((N + 1 : ℕ) : ℂ) = ((x + ((N : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast <;> ring
  have hval : ∑ n ∈ Finset.range (N + 1), digTerm n (x : ℂ) -
      (Complex.digamma (x : ℂ) - Complex.digamma 1) =
      ((realDigamma (1 + ((N : ℝ) + 1)) - realDigamma (x + ((N : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [hsum, e1, e2, digamma_ofReal (x := 1 + ((N : ℝ) + 1)) (by positivity),
      digamma_ofReal (x := x + ((N : ℝ) + 1)) (by positivity)]
    push_cast <;> ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs]
  have hm1 : realDigamma (x + ((N : ℝ) + 1)) ≤ realDigamma (1 + ((N : ℝ) + 1)) :=
    realDigamma_mono (by positivity) (by linarith)
  have hm2 : realDigamma ((N : ℝ) + 1) ≤ realDigamma (x + ((N : ℝ) + 1)) :=
    realDigamma_mono hN (by linarith)
  have hrec : realDigamma (1 + ((N : ℝ) + 1)) =
      realDigamma ((N : ℝ) + 1) + ((N : ℝ) + 1)⁻¹ := by
    rw [show (1 : ℝ) + ((N : ℝ) + 1) = ((N : ℝ) + 1) + 1 by ring]
    exact realDigamma_add_one hN
  rw [abs_of_nonneg (by linarith), one_div]
  linarith

/-- **D3.** For `1/2 < x ≤ 1`, `ψ(x) = ψ(1) + ∑_{n ≥ 0} t_n(x)`. -/
theorem digamma_eq_digSeries_real {x : ℝ} (hx : 1 / 2 < x) (hx1 : x ≤ 1) :
    Complex.digamma (x : ℂ) = digSeries (x : ℂ) := by
  have hre : 1 / 2 < (x : ℂ).re := by rw [Complex.ofReal_re]; exact hx
  have hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), digTerm n (x : ℂ)) atTop
      (𝓝 (∑' n, digTerm n (x : ℂ))) :=
    (summable_digTerm hre).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hB : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), digTerm n (x : ℂ)) atTop
      (𝓝 (Complex.digamma (x : ℂ) - Complex.digamma 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun N => norm_nonneg _) (partial_err_le hx hx1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h := tendsto_nhds_unique hA hB
  unfold digSeries
  rw [h]
  ring

/-! ## D4: the identity theorem -/

/-- The region `{Re s > 1/2} ∩ {|s| < R}`. -/
noncomputable abbrev regionR (R : ℝ) : Set ℂ := {s : ℂ | 1 / 2 < s.re} ∩ Metric.ball (0 : ℂ) R

theorem isOpen_regionR (R : ℝ) : IsOpen (regionR R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

theorem convex_regionR (R : ℝ) : Convex ℝ (regionR R) :=
  (convex_halfSpace_re_gt (1 / 2)).inter (convex_ball (0 : ℂ) R)

/-- `ψ` is holomorphic on `Re s > 0`. -/
theorem differentiableOn_digamma :
    DifferentiableOn ℂ Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΓ : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (ne_neg_natCast_of_re_pos hs)).differentiableWithinAt
  have hΓ' : DifferentiableOn ℂ (deriv Complex.Gamma) {s : ℂ | 0 < s.re} :=
    (hΓ.analyticOnNhd hU).deriv.differentiableOn
  have e : Complex.digamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := by
    funext s
    rw [Complex.digamma_def, logDeriv_apply]
  rw [e]
  exact hΓ'.div hΓ (fun s hs => Complex.Gamma_ne_zero_of_re_pos hs)

/-- The series is holomorphic on `{Re s > 1/2, |s| < R}`. -/
theorem differentiableOn_tsum_digTerm (R : ℝ) :
    DifferentiableOn ℂ (fun s => ∑' n : ℕ, digTerm n s) (regionR R) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_inv_one_add_sq.mul_left (2 * (R + 1))) (fun n => ?_) (isOpen_regionR R) ?_
  · have hne : ∀ s ∈ regionR R, s + (n : ℂ) ≠ 0 := by
      intro s hs h
      have h2 := congrArg Complex.re h
      have h3 : (1 / 2 : ℝ) < s.re := hs.1
      rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h2
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    show DifferentiableOn ℂ (fun s => (1 + (n : ℂ))⁻¹ - (s + (n : ℂ))⁻¹) (regionR R)
    exact (differentiableOn_const _).sub ((differentiableOn_id.add_const _).inv hne)
  · intro n s hs
    have h1 : (1 / 2 : ℝ) < s.re := hs.1
    have h2 : ‖s‖ < R := mem_ball_zero_iff.mp hs.2
    have h3 : ‖s - 1‖ ≤ R + 1 := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    calc ‖digTerm n s‖ ≤ 2 * ‖s - 1‖ * ((1 + (n : ℝ)) ^ 2)⁻¹ := norm_digTerm_le h1
      _ ≤ 2 * (R + 1) * ((1 + (n : ℝ)) ^ 2)⁻¹ := by gcongr

/-- **D4 on a bounded region.** `ψ = S` on `{Re s > 1/2, |s| < R}` for `R > 1`. -/
theorem digamma_eqOn_regionR {R : ℝ} (hR : 1 < R) :
    Set.EqOn Complex.digamma digSeries (regionR R) := by
  have hU := isOpen_regionR R
  have hψd : DifferentiableOn ℂ Complex.digamma (regionR R) :=
    differentiableOn_digamma.mono
      (fun s hs => show (0 : ℝ) < s.re from lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs.1)
  have hSd : DifferentiableOn ℂ digSeries (regionR R) :=
    (differentiableOn_const (Complex.digamma 1)).add (differentiableOn_tsum_digTerm R)
  have h1 : (1 : ℂ) ∈ regionR R := by
    refine ⟨?_, ?_⟩
    · show (1 / 2 : ℝ) < (1 : ℂ).re
      rw [Complex.one_re]
      norm_num
    · rw [mem_ball_zero_iff, norm_one]
      exact hR
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) - 1 / 4 * (1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)).const_sub (1 : ℝ)
    rw [mul_zero, sub_zero] at h
    exact h
  have hlimC : Tendsto (fun N : ℕ => (((1 : ℝ) - 1 / 4 * (1 / ((N : ℝ) + 1)) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun N => ?_)⟩
    · have h := (Complex.continuous_ofReal.tendsto 1).comp hlim
      rw [Complex.ofReal_one] at h
      exact h
    · show (((1 : ℝ) - 1 / 4 * (1 / ((N : ℝ) + 1)) : ℝ) : ℂ) ∈ ({1}ᶜ : Set ℂ)
      rw [Set.mem_compl_singleton_iff]
      intro h
      have h' : ((1 : ℝ) - 1 / 4 * (1 / ((N : ℝ) + 1)) : ℝ) = 1 :=
        Complex.ofReal_injective (by rw [h, Complex.ofReal_one])
      have : (0 : ℝ) < 1 / 4 * (1 / ((N : ℝ) + 1)) := by positivity
      linarith
  refine (hψd.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hSd.analyticOnNhd hU)
    (convex_regionR R).isPreconnected h1 ?_
  refine hlimC.frequently (Filter.Frequently.of_forall (fun N => ?_))
  have hle : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hx : (1 / 2 : ℝ) < 1 - 1 / 4 * (1 / ((N : ℝ) + 1)) := by linarith
  have hx1 : (1 : ℝ) - 1 / 4 * (1 / ((N : ℝ) + 1)) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 4 * (1 / ((N : ℝ) + 1)) := by positivity
    linarith
  exact digamma_eq_digSeries_real hx hx1

/-- **D4.** `ψ(s) = ψ(1) + ∑_{n ≥ 0} (1/(1 + n) - 1/(s + n))` on `Re s > 1/2`. -/
theorem digamma_eq_digSeries {s : ℂ} (hs : 1 / 2 < s.re) : Complex.digamma s = digSeries s := by
  have hR : (1 : ℝ) < ‖s‖ + 2 := by linarith [norm_nonneg s]
  exact digamma_eqOn_regionR hR ⟨hs, by rw [mem_ball_zero_iff]; linarith⟩

/-! ## D5: the bound on the strip -/

/-- The series at `M + 1`: `∑_{n ≥ 0} t_n(M + 1) = H_M`. -/
theorem tsum_digTerm_nat (M : ℕ) : ∑' n, digTerm n ((M : ℂ) + 1) = (harmonic M : ℂ) := by
  have hre : ((M : ℂ) + 1).re = (M : ℝ) + 1 := by simp
  have h := digamma_eq_digSeries (s := (M : ℂ) + 1)
    (by rw [hre]; linarith [Nat.cast_nonneg (α := ℝ) M])
  unfold digSeries at h
  rw [Complex.digamma_nat_add_one, Complex.digamma_one] at h
  linear_combination -h

/-- The real comparison term `1/(1 + n) - 1/(M + 1 + n)`. -/
noncomputable def rTerm (M n : ℕ) : ℝ := (1 + (n : ℝ))⁻¹ - ((M : ℝ) + 1 + n)⁻¹

theorem ofReal_rTerm (M n : ℕ) : ((rTerm M n : ℝ) : ℂ) = digTerm n ((M : ℂ) + 1) := by
  simp only [rTerm, digTerm]
  push_cast
  ring

theorem rTerm_eq (M n : ℕ) :
    rTerm M n = (M : ℝ) / ((1 + (n : ℝ)) * ((M : ℝ) + (1 + (n : ℝ)))) := by
  have h1 : (1 + (n : ℝ)) ≠ 0 := by positivity
  have h2 : ((M : ℝ) + 1 + n) ≠ 0 := by positivity
  unfold rTerm
  rw [inv_sub_inv h1 h2]
  congr 1 <;> ring

theorem summable_rTerm (M : ℕ) : Summable (rTerm M) := by
  have hre : 1 / 2 < ((M : ℂ) + 1).re := by
    have e : ((M : ℂ) + 1).re = (M : ℝ) + 1 := by simp
    rw [e]
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have h : Summable (fun n => ((rTerm M n : ℝ) : ℂ)) :=
    (summable_digTerm hre).congr (fun n => (ofReal_rTerm M n).symm)
  exact Complex.summable_ofReal.mp h

/-- `∑_{n ≥ 0} (1/(1 + n) - 1/(M + 1 + n)) = H_M`. -/
theorem tsum_rTerm (M : ℕ) : ∑' n, rTerm M n = (harmonic M : ℝ) := by
  have h := tsum_digTerm_nat M
  rw [tsum_congr (fun n => (ofReal_rTerm M n).symm), ← Complex.ofReal_tsum] at h
  exact_mod_cast h

/-- The real inequality behind the termwise bound. -/
theorem strip_ineq {a b c T M : ℝ} (ha : 1 ≤ a) (hT : 0 ≤ T) (hc : c ≤ 1 + T)
    (hb : a + T ≤ 2 * b) (hM1 : 1 + T ≤ M) (hM2 : M ≤ T + 2) :
    c / (a * b) ≤ 6 * (M / (a * (M + a))) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hMa : 0 < M + a := by linarith
  have key : c * (M + a) ≤ 6 * M * b := by
    calc c * (M + a) ≤ (1 + T) * (M + a) := mul_le_mul_of_nonneg_right hc hMa.le
      _ ≤ M * (M + a) := mul_le_mul_of_nonneg_right hM1 hMa.le
      _ ≤ M * (3 * (a + T)) := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ ≤ M * (6 * b) := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = 6 * M * b := by ring
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos ha0 hb0) (mul_pos ha0 hMa)]
  calc c * (a * (M + a)) = a * (c * (M + a)) := by ring
    _ ≤ a * (6 * M * b) := mul_le_mul_of_nonneg_left key ha0.le
    _ = 6 * M * (a * b) := by ring

/-- **D5, termwise.** For `1 ≤ Re s ≤ 2` and `|Im s| + 1 ≤ M ≤ |Im s| + 2`,
`‖t_n(s)‖ ≤ 6 (1/(1 + n) - 1/(M + 1 + n))`. -/
theorem norm_digTerm_le_rTerm {s : ℂ} (h1 : 1 ≤ s.re) (h2 : s.re ≤ 2) {M : ℕ}
    (hM1 : 1 + |s.im| ≤ (M : ℝ)) (hM2 : (M : ℝ) ≤ |s.im| + 2) (n : ℕ) :
    ‖digTerm n s‖ ≤ 6 * rTerm M n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : (s + (n : ℂ)).re = s.re + n := by simp
  have him : (s + (n : ℂ)).im = s.im := by simp
  have hsn : s + (n : ℂ) ≠ 0 := by
    intro h
    have h3 := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h3
    linarith
  have hc : ‖s - 1‖ ≤ 1 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im (s - 1)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.re - 1)] at this
    linarith
  have hb : (1 + (n : ℝ)) + |s.im| ≤ 2 * ‖s + (n : ℂ)‖ := by
    have e1 := Complex.abs_re_le_norm (s + (n : ℂ))
    have e2 := Complex.abs_im_le_norm (s + (n : ℂ))
    rw [hre, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.re + n)] at e1
    rw [him] at e2
    linarith
  rw [digTerm_eq hsn, norm_div, norm_mul, norm_one_add_natCast, rTerm_eq]
  exact strip_ineq (by linarith) (abs_nonneg _) hc hb hM1 hM2

/-- **D5, the sum.** For `1 ≤ Re s ≤ 2`, `‖∑_{n ≥ 0} t_n(s)‖ ≤ 6 (1 + log(|Im s| + 2))`. -/
theorem norm_tsum_digTerm_le {s : ℂ} (h1 : 1 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖∑' n, digTerm n s‖ ≤ 6 * (1 + Real.log (|s.im| + 2)) := by
  have hT0 : 0 ≤ |s.im| := abs_nonneg _
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 1 + |s.im| ≤ (M : ℝ) ∧ (M : ℝ) ≤ |s.im| + 2 :=
    ⟨⌈|s.im|⌉₊ + 1, by push_cast; linarith [Nat.le_ceil |s.im|],
      by push_cast; linarith [Nat.ceil_lt_add_one hT0]⟩
  have hle := norm_digTerm_le_rTerm h1 h2 hM1 hM2
  have hsR : Summable (fun n => 6 * rTerm M n) := (summable_rTerm M).mul_left 6
  have hsum : Summable (fun n => ‖digTerm n s‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsR
  have hM0 : (0 : ℝ) < M := by linarith
  calc ‖∑' n, digTerm n s‖ ≤ ∑' n, ‖digTerm n s‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, 6 * rTerm M n := hasSum_le hle hsum.hasSum hsR.hasSum
    _ = 6 * (harmonic M : ℝ) := by rw [tsum_mul_left, tsum_rTerm]
    _ ≤ 6 * (1 + Real.log (|s.im| + 2)) := by
        have h := harmonic_le_one_add_log M
        have hlog : Real.log M ≤ Real.log (|s.im| + 2) := Real.log_le_log hM0 hM2
        linarith

/-- **Step 38: `DigammaStripBoundStatement` holds**, with `C = 7/log 2 + 6`. -/
theorem digammaStripBound_holds : DigammaStripBoundStatement := by
  refine ⟨7 / Real.log 2 + 6, fun s h1 h2 => ?_⟩
  have hs : 1 / 2 < s.re := by linarith
  have hb := norm_tsum_digTerm_le h1 h2
  have hγ : ‖Complex.digamma 1‖ ≤ 1 := by
    rw [Complex.digamma_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hψ : ‖Complex.digamma s‖ ≤ 1 + 6 * (1 + Real.log (|s.im| + 2)) := by
    rw [digamma_eq_digSeries hs]
    unfold digSeries
    exact (norm_add_le _ _).trans (add_le_add hγ hb)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have h7 : 7 ≤ 7 / Real.log 2 * Real.log (|s.im| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  calc ‖Complex.digamma s‖ ≤ 1 + 6 * (1 + Real.log (|s.im| + 2)) := hψ
    _ ≤ 7 / Real.log 2 * Real.log (|s.im| + 2) + 6 * Real.log (|s.im| + 2) := by linarith
    _ = (7 / Real.log 2 + 6) * Real.log (|s.im| + 2) := by ring

/-! ## Consequences: the left edge with no stated input -/

/-- The digamma bound on the line `Re s = -1/2`, now a theorem. -/
theorem digammaLeftBound_holds : DigammaLeftBoundStatement :=
  digammaLeftBound_of_strip digammaStripBound_holds

/-- **M5 with no stated input.** For every `x > 0` the left-edge integrand is integrable, its
integral of norms is at most `K x^{-1/2}`, and so is every truncation. -/
theorem leftEdge_holds :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ => perronH x (leftPt y)) ∧
      ∫ y : ℝ, ‖perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) ∧
      ∀ T : ℝ, ‖∫ y : ℝ in (-T)..T, perronH x (leftPt y)‖ ≤ K * x ^ (-1 / 2 : ℝ) :=
  leftEdge_of_strip digammaStripBound_holds

/-- **The left-edge input of M6 with no stated input.** -/
theorem leftEdge_scaled_holds :
    ∃ K' : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ T : ℝ,
      ‖(x : ℂ) / (2 * π) * ∫ y : ℝ in (-T)..T, perronH x (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        K' * x :=
  leftEdge_scaled_of_strip digammaStripBound_holds

end MPCClean

#print axioms MPCClean.ne_neg_natCast_of_pos
#print axioms MPCClean.ne_neg_natCast_of_re_pos
#print axioms MPCClean.hasDerivAt_logGammaR
#print axioms MPCClean.convexOn_logGammaR
#print axioms MPCClean.realDigamma_eq_deriv
#print axioms MPCClean.realDigamma_mono
#print axioms MPCClean.digamma_ofReal
#print axioms MPCClean.realDigamma_add_one
#print axioms MPCClean.one_add_natCast_ne_zero
#print axioms MPCClean.norm_one_add_natCast
#print axioms MPCClean.digTerm_eq
#print axioms MPCClean.sum_digTerm
#print axioms MPCClean.norm_digTerm_le
#print axioms MPCClean.summable_inv_one_add_sq
#print axioms MPCClean.summable_digTerm
#print axioms MPCClean.partial_err_le
#print axioms MPCClean.digamma_eq_digSeries_real
#print axioms MPCClean.isOpen_regionR
#print axioms MPCClean.convex_regionR
#print axioms MPCClean.differentiableOn_digamma
#print axioms MPCClean.differentiableOn_tsum_digTerm
#print axioms MPCClean.digamma_eqOn_regionR
#print axioms MPCClean.digamma_eq_digSeries
#print axioms MPCClean.tsum_digTerm_nat
#print axioms MPCClean.ofReal_rTerm
#print axioms MPCClean.rTerm_eq
#print axioms MPCClean.summable_rTerm
#print axioms MPCClean.tsum_rTerm
#print axioms MPCClean.strip_ineq
#print axioms MPCClean.norm_digTerm_le_rTerm
#print axioms MPCClean.norm_tsum_digTerm_le
#print axioms MPCClean.digammaStripBound_holds
#print axioms MPCClean.digammaLeftBound_holds
#print axioms MPCClean.leftEdge_holds
#print axioms MPCClean.leftEdge_scaled_holds
