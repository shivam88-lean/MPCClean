import Mathlib
import MPCClean.TrivialZeros
import MPCClean.LandauLemma

/-!
# Angle 13 step 46 (run 56): E4(i), the horizontal edges, and the limit `T → ∞` for fixed `k`

`MontResidues.lean` (run 54) proves, under RH, the right-edge formula `montRight_eq` for
Montgomery's integrand `h(s) = (-ζ'/ζ)(s + it) x^s K(s)` on the rectangle
`[σ_k, 5/4] × [-T - t, T - t]`, `σ_k = -(2k + 1)`, with the two horizontal edges and the left edge
kept in `montEdges x t k T`. The left edge is bounded uniformly in `T` (run 53). This file bounds
the two horizontal edges at good heights and takes the limit `T → ∞` along good heights for fixed
`k`.

Notation: on the horizontal edges `s = u + i(±T - t)`, so `s + it = u ± iT`, with `σ_k ≤ u ≤ 5/4`.

* **Harmonic numbers are monotone** (`harmonic_le_of_le`) and nonnegative (`harmonic_real_nonneg`).
* **Digamma on `1 ≤ Re v ≤ N + 1`** (`norm_digamma_le_of_re_le`). With `m = ⌊Re v - 1⌋₊ ≤ N`,
  `v - m` lies in `1 ≤ Re ≤ 2`, so run 53's `‖ψ(u + m)‖ ≤ ‖ψ(u)‖ + H_m` and run 48's strip bound
  give `‖ψ(v)‖ ≤ C log(|Im v| + 2) + H_N`.
* **`ζ'/ζ` on the left part** (`norm_logDeriv_zeta_leftPart_le`, no hypothesis about ζ). For
  `σ_k ≤ Re w ≤ -1/2` and `|Im w| ≥ 1`, Mathlib's `logDeriv_riemannZeta_one_sub` at `1 - w` gives
  `ζ'/ζ(w) = -ζ'/ζ(1 - w) + log 2π - ψ(1 - w) + (π/2) tan(π(1 - w)/2)`, with
  `‖ζ'/ζ(1 - w)‖ ≤ ∑ Λ(n) n^{-3/2}` (`Re(1 - w) ≥ 3/2`), `‖tan‖ ≤ 2` (run 49) and
  `1 ≤ Re(1 - w) ≤ 2k + 2`, so
  `‖ζ'/ζ(w)‖ ≤ horizLeftConst + H_{2k+1} + C log(|Im w| + 2)`,
  `horizLeftConst = ∑ Λ(n) n^{-3/2} + ‖log 2π‖ + π`.
* **`ζ'/ζ` on the whole segment** (`norm_logDeriv_zeta_segment`, under RH). For `|T| ≥ 4`, `ε > 0`
  with `|T - γ| ≥ ε` for every ordinate `γ`, and `σ_k ≤ u ≤ 2`:
  `‖ζ'/ζ(u + iT)‖ ≤ horizLeftConst + H_{2k+1} + K (1 + 1/ε) log(|T| + 2)`, from run 49's
  `norm_logDeriv_zeta_horiz` on `[-1/2, 2]` with Landau's lemma now a theorem (run 51).
* **`K` off the real axis** (`norm_montK_le_of_im`): `‖K(s)‖ ≤ 2/D²` when `|Im s| ≥ D > 0`.
* **E4(i), the horizontal edges** (`montHorizEdges_le`, under RH). With
  `montHoriz x t k T = ∫_{σ_k}^{5/4} h(u + i(-T - t)) du - ∫_{σ_k}^{5/4} h(u + i(T - t)) du`, for
  `x ≥ 1`, `T ≥ 4`, `|t| < T` and an `ε`-good `T`:
  `‖montHoriz x t k T‖ ≤ 4(2k + 9/4)(horizLeftConst + H_{2k+1} + K(1 + 1/ε) log(T + 2))
  x^{5/4}/(T - |t|)²`.
* **Along good heights** (`montHorizEdges_tendsto`): for `x ≥ 1`, real `t` and `k`, there are
  heights `T_n ≥ n + |t| + 4` with `ζ(1/2 + iT_n) ≠ 0` and `montHoriz x t k T_n → 0`. The heights
  come from run 46's `exists_good_height` with `T₀ = n + |t| + 4`, `ε_n = c/log(n + |t| + 7)`; the
  bound is `O((1 + log² n)/n)`, and `log^m(n + a)/(n + 4) → 0` is Mathlib's
  `Real.tendsto_pow_log_div_mul_add_atTop`.
* **The limit `T → ∞` for fixed `k`** (`tendsto_montResSum_T`, under RH). Along those heights, for
  any zero data `Γ_n` at height `T_n`,
  `2π montResSum Γ_n x t k → ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`,
  from `montRight_eq` (`2π S = R_T - i·montHoriz - L_T`), Mathlib's
  `intervalIntegral_tendsto_integral` for the right edge (integrable by run 52) and the left edge
  (integrable by run 53), and the horizontal edges above. By `mont_perron_montH` the first integral
  is `2π ∑ Λ(n) a(n/x) n^{-it}`.

Still open before `ExplicitFormulaLemmaStatement`: the limit `k → ∞` (run 53's
`montLeftEdge_small` and run 55's `tendsto_montResSum` are the inputs), a `t`-uniform bound on the
trivial-zero sum, `DigammaLogStatement` for the term at `-1/2 + it`, and the assembly.

Classical (Davenport, *Multiplicative Number Theory*, chs. 15 and 17; Montgomery 1973;
Titchmarsh Thm 9.6(A); Montgomery–Vaughan §12.1), only formalized here. Nothing here bears on
`AvgPairHyp η`.
-/

open Filter Topology MeasureTheory
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Harmonic numbers -/

/-- `0 ≤ H_n` in `ℝ`. -/
theorem harmonic_real_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_real]
  exact Finset.sum_nonneg fun j _ => by positivity

/-- `H_m ≤ H_n` for `m ≤ n`. -/
theorem harmonic_le_of_le {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_real, harmonic_eq_sum_real]
  have hsub : Finset.range m ⊆ Finset.range n := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity

/-! ## Digamma on `1 ≤ Re v ≤ N + 1` -/

/-- **Digamma on `1 ≤ Re v ≤ N + 1`.** Under the strip bound with constant `C`,
`‖ψ(v)‖ ≤ C log(|Im v| + 2) + H_N`. -/
theorem norm_digamma_le_of_re_le (C : ℝ)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    {v : ℂ} {N : ℕ} (h1 : 1 ≤ v.re) (h2 : v.re ≤ (N : ℝ) + 1) :
    ‖Complex.digamma v‖ ≤ C * Real.log (|v.im| + 2) + (harmonic N : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊v.re - 1⌋₊ := ⟨_, rfl⟩
  have hm0 : 0 ≤ v.re - 1 := by linarith
  have hmle : (m : ℝ) ≤ v.re - 1 := by
    rw [hm]
    exact Nat.floor_le hm0
  have hmlt : v.re - 1 < (m : ℝ) + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have hmN : m ≤ N := by
    rw [hm]
    exact Nat.floor_le_of_le (by linarith)
  have hre : (v - (m : ℂ)).re = v.re - m := by
    rw [Complex.sub_re, Complex.natCast_re]
  have him : (v - (m : ℂ)).im = v.im := by
    rw [Complex.sub_im, Complex.natCast_im, sub_zero]
  have hr1 : 1 ≤ (v - (m : ℂ)).re := by
    rw [hre]
    linarith
  have hr2 : (v - (m : ℂ)).re ≤ 2 := by
    rw [hre]
    linarith
  have e : Complex.digamma v = Complex.digamma ((v - (m : ℂ)) + (m : ℂ)) := by
    rw [sub_add_cancel]
  have hd := norm_digamma_add_nat_le hr1 m
  have hs := hC (v - (m : ℂ)) hr1 hr2
  rw [him] at hs
  have hH := harmonic_le_of_le hmN
  rw [e]
  linarith

/-! ## `ζ'/ζ` on the horizontal segments -/

/-- The constant `∑ Λ(n) n^{-3/2} + ‖log 2π‖ + π` of the left-part bound. -/
noncomputable def horizLeftConst : ℝ := vmSum (3 / 2) + ‖Complex.log (2 * π)‖ + π

theorem horizLeftConst_nonneg : 0 ≤ horizLeftConst := by
  have := vmSum_nonneg (3 / 2)
  have := norm_nonneg (Complex.log (2 * π))
  have := Real.pi_pos
  unfold horizLeftConst
  linarith

/-- **`ζ'/ζ` left of `Re w = -1/2`, off the real axis**, with no hypothesis about ζ. Under the
strip bound with constant `C`, for `σ_k ≤ Re w ≤ -1/2` and `|Im w| ≥ 1`:
`‖ζ'/ζ(w)‖ ≤ horizLeftConst + H_{2k+1} + C log(|Im w| + 2)`. -/
theorem norm_logDeriv_zeta_leftPart_le (C : ℝ)
    (hC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2))
    (k : ℕ) {w : ℂ} (h1 : -(2 * (k : ℝ) + 1) ≤ w.re) (h2 : w.re ≤ -1 / 2) (hw : 1 ≤ |w.im|) :
    ‖logDeriv riemannZeta w‖ ≤
      horizLeftConst + (harmonic (2 * k + 1) : ℝ) + C * Real.log (|w.im| + 2) := by
  have hre : (1 - w).re = 1 - w.re := by rw [Complex.sub_re, Complex.one_re]
  have him : (1 - w).im = -w.im := by rw [Complex.sub_im, Complex.one_im, zero_sub]
  have hint : ∀ n : ℤ, 1 - w ≠ n := by
    intro n h
    have h3 := congrArg Complex.im h
    rw [him, Complex.intCast_im] at h3
    have h4 : w.im = 0 := by linarith
    rw [h4, abs_zero] at hw
    norm_num at hw
  have hz : riemannZeta (1 - w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; linarith)
  have hfe := logDeriv_riemannZeta_one_sub hint hz
  rw [sub_sub_cancel] at hfe
  have e : logDeriv riemannZeta w = -logDeriv riemannZeta (1 - w) + Complex.log (2 * ↑π) -
      Complex.digamma (1 - w) + (↑π / 2 : ℂ) * Complex.tan (↑π * (1 - w) / 2) := by
    linear_combination hfe
  rw [e]
  have hA : ‖logDeriv riemannZeta (1 - w)‖ ≤ vmSum (3 / 2) :=
    norm_logDeriv_zeta_le_of_le_re (by norm_num) (by rw [hre]; linarith)
  have hψ : ‖Complex.digamma (1 - w)‖ ≤
      C * Real.log (|w.im| + 2) + (harmonic (2 * k + 1) : ℝ) := by
    have h := norm_digamma_le_of_re_le C hC (v := 1 - w) (N := 2 * k + 1)
      (by rw [hre]; linarith) (by rw [hre]; push_cast; linarith)
    rwa [him, abs_neg] at h
  have hw1 : 1 ≤ |(1 - w).im| := by rwa [him, abs_neg]
  have htan : ‖(↑π / 2 : ℂ) * Complex.tan (↑π * (1 - w) / 2)‖ ≤ π := by
    rw [norm_mul]
    have e2 : (↑π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_tan_pi_mul_div_two_le hw1
    have h4 : 0 < π / 2 := by positivity
    nlinarith
  have h4 := norm_four_le (logDeriv riemannZeta (1 - w)) (Complex.log (2 * ↑π))
    (Complex.digamma (1 - w)) ((↑π / 2 : ℂ) * Complex.tan (↑π * (1 - w) / 2))
  unfold horizLeftConst
  linarith

/-- **`ζ'/ζ` on the horizontal segments**, under RH: there is `K ≥ 0` such that for `k ∈ ℕ`,
`|T| ≥ 4`, `ε > 0` with `|T - γ| ≥ ε` for every ordinate `γ`, and `σ_k ≤ u ≤ 2`,
`‖ζ'/ζ(u + iT)‖ ≤ horizLeftConst + H_{2k+1} + K (1 + 1/ε) log(|T| + 2)`. -/
theorem norm_logDeriv_zeta_segment (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (T ε u : ℝ), 4 ≤ |T| → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      -(2 * (k : ℝ) + 1) ≤ u → u ≤ 2 →
      ‖logDeriv riemannZeta ((u : ℂ) + (T : ℂ) * I)‖ ≤
        horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (|T| + 2) := by
  obtain ⟨Km, hKm0, hKm⟩ := norm_logDeriv_zeta_horiz landauLemma_holds hRH
  obtain ⟨C, hC0, hC⟩ := digammaStrip_nonneg
  refine ⟨Km + C, by linarith, fun k T ε u hT hε hgood h1 h2 => ?_⟩
  have hL0 : 0 ≤ Real.log (|T| + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
  have hε1 : 1 ≤ 1 + 1 / ε := by
    have := one_div_pos.mpr hε
    linarith
  have hH0 := harmonic_real_nonneg (2 * k + 1)
  have hc0 := horizLeftConst_nonneg
  have hP : 0 ≤ (1 + 1 / ε) * Real.log (|T| + 2) := mul_nonneg (by linarith) hL0
  have e : (Km + C) * (1 + 1 / ε) * Real.log (|T| + 2) =
      Km * (1 + 1 / ε) * Real.log (|T| + 2) + C * (1 + 1 / ε) * Real.log (|T| + 2) := by ring
  have hKP : 0 ≤ Km * (1 + 1 / ε) * Real.log (|T| + 2) := by
    rw [mul_assoc]
    exact mul_nonneg hKm0 hP
  have hCP : 0 ≤ C * (1 + 1 / ε) * Real.log (|T| + 2) := by
    rw [mul_assoc]
    exact mul_nonneg hC0 hP
  rw [e]
  by_cases hu : -1 / 2 ≤ u
  · have h := hKm T ε u hT hε hgood hu h2
    linarith
  · push_neg at hu
    have hre : ((u : ℂ) + (T : ℂ) * I).re = u := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : ((u : ℂ) + (T : ℂ) * I).im = T := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    have h := norm_logDeriv_zeta_leftPart_le C hC k (w := (u : ℂ) + (T : ℂ) * I)
      (by rw [hre]; exact h1) (by rw [hre]; linarith) (by rw [him]; linarith)
    rw [him] at h
    have hCle : C * Real.log (|T| + 2) ≤ C * (1 + 1 / ε) * Real.log (|T| + 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL0 hε1) hC0
    linarith

/-! ## `K` off the real axis -/

/-- `‖K(s)‖ ≤ 2/D²` when `|Im s| ≥ D > 0`. -/
theorem norm_montK_le_of_im {s : ℂ} {D : ℝ} (hD : 0 < D) (hs : D ≤ |s.im|) :
    ‖montK s‖ ≤ 2 / D ^ 2 := by
  have e1 : (s + 1 / 2).im = s.im := by
    rw [Complex.add_im]
    have : (1 / 2 : ℂ).im = 0 := by
      first
        | (norm_num; done)
        | (simp; done)
        | (rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_im])
    rw [this, add_zero]
  have e2 : (3 / 2 - s).im = -s.im := by
    rw [Complex.sub_im]
    have : (3 / 2 : ℂ).im = 0 := by
      first
        | (norm_num; done)
        | (simp; done)
        | (rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_im])
    rw [this, zero_sub]
  have h1 : D ≤ ‖s + 1 / 2‖ := by
    have h := Complex.abs_im_le_norm (s + 1 / 2)
    rw [e1] at h
    linarith
  have h2 : D ≤ ‖3 / 2 - s‖ := by
    have h := Complex.abs_im_le_norm (3 / 2 - s)
    rw [e2, abs_neg] at h
    linarith
  have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [montK, norm_div, h2', norm_mul, sq]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hD hD)
    (mul_le_mul h1 h2 hD.le (norm_nonneg _))

/-! ## The integrand on the horizontal segments -/

theorem horizPt_add (u T t : ℝ) :
    (u : ℂ) + ((T - t : ℝ) : ℂ) * I + (t : ℂ) * I = (u : ℂ) + (T : ℂ) * I := by
  push_cast
  ring

theorem horizPt_re (u T t : ℝ) : ((u : ℂ) + ((T - t : ℝ) : ℂ) * I).re = u := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem horizPt_im (u T t : ℝ) : ((u : ℂ) + ((T - t : ℝ) : ℂ) * I).im = T - t := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

/-- **The integrand on a horizontal segment**, under RH: there is `K ≥ 0` such that for `x ≥ 1`,
`|T| ≥ 4`, `|t| < |T|`, an `ε`-good `T` and `σ_k ≤ u ≤ 5/4`,
`‖h(u + i(T - t))‖ ≤ (horizLeftConst + H_{2k+1} + K(1 + 1/ε) log(|T| + 2)) x^{5/4} 2/(|T| - |t|)²`. -/
theorem norm_montH_horiz_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x t : ℝ) (k : ℕ) (T ε u : ℝ), 1 ≤ x → 4 ≤ |T| → |t| < |T| → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      -(2 * (k : ℝ) + 1) ≤ u → u ≤ 5 / 4 →
      ‖montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)‖ ≤
        (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (|T| + 2)) *
          (x ^ (5 / 4 : ℝ) * (2 / (|T| - |t|) ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := norm_logDeriv_zeta_segment hRH
  refine ⟨K, hK0, fun x t k T ε u hx hT htT hε hgood h1 h2 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hD : 0 < |T| - |t| := by linarith
  have hld := hK k T ε u hT hε hgood h1 (by linarith)
  rw [montH, horizPt_add, norm_mul, norm_negLogDeriv_eq, norm_mul]
  have hcpow : ‖(x : ℂ) ^ ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)‖ ≤ x ^ (5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, horizPt_re]
    exact Real.rpow_le_rpow_of_exponent_le hx h2
  have hKs : ‖montK ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)‖ ≤ 2 / (|T| - |t|) ^ 2 := by
    apply norm_montK_le_of_im hD
    rw [horizPt_im]
    have := abs_sub_abs_le_abs_sub T t
    linarith
  have hB0 : 0 ≤ horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
      K * (1 + 1 / ε) * Real.log (|T| + 2) := (norm_nonneg _).trans hld
  exact mul_le_mul hld (mul_le_mul hcpow hKs (norm_nonneg _) (Real.rpow_nonneg hx0.le _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB0

/-- **One horizontal edge**, under RH: with `K` as in `norm_montH_horiz_le`,
`‖∫_{σ_k}^{5/4} h(u + i(T - t)) du‖ ≤ (bound of `norm_montH_horiz_le`) · (2k + 9/4)`. -/
theorem norm_montHorizEdge_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x t : ℝ) (k : ℕ) (T ε : ℝ), 1 ≤ x → 4 ≤ |T| → |t| < |T| → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      ‖∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)‖ ≤
        (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (|T| + 2)) *
          (x ^ (5 / 4 : ℝ) * (2 / (|T| - |t|) ^ 2)) * (2 * (k : ℝ) + 9 / 4) := by
  obtain ⟨K, hK0, hK⟩ := norm_montH_horiz_le hRH
  refine ⟨K, hK0, fun x t k T ε hx hT htT hε hgood => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : ∀ u ∈ Set.uIoc (-(2 * (k : ℝ) + 1)) (5 / 4),
      ‖montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)‖ ≤
        (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (|T| + 2)) *
          (x ^ (5 / 4 : ℝ) * (2 / (|T| - |t|) ^ 2)) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    exact hK x t k T ε u hx hT htT hε hgood hu.1.le hu.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |(5 / 4 : ℝ) - -(2 * (k : ℝ) + 1)| = 2 * (k : ℝ) + 9 / 4 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rwa [hlen] at h

/-! ## E4(i): the two horizontal edges -/

/-- The two horizontal edges of `[σ_k, 5/4] × [-T - t, T - t]` for `h`, as they enter
`montEdges`: `∫_{σ_k}^{5/4} h(u + i(-T - t)) du - ∫_{σ_k}^{5/4} h(u + i(T - t)) du`. -/
noncomputable def montHoriz (x t : ℝ) (k : ℕ) (T : ℝ) : ℂ :=
  (∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((-T - t : ℝ) : ℂ) * I)) -
    ∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)

/-- `montEdges` is the horizontal part minus `i` times the left edge. -/
theorem montEdges_eq (x t : ℝ) (k : ℕ) (T : ℝ) :
    montEdges x t k T =
      montHoriz x t k T - I * ∫ y : ℝ in (-T - t)..(T - t), montH x t (montLeftPt k y) :=
  rfl

/-- **E4(i), the horizontal edges at an `ε`-good height**, under RH: there is `K ≥ 0` such that for
`x ≥ 1`, `k ∈ ℕ`, `T ≥ 4`, `|t| < T` and `ε > 0` with `|T - γ| ≥ ε` for every ordinate `γ`,
`‖montHoriz x t k T‖ ≤
4(2k + 9/4)(horizLeftConst + H_{2k+1} + K(1 + 1/ε) log(T + 2)) x^{5/4}/(T - |t|)²`. -/
theorem montHorizEdges_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x t : ℝ) (k : ℕ) (T ε : ℝ), 1 ≤ x → 4 ≤ T → |t| < T → 0 < ε →
      (∀ γ : ℝ, riemannZeta (critPt γ) = 0 → ε ≤ |T - γ|) →
      ‖montHoriz x t k T‖ ≤
        4 * (2 * (k : ℝ) + 9 / 4) *
          (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (T + 2)) *
          x ^ (5 / 4 : ℝ) / (T - |t|) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := norm_montHorizEdge_le hRH
  refine ⟨K, hK0, fun x t k T ε hx hT htT hε hgood => ?_⟩
  have hTabs : |T| = T := abs_of_pos (by linarith)
  have hTnabs : |-T| = T := by rw [abs_neg, hTabs]
  have hbot := hK x t k (-T) ε hx (by rw [hTnabs]; exact hT) (by rw [hTnabs]; exact htT) hε
    (good_neg hgood)
  have htop := hK x t k T ε hx (by rw [hTabs]; exact hT) (by rw [hTabs]; exact htT) hε hgood
  rw [hTnabs] at hbot
  rw [hTabs] at htop
  have h3 := norm_sub_le (∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4),
      montH x t ((u : ℂ) + ((-T - t : ℝ) : ℂ) * I))
    (∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I))
  have e : 4 * (2 * (k : ℝ) + 9 / 4) *
      (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (T + 2)) *
      x ^ (5 / 4 : ℝ) / (T - |t|) ^ 2 =
      (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (T + 2)) *
        (x ^ (5 / 4 : ℝ) * (2 / (T - |t|) ^ 2)) * (2 * (k : ℝ) + 9 / 4) +
      (horizLeftConst + (harmonic (2 * k + 1) : ℝ) + K * (1 + 1 / ε) * Real.log (T + 2)) *
        (x ^ (5 / 4 : ℝ) * (2 / (T - |t|) ^ 2)) * (2 * (k : ℝ) + 9 / 4) := by
    ring
  rw [montHoriz, e]
  linarith

/-! ## Along good heights -/

/-- `log^m(n + a)/(n + 4) → 0` as `n → ∞`. -/
theorem tendsto_log_pow_div_nat (a : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + a) ^ m / ((n : ℝ) + 4)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (4 - a) m one_ne_zero).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-- **E4(i) along good heights**, under RH: for `x ≥ 1`, real `t` and `k ∈ ℕ` there are heights
`T_n ≥ n + |t| + 4` with `ζ(1/2 + iT_n) ≠ 0` such that `montHoriz x t k T_n → 0`. -/
theorem montHorizEdges_tendsto (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) (k : ℕ) :
    ∃ T : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) + |t| + 4 ≤ T n) ∧
      (∀ n : ℕ, riemannZeta (critPt (T n)) ≠ 0) ∧
      Tendsto (fun n : ℕ => montHoriz x t k (T n)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := montHorizEdges_le hRH
  obtain ⟨c, hc, hgood⟩ := exists_good_height
  have hex : ∀ n : ℕ, ∃ T ∈ Set.Icc ((n : ℝ) + |t| + 4) ((n : ℝ) + |t| + 4 + 1),
      ∀ γ : ℝ, riemannZeta (critPt γ) = 0 → c / Real.log ((n : ℝ) + |t| + 4 + 3) ≤ |T - γ| :=
    fun n => hgood _ (by
      have := abs_nonneg t
      have := Nat.cast_nonneg (α := ℝ) n
      linarith)
  choose T hT hfar using hex
  refine ⟨T, fun n => (hT n).1, fun n => good_height_ne_zero hc (by
      have := abs_nonneg t
      have := Nat.cast_nonneg (α := ℝ) n
      linarith) (hfar n), ?_⟩
  have hx0 : 0 ≤ x ^ (5 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP0 : 0 ≤ 4 * (2 * (k : ℝ) + 9 / 4) := by linarith
  have hA0 : 0 ≤ horizLeftConst + (harmonic (2 * k + 1) : ℝ) := by
    have := horizLeftConst_nonneg
    have := harmonic_real_nonneg (2 * k + 1)
    linarith
  have hbound : ∀ n : ℕ, ‖montHoriz x t k (T n)‖ ≤
      4 * (2 * (k : ℝ) + 9 / 4) * x ^ (5 / 4 : ℝ) *
        (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
          K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log ((n : ℝ) + (|t| + 7))) /
        ((n : ℝ) + 4) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht0 := abs_nonneg t
    obtain ⟨hT1, hT2⟩ := hT n
    have eℓ : Real.log ((n : ℝ) + |t| + 4 + 3) = Real.log ((n : ℝ) + (|t| + 7)) := by
      congr 1
      ring
    have hℓ : 0 < Real.log ((n : ℝ) + (|t| + 7)) := Real.log_pos (by linarith)
    have hε : 0 < c / Real.log ((n : ℝ) + |t| + 4 + 3) := by
      rw [eℓ]
      exact div_pos hc hℓ
    have h := hK x t k (T n) _ hx (by linarith) (by linarith) hε (hfar n)
    rw [one_div_div, eℓ] at h
    refine h.trans ?_
    have hlog : Real.log (T n + 2) ≤ Real.log ((n : ℝ) + (|t| + 7)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hD0 : (0 : ℝ) < (n : ℝ) + 4 := by linarith
    have hy : (n : ℝ) + 4 ≤ T n - |t| := by linarith
    have hD : (n : ℝ) + 4 ≤ (T n - |t|) ^ 2 := by
      have i1 : ((n : ℝ) + 4) * 1 ≤ ((n : ℝ) + 4) * ((n : ℝ) + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hD0.le
      have i2 : ((n : ℝ) + 4) * ((n : ℝ) + 4) ≤ (T n - |t|) * (T n - |t|) :=
        mul_self_le_mul_self hD0.le hy
      rw [sq]
      linarith
    have hq : 0 ≤ 1 + Real.log ((n : ℝ) + (|t| + 7)) / c := by
      have := div_nonneg hℓ.le hc.le
      linarith
    have hL0 : 0 ≤ Real.log (T n + 2) := Real.log_nonneg (by linarith)
    have hnum : horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
        K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2) ≤
        horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
        K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log ((n : ℝ) + (|t| + 7)) := by
      have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hK0 hq)
      linarith
    have hN0 : 0 ≤ horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
        K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2) := by
      have := mul_nonneg (mul_nonneg hK0 hq) hL0
      linarith
    calc 4 * (2 * (k : ℝ) + 9 / 4) * (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
          K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2)) * x ^ (5 / 4 : ℝ) /
          (T n - |t|) ^ 2
        ≤ 4 * (2 * (k : ℝ) + 9 / 4) * (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
          K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2)) * x ^ (5 / 4 : ℝ) /
          ((n : ℝ) + 4) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hP0 hN0) hx0) hD0 hD
      _ ≤ 4 * (2 * (k : ℝ) + 9 / 4) * x ^ (5 / 4 : ℝ) *
          (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
            K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log ((n : ℝ) + (|t| + 7))) /
          ((n : ℝ) + 4) := by
          refine div_le_div_of_nonneg_right ?_ hD0.le
          calc 4 * (2 * (k : ℝ) + 9 / 4) * (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
                K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2)) *
                x ^ (5 / 4 : ℝ)
              = 4 * (2 * (k : ℝ) + 9 / 4) * x ^ (5 / 4 : ℝ) *
                (horizLeftConst + (harmonic (2 * k + 1) : ℝ) +
                  K * (1 + Real.log ((n : ℝ) + (|t| + 7)) / c) * Real.log (T n + 2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hnum (mul_nonneg hP0 hx0)
  refine squeeze_zero_norm hbound ?_
  have h0 := tendsto_log_pow_div_nat (|t| + 7) 0
  have h1 := tendsto_log_pow_div_nat (|t| + 7) 1
  have h2 := tendsto_log_pow_div_nat (|t| + 7) 2
  have hlim := (((h0.const_mul (horizLeftConst + (harmonic (2 * k + 1) : ℝ))).add
    (h1.const_mul K)).add (h2.const_mul (K / c))).const_mul
      (4 * (2 * (k : ℝ) + 9 / 4) * x ^ (5 / 4 : ℝ))
  rw [show 4 * (2 * (k : ℝ) + 9 / 4) * x ^ (5 / 4 : ℝ) *
      ((horizLeftConst + (harmonic (2 * k + 1) : ℝ)) * 0 + K * 0 + K / c * 0) = 0 by ring] at hlim
  refine hlim.congr fun n => ?_
  simp only [pow_zero, pow_one]
  ring

/-! ## The limit `T → ∞` for fixed `k` -/

/-- `y ↦ h(5/4 + iy)` is integrable for `x > 0` (run 52's integrand). -/
theorem integrable_montH_right {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable fun y : ℝ => montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by
  have hfun : ∀ y : ℝ,
      LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) =
      montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by
    intro y
    rw [montH_line, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by rw [re_line]; norm_num)]
  exact (integrable_mont_integrand hx t).congr (ae_of_all _ hfun)

/-- **The limit `T → ∞` for fixed `k`**, under RH: for `x ≥ 1`, real `t` and `k ∈ ℕ` there are
heights `T_n → ∞` with `|t| < T_n` and `ζ(1/2 + iT_n) ≠ 0` such that, for any zero data `Γ_n` at
height `T_n`, `2π montResSum Γ_n x t k → ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`. -/
theorem tendsto_montResSum_T (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) (k : ℕ) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, |t| < T n) ∧
      (∀ n : ℕ, riemannZeta (critPt (T n)) ≠ 0) ∧
      ∀ Γ : ℕ → Multiset ℝ, (∀ n : ℕ, IsCriticalOrdinates (T n) (Γ n)) →
        Tendsto (fun n : ℕ => 2 * π * montResSum (Γ n) x t k) atTop
          (𝓝 ((∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
            ∫ y : ℝ, montH x t (montLeftPt k y))) := by
  obtain ⟨T, hT, hTz, hH⟩ := montHorizEdges_tendsto hRH hx t k
  have hx0 : 0 < x := by linarith
  have hTt : ∀ n : ℕ, |t| < T n := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n
    have := hT n
    linarith
  have hTtop : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := abs_nonneg t
    have := hT n
    linarith
  refine ⟨T, hTtop, hTt, hTz, fun Γ hΓ => ?_⟩
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => -T n - t) atTop atBot := by
    refine tendsto_atBot_mono (fun n => ?_) hneg
    show -T n - t ≤ -(n : ℝ)
    have := neg_abs_le t
    have := hT n
    linarith
  have hhi : Tendsto (fun n : ℕ => T n - t) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    show (n : ℝ) ≤ T n - t
    have := le_abs_self t
    have := hT n
    linarith
  have hR := intervalIntegral_tendsto_integral (integrable_montH_right hx0 t) hlo hhi
  obtain ⟨C, hC0, hC⟩ := digammaStrip_nonneg
  have hL := intervalIntegral_tendsto_integral (montLeftEdge_le C hC0 hC hx0 t k).1 hlo hhi
  have heq : ∀ n : ℕ, 2 * π * montResSum (Γ n) x t k =
      (∫ y : ℝ in (-T n - t)..(T n - t), montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
        I * montHoriz x t k (T n) -
        ∫ y : ℝ in (-T n - t)..(T n - t), montH x t (montLeftPt k y) := by
    intro n
    have h := montRight_eq hRH hx0 k (hTt n) (hΓ n) (hTz n)
    rw [montEdges_eq] at h
    rw [h]
    linear_combination
      (∫ y : ℝ in (-T n - t)..(T n - t), montH x t (montLeftPt k y)) * Complex.I_sq
  have hlim := (hR.sub (hH.const_mul I)).sub hL
  rw [mul_zero, sub_zero] at hlim
  exact hlim.congr fun n => (heq n).symm

end MPCClean

#print axioms MPCClean.harmonic_real_nonneg
#print axioms MPCClean.harmonic_le_of_le
#print axioms MPCClean.norm_digamma_le_of_re_le
#print axioms MPCClean.horizLeftConst_nonneg
#print axioms MPCClean.norm_logDeriv_zeta_leftPart_le
#print axioms MPCClean.norm_logDeriv_zeta_segment
#print axioms MPCClean.norm_montK_le_of_im
#print axioms MPCClean.horizPt_add
#print axioms MPCClean.horizPt_re
#print axioms MPCClean.horizPt_im
#print axioms MPCClean.norm_montH_horiz_le
#print axioms MPCClean.norm_montHorizEdge_le
#print axioms MPCClean.montEdges_eq
#print axioms MPCClean.montHorizEdges_le
#print axioms MPCClean.tendsto_log_pow_div_nat
#print axioms MPCClean.montHorizEdges_tendsto
#print axioms MPCClean.integrable_montH_right
#print axioms MPCClean.tendsto_montResSum_T
