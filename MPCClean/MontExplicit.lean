import Mathlib
import MPCClean.MontHorizontal
import MPCClean.ZetaGrowth

/-!
# Angle 13 step 47 (run 57): E6, the exact explicit formula for `x ≥ 1`, and
`ExplicitFormulaLemmaStatement` from `DigammaLogStatement`

Runs 52–56 proved, for Montgomery's integrand `h(s) = (-ζ'/ζ)(s + it) x^s K(s)`,
`K(s) = 2/((s + 1/2)(3/2 - s))`, the Perron identity on `Re s = 5/4` (`mont_perron_montH`), the
left edge on `Re s = σ_k = -(2k + 1)` (`montLeftEdge_bound`, `tendsto_montLeftBound`), the residue
sum on `[σ_k, 5/4] × [-T - t, T - t]` with the trivial zeros evaluated (`montResSum_eq`), and the
limit `T → ∞` for fixed `k` along good heights (`tendsto_montResSum_T`, under RH). This file takes
the two limits and assembles Montgomery's explicit-formula lemma.

Notation: `Λ` is von Mangoldt's function, `a(u) = min(u^{1/2}, u^{-3/2})` (`montWeight x n = a(n/x)`),
`φ(w) = x^{w - it} K(w - it)` (`montPhi`), `w₀ = -1/2 + it` (`leftPt t`), and `Z` is the full zero
sum `lim_{T → ∞} zeroCauchySum (Γ T) x t`.

* **`montResMainZ`**: `montResMain` (run 55) with the truncated zero sum replaced by a value `Z`:
  `2x^{1-it}/((1/2 + it)(3/2 - it)) + (-ζ'/ζ)(w₀) x^{-1/2} - 2x^{1/2-it} Z`. It is affine in `Z`,
  so it is continuous in `Z` (`tendsto_montResMainZ`).
* **E6a, the `T`-limit identified** (`montResMainZ_eq_edges`, under RH). For zero data `Γ` at every
  height, `x ≥ 1`, real `t`, `Z` the limit of the truncations, and every `k`:
  `2π (montResMainZ Z x t - ∑_{j<k} φ(-2(j + 1))) = ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`.
  Run 56's heights `T_n → ∞` and zero data `Γ(T_n)` give one limit; `zeroCauchySum (Γ(T_n)) x t → Z`
  and `montResSum_eq` give the other; `tendsto_nhds_unique` equates them.
* **The left edge vanishes** (`tendsto_montLeftEdge_integral`): for `x ≥ 1`,
  `∫_ℝ h(σ_k + iy) dy → 0` as `k → ∞` (run 53's bound, valid for `k ≥ 1`).
* **E6, the exact formula** (`mont_explicit_exact`, under RH). For `x ≥ 1` and real `t`,
  `∑ Λ(n) a(n/x) n^{-it} = montResMainZ Z x t - ∑'_j φ(-2(j + 1))`: let `k → ∞` in E6a and use
  `mont_perron_montH`.
* **The trivial-zero bound** (`norm_tsum_montPhi_trivZero_le`, no hypothesis about ζ). For `x ≥ 1`,
  `‖∑'_j φ(-2(j + 1))‖ ≤ trivB · x^{-2}`, `trivB = ∑'_j (1/2)(1 + j)^{-2}`, since
  `x^{-2(j+1)} ≤ x^{-2}`. As `x^{-2} ≤ x^{-1/2}` for `x ≥ 1`, this term is absorbed into the
  `C x^{-1/2}` term of `ExplicitFormulaLemmaStatement`; no `t`-uniform `1/(|t| + 2)` bound is needed.
* **The term at `w₀`** (`norm_negLogDeriv_leftPt_sub_log_le`, from `DigammaLogStatement`).
  Mathlib's `logDeriv_riemannZeta_one_sub` at `s = w₀` gives
  `(-ζ'/ζ)(w₀) = ζ'/ζ(3/2 - it) - log 2π + ψ(w₀) - (π/2) tan(π w₀/2)`, with
  `‖ζ'/ζ(3/2 - it)‖ ≤ leftSum`, `‖tan(π w₀/2)‖ ≤ 1` (run 47), and
  `ψ(w₀) = ψ(w₀ + 2) - 1/w₀ - 1/(w₀ + 1)`, `Re(w₀ + 2) = 3/2`, so
  `‖(-ζ'/ζ)(w₀) - log(|t| + 2)‖ ≤ leftConst + 8` under `DigammaLogStatement`.
* **Assembly** (`explicitFormulaLemma_of_digammaLog`): `DigammaLogStatement →
  ExplicitFormulaLemmaStatement`, with `C = leftConst + 8 + trivB`. By E6 the expression bounded in
  the statement equals `x^{-1/2}((-ζ'/ζ)(w₀) - log(|t| + 2)) - ∑'_j φ(-2(j + 1))`. The zero sum is
  the one of `zeroSumConverges_holds`.
* **The backbone** (`fNearOne_of_avgPair_digammaLog_sv`): RH (inside `FNearOne`),
  `DigammaLogStatement`, `SaffariVaughanBoundStatement` and `AvgPairHyp η` give
  `FNearOne 1 (1 + η')` for `0 < η' < η`.

Still open after this file: `DigammaLogStatement` (Stirling-type, classical: DLMF 5.11.2), which
`DigammaLog.lean` (run 57) proves (`digammaLog_holds`, `explicitFormulaLemma_holds`), and
`SaffariVaughanBoundStatement`.

Everything here is classical (Montgomery 1973; Goldston's notes, arXiv math/0412313, Prop. 1;
Davenport, *Multiplicative Number Theory*, chs. 12 and 17), only formalized. Nothing here bears on
`AvgPairHyp η`, the core barrier.
-/

open Filter Topology MeasureTheory
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The residue sum with a limiting zero sum -/

/-- `montResMain` with the truncated zero sum replaced by `Z`:
`2x^{1-it}/((1/2 + it)(3/2 - it)) + (-ζ'/ζ)(-1/2 + it) x^{-1/2} - 2x^{1/2-it} Z`. -/
noncomputable def montResMainZ (Z : ℂ) (x t : ℝ) : ℂ :=
  2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I) /
      (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I))
    + (-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    - 2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * Z

theorem montResMain_eq_Z (Γ : Multiset ℝ) (x t : ℝ) :
    montResMain Γ x t = montResMainZ (zeroCauchySum Γ x t) x t := rfl

theorem continuous_montResMainZ (x t : ℝ) : Continuous fun Z : ℂ => montResMainZ Z x t := by
  unfold montResMainZ
  fun_prop

theorem tendsto_montResMainZ {α : Type*} {l : Filter α} {f : α → ℂ} {Z : ℂ}
    (hf : Tendsto f l (𝓝 Z)) (x t : ℝ) :
    Tendsto (fun a => montResMainZ (f a) x t) l (𝓝 (montResMainZ Z x t)) :=
  ((continuous_montResMainZ x t).tendsto Z).comp hf

/-! ## E6a: the limit `T → ∞` identified -/

/-- **E6a.** Under RH, for zero data `Γ` at every height, `x ≥ 1`, real `t` and `Z` the limit of
`zeroCauchySum (Γ T) x t` as `T → ∞`: for every `k`,
`2π (montResMainZ Z x t - ∑_{j<k} φ(-2(j + 1))) = ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`. -/
theorem montResMainZ_eq_edges (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) {Z : ℂ}
    (hZ : Tendsto (fun T : ℝ => zeroCauchySum (Γ T) x t) atTop (𝓝 Z)) (k : ℕ) :
    2 * (π : ℂ) * (montResMainZ Z x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1))) =
      (∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
        ∫ y : ℝ, montH x t (montLeftPt k y) := by
  obtain ⟨T, hTtop, -, -, hlim⟩ := tendsto_montResSum_T hRH t
  have h1 := hlim x hx k (fun n => Γ (T n)) (fun n => hΓ (T n))
  have hz : Tendsto (fun n : ℕ => zeroCauchySum (Γ (T n)) x t) atTop (𝓝 Z) := hZ.comp hTtop
  have hm := tendsto_montResMainZ hz x t
  have hc : Tendsto (fun _ : ℕ => ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1))) atTop
      (𝓝 (∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1)))) := tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => 2 * (π : ℂ) * montResSum (Γ (T n)) x t k) atTop
      (𝓝 (2 * (π : ℂ) *
        (montResMainZ Z x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1))))) := by
    refine ((hm.sub hc).const_mul (2 * (π : ℂ))).congr fun n => ?_
    rw [montResSum_eq, montResMain_eq_Z]
  exact tendsto_nhds_unique h2 h1

/-! ## E6: the limit `k → ∞` -/

/-- **The left edge vanishes as `k → ∞`**, for `x ≥ 1`: `∫_ℝ h(σ_k + iy) dy → 0`. -/
theorem tendsto_montLeftEdge_integral {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Tendsto (fun k : ℕ => ∫ y : ℝ, montH x t (montLeftPt k y)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hb⟩ := montLeftEdge_bound
  refine squeeze_zero_norm' ?_ (tendsto_montLeftBound hC0 hx t)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (norm_integral_le_integral_norm _).trans (hb x (by linarith) t k hk).2

/-- **E6, the exact explicit formula for `x ≥ 1`**, under RH. With `Z` the full zero sum (the limit
of `zeroCauchySum (Γ T) x t` as `T → ∞`):
`∑ Λ(n) a(n/x) n^{-it} = montResMainZ Z x t - ∑'_j φ(-2(j + 1))`, that is,
`∑ Λ(n) a(n/x) n^{-it} = 2x^{1-it}/((1/2 + it)(3/2 - it)) + (-ζ'/ζ)(-1/2 + it) x^{-1/2}
  - 2x^{1/2-it} Z - ∑'_j φ(-2(j + 1))`. -/
theorem mont_explicit_exact (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) {Z : ℂ}
    (hZ : Tendsto (fun T : ℝ => zeroCauchySum (Γ T) x t) atTop (𝓝 Z)) :
    ∑' n : ℕ, (((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) =
      montResMainZ Z x t - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1)) := by
  have hx0 : 0 < x := by linarith
  have hS := (summable_montPhi_trivZero hx t).hasSum.tendsto_sum_nat
  have hM : Tendsto (fun _ : ℕ => montResMainZ Z x t) atTop (𝓝 (montResMainZ Z x t)) :=
    tendsto_const_nhds
  have hL : Tendsto (fun k : ℕ => 2 * (π : ℂ) *
      (montResMainZ Z x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1)))) atTop
      (𝓝 (2 * (π : ℂ) * (montResMainZ Z x t - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))))) :=
    (hM.sub hS).const_mul (2 * (π : ℂ))
  have hR0 : Tendsto (fun _ : ℕ => ∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := tendsto_const_nhds
  have hR : Tendsto (fun k : ℕ => 2 * (π : ℂ) *
      (montResMainZ Z x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1)))) atTop
      (𝓝 ((∫ y : ℝ, montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) - 0)) := by
    refine (hR0.sub (tendsto_montLeftEdge_integral hx t)).congr fun k => ?_
    exact (montResMainZ_eq_edges hRH hΓ hx t hZ k).symm
  have heq := tendsto_nhds_unique hL hR
  rw [sub_zero, ← mont_perron_montH hx0 t] at heq
  have hπ : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_left_cancel₀ hπ heq).symm

/-! ## The trivial-zero sum -/

/-- `trivB = ∑'_j (1/2)(1 + j)^{-2}`, the constant of the trivial-zero bound. -/
noncomputable def trivB : ℝ := ∑' j : ℕ, (1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹

theorem trivB_nonneg : 0 ≤ trivB :=
  tsum_nonneg fun j => by positivity

/-- For `x ≥ 1`, `‖φ(-2(j + 1))‖ ≤ x^{-2} · (1/2)(1 + j)^{-2}`. -/
theorem norm_montPhi_trivZero_le_rpow {x : ℝ} (hx : 1 ≤ x) (t : ℝ) (j : ℕ) :
    ‖montPhi x t (-2 * ((j : ℂ) + 1))‖ ≤ x ^ (-(2 : ℝ)) * ((1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx0 : 0 < x := by linarith
  have h := norm_montPhi_trivZero_le hx0 t j
  have hpow : x ^ (-2 * ((j : ℝ) + 1)) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hden : 4 * (1 + (j : ℝ)) ^ 2 ≤ (2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2) := by
    nlinarith
  have hsq : 0 < 4 * (1 + (j : ℝ)) ^ 2 := by positivity
  have hD : 0 < (2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2) := by positivity
  have hx2 : 0 ≤ x ^ (-(2 : ℝ)) := Real.rpow_nonneg hx0.le _
  have hstep : 2 * x ^ (-2 * ((j : ℝ) + 1)) /
      ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) ≤
        2 * x ^ (-(2 : ℝ)) / (4 * (1 + (j : ℝ)) ^ 2) :=
    calc 2 * x ^ (-2 * ((j : ℝ) + 1)) / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2))
        ≤ 2 * x ^ (-(2 : ℝ)) / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) :=
          div_le_div_of_nonneg_right (by linarith) hD.le
      _ ≤ 2 * x ^ (-(2 : ℝ)) / (4 * (1 + (j : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hx2) hsq hden
  have heq : 2 * x ^ (-(2 : ℝ)) / (4 * (1 + (j : ℝ)) ^ 2) =
      x ^ (-(2 : ℝ)) * ((1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  linarith

/-- **The trivial-zero bound.** For `x ≥ 1` and real `t`, `‖∑'_j φ(-2(j + 1))‖ ≤ trivB · x^{-2}`. -/
theorem norm_tsum_montPhi_trivZero_le {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ‖∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))‖ ≤ trivB * x ^ (-(2 : ℝ)) := by
  have hmaj : Summable fun j : ℕ => x ^ (-(2 : ℝ)) * ((1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹) :=
    (summable_inv_one_add_sq.mul_left (1 / 2)).mul_left _
  have hnorm : Summable fun j : ℕ => ‖montPhi x t (-2 * ((j : ℂ) + 1))‖ :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => norm_montPhi_trivZero_le_rpow hx t j) hmaj
  calc ‖∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))‖
      ≤ ∑' j : ℕ, ‖montPhi x t (-2 * ((j : ℂ) + 1))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, x ^ (-(2 : ℝ)) * ((1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹) :=
        hnorm.tsum_le_tsum (fun j => norm_montPhi_trivZero_le_rpow hx t j) hmaj
    _ = x ^ (-(2 : ℝ)) * trivB := by simp only [tsum_mul_left, trivB]
    _ = trivB * x ^ (-(2 : ℝ)) := mul_comm _ _

/-! ## The term at `-1/2 + it` -/

/-- `‖ψ(-1/2 + it) - log(|t| + 2)‖ ≤ 8` under `DigammaLogStatement`, from
`ψ(s) = ψ(s + 2) - 1/s - 1/(s + 1)` at `s = -1/2 + it`. -/
theorem norm_digamma_leftPt_sub_log_le (hψ : DigammaLogStatement) (t : ℝ) :
    ‖Complex.digamma (leftPt t) - (Real.log (|t| + 2) : ℂ)‖ ≤ 8 := by
  have h1 := Complex.digamma_apply_add_one (leftPt t) (leftPt_ne_neg_natCast t)
  have h2 := Complex.digamma_apply_add_one (leftPt t + 1) (leftPt_add_one_ne_neg_natCast t)
  have e : Complex.digamma (leftPt t) - (Real.log (|t| + 2) : ℂ) =
      (Complex.digamma (leftPt t + 1 + 1) - (Real.log (|t| + 2) : ℂ)) - (leftPt t)⁻¹ -
        (leftPt t + 1)⁻¹ := by
    linear_combination -h1 - h2
  have hre : (leftPt t + 1 + 1).re = 3 / 2 := by
    rw [Complex.add_re, Complex.add_re, leftPt_re, Complex.one_re]
    norm_num
  have him : (leftPt t + 1 + 1).im = t := by
    rw [Complex.add_im, Complex.add_im, leftPt_im, Complex.one_im]
    ring
  have hw := hψ (leftPt t + 1 + 1) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him] at hw
  have hi1 : ‖(leftPt t)⁻¹‖ ≤ 2 := norm_inv_le_two (by
    rw [leftPt_re, abs_of_neg (by norm_num)]
    norm_num)
  have hi2 : ‖(leftPt t + 1)⁻¹‖ ≤ 2 := norm_inv_le_two (by
    rw [Complex.add_re, leftPt_re, Complex.one_re, abs_of_pos (by norm_num)]
    norm_num)
  rw [e]
  have a1 := norm_sub_le
    (Complex.digamma (leftPt t + 1 + 1) - (Real.log (|t| + 2) : ℂ) - (leftPt t)⁻¹) (leftPt t + 1)⁻¹
  have a2 := norm_sub_le (Complex.digamma (leftPt t + 1 + 1) - (Real.log (|t| + 2) : ℂ))
    (leftPt t)⁻¹
  linarith

/-- **The term at `w₀ = -1/2 + it`.** Under `DigammaLogStatement`,
`‖(-ζ'/ζ)(-1/2 + it) - log(|t| + 2)‖ ≤ leftConst + 8`, `leftConst = ∑ Λ(n) n^{-3/2} + ‖log 2π‖ + π/2`. -/
theorem norm_negLogDeriv_leftPt_sub_log_le (hψ : DigammaLogStatement) (t : ℝ) :
    ‖(-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) - (Real.log (|t| + 2) : ℂ)‖ ≤
      leftConst + 8 := by
  have hfe := logDeriv_riemannZeta_one_sub (leftPt_ne_intCast t) (riemannZeta_leftPt_ne_zero t)
  have hsplit : (-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) -
      (Real.log (|t| + 2) : ℂ) =
      logDeriv riemannZeta (1 - leftPt t) - Complex.log (2 * (π : ℂ)) +
        (Complex.digamma (leftPt t) - (Real.log (|t| + 2) : ℂ)) -
        (π : ℂ) / 2 * Complex.tan ((π : ℂ) * leftPt t / 2) := by
    have hN : -deriv riemannZeta (leftPt t) / riemannZeta (leftPt t) =
        -logDeriv riemannZeta (leftPt t) := by
      rw [logDeriv_apply]
      ring
    rw [hN, hfe]
    ring
  have hw : (1 - leftPt t).re = 3 / 2 := by
    rw [Complex.sub_re, Complex.one_re, leftPt_re]
    norm_num
  have ha := norm_logDeriv_zeta_le_of_re hw
  have hd : ‖(π : ℂ) / 2 * Complex.tan ((π : ℂ) * leftPt t / 2)‖ ≤ π / 2 := by
    rw [norm_mul]
    have e : ((π : ℂ) / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_tan_leftPt_le t
    have h4 : 0 < π / 2 := by positivity
    nlinarith
  have hc := norm_digamma_leftPt_sub_log_le hψ t
  rw [hsplit]
  have b1 := norm_sub_le (logDeriv riemannZeta (1 - leftPt t) - Complex.log (2 * (π : ℂ)) +
      (Complex.digamma (leftPt t) - (Real.log (|t| + 2) : ℂ)))
    ((π : ℂ) / 2 * Complex.tan ((π : ℂ) * leftPt t / 2))
  have b2 := norm_add_le (logDeriv riemannZeta (1 - leftPt t) - Complex.log (2 * (π : ℂ)))
    (Complex.digamma (leftPt t) - (Real.log (|t| + 2) : ℂ))
  have b3 := norm_sub_le (logDeriv riemannZeta (1 - leftPt t)) (Complex.log (2 * (π : ℂ)))
  unfold leftConst
  linarith

/-! ## The assembly -/

/-- **Montgomery's explicit-formula lemma from `DigammaLogStatement`.**
`DigammaLogStatement → ExplicitFormulaLemmaStatement`, with `C = leftConst + 8 + trivB`. By E6
the expression bounded there equals `x^{-1/2}((-ζ'/ζ)(-1/2 + it) - log(|t| + 2)) - ∑'_j φ(-2(j + 1))`,
and the zero sum is the full zero sum of `zeroSumConverges_holds`. -/
theorem explicitFormulaLemma_of_digammaLog (hψ : DigammaLogStatement) :
    ExplicitFormulaLemmaStatement := by
  unfold ExplicitFormulaLemmaStatement
  intro hRH Γ hΓ
  have hC0 : 0 ≤ leftConst + 8 + trivB := by
    have := leftConst_nonneg
    have := trivB_nonneg
    linarith
  refine ⟨leftConst + 8 + trivB, fun x hx t => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨Zf, hZf⟩ := zeroSumConverges_holds hRH Γ hΓ x hx
  refine ⟨Zf t, hZf t, ?_⟩
  rw [mont_explicit_exact hRH hΓ hx t (hZf t)]
  have key : 2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * Zf t
      + (montResMainZ (Zf t) x t - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1)))
      - 2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)
          / (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I))
      - (((x ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ) =
      ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) - (Real.log (|t| + 2) : ℂ))
        - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1)) := by
    rw [Complex.ofReal_mul]
    unfold montResMainZ
    ring
  refine (congrArg norm key).trans_le ?_
  have hP0 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
  have hQ0 : 0 ≤ x ^ (-(2 : ℝ)) := Real.rpow_nonneg hx0.le _
  have hQP : x ^ (-(2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hA := norm_negLogDeriv_leftPt_sub_log_le hψ t
  have hR := norm_tsum_montPhi_trivZero_le hx t
  have ht2 : 0 < |t| + 2 := by positivity
  calc ‖((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) - (Real.log (|t| + 2) : ℂ))
        - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))‖
      ≤ ‖((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) - (Real.log (|t| + 2) : ℂ))‖
        + ‖∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))‖ := norm_sub_le _ _
    _ = x ^ (-(1 / 2 : ℝ)) *
          ‖(-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) - (Real.log (|t| + 2) : ℂ)‖
        + ‖∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1))‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hP0]
    _ ≤ x ^ (-(1 / 2 : ℝ)) * (leftConst + 8) + trivB * x ^ (-(2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hP0) hR
    _ ≤ x ^ (-(1 / 2 : ℝ)) * (leftConst + 8) + trivB * x ^ (-(1 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hQP trivB_nonneg)
    _ = (leftConst + 8 + trivB) * x ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (leftConst + 8 + trivB) * (x ^ (-(1 / 2 : ℝ)) + x ^ (-(2 : ℝ)) / (|t| + 2)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hQ0 ht2.le)) hC0

/-- **The backbone with `DigammaLogStatement`.** For `0 < η < 1`, `DigammaLogStatement`,
`SaffariVaughanBoundStatement` and `AvgPairHyp η` give `FNearOne 1 (1 + η')` for every
`η' ∈ (0, η)` (RH is the hypothesis inside `FNearOne`). -/
theorem fNearOne_of_avgPair_digammaLog_sv (hψ : DigammaLogStatement)
    (hSV : SaffariVaughanBoundStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_ef_sv (explicitFormulaLemma_of_digammaLog hψ) hSV hη0 hη1 hP

end MPCClean

#print axioms MPCClean.montResMain_eq_Z
#print axioms MPCClean.continuous_montResMainZ
#print axioms MPCClean.tendsto_montResMainZ
#print axioms MPCClean.montResMainZ_eq_edges
#print axioms MPCClean.tendsto_montLeftEdge_integral
#print axioms MPCClean.mont_explicit_exact
#print axioms MPCClean.trivB_nonneg
#print axioms MPCClean.norm_montPhi_trivZero_le_rpow
#print axioms MPCClean.norm_tsum_montPhi_trivZero_le
#print axioms MPCClean.norm_digamma_leftPt_sub_log_le
#print axioms MPCClean.norm_negLogDeriv_leftPt_sub_log_le
#print axioms MPCClean.explicitFormulaLemma_of_digammaLog
#print axioms MPCClean.fNearOne_of_avgPair_digammaLog_sv
