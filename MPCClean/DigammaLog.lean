import Mathlib
import MPCClean.MontExplicit

/-!
# Run 57, angle 13 step 48: `DigammaLogStatement`, so `ExplicitFormulaLemmaStatement` is a theorem

Run 52 stated `DigammaLogStatement`: `‖ψ(s) - log(|Im s| + 2)‖ ≤ 4` on the strip `1 ≤ Re s ≤ 2`,
`ψ = Complex.digamma`. This file proves it, by comparing the digamma series (run 48,
`digamma_eq_digSeries`) with a telescoping sum of logarithms, with Euler's constant entering
through Mathlib's `Complex.digamma_one` and `Real.tendsto_harmonic_sub_log_add_one`.

Notation: `log` is the principal complex logarithm, `e(z) = 1/z - (log(z + 1) - log z)`
(`logStepErr`), `γ` is Euler's constant.

* **One step** (`integral_inv_add_eq_log`, `norm_logStepErr_le`). For `Re z > 0`,
  `∫_0^1 (z + u)⁻¹ du = log(z + 1) - log z` (the fundamental theorem of calculus; `z + u` stays in
  the slit plane). So `e(z) = ∫_0^1 (1/z - 1/(z + u)) du = ∫_0^1 u/(z(z + u)) du`, and for
  `0 < c ≤ Re z`, `‖e(z)‖ ≤ ∫_0^1 u/c² du = 1/(2c²)`.
* **Telescoping** (`sum_logStepErr_eq`): `∑_{n<N} 1/(s + n) = ∑_{n<N} e(s + n) + log(s + N) - log s`.
* **Harmonic numbers** (`sum_inv_one_add_natCast`): `∑_{n<N} 1/(1 + n) = H_N`.
* **The logarithms at large `N`** (`tendsto_log_add_sub_log_one_add`): for `Re s > 0`,
  `log(s + N) - log(1 + N) = log(1 + (s - 1)/(N + 1)) → 0`.
* **The identity** (`digamma_sub_log_eq`). For `Re s ≥ 1`, `ψ(s) - log s = -∑_{n≥0} e(s + n)`.
  The partial sums of the digamma series are
  `∑_{n<N} (1/(1 + n) - 1/(s + n)) = ∑_{n<N} e(1 + n) - ∑_{n<N} e(s + n)
    - (log(s + N) - log(1 + N)) + log s`; as `N → ∞` the left side tends to `ψ(s) - ψ(1)`,
  `∑_{n<N} e(1 + n) = H_N - log(N + 1) → γ`, and `ψ(1) = -γ`.
* **The bound** (`digammaLog_holds`). `‖∑ e(s + n)‖ ≤ ∑ 1/(2(1 + n)²) = π²/12 < 0.83`
  (`norm_tsum_logStepErr_le`, `trivB_eq`, from Mathlib's `hasSum_zeta_two`). For
  `1 ≤ Re s ≤ 2`, `(|Im s| + 2)/3 ≤ ‖s‖ ≤ |Im s| + 2` and `|arg s| ≤ π/2`, so
  `‖log s - log(|Im s| + 2)‖ ≤ log 4 + π/2`. In total `0.83 + 2 log 2 + π/2 < 3.8 ≤ 4`.
* **Corollaries.** `explicitFormulaLemma_holds : ExplicitFormulaLemmaStatement` (run 57's
  `explicitFormulaLemma_of_digammaLog`), and the backbone `fNearOne_of_avgPair_sv`: RH (inside
  `FNearOne`), `SaffariVaughanBoundStatement` and `AvgPairHyp η` give `FNearOne 1 (1 + η')` for
  `0 < η' < η`.

Classical (`ψ(s) = log s + O(1/|s|)`: DLMF 5.11.2; Whittaker–Watson §12.33; the series is
Abramowitz–Stegun 6.3.16), only formalized here. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory
open scoped Real

namespace MPCClean

/-! ## One step of the logarithm -/

/-- `e(z) = 1/z - (log(z + 1) - log z)`. -/
noncomputable def logStepErr (z : ℂ) : ℂ := z⁻¹ - (Complex.log (z + 1) - Complex.log z)

theorem dl_re_add_pos {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u) :
    0 < (z + (u : ℂ)).re := by
  rw [Complex.add_re, Complex.ofReal_re]
  linarith

theorem dl_add_ne_zero {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u) : z + (u : ℂ) ≠ 0 := by
  intro h
  have h1 := dl_re_add_pos hz hu
  rw [h, Complex.zero_re] at h1
  exact lt_irrefl _ h1

theorem dl_continuousOn_inv_add {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun u : ℝ => (z + (u : ℂ))⁻¹) (Set.uIcc 0 1) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · fun_prop
  · intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact dl_add_ne_zero hz hu.1

/-- `∫_0^1 (z + u)⁻¹ du = log(z + 1) - log z` for `Re z > 0`. -/
theorem integral_inv_add_eq_log {z : ℂ} (hz : 0 < z.re) :
    ∫ u in (0 : ℝ)..1, (z + (u : ℂ))⁻¹ = Complex.log (z + 1) - Complex.log z := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Complex.log (z + (y : ℂ))) ((z + (u : ℂ))⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hslit : z + (u : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (dl_re_add_pos hz hu.1))
    have h1 : HasDerivAt (fun w : ℂ => z + w) 1 (u : ℂ) :=
      (hasDerivAt_id' : HasDerivAt (fun w : ℂ => w) 1 (u : ℂ)).const_add z
    have h2 := (h1.clog hslit).comp_ofReal
    simpa only [one_div] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (dl_continuousOn_inv_add hz).intervalIntegrable]
  simp

/-- **One step.** For `0 < c ≤ Re z`, `‖e(z)‖ ≤ (1/2) c⁻²`. -/
theorem norm_logStepErr_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hcz : c ≤ z.re) :
    ‖logStepErr z‖ ≤ (1 / 2) * (c ^ 2)⁻¹ := by
  have hz : 0 < z.re := lt_of_lt_of_le hc hcz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    exact lt_irrefl _ hz
  have hint1 : IntervalIntegrable (fun _ : ℝ => z⁻¹) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ => (z + (u : ℂ))⁻¹) volume 0 1 :=
    (dl_continuousOn_inv_add hz).intervalIntegrable
  have hrepr : logStepErr z = ∫ u in (0 : ℝ)..1, (z⁻¹ - (z + (u : ℂ))⁻¹) := by
    rw [intervalIntegral.integral_sub hint1 hint2, integral_inv_add_eq_log hz,
      intervalIntegral.integral_const]
    simp [logStepErr]
  have hpt : ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 → ‖z⁻¹ - (z + (u : ℂ))⁻¹‖ ≤ u / c ^ 2 := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hzu : z + (u : ℂ) ≠ 0 := dl_add_ne_zero hz hu0
    have e : z⁻¹ - (z + (u : ℂ))⁻¹ = (u : ℂ) / (z * (z + (u : ℂ))) := by
      rw [inv_sub_inv hz0 hzu]
      congr 1
      ring
    have hn1 : c ≤ ‖z‖ := hcz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
    have hn2 : c ≤ ‖z + (u : ℂ)‖ := by
      have h := (le_abs_self (z + (u : ℂ)).re).trans (Complex.abs_re_le_norm (z + (u : ℂ)))
      rw [Complex.add_re, Complex.ofReal_re] at h
      linarith
    have hcc : c ^ 2 ≤ ‖z‖ * ‖z + (u : ℂ)‖ := by
      rw [sq]
      exact mul_le_mul hn1 hn2 hc.le (norm_nonneg _)
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    exact div_le_div_of_nonneg_left hu0 (pow_pos hc 2) hcc
  have hg : IntervalIntegrable (fun u : ℝ => u / c ^ 2) volume 0 1 :=
    (continuous_id.div_const _).intervalIntegrable 0 1
  rw [hrepr]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hpt) hg).trans_eq ?_
  rw [intervalIntegral.integral_div, integral_id]
  ring

/-! ## Telescoping and harmonic numbers -/

/-- `∑_{n<N} 1/(s + n) = ∑_{n<N} e(s + n) + log(s + N) - log s`. -/
theorem sum_logStepErr_eq (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (s + (n : ℂ))⁻¹ =
      ∑ n ∈ Finset.range N, logStepErr (s + (n : ℂ)) + (Complex.log (s + N) - Complex.log s) := by
  have h2 : ∑ n ∈ Finset.range N, logStepErr (s + (n : ℂ)) =
      ∑ n ∈ Finset.range N, (s + (n : ℂ))⁻¹ -
        ∑ n ∈ Finset.range N, (Complex.log (s + (n : ℂ) + 1) - Complex.log (s + (n : ℂ))) := by
    unfold logStepErr
    rw [Finset.sum_sub_distrib]
  have htel : ∑ n ∈ Finset.range N,
      (Complex.log (s + ((n + 1 : ℕ) : ℂ)) - Complex.log (s + (n : ℂ))) =
      Complex.log (s + (N : ℂ)) - Complex.log (s + ((0 : ℕ) : ℂ)) :=
    Finset.sum_range_sub (fun n : ℕ => Complex.log (s + (n : ℂ))) N
  have h3 : ∑ n ∈ Finset.range N, (Complex.log (s + (n : ℂ) + 1) - Complex.log (s + (n : ℂ))) =
      Complex.log (s + N) - Complex.log s := by
    rw [Nat.cast_zero, add_zero] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  linear_combination -h2 + h3

/-- `∑_{n<N} 1/(1 + n) = H_N`. -/
theorem sum_inv_one_add_natCast (N : ℕ) :
    ∑ n ∈ Finset.range N, ((1 : ℂ) + (n : ℂ))⁻¹ = (((harmonic N : ℚ) : ℝ) : ℂ) := by
  rw [harmonic_eq_sum_real]
  push_cast
  exact Finset.sum_congr rfl fun n _ => by ring

/-- For `Re s > 0`, `log(s + N) - log(1 + N) → 0` as `N → ∞`. -/
theorem tendsto_log_add_sub_log_one_add {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ => Complex.log (s + N) - Complex.log (1 + N)) atTop (𝓝 0) := by
  have hinvR : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℂ) + 1)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hinvR
    rw [Complex.ofReal_zero] at h
    refine h.congr fun N => ?_
    simp
  have hw : Tendsto (fun N : ℕ => 1 + (s - 1) * (1 / ((N : ℂ) + 1))) atTop (𝓝 1) := by
    have h := (hinv.const_mul (s - 1)).const_add 1
    rw [mul_zero, add_zero] at h
    exact h
  have hlog : Tendsto (fun N : ℕ => Complex.log (1 + (s - 1) * (1 / ((N : ℂ) + 1)))) atTop
      (𝓝 0) := by
    have h := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hw
    rw [Complex.log_one] at h
    exact h
  refine hlog.congr fun N => ?_
  show Complex.log (1 + (s - 1) * (1 / ((N : ℂ) + 1))) =
    Complex.log (s + N) - Complex.log (1 + N)
  have hr : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hcast : (((N : ℝ) + 1 : ℝ) : ℂ) = (N : ℂ) + 1 := by simp
  have hk : ((N : ℂ) + 1) * (1 / ((N : ℂ) + 1)) = 1 := mul_one_div_cancel hN1
  have hsN : s + (N : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) * (1 + (s - 1) * (1 / ((N : ℂ) + 1))) := by
    rw [hcast]
    linear_combination -(s - 1) * hk
  have hsN0 : s + (N : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h1
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  have hw0 : 1 + (s - 1) * (1 / ((N : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hsN0
    rw [hsN, h, mul_zero]
  have h1N : (1 : ℂ) + (N : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hsN, Complex.log_ofReal_mul hr hw0, h1N, ← Complex.ofReal_log hr.le]
  ring

/-! ## `ψ(s) - log s` -/

/-- For `Re z ≥ 1`, `‖e(z + n)‖ ≤ (1/2)(1 + n)⁻²`. -/
theorem norm_logStepErr_add_le {z : ℂ} (hz : 1 ≤ z.re) (n : ℕ) :
    ‖logStepErr (z + (n : ℂ))‖ ≤ (1 / 2) * ((1 + (n : ℝ)) ^ 2)⁻¹ := by
  refine norm_logStepErr_le (c := 1 + (n : ℝ)) (by positivity) ?_
  rw [Complex.add_re, Complex.natCast_re]
  linarith

theorem summable_logStepErr {z : ℂ} (hz : 1 ≤ z.re) :
    Summable fun n : ℕ => logStepErr (z + (n : ℂ)) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => norm_logStepErr_add_le hz n) (summable_inv_one_add_sq.mul_left (1 / 2)))

/-- **The identity.** For `Re s ≥ 1`, `ψ(s) - log s = -∑_{n≥0} e(s + n)`. -/
theorem digamma_sub_log_eq {s : ℂ} (hs : 1 ≤ s.re) :
    Complex.digamma s - Complex.log s = -∑' n : ℕ, logStepErr (s + (n : ℂ)) := by
  have hs0 : 0 < s.re := by linarith
  have hshalf : 1 / 2 < s.re := by linarith
  have hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, digTerm n s) atTop
      (𝓝 (Complex.digamma s - Complex.digamma 1)) := by
    have h := (summable_digTerm hshalf).hasSum.tendsto_sum_nat
    have e : ∑' n : ℕ, digTerm n s = Complex.digamma s - Complex.digamma 1 := by
      rw [digamma_eq_digSeries hshalf, digSeries]
      ring
    rw [e] at h
    exact h
  have hE1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, logStepErr (1 + (n : ℂ))) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
    refine h.congr fun N => ?_
    show ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, logStepErr (1 + (n : ℂ))
    have h1 := sum_logStepErr_eq 1 N
    rw [sum_inv_one_add_natCast, Complex.log_one, sub_zero] at h1
    have h1N : (1 : ℂ) + (N : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1N, ← Complex.ofReal_log (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)] at h1
    rw [Complex.ofReal_sub]
    linear_combination h1
  have hEs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, logStepErr (s + (n : ℂ))) atTop
      (𝓝 (∑' n : ℕ, logStepErr (s + (n : ℂ)))) :=
    (summable_logStepErr hs).hasSum.tendsto_sum_nat
  have hlogd := tendsto_log_add_sub_log_one_add hs0
  have hid : ∀ N : ℕ, ∑ n ∈ Finset.range N, digTerm n s =
      ∑ n ∈ Finset.range N, logStepErr (1 + (n : ℂ)) -
        ∑ n ∈ Finset.range N, logStepErr (s + (n : ℂ)) -
          (Complex.log (s + N) - Complex.log (1 + N)) + Complex.log s := by
    intro N
    have h1 := sum_logStepErr_eq 1 N
    have h2 := sum_logStepErr_eq s N
    rw [Complex.log_one, sub_zero] at h1
    have h3 : ∑ n ∈ Finset.range N, digTerm n s =
        ∑ n ∈ Finset.range N, ((1 : ℂ) + (n : ℂ))⁻¹ - ∑ n ∈ Finset.range N, (s + (n : ℂ))⁻¹ := by
      unfold digTerm
      rw [Finset.sum_sub_distrib]
    rw [h3]
    linear_combination h1 - h2
  have hc : Tendsto (fun _ : ℕ => Complex.log s) atTop (𝓝 (Complex.log s)) := tendsto_const_nhds
  have hB : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, logStepErr (1 + (n : ℂ)) -
      ∑ n ∈ Finset.range N, logStepErr (s + (n : ℂ)) -
        (Complex.log (s + N) - Complex.log (1 + N)) + Complex.log s) atTop
      (𝓝 ((Real.eulerMascheroniConstant : ℂ) - ∑' n : ℕ, logStepErr (s + (n : ℂ)) - 0 +
        Complex.log s)) :=
    ((hE1.sub hEs).sub hlogd).add hc
  have hA' := hA.congr hid
  have heq := tendsto_nhds_unique hA' hB
  rw [Complex.digamma_one] at heq
  linear_combination heq

/-! ## The bound -/

/-- `∑_{n≥0} (1 + n)⁻² = π²/6` (Mathlib's `hasSum_zeta_two`, shifted by one). -/
theorem hasSum_inv_one_add_sq : HasSum (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) (π ^ 2 / 6) := by
  have h : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2)
      (π ^ 2 / 6 - ∑ i ∈ Finset.range 1, (1 : ℝ) / ((i : ℕ) : ℝ) ^ 2) :=
    (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hv : (∑ i ∈ Finset.range 1, (1 : ℝ) / ((i : ℕ) : ℝ) ^ 2) = 0 := by simp
  rw [hv, sub_zero] at h
  convert h using 1
  funext n
  push_cast
  ring

/-- `trivB = π²/12`. -/
theorem trivB_eq : trivB = π ^ 2 / 12 := by
  have h := (hasSum_inv_one_add_sq.mul_left (1 / 2)).tsum_eq
  unfold trivB
  rw [h]
  ring

/-- For `Re s ≥ 1`, `‖∑_{n≥0} e(s + n)‖ ≤ trivB`. -/
theorem norm_tsum_logStepErr_le {s : ℂ} (hs : 1 ≤ s.re) :
    ‖∑' n : ℕ, logStepErr (s + (n : ℂ))‖ ≤ trivB := by
  have hmaj : Summable fun n : ℕ => (1 / 2) * ((1 + (n : ℝ)) ^ 2)⁻¹ :=
    summable_inv_one_add_sq.mul_left (1 / 2)
  have hnorm : Summable fun n : ℕ => ‖logStepErr (s + (n : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_logStepErr_add_le hs n) hmaj
  show _ ≤ ∑' j : ℕ, (1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun n => norm_logStepErr_add_le hs n) hmaj)

/-- **`DigammaLogStatement` holds**: `‖ψ(s) - log(|Im s| + 2)‖ ≤ 4` on `1 ≤ Re s ≤ 2`. -/
theorem digammaLog_holds : DigammaLogStatement := by
  unfold DigammaLogStatement
  intro s hs1 hs2
  have hs0 : 0 < s.re := by linarith
  have hS := norm_tsum_logStepErr_le hs1
  have hψ := digamma_sub_log_eq hs1
  have hre : |s.re| ≤ 2 := by
    rw [abs_of_pos hs0]
    exact hs2
  have hpos : 0 < ‖s‖ := lt_of_lt_of_le hs0 ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hnorm_le : ‖s‖ ≤ |s.im| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im s
    linarith
  have hnorm_ge : |s.im| + 2 ≤ 3 * ‖s‖ := by
    have h1 : 1 ≤ ‖s‖ := hs1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
    have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    linarith
  have hL0 : 0 < |s.im| + 2 := by positivity
  have hlog1 : Real.log ‖s‖ ≤ Real.log (|s.im| + 2) := Real.log_le_log hpos hnorm_le
  have hlog2 : Real.log (|s.im| + 2) ≤ Real.log 4 + Real.log ‖s‖ := by
    calc Real.log (|s.im| + 2) ≤ Real.log (4 * ‖s‖) := Real.log_le_log hL0 (by linarith)
      _ = Real.log 4 + Real.log ‖s‖ := Real.log_mul (by norm_num) hpos.ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul two_ne_zero two_ne_zero]
    ring
  have harg : |Complex.arg s| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hs0.le
  have hlogpart : ‖Complex.log s - (Real.log (|s.im| + 2) : ℂ)‖ ≤ 2 * Real.log 2 + π / 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    have habs : |Real.log ‖s‖ - Real.log (|s.im| + 2)| ≤ 2 * Real.log 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    linarith
  have htriv : trivB ≤ 83 / 100 := by
    rw [trivB_eq]
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hl2 := Real.log_two_lt_d9
  have hpi := Real.pi_lt_d2
  have e : Complex.digamma s - (Real.log (|s.im| + 2) : ℂ) =
      (Complex.digamma s - Complex.log s) + (Complex.log s - (Real.log (|s.im| + 2) : ℂ)) := by
    ring
  rw [e, hψ]
  have h3 := norm_add_le (-∑' n : ℕ, logStepErr (s + (n : ℂ)))
    (Complex.log s - (Real.log (|s.im| + 2) : ℂ))
  rw [norm_neg] at h3
  linarith

/-- **Montgomery's explicit-formula lemma is a theorem** (under RH, its own hypothesis). -/
theorem explicitFormulaLemma_holds : ExplicitFormulaLemmaStatement :=
  explicitFormulaLemma_of_digammaLog digammaLog_holds

/-- **The backbone.** For `0 < η < 1`, `SaffariVaughanBoundStatement` and `AvgPairHyp η` give
`FNearOne 1 (1 + η')` for every `η' ∈ (0, η)` (RH is the hypothesis inside `FNearOne`). -/
theorem fNearOne_of_avgPair_sv (hSV : SaffariVaughanBoundStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_digammaLog_sv digammaLog_holds hSV hη0 hη1 hP

end MPCClean

#print axioms MPCClean.dl_re_add_pos
#print axioms MPCClean.dl_add_ne_zero
#print axioms MPCClean.dl_continuousOn_inv_add
#print axioms MPCClean.integral_inv_add_eq_log
#print axioms MPCClean.norm_logStepErr_le
#print axioms MPCClean.sum_logStepErr_eq
#print axioms MPCClean.sum_inv_one_add_natCast
#print axioms MPCClean.tendsto_log_add_sub_log_one_add
#print axioms MPCClean.norm_logStepErr_add_le
#print axioms MPCClean.summable_logStepErr
#print axioms MPCClean.digamma_sub_log_eq
#print axioms MPCClean.hasSum_inv_one_add_sq
#print axioms MPCClean.trivB_eq
#print axioms MPCClean.norm_tsum_logStepErr_le
#print axioms MPCClean.digammaLog_holds
#print axioms MPCClean.explicitFormulaLemma_holds
#print axioms MPCClean.fNearOne_of_avgPair_sv
