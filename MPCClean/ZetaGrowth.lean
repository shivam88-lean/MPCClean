import Mathlib
import MPCClean.LocalCount

/-!
# Run 33, angle 13 step 22: the growth bound for `ζ` in the strip `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`

`ZetaStripGrowthStatement` (run 32) asks for `A` and `K` with `‖ζ(s)‖ ≤ A(|Im s| + 2)^K` for
`1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`. It is proved here with `A = 10`, `K = 1`, by the classical
route (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §2.1 and §3.5; Montgomery–Vaughan,
*Multiplicative Number Theory I*, §1.3):

* `riemannZeta_eq_of_one_lt_re`: for `Re s > 1`, `ζ(s) = s/(s - 1) - s G(s)` with
  `G(s) = ∫_{t>1} {t} t^{-s-1} dt` (`fracIntegral`). From Mathlib's Abel-summation formula
  `LSeries_eq_mul_integral` for the constant sequence `1`, `⌊t⌋ = t - {t}` and
  `∫_{t>1} t^{-s} dt = 1/(s - 1)`.
* `differentiableAt_fracIntegral`: `G` is complex differentiable on `Re s > 0`, as
  `G(s) = M(-s)` for the Mellin transform `M` of `{t}·1_{t>1}` (`mellin_differentiableAt_of_isBigO_rpow`).
* `riemannZeta_eq_fracIntegral`: the identity holds for `Re s > 0`, `|Im s| > 1/2`, by the identity
  theorem on the convex open sets `{Re s > 0, Im s > 1/2}` and `{Re s > 0, Im s < -1/2}`, which avoid
  the pole and meet `Re s > 1`.
* `norm_fracIntegral_le`: `‖G(s)‖ ≤ ∫_{t>1} t^{-Re s-1} dt = 1/Re s`.
* `norm_riemannZeta_le_strip`: `‖ζ(s)‖ ≤ ‖s‖/‖s - 1‖ + ‖s‖/Re s ≤ 5(|Im s| + 4) ≤ 10(|Im s| + 2)`.

Consequences: `zetaStripGrowth_holds`, `localZeroCount_holds` (via run 32's
`localZeroCount_of_growth`), `truncation_holds`, `chanLemma37_holds`, `zeroSumConverges_holds`,
`zeroSumBound_holds`, and the backbone
`fNearOne_of_avgPair_g2`, whose only named input besides RH and `AvgPairHyp η` is
`PrimesToFejerStatement` (G2). Classical mathematics, only formalized here; nothing here bears on
`AvgPairHyp η`.
-/

open Filter Topology MeasureTheory Set

namespace MPCClean

/-! ## The fractional-part integral `G(s) = ∫_{t>1} {t} t^{-s-1} dt` -/

/-- `{t}` for `t > 1` and `0` otherwise, as a complex-valued function on `ℝ`. -/
noncomputable def fracTail : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t => ((Int.fract t : ℝ) : ℂ))

/-- `G(s) = ∫_{t>1} {t} t^{-s-1} dt`. -/
noncomputable def fracIntegral (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

theorem measurable_fract_complex : Measurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp measurable_fract

theorem fracTail_measurable : Measurable fracTail :=
  measurable_fract_complex.indicator measurableSet_Ioi

theorem norm_fracTail_le_one (t : ℝ) : ‖fracTail t‖ ≤ 1 := by
  rw [fracTail, Set.indicator_apply]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [norm_zero]
    exact zero_le_one

/-- `‖{t} t^{-s-1}‖ = {t} t^{-Re s-1}` for `t > 0`. -/
theorem norm_fract_mul_cpow {s : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ = Int.fract t * t ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have he : (-(s + 1)).re = -s.re - 1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    ring
  rw [he]

theorem fract_mul_rpow_le {s : ℂ} {t : ℝ} (ht : 0 < t) :
    Int.fract t * t ^ (-s.re - 1) ≤ t ^ (-s.re - 1) :=
  mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) (Int.fract_lt_one t).le

/-- The integrand of `G(s)` is integrable on `(1, ∞)` for `Re s > 0`. -/
theorem integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine Integrable.mono' hg
    ((measurable_fract_complex.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  show ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-s.re - 1)
  rw [norm_fract_mul_cpow ht0]
  exact fract_mul_rpow_le ht0

/-- **`‖G(s)‖ ≤ 1/Re s`** for `Re s > 0`. -/
theorem norm_fracIntegral_le {s : ℂ} (hs : 0 < s.re) : ‖fracIntegral s‖ ≤ 1 / s.re := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hint : ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
  rw [← hint]
  unfold fracIntegral
  refine norm_integral_le_of_norm_le hg ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  show ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-s.re - 1)
  rw [norm_fract_mul_cpow ht0]
  exact fract_mul_rpow_le ht0

/-- `G(s)` is the Mellin transform of `{t}·1_{t>1}` at `-s`. -/
theorem fracIntegral_eq_mellin (s : ℂ) : fracIntegral s = mellin fracTail (-s) := by
  have he : -s - 1 = -(s + 1) := by ring
  have hfun : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fracTail t)
      = (Set.Ioi (1 : ℝ)).indicator
          (fun t => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simp only [fracTail, Set.indicator_of_mem ht, smul_eq_mul, he]
      ring
    · simp only [fracTail, Set.indicator_of_notMem ht, smul_zero]
  unfold fracIntegral
  rw [mellin, hfun, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]

/-- `{t}·1_{t>1}` is locally integrable on `(0, ∞)`. -/
theorem fracTail_locallyIntegrableOn : LocallyIntegrableOn fracTail (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  refine ⟨Set.Ioo 0 (x + 1),
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hx0, by linarith⟩), ?_⟩
  exact Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne
    fracTail_measurable.aestronglyMeasurable (ae_of_all _ (fun t => norm_fracTail_le_one t))

/-- **`G` is complex differentiable on `Re s > 0`.** -/
theorem differentiableAt_fracIntegral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fracIntegral s := by
  have hm : DifferentiableAt ℂ (mellin fracTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      fracTail_locallyIntegrableOn ?_ ?_ ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      show ‖fracTail t‖ ≤ 1 * ‖t ^ (-(0 : ℝ))‖
      rw [neg_zero, Real.rpow_zero, norm_one, one_mul]
      exact norm_fracTail_le_one t
    · rw [Complex.neg_re]
      linarith
    · have hev : fracTail =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℂ) := by
        have h1 : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
        filter_upwards [h1] with t ht
        have hnot : t ∉ Set.Ioi (1 : ℝ) := by
          rw [Set.mem_Ioi, not_lt]
          exact (Set.mem_Iio.mp ht).le
        simp only [fracTail, Set.indicator_of_notMem hnot]
      exact (Asymptotics.isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
    · rw [Complex.neg_re]
      linarith
  have hfun : fracIntegral = fun z => mellin fracTail (-z) := funext fracIntegral_eq_mellin
  rw [hfun]
  exact DifferentiableAt.comp (g := mellin fracTail) (f := fun z : ℂ => -z) s hm
    (differentiableAt_id.neg : DifferentiableAt ℂ (fun z : ℂ => -z) s)

/-! ## `ζ(s) = s/(s - 1) - s G(s)` -/

theorem natFloor_eq_sub_fract {t : ℝ} (ht : 0 ≤ t) : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
  have h2 : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht)]
  have h3 : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by exact_mod_cast h2
  rw [h3]
  unfold Int.fract
  ring

/-- **`ζ(s) = s/(s - 1) - s G(s)` for `Re s > 1`**, from Abel summation (`LSeries_eq_mul_integral`). -/
theorem riemannZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fracIntegral s := by
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k = (n : ℂ) := by
    intro n
    simp
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    show ‖∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖
    exact le_of_eq (by rw [hsum n, Real.rpow_one, one_mul, Complex.norm_natCast, Real.norm_natCast])
  have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hs
    (LSeriesSummable_one_iff.mpr hs) hO
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) one_pos
  have hB := integrableOn_fract_mul_cpow hs0
  have hcongr : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1))
      = ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hfl : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, natFloor_eq_sub_fract ht0.le, Complex.ofReal_sub]
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have e : -s = (1 : ℂ) + -(s + 1) := by ring
      rw [e, Complex.cpow_add _ _ htne, Complex.cpow_one]
    rw [hsum, hfl, sub_mul, hpow]
  unfold fracIntegral
  rw [← LSeries_one_eq_riemannZeta hs, hL, hcongr, integral_sub hA hB,
    integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) one_pos,
    Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring, div_neg, neg_div,
    neg_neg, mul_sub, mul_one_div]

/-- **The continuation step**: on a convex open set `U` in `Re s > 0` that avoids `s = 1` and meets
`Re s > 1`, `ζ(s) = s/(s - 1) - s G(s)`, by the identity theorem. -/
theorem riemannZeta_eq_on_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUre : ∀ s ∈ U, 0 < s.re) (hU1 : ∀ s ∈ U, s ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hz₀re : 1 < z₀.re) :
    ∀ s ∈ U, riemannZeta s = s / (s - 1) - s * fracIntegral s := by
  set H : ℂ → ℂ := fun s => riemannZeta s - (s / (s - 1) - s * fracIntegral s) with hH
  have hd : DifferentiableOn ℂ H U := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (hU1 s hs)
    have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta (hU1 s hs)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z / (z - 1)) s :=
      (differentiableAt_id : DifferentiableAt ℂ id s).div
        ((differentiableAt_id : DifferentiableAt ℂ id s).sub_const (1 : ℂ)) hs1
    have h3 : DifferentiableAt ℂ (fun z : ℂ => z * fracIntegral z) s :=
      (differentiableAt_id : DifferentiableAt ℂ id s).mul (differentiableAt_fracIntegral (hUre s hs))
    exact (h1.sub (h2.sub h3)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ H U := hd.analyticOnNhd hUo
  have h0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U := analyticOnNhd_const
  have hev : H =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
    have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀re
    filter_upwards [hV] with s hs
    simp only [hH]
    rw [riemannZeta_eq_of_one_lt_re hs, sub_self]
  have hEq := ha.eqOn_of_preconnected_of_eventuallyEq h0 hUc.isPreconnected hz₀ hev
  intro s hs
  have h := hEq hs
  simp only [hH] at h
  exact sub_eq_zero.mp h

/-- **`ζ(s) = s/(s - 1) - s G(s)` for `Re s > 0`, `|Im s| > 1/2`.** -/
theorem riemannZeta_eq_fracIntegral {s : ℂ} (hre : 0 < s.re) (him : 1 / 2 < |s.im|) :
    riemannZeta s = s / (s - 1) - s * fracIntegral s := by
  have hUo : ∀ c : ℝ, IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | c < z.im}) := fun c =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUo' : ∀ c : ℝ, IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < c}) := fun c =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  rcases lt_abs.mp him with h | h
  · refine riemannZeta_eq_on_convex (hUo (1 / 2))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt (1 / 2)))
      (fun z hz => hz.1) ?_ (z₀ := ⟨2, 1⟩) ⟨by show (0 : ℝ) < 2; norm_num,
        by show (1 / 2 : ℝ) < 1; norm_num⟩ (by show (1 : ℝ) < 2; norm_num) s ⟨hre, h⟩
    intro z hz h1
    have h2 : (1 / 2 : ℝ) < z.im := hz.2
    rw [h1, Complex.one_im] at h2
    norm_num at h2
  · refine riemannZeta_eq_on_convex (hUo' (-(1 / 2)))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt (-(1 / 2))))
      (fun z hz => hz.1) ?_ (z₀ := ⟨2, -1⟩) ⟨by show (0 : ℝ) < 2; norm_num,
        by show (-1 : ℝ) < -(1 / 2); norm_num⟩ (by show (1 : ℝ) < 2; norm_num) s
      ⟨hre, by show s.im < -(1 / 2); linarith⟩
    intro z hz h1
    have h2 : z.im < -(1 / 2 : ℝ) := hz.2
    rw [h1, Complex.one_im] at h2
    norm_num at h2

/-! ## The bound -/

/-- `‖ζ(s)‖ ≤ ‖s‖/‖s - 1‖ + ‖s‖/Re s` for `Re s > 0`, `|Im s| > 1/2`. -/
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hre : 0 < s.re) (him : 1 / 2 < |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_fracIntegral hre him]
  calc ‖s / (s - 1) - s * fracIntegral s‖
      ≤ ‖s / (s - 1)‖ + ‖s * fracIntegral s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖fracIntegral s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (1 / s.re) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_fracIntegral_le hre) (norm_nonneg s))
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by rw [mul_one_div]

/-- **`‖ζ(s)‖ ≤ 10(|Im s| + 2)` for `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`.** -/
theorem norm_riemannZeta_le_strip {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 4)
    (h3 : 1 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 10 * (|s.im| + 2) := by
  have hre : 0 < s.re := by linarith
  have hb := norm_riemannZeta_le_of_re_pos hre (by linarith)
  have hs : ‖s‖ ≤ 4 + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 4 + |s.im| := by rw [abs_of_pos hre]; linarith
  have hs1 : 1 ≤ ‖s - 1‖ := by
    calc (1 : ℝ) ≤ |s.im| := h3
      _ = |(s - 1).im| := by rw [Complex.sub_im, Complex.one_im, sub_zero]
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hA : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (norm_nonneg _) hs1
  have hB : ‖s‖ / s.re ≤ 4 * ‖s‖ := by
    rw [div_le_iff₀ hre]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg s)]
  linarith [abs_nonneg s.im]

/-- **`ZetaStripGrowthStatement` holds**, with `A = 10`, `K = 1`. -/
theorem zetaStripGrowth_holds : ZetaStripGrowthStatement :=
  ⟨10, 1, fun s h1 h2 h3 => by
    rw [pow_one]
    exact norm_riemannZeta_le_strip h1 h2 h3⟩

/-! ## Consequences for the backbone -/

/-- **The classical local zero count**, now a theorem (run 32's `localZeroCount_of_growth`). -/
theorem localZeroCount_holds : LocalZeroCountStatement :=
  localZeroCount_of_growth zetaStripGrowth_holds

/-- **G1 (`TruncationStatement`)**, now a theorem (run 31's `truncation_of_localCount`). -/
theorem truncation_holds : TruncationStatement :=
  truncation_of_localCount localZeroCount_holds

/-- **Chan's Lemma 3.7 on the truncations**, now a theorem (run 30's `chanLemma37_of_localCount`). -/
theorem chanLemma37_holds : ChanLemma37Statement :=
  chanLemma37_of_localCount localZeroCount_holds

/-- **The full zero sum exists** (`ZeroSumConvergesStatement`), from run 29's `zeroSumConverges_of_chan`. -/
theorem zeroSumConverges_holds : ZeroSumConvergesStatement :=
  zeroSumConverges_of_chan chanLemma37_holds

/-- **The growth bound for the full zero sum** (`ZeroSumBoundStatement`), from run 29's
`zeroSumBound_of_chan`. -/
theorem zeroSumBound_holds : ZeroSumBoundStatement :=
  zeroSumBound_of_chan chanLemma37_holds

/-- **`GMConverseStatement` from G2 alone.** -/
theorem gmConverse_of_g2 (hG2 : PrimesToFejerStatement) : GMConverseStatement :=
  gmConverse_of_growth_g2 zetaStripGrowth_holds hG2

/-- **The backbone with one named input**: for `0 < η < 1`, under RH (inside `FNearOne`), the
open hypothesis `AvgPairHyp η` and `PrimesToFejerStatement` (G2) give `F(α) = 1 + o(1)` uniformly
on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_g2 (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_growth_g2 zetaStripGrowth_holds hG2 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.measurable_fract_complex
#print axioms MPCClean.fracTail_measurable
#print axioms MPCClean.norm_fracTail_le_one
#print axioms MPCClean.norm_fract_mul_cpow
#print axioms MPCClean.fract_mul_rpow_le
#print axioms MPCClean.integrableOn_fract_mul_cpow
#print axioms MPCClean.norm_fracIntegral_le
#print axioms MPCClean.fracIntegral_eq_mellin
#print axioms MPCClean.fracTail_locallyIntegrableOn
#print axioms MPCClean.differentiableAt_fracIntegral
#print axioms MPCClean.natFloor_eq_sub_fract
#print axioms MPCClean.riemannZeta_eq_of_one_lt_re
#print axioms MPCClean.riemannZeta_eq_on_convex
#print axioms MPCClean.riemannZeta_eq_fracIntegral
#print axioms MPCClean.norm_riemannZeta_le_of_re_pos
#print axioms MPCClean.norm_riemannZeta_le_strip
#print axioms MPCClean.zetaStripGrowth_holds
#print axioms MPCClean.localZeroCount_holds
#print axioms MPCClean.truncation_holds
#print axioms MPCClean.chanLemma37_holds
#print axioms MPCClean.zeroSumConverges_holds
#print axioms MPCClean.zeroSumBound_holds
#print axioms MPCClean.gmConverse_of_g2
#print axioms MPCClean.fNearOne_of_avgPair_g2
