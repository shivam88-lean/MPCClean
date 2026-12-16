import Mathlib
import MPCClean.TruncationProof
import MPCClean.AtomTarget

/-!
# Run 32, angle 13 step 21: the local zero count from Jensen's formula and a growth bound

`LocalZeroCountStatement` (run 30) is the classical local count
`#{γ ∈ Γ T : u < γ ≤ u + 1} ≤ C log(|u| + 2)` on the zero data (Titchmarsh, *The Theory of the
Riemann Zeta-Function*, Thm 9.2, whose proof applies Jensen's formula on a disc). Here it is proved
from one named analytic input, a polynomial growth bound for `ζ` in the strip
`1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1` (`ZetaStripGrowthStatement`), together with Mathlib's Jensen formula
(`AnalyticOnNhd.circleAverage_log_norm`).

The argument, all proved here:

* `norm_riemannZeta_ge_of_re_eq_two`: `‖ζ(s)‖ ≥ 2 - π²/6 > 0` on `Re s = 2`, from the Dirichlet
  series: `|ζ(s)| ≥ 1 - ∑_{n≥2} n^{-2}`.
* `divisor_eq_analyticOrderNatAt`: Mathlib's divisor of an analytic function is its order of
  vanishing `analyticOrderNatAt`, the multiplicity used by the zero data.
* `jensen_count`: if `f` is analytic on a neighbourhood of the closed disc of radius `R` about `c`,
  `f(c) ≠ 0`, `‖f‖ ≤ M` on the circle of radius `R` (`M ≥ 1`) and `0 < r < R`, then the zeros in the
  closed disc of radius `r`, with multiplicity, number at most `(log M - log ‖f(c)‖)/log(R/r)`.
  This is Jensen's inequality, proved here from Mathlib's Jensen formula; Mathlib also states it
  with the divisor of the small disc (`AnalyticOnNhd.sum_divisor_le`).
* For `u ≥ 3` the disc of radius `7/4` about `c_u = 2 + i(u + 1/2)` avoids `s = 1`, its circle lies
  in `1/4 ≤ Re s ≤ 4`, `u - 5/4 ≤ Im s ≤ u + 9/4` (in fact `Re s ≤ 15/4`), and the disc of radius `8/5` contains the
  segment `1/2 + i(u, u + 1]`. Jensen with `R/r = 35/32` gives the block count
  `≤ (log A₁ + K log(u + 5) - log(2 - π²/6))/log(35/32) ≪ log(u + 2)`.
* For `u < 3` the block lies in `(0, 4]`, so its count is at most `#Γ(4)`.
* `localZeroCount_of_growth`: `ZetaStripGrowthStatement → LocalZeroCountStatement`, and the
  backbone `fNearOne_of_avgPair_growth_g2` with inputs `ZetaStripGrowthStatement` and
  `PrimesToFejerStatement` (G2), besides RH and `AvgPairHyp η`.

This swaps one classical input (`LocalZeroCountStatement`) for a more elementary one
(`ZetaStripGrowthStatement`). Run 33 proves `ZetaStripGrowthStatement` (`ZetaGrowth.lean`), so
`LocalZeroCountStatement` is a theorem (`localZeroCount_holds`). Classical and only formalized here;
nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology

namespace MPCClean

/-! ## `ζ` on the line `Re s = 2` -/

theorem norm_one_div_natCast_cpow_of_re_eq_two {s : ℂ} (hs : s.re = 2) (n : ℕ) :
    ‖(1 : ℂ) / (n : ℂ) ^ s‖ = 1 / (n : ℝ) ^ 2 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Complex.zero_cpow hs0]
  · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn, hs, Real.rpow_two]

/-- **`‖ζ(s)‖ ≥ 2 - π²/6` on `Re s = 2`**, from `ζ(s) = ∑ n^{-s}`: the term `n = 1` is `1` and the
rest has norm at most `∑_{n≥2} n^{-2} = π²/6 - 1`. -/
theorem norm_riemannZeta_ge_of_re_eq_two {s : ℂ} (hs : s.re = 2) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have hsre : 1 < s.re := by rw [hs]; norm_num
  have hnorm : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ s‖ = 1 / (n : ℝ) ^ 2 :=
    norm_one_div_natCast_cpow_of_re_eq_two hs
  have hR : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsumN : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) := by
    have e : (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) = fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
      funext hnorm
    rw [e]
    exact hR.summable
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := hsumN.of_norm
  have hz : riemannZeta s = 1 + ∑' n : ℕ, (if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hsre, hsum.tsum_eq_add_tsum_ite 1]
    simp
  rw [hz]
  have hite : ∀ n : ℕ, ‖if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖
      = if n = 1 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 := by
    intro n
    split_ifs
    · simp
    · exact hnorm n
  have hsumI : Summable (fun n : ℕ => if n = 1 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hR.summable
    · split_ifs
      · exact le_rfl
      · positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hsumI' : Summable (fun n : ℕ => ‖if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖) := by
    have e : (fun n : ℕ => ‖if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖)
        = fun n : ℕ => if n = 1 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 := funext hite
    rw [e]
    exact hsumI
  have e1 : Real.pi ^ 2 / 6 = 1 + ∑' n : ℕ, if n = 1 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 := by
    rw [← hR.tsum_eq, hR.summable.tsum_eq_add_tsum_ite 1]
    norm_num
  have hXle : ‖∑' n : ℕ, if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖
      ≤ Real.pi ^ 2 / 6 - 1 := by
    calc ‖∑' n : ℕ, if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖
        ≤ ∑' n : ℕ, ‖if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsumI'
      _ = ∑' n : ℕ, if n = 1 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 := tsum_congr hite
      _ = Real.pi ^ 2 / 6 - 1 := by linarith
  have htri := norm_sub_le ((1 : ℂ) + ∑' n : ℕ, if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s)
    (∑' n : ℕ, if n = 1 then (0 : ℂ) else 1 / (n : ℂ) ^ s)
  rw [add_sub_cancel_right, norm_one] at htri
  linarith

/-- `2 - π²/6 > 0` (as `π < 3.15`), and `2 - π²/6 ≤ 1` (as `π > 3`). -/
theorem two_sub_pi_sq_div_six_pos : 0 < 2 - Real.pi ^ 2 / 6 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

theorem two_sub_pi_sq_div_six_le_one : 2 - Real.pi ^ 2 / 6 ≤ 1 := by
  have h := Real.pi_gt_three
  nlinarith

/-! ## Jensen's inequality from Mathlib's Jensen formula -/

/-- The divisor of an analytic function is its order of vanishing. -/
theorem divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq]
  by_cases htop : analyticOrderAt f z = ⊤
  · simp [analyticOrderNatAt, htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    simp [analyticOrderNatAt, ← hn]

/-- **Jensen's inequality (zero count in a disc).** If `f` is analytic on a neighbourhood of the
closed disc `|z - c| ≤ R`, `f(c) ≠ 0`, `‖f‖ ≤ M` on the circle `|z - c| = R` with `M ≥ 1`, and
`0 < r < R`, then for every finite set `S` of points in the closed disc `|z - c| ≤ r`,
`(∑_{z∈S} ord_z f) · log(R/r) ≤ log M - log ‖f(c)‖`. From Mathlib's Jensen formula
`AnalyticOnNhd.circleAverage_log_norm`. -/
theorem jensen_count {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hfc : f c ≠ 0) (hM1 : 1 ≤ M)
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ Metric.closedBall c r) :
    (∑ z ∈ S, (analyticOrderNatAt f z : ℝ)) * Real.log (R / r)
      ≤ Real.log M - Real.log ‖f c‖ := by
  classical
  have hR0 : 0 < R := hr.trans hrR
  have habs : |R| = R := abs_of_pos hR0
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) := by rw [habs]; exact hf
  have hJ := hf'.circleAverage_log_norm hfc
  rw [habs] at hJ
  -- the circle average is at most `log M`
  have hup : Real.circleAverage (fun x => Real.log ‖f x‖) c R ≤ Real.log M := by
    by_cases hint : CircleIntegrable (fun x => Real.log ‖f x‖) c R
    · apply Real.circleAverage_mono_on_of_le_circle hint
      intro x hx
      rw [habs] at hx
      rcases (norm_nonneg (f x)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]
        exact Real.log_nonneg hM1
      · exact Real.log_le_log hpos (hM x hx)
    · rw [Real.circleAverage.integral_undef hint]
      exact Real.log_nonneg hM1
  -- the divisor, explicitly
  have hDval : ∀ u, MeromorphicOn.divisor f (Metric.closedBall c R) u
      = if u ∈ Metric.closedBall c R then (analyticOrderNatAt f u : ℤ) else 0 := by
    intro u
    split_ifs with hu
    · exact divisor_eq_analyticOrderNatAt hf hu
    · rw [MeromorphicOn.divisor_def]
      simp [hu]
  have hlog_nonneg : ∀ u ∈ Metric.closedBall c R, 0 ≤ Real.log (R * ‖c - u‖⁻¹) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hu
    rcases (norm_nonneg (c - u)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · apply Real.log_nonneg
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact hu
  set g : ℂ → ℝ := fun u =>
    (MeromorphicOn.divisor f (Metric.closedBall c R) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) with hg
  have hg_nonneg : ∀ u, 0 ≤ g u := by
    intro u
    simp only [hg]
    rw [hDval u]
    split_ifs with hu
    · push_cast
      exact mul_nonneg (Nat.cast_nonneg _) (hlog_nonneg u hu)
    · simp
  have hterm : ∀ z ∈ S, (analyticOrderNatAt f z : ℝ) * Real.log (R / r) ≤ g z := by
    intro z hz
    have hzr := hS z hz
    have hzR : z ∈ Metric.closedBall c R := Metric.closedBall_subset_closedBall hrR.le hzr
    simp only [hg]
    rw [hDval z, if_pos hzR]
    push_cast
    rcases eq_or_ne z c with hzc | hzc
    · have h0 : analyticOrderNatAt f z = 0 := by
        rw [hzc]
        have hz0 : analyticOrderAt f c = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hfc)
        simp [analyticOrderNatAt, hz0]
      rw [h0]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      apply Real.log_le_log (div_pos hR0 hr)
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hzr
      have hpos : 0 < ‖c - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc.symm)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hR0.le hpos hzr
  have hDfin : (Function.support (MeromorphicOn.divisor f (Metric.closedBall c R))).Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hgfin : (Function.support g).Finite := by
    apply hDfin.subset
    intro u hu
    rw [Function.mem_support] at hu ⊢
    intro h0
    apply hu
    simp only [hg, h0, Int.cast_zero, zero_mul]
  have hsum_le : ∑ z ∈ S, g z ≤ ∑ᶠ u, g u := by
    rw [finsum_eq_sum_of_support_subset g (s := S ∪ hgfin.toFinset) ?_]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun u _ _ => hg_nonneg u)
    · intro u hu
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hu
  have hlower : (∑ z ∈ S, (analyticOrderNatAt f z : ℝ)) * Real.log (R / r) ≤ ∑ᶠ u, g u := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum hterm).trans hsum_le
  have hJ' : Real.circleAverage (fun x => Real.log ‖f x‖) c R
      = ∑ᶠ u, g u + Real.log ‖f c‖ := hJ
  linarith [hJ', hup, hlower]

/-! ## The disc about `2 + i(u + 1/2)` -/

/-- The centre `2 + i(u + 1/2)` of the Jensen disc for the block `(u, u + 1]`. -/
noncomputable def jensenCenter (u : ℝ) : ℂ := ⟨2, u + 1 / 2⟩

theorem jensenCenter_re (u : ℝ) : (jensenCenter u).re = 2 := rfl

theorem jensenCenter_im (u : ℝ) : (jensenCenter u).im = u + 1 / 2 := rfl

theorem critPt_re (γ : ℝ) : (critPt γ).re = 1 / 2 := by
  norm_num [critPt, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

theorem critPt_im (γ : ℝ) : (critPt γ).im = γ := by
  norm_num [critPt, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

/-- The segment `1/2 + i(u, u + 1]` lies in the closed disc of radius `8/5` about
`2 + i(u + 1/2)` (its points are at distance at most `√10/2 < 8/5`). -/
theorem critPt_mem_closedBall {u γ : ℝ} (h1 : u < γ) (h2 : γ ≤ u + 1) :
    critPt γ ∈ Metric.closedBall (jensenCenter u) (8 / 5) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : (critPt γ - jensenCenter u).re = -3 / 2 := by
    rw [Complex.sub_re, critPt_re, jensenCenter_re]
    norm_num
  have him : (critPt γ - jensenCenter u).im = γ - (u + 1 / 2) := by
    rw [Complex.sub_im, critPt_im, jensenCenter_im]
  have hsq : ‖critPt γ - jensenCenter u‖ ^ 2 ≤ (8 / 5) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]
  nlinarith [norm_nonneg (critPt γ - jensenCenter u)]

/-- The circle of radius `7/4` about `2 + i(u + 1/2)` lies in `1/4 ≤ Re s ≤ 4`,
`u - 5/4 ≤ Im s ≤ u + 9/4`. -/
theorem sphere_jensenCenter_bounds {u : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (jensenCenter u) (7 / 4)) :
    1 / 4 ≤ z.re ∧ z.re ≤ 4 ∧ u - 5 / 4 ≤ z.im ∧ z.im ≤ u + 9 / 4 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm (z - jensenCenter u)
  have him := Complex.abs_im_le_norm (z - jensenCenter u)
  rw [hz, Complex.sub_re, jensenCenter_re] at hre
  rw [hz, Complex.sub_im, jensenCenter_im] at him
  rw [abs_le] at hre him
  refine ⟨by linarith [hre.1], by linarith [hre.2], by linarith [him.1], by linarith [him.2]⟩

/-- For `u ≥ 3` the closed disc of radius `7/4` about `2 + i(u + 1/2)` avoids the pole `s = 1`. -/
theorem closedBall_jensenCenter_subset {u : ℝ} (hu : 3 ≤ u) :
    Metric.closedBall (jensenCenter u) (7 / 4) ⊆ ({1}ᶜ : Set ℂ) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him := Complex.abs_im_le_norm (z - jensenCenter u)
  rw [Complex.sub_im, jensenCenter_im] at him
  have hpos : 0 < z.im := by
    have := (abs_le.mp (him.trans hz)).1
    linarith
  rw [Set.mem_compl_singleton_iff]
  intro h
  rw [h, Complex.one_im] at hpos
  exact lt_irrefl 0 hpos

/-! ## Block counts as sums of orders -/

/-- The block count is at most the sum of the orders of `ζ` at the points `1/2 + iγ` of the block. -/
theorem blockCount_le_sum_order {T : ℝ} {s : Multiset ℝ} (hs : IsCriticalOrdinates T s) (u : ℝ) :
    (blockCount s u : ℝ) ≤ ∑ z ∈ (s.filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset.image critPt,
      (analyticOrderNatAt riemannZeta z : ℝ) := by
  rw [Finset.sum_image (fun x _ y _ h => critPt_injective h)]
  have hcard : (blockCount s u : ℝ) = ∑ γ ∈ (s.filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset,
      ((s.filter (fun γ => u < γ ∧ γ ≤ u + 1)).count γ : ℝ) := by
    unfold blockCount
    exact_mod_cast (Multiset.toFinset_sum_count_eq (s.filter (fun γ => u < γ ∧ γ ≤ u + 1))).symm
  rw [hcard]
  apply Finset.sum_le_sum
  intro γ hγ
  have hp : u < γ ∧ γ ≤ u + 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hγ)).2
  rw [Multiset.count_filter_of_pos (p := fun x => u < x ∧ x ≤ u + 1) (a := γ) hp, hs γ]
  unfold critOrder
  split_ifs
  · exact le_rfl
  · exact_mod_cast Nat.zero_le _

/-- A block `(u, u + 1]` with `u + 1 ≤ U` holds at most `#Γ(U)` points. -/
theorem blockCount_le_card {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {T u U : ℝ} (hu : u + 1 ≤ U) : blockCount (Γ T) u ≤ (Γ U).card := by
  unfold blockCount
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro γ
  rw [Multiset.count_filter, hΓ T γ, hΓ U γ]
  split_ifs with hp
  · unfold critOrder
    by_cases h1 : 0 < γ ∧ γ ≤ T
    · rw [if_pos h1, if_pos ⟨h1.1, hp.2.trans hu⟩]
    · rw [if_neg h1]
      exact Nat.zero_le _
  · exact Nat.zero_le _

/-! ## The growth input and the local count -/

/-- STATEMENT of a classical bound: `ζ` grows at most polynomially in the strip
`1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`. Known: from `ζ(s) = s/(s - 1) - s ∫₁^∞ {x} x^{-s-1} dx`
(`Re s > 0`; Titchmarsh, *The Theory of the Riemann Zeta-Function*, §2.1 and §3.5;
Montgomery–Vaughan, *Multiplicative Number Theory I*, §1.3) one gets
`|ζ(s)| ≤ |s|/|s - 1| + |s|/Re s ≤ 5(|Im s| + 4) ≤ 10(|Im s| + 2)`, so `A = 10`, `K = 1` work.
Not proved in this file (Mathlib v4.36 has no growth bound for `riemannZeta` in vertical strips);
run 33 proves it with `A = 10`, `K = 1` (`zetaStripGrowth_holds`, `ZetaGrowth.lean`). -/
def ZetaStripGrowthStatement : Prop :=
  ∃ A : ℝ, ∃ K : ℕ, ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ A * (|s.im| + 2) ^ K

/-- **`LocalZeroCountStatement` from the growth bound**, by Jensen's inequality on the disc of
radius `7/4` about `2 + i(u + 1/2)` for `u ≥ 3`, and the finite count `#Γ(4)` for `u < 3`. -/
theorem localZeroCount_of_growth (hG : ZetaStripGrowthStatement) : LocalZeroCountStatement := by
  obtain ⟨A, K, hA⟩ := hG
  intro Γ hΓ
  have hm₀pos := two_sub_pi_sq_div_six_pos
  have hm₀le := two_sub_pi_sq_div_six_le_one
  have hL₀pos : 0 < Real.log ((7 / 4) / (8 / 5)) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max ((Real.log (max A 1) - Real.log (2 - Real.pi ^ 2 / 6) + 2 * K)
      / Real.log ((7 / 4) / (8 / 5))) (((Γ 4).card : ℝ) / Real.log 2), fun T u => ?_⟩
  by_cases hu : 3 ≤ u
  · have hu0 : 0 ≤ u := by linarith
    have hcount := blockCount_le_sum_order (hΓ T) u
    have hf : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (jensenCenter u) (7 / 4)) :=
      riemannZeta_analyticOnNhd.mono (closedBall_jensenCenter_subset hu)
    have hzc : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (jensenCenter u)‖ :=
      norm_riemannZeta_ge_of_re_eq_two rfl
    have hfc : riemannZeta (jensenCenter u) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hzc
      linarith
    have hA₁ : 1 ≤ max A 1 := le_max_right _ _
    have hpow1 : 1 ≤ (u + 5) ^ K := one_le_pow₀ (by linarith)
    have hM1 : 1 ≤ max A 1 * (u + 5) ^ K := one_le_mul_of_one_le_of_one_le hA₁ hpow1
    have hMb : ∀ z ∈ Metric.sphere (jensenCenter u) (7 / 4),
        ‖riemannZeta z‖ ≤ max A 1 * (u + 5) ^ K := by
      intro z hz
      obtain ⟨hr1, hr2, hi1, hi2⟩ := sphere_jensenCenter_bounds hz
      have him0 : 0 ≤ z.im := by linarith
      have habs : |z.im| = z.im := abs_of_nonneg him0
      have h := hA z hr1 hr2 (by rw [habs]; linarith)
      rw [habs] at h
      calc ‖riemannZeta z‖ ≤ A * (z.im + 2) ^ K := h
        _ ≤ max A 1 * (z.im + 2) ^ K :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) K)
        _ ≤ max A 1 * (u + 5) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) K)
              (by linarith)
    have hSball : ∀ z ∈ ((Γ T).filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset.image critPt,
        z ∈ Metric.closedBall (jensenCenter u) (8 / 5) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      have hp := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hγ)).2
      exact critPt_mem_closedBall hp.1 hp.2
    have hJ := jensen_count (by norm_num : (0 : ℝ) < 8 / 5) (by norm_num : (8 / 5 : ℝ) < 7 / 4)
      hf hfc hM1 hMb _ hSball
    have hlogM : Real.log (max A 1 * (u + 5) ^ K) = Real.log (max A 1) + K * Real.log (u + 5) := by
      rw [Real.log_mul (ne_of_gt (by linarith : (0 : ℝ) < max A 1)) (pow_pos (by linarith) K).ne',
        Real.log_pow]
    rw [hlogM] at hJ
    have hlogc : Real.log (2 - Real.pi ^ 2 / 6) ≤ Real.log ‖riemannZeta (jensenCenter u)‖ :=
      Real.log_le_log hm₀pos hzc
    have hlog5 : Real.log (u + 5) ≤ 2 * Real.log (u + 2) := by
      have e : Real.log ((u + 2) ^ 2) = 2 * Real.log (u + 2) := by
        rw [Real.log_pow]
        norm_num
      rw [← e]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hlog1 : 1 ≤ Real.log (u + 2) := by
      have he := Real.exp_one_lt_d9
      have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ u + 2 by linarith)
      rw [Real.log_exp] at h
      exact h
    have hA₁log : 0 ≤ Real.log (max A 1) := Real.log_nonneg hA₁
    have hm₀log : Real.log (2 - Real.pi ^ 2 / 6) ≤ 0 := Real.log_nonpos hm₀pos.le hm₀le
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : (K : ℝ) * Real.log (u + 5) ≤ K * (2 * Real.log (u + 2)) :=
      mul_le_mul_of_nonneg_left hlog5 hK
    have e2 : 0 ≤ (Real.log (max A 1) - Real.log (2 - Real.pi ^ 2 / 6)) * (Real.log (u + 2) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hsum_le : (∑ z ∈ ((Γ T).filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset.image critPt,
        (analyticOrderNatAt riemannZeta z : ℝ))
        ≤ (Real.log (max A 1) - Real.log (2 - Real.pi ^ 2 / 6) + 2 * K)
            / Real.log ((7 / 4) / (8 / 5)) * Real.log (u + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL₀pos]
      linarith [hJ, hlogc, e1, e2]
    have habsu : |u| = u := abs_of_nonneg hu0
    rw [habsu]
    calc (blockCount (Γ T) u : ℝ)
        ≤ ∑ z ∈ ((Γ T).filter (fun γ => u < γ ∧ γ ≤ u + 1)).toFinset.image critPt,
            (analyticOrderNatAt riemannZeta z : ℝ) := hcount
      _ ≤ (Real.log (max A 1) - Real.log (2 - Real.pi ^ 2 / 6) + 2 * K)
            / Real.log ((7 / 4) / (8 / 5)) * Real.log (u + 2) := hsum_le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith))
  · push_neg at hu
    have hb := blockCount_le_card hΓ (T := T) (u := u) (U := 4) (by linarith)
    have hlogu : Real.log 2 ≤ Real.log (|u| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg u])
    have hC₂ : (0 : ℝ) ≤ ((Γ 4).card : ℝ) / Real.log 2 := div_nonneg (Nat.cast_nonneg _) hlog2.le
    calc (blockCount (Γ T) u : ℝ) ≤ ((Γ 4).card : ℝ) := by exact_mod_cast hb
      _ = ((Γ 4).card : ℝ) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ ((Γ 4).card : ℝ) / Real.log 2 * Real.log (|u| + 2) :=
          mul_le_mul_of_nonneg_left hlogu hC₂
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.log_nonneg (by linarith [abs_nonneg u]))

/-- **`GMConverseStatement` from the growth bound and G2.** -/
theorem gmConverse_of_growth_g2 (hG : ZetaStripGrowthStatement) (hG2 : PrimesToFejerStatement) :
    GMConverseStatement :=
  gmConverse_of_lzc_g2 (localZeroCount_of_growth hG) hG2

/-- **The backbone with two named inputs**: under RH (inside `FNearOne`), the open hypothesis
`AvgPairHyp η`, `ZetaStripGrowthStatement` (unconditional, classical) and `PrimesToFejerStatement`
(G2) give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_growth_g2 (hG : ZetaStripGrowthStatement)
    (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_lzc_g2 (localZeroCount_of_growth hG) hG2 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.norm_one_div_natCast_cpow_of_re_eq_two
#print axioms MPCClean.norm_riemannZeta_ge_of_re_eq_two
#print axioms MPCClean.two_sub_pi_sq_div_six_pos
#print axioms MPCClean.two_sub_pi_sq_div_six_le_one
#print axioms MPCClean.divisor_eq_analyticOrderNatAt
#print axioms MPCClean.jensen_count
#print axioms MPCClean.critPt_re
#print axioms MPCClean.critPt_im
#print axioms MPCClean.critPt_mem_closedBall
#print axioms MPCClean.sphere_jensenCenter_bounds
#print axioms MPCClean.closedBall_jensenCenter_subset
#print axioms MPCClean.blockCount_le_sum_order
#print axioms MPCClean.blockCount_le_card
#print axioms MPCClean.localZeroCount_of_growth
#print axioms MPCClean.gmConverse_of_growth_g2
#print axioms MPCClean.fNearOne_of_avgPair_growth_g2
