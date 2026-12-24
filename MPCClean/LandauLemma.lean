import Mathlib
import MPCClean.LandauZeroFree
import MPCClean.LocalCount
import MPCClean.PsiOneLimit

/-!
# Angle 13 step 41 (run 51): Landau's lemma, and Ingham's formula for `ψ₁` without stated inputs

`LandauLemmaStatement` (stated in `PsiOneHorizontal.lean`, run 49; Montgomery–Vaughan,
*Multiplicative Number Theory I*, Lemma 6.3; Titchmarsh, *The Theory of the Riemann
Zeta-Function*, §3.9) was the last stated input of the contour shift behind Ingham's explicit
formula for `ψ₁` (`psiOneExplicit_of_landau`, `PsiOneLimit.lean`). Run 50 proved its zero-free
case (`norm_logDeriv_le_of_zeroFree`, `LandauZeroFree.lean`). This file divides out the zeros and
proves the statement.

Notation: `f` is analytic on a neighbourhood of `closedBall z₀ r`, `f z₀ ≠ 0`,
`‖f‖ ≤ M ‖f z₀‖` there, `0 < δ < 1/2`, `Z` is the finite set of zeros in
`closedBall z₀ ((1 - δ) r)`, `m_ρ = analyticOrderNatAt f ρ` and `N = ∑_{ρ∈Z} m_ρ`.

* **L1a, finite orders.** The closed ball is connected and the order of `f` at `z₀` is `0`, so the
  order is finite at every point of the ball (Mathlib's
  `AnalyticOnNhd.exists_analyticOrderAt_ne_top_iff_forall`).
* **L1b, dividing out one zero** (`exists_eq_sub_pow_mul`). For `f` analytic at every point of
  `U`, `ρ ∈ U` and a finite order `n` at `ρ`, there is `g` analytic at every point of `U` with
  `g ρ ≠ 0` and `f z = (z - ρ)^n g z` for every `z`: `g = f/(z - ρ)^n` off `ρ`, and at `ρ` the
  value of the local factor from `AnalyticAt.analyticOrderAt_eq_natCast`. The orders of `g` and
  `f` agree off `ρ` (`analyticOrderAt_eq_of_mul`).
* **L1b, all zeros** (`exists_eq_prod_mul`). Finset induction gives
  `f = (∏_{ρ∈Z} (z - ρ)^{m_ρ}) F` with `F` analytic at every point of the closed ball, `F ρ ≠ 0`
  on `Z`, and the orders of `F` and `f` equal off `Z`; so `F` has no zeros in
  `closedBall z₀ ((1 - δ) r)`.
* **L2, the maximum principle.** On `|w - z₀| = r`, `|w - ρ| ≥ δ r` for `ρ ∈ Z`, so
  `‖F w‖ ≤ M ‖f z₀‖/(δ r)^N`, and by the maximum modulus principle on the whole closed ball.
  With `‖f z₀‖ ≤ ((1 - δ) r)^N ‖F z₀‖`, `‖F‖ ≤ M ((1 - δ)/δ)^N ‖F z₀‖` on
  `ball z₀ ((1 - δ) r)`.
* **L5, Jensen.** Run 32's `jensen_count` for `f/f(z₀)` (circle bound `M ≥ 1`, radii
  `(1 - δ) r < r`) gives `N log(1/(1 - δ)) ≤ log M`.
* **Assembly** (`landauLemma_holds`). Run 50's lemma for `F` on `ball z₀ ((1 - δ) r)` with inner
  radius `(1 - 2δ) r`, and `logDeriv f = ∑ m_ρ/(z - ρ) + logDeriv F` where `f z ≠ 0`
  (`logDeriv_mul`, `logDeriv_fun_pow` and a Finset induction, `logDeriv_prod_sub_pow`), give
  `‖f'/f(z) - ∑_{ρ∈Z} m_ρ/(z - ρ)‖ ≤ C log M` for `|z - z₀| ≤ (1 - 2δ) r`, with
  `C = 8 (1 - δ) r/(δ r)² · (1 + log((1 - δ)/δ)/log(r/((1 - δ) r)))`.

So `PsiOneExplicitStatement` and `VonKochStatement` hold (`psiOneExplicit_holds`,
`vonKoch_holds`; both are stated under RH), and the backbone needs RH,
`ExplicitFormulaLemmaStatement`, `SaffariVaughanBoundStatement` and the open hypothesis
`AvgPairHyp η` (`fNearOne_of_avgPair_ef_sv`).

Everything here is classical (Titchmarsh §3.9; Montgomery–Vaughan Lemma 6.3; the Strong PNT
project's blueprint has a formalized version on the unit disc with a Blaschke-type factor), only
formalized here. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology

namespace MPCClean

/-! ## Orders of products -/

/-- If `f = p g` pointwise, `p` and `g` are analytic at `u` and `p u ≠ 0`, then `f` and `g` have
the same order at `u`. -/
theorem analyticOrderAt_eq_of_mul {f p g : ℂ → ℂ} {u : ℂ} (hfac : ∀ z, f z = p z * g z)
    (hp : AnalyticAt ℂ p u) (hpu : p u ≠ 0) (hg : AnalyticAt ℂ g u) :
    analyticOrderAt f u = analyticOrderAt g u := by
  have hfeq : f = p * g := funext fun z => hfac z
  rw [hfeq, analyticOrderAt_mul hp hg, analyticOrderAt_eq_zero.mpr (Or.inr hpu), zero_add]

/-- A nonzero constant multiple has the same order. -/
theorem analyticOrderAt_const_mul_eq {f : ℂ → ℂ} {u c : ℂ} (hf : AnalyticAt ℂ f u)
    (hc : c ≠ 0) : analyticOrderAt (fun w => c * f w) u = analyticOrderAt f u :=
  analyticOrderAt_eq_of_mul (p := fun _ => c) (g := f) (fun _ => rfl) analyticAt_const hc hf

/-! ## L1b: dividing out the zeros -/

/-- **L1b, one zero.** If `f` is analytic at every point of `U`, `ρ ∈ U` and the order of `f` at
`ρ` is finite, there is `g` analytic at every point of `U` with `g ρ ≠ 0` and
`f z = (z - ρ)^{m} g z` for every `z`, where `m = analyticOrderNatAt f ρ`. -/
theorem exists_eq_sub_pow_mul {f : ℂ → ℂ} {U : Set ℂ} {ρ : ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hρ : ρ ∈ U) (htop : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g ρ ≠ 0 ∧
      ∀ z, f z = (z - ρ) ^ analyticOrderNatAt f ρ * g z := by
  classical
  have hord : analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt htop).symm
  obtain ⟨g₀, hg₀, hg₀0, hfg⟩ := (hf ρ hρ).analyticOrderAt_eq_natCast.mp hord
  obtain ⟨g, hgρ, hgne⟩ : ∃ g : ℂ → ℂ, g ρ = g₀ ρ ∧
      ∀ z, z ≠ ρ → g z = f z / (z - ρ) ^ analyticOrderNatAt f ρ :=
    ⟨fun z => if z = ρ then g₀ ρ else f z / (z - ρ) ^ analyticOrderNatAt f ρ, if_pos rfl,
      fun z hz => if_neg hz⟩
  have hfact : ∀ z, f z = (z - ρ) ^ analyticOrderNatAt f ρ * g z := by
    intro z
    by_cases hz : z = ρ
    · rw [hz, hgρ]
      have h1 := hfg.self_of_nhds
      rw [smul_eq_mul] at h1
      exact h1
    · rw [hgne z hz, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  have hev : g₀ =ᶠ[𝓝 ρ] g := by
    filter_upwards [hfg] with z hz
    by_cases hzρ : z = ρ
    · rw [hzρ, hgρ]
    · rw [hgne z hzρ, hz, smul_eq_mul,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hzρ))]
  refine ⟨g, fun z hz => ?_, by rw [hgρ]; exact hg₀0, hfact⟩
  by_cases hzρ : z = ρ
  · rw [hzρ]
    exact hg₀.congr hev
  · have hp : AnalyticAt ℂ (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt f ρ) z :=
      (analyticAt_id.sub analyticAt_const).pow _
    have hq : AnalyticAt ℂ (fun w => f w / (w - ρ) ^ analyticOrderNatAt f ρ) z :=
      (hf z hz).div hp (pow_ne_zero _ (sub_ne_zero.mpr hzρ))
    apply hq.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hzρ)]
      with w hw
    exact (hgne w (Set.mem_compl_singleton_iff.mp hw)).symm

/-- **L1b, all zeros.** If `f` is analytic at every point of `U` with finite order at every point
of `U`, and `Z ⊆ U` is finite, there is `F` analytic at every point of `U` with `F ρ ≠ 0` for
`ρ ∈ Z`, the same order as `f` at every point of `U \ Z`, and
`f z = (∏_{ρ∈Z} (z - ρ)^{m_ρ}) F z` for every `z`, `m_ρ = analyticOrderNatAt f ρ`. -/
theorem exists_eq_prod_mul {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (htop : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ U) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ (∀ ρ ∈ Z, F ρ ≠ 0) ∧
      (∀ u ∈ U, u ∉ Z → analyticOrderAt F u = analyticOrderAt f u) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * F z := by
  classical
  revert hZ
  refine Finset.induction_on Z ?_ ?_
  · intro _
    refine ⟨f, hf, fun ρ hρ => by simp at hρ, fun _ _ _ => rfl, fun z => ?_⟩
    rw [Finset.prod_empty, one_mul]
  · intro a s ha ih hZ
    obtain ⟨F, hFa, hFne, hFord, hFfac⟩ := ih fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ)
    have haU : a ∈ U := hZ a (Finset.mem_insert_self a s)
    have hordFa : analyticOrderAt F a = analyticOrderAt f a := hFord a haU ha
    have hnat : analyticOrderNatAt F a = analyticOrderNatAt f a := by
      unfold analyticOrderNatAt
      rw [hordFa]
    obtain ⟨G, hGa, hGne, hGfac⟩ :=
      exists_eq_sub_pow_mul hFa haU (by rw [hordFa]; exact htop a haU)
    refine ⟨G, hGa, fun ρ hρ => ?_, fun u hu hus => ?_, fun z => ?_⟩
    · rcases Finset.mem_insert.mp hρ with h | h
      · rw [h]
        exact hGne
      · intro hG0
        apply hFne ρ h
        rw [hGfac ρ, hG0, mul_zero]
    · have hua : u ≠ a := fun h => hus (by rw [h]; exact Finset.mem_insert_self a s)
      have hus' : u ∉ s := fun h => hus (Finset.mem_insert_of_mem h)
      rw [← hFord u hu hus']
      exact (analyticOrderAt_eq_of_mul (p := fun w => (w - a) ^ analyticOrderNatAt F a) hGfac
        ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.mpr hua))
        (hGa u hu)).symm
    · rw [Finset.prod_insert ha, hFfac z, hGfac z, hnat]
      ring

/-- The polynomial `∏_{ρ∈Z} (w - ρ)^{m ρ}` is differentiable. -/
theorem differentiable_prod_sub_pow (Z : Finset ℂ) (m : ℂ → ℕ) :
    Differentiable ℂ (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) := by
  classical
  refine Finset.induction_on Z ?_ ?_
  · simp only [Finset.prod_empty]
    exact differentiable_const 1
  · intro a s ha ih
    have h : (fun w => ∏ ρ ∈ insert a s, (w - ρ) ^ m ρ) =
        fun w => (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ := by
      funext w
      rw [Finset.prod_insert ha]
    rw [h]
    exact ((differentiable_id.sub_const a).pow (m a)).mul ih

/-- `logDeriv` of `(w - ρ)^m` is `m/(z - ρ)`. -/
theorem logDeriv_sub_pow (ρ z : ℂ) (m : ℕ) :
    logDeriv (fun w => (w - ρ) ^ m) z = m / (z - ρ) := by
  have hd : HasDerivAt (fun w : ℂ => w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
  have h1 : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
    rw [logDeriv_apply, hd.deriv]
  have h2 : logDeriv (fun w : ℂ => (w - ρ) ^ m) z = m * logDeriv (fun w : ℂ => w - ρ) z :=
    logDeriv_fun_pow hd.differentiableAt m
  rw [h2, h1, mul_one_div]

/-- `∏ f ≤ ∏ g` when `0 ≤ f ≤ g` on `s`, for a finite set of complex numbers (as
`prod_le_prod_of_nonneg` in `SingSeriesMean.lean`; Mathlib's `Finset.prod_le_prod` is now the
ordered-monoid version). -/
theorem prod_le_prod_of_nonneg_cpx (s : Finset ℂ) (f g : ℂ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  revert h0 h1
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih h0 h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h0 a (Finset.mem_insert_self a s)
    have hfga := h1 a (Finset.mem_insert_self a s)
    have hf : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hfg := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := hfa.trans hfga
    nlinarith [mul_le_mul_of_nonneg_left hfg hga, mul_le_mul_of_nonneg_right hfga hf]

/-- `logDeriv` of `∏_{ρ∈Z} (w - ρ)^{m ρ}` at `z ∉ Z` is `∑_{ρ∈Z} m ρ/(z - ρ)`. -/
theorem logDeriv_prod_sub_pow (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) (hz : ∀ ρ ∈ Z, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  classical
  revert hz
  refine Finset.induction_on Z ?_ ?_
  · intro _
    have h : (fun w : ℂ => ∏ ρ ∈ (∅ : Finset ℂ), (w - ρ) ^ m ρ) = fun _ => 1 := by
      funext w
      rw [Finset.prod_empty]
    rw [h, Finset.sum_empty, logDeriv_apply, deriv_const, zero_div]
  · intro a s ha ih hz
    have hza : z ≠ a := hz a (Finset.mem_insert_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ => hz ρ (Finset.mem_insert_of_mem hρ)
    have h : (fun w => ∏ ρ ∈ insert a s, (w - ρ) ^ m ρ) =
        fun w => (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ := by
      funext w
      rw [Finset.prod_insert ha]
    have h1 : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have h2 : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hmul : logDeriv (fun w => (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ) z =
        logDeriv (fun w => (w - a) ^ m a) z + logDeriv (fun w => ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      logDeriv_mul (f := fun w => (w - a) ^ m a) (g := fun w => ∏ ρ ∈ s, (w - ρ) ^ m ρ) z h1 h2
        ((differentiableAt_id.sub_const a).pow _) (differentiable_prod_sub_pow s m z)
    rw [h, hmul, logDeriv_sub_pow, ih hzs, Finset.sum_insert ha]

/-! ## Landau's lemma -/

/-- **Landau's lemma** (Montgomery–Vaughan Lemma 6.3; Titchmarsh §3.9), in the form of
`LandauLemmaStatement`: for `f` analytic on a neighbourhood of `closedBall z₀ r` with
`f z₀ ≠ 0` and `‖f‖ ≤ M ‖f z₀‖` there, `0 < δ < 1/2`, `Z` the zeros in
`closedBall z₀ ((1 - δ) r)` and `z ∈ closedBall z₀ ((1 - 2δ) r)` with `f z ≠ 0`,
`‖f'/f(z) - ∑_{ρ∈Z} m_ρ/(z - ρ)‖ ≤ C log M` with
`C = 8 (1 - δ) r/(δ r)² · (1 + log((1 - δ)/δ)/log(r/((1 - δ) r)))`. -/
theorem landauLemma_holds : LandauLemmaStatement := by
  unfold LandauLemmaStatement
  intro r δ hr hδ hδ2
  refine ⟨8 * ((1 - δ) * r) / (δ * r) ^ 2 *
    (1 + Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))), ?_⟩
  intro f z₀ M Z hf hfz₀ hM hZ z hz hfz
  -- radii
  have hδr : 0 < δ * r := mul_pos hδ hr
  have hR₁ : 0 < (1 - δ) * r := mul_pos (by linarith) hr
  have hR₁r : (1 - δ) * r < r := by nlinarith [mul_pos hδ hr]
  have hR₂ : 0 ≤ (1 - 2 * δ) * r := mul_nonneg (by linarith) hr.le
  have hR₂R₁ : (1 - 2 * δ) * r < (1 - δ) * r := by nlinarith [mul_pos hδ hr]
  have hR₂r : (1 - 2 * δ) * r ≤ r := by nlinarith [mul_pos hδ hr]
  have hdiff : (1 - δ) * r - (1 - 2 * δ) * r = δ * r := by ring
  have hL : 0 < Real.log (r / ((1 - δ) * r)) :=
    Real.log_pos ((one_lt_div hR₁).mpr hR₁r)
  have hq1 : 1 < (1 - δ) / δ := (one_lt_div hδ).mpr (by linarith)
  have hlq : 0 < Real.log ((1 - δ) / δ) := Real.log_pos hq1
  have hz₀r : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  -- `M ≥ 1`
  have hfz₀n : 0 < ‖f z₀‖ := norm_pos_iff.mpr hfz₀
  have hM1 : 1 ≤ M := by
    have h := hM z₀ hz₀r
    by_contra hlt
    have hlt' : M < 1 := not_le.mp hlt
    nlinarith
  have hM0 : 0 < M := by linarith
  -- L1a: finite orders on the closed ball
  have hconn : IsConnected (Metric.closedBall z₀ r) :=
    ⟨⟨z₀, hz₀r⟩, (convex_closedBall z₀ r).isPreconnected⟩
  have hord0 : analyticOrderAt f z₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hfz₀)]
    simp
  have key := (hf.exists_analyticOrderAt_ne_top_iff_forall hconn).mp ⟨⟨z₀, hz₀r⟩, hord0⟩
  have htop : ∀ u ∈ Metric.closedBall z₀ r, analyticOrderAt f u ≠ ⊤ := fun u hu => key ⟨u, hu⟩
  -- L1b: divide out the zeros in the smaller ball
  have hZb : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall z₀ ((1 - δ) * r) := fun ρ hρ => ((hZ ρ).mp hρ).1
  have hZU : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall z₀ r := fun ρ hρ =>
    Metric.closedBall_subset_closedBall hR₁r.le (hZb ρ hρ)
  obtain ⟨F, hFa, hFne, hFord, hFfac⟩ := exists_eq_prod_mul hf htop Z hZU
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ ρ ∈ Z, analyticOrderNatAt f ρ := ⟨_, rfl⟩
  have hFnz : ∀ u ∈ Metric.closedBall z₀ ((1 - δ) * r), F u ≠ 0 := by
    intro u hu
    by_cases huZ : u ∈ Z
    · exact hFne u huZ
    · have huU : u ∈ Metric.closedBall z₀ r := Metric.closedBall_subset_closedBall hR₁r.le hu
      have hfu : f u ≠ 0 := fun h0 => huZ ((hZ u).mpr ⟨hu, h0⟩)
      have h1 : analyticOrderAt F u = 0 := by
        rw [hFord u huU huZ]
        exact analyticOrderAt_eq_zero.mpr (Or.inr hfu)
      intro h0
      exact ((hFa u huU).analyticOrderAt_ne_zero.mpr h0) h1
  have hnormP : ∀ w : ℂ, ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ‖ =
      ∏ ρ ∈ Z, ‖w - ρ‖ ^ analyticOrderNatAt f ρ := by
    intro w
    rw [norm_prod]
    exact Finset.prod_congr rfl fun ρ _ => norm_pow _ _
  -- L2: the bound on the circle `|w - z₀| = r`
  have hsph : ∀ w ∈ Metric.sphere z₀ r, ‖F w‖ ≤ M * ‖f z₀‖ / (δ * r) ^ N := by
    intro w hw
    have hwr : ‖w - z₀‖ = r := by
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      exact hw
    have hdist : ∀ ρ ∈ Z, δ * r ≤ ‖w - ρ‖ := by
      intro ρ hρ
      have hρb := hZb ρ hρ
      rw [Metric.mem_closedBall, dist_eq_norm] at hρb
      have htri := norm_sub_le_norm_sub_add_norm_sub w ρ z₀
      nlinarith
    have hP : (δ * r) ^ N ≤ ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ‖ := by
      rw [hnormP, hN, ← Finset.prod_pow_eq_pow_sum]
      apply prod_le_prod_of_nonneg_cpx
      · intro ρ _
        exact pow_nonneg hδr.le _
      · intro ρ hρ
        exact pow_le_pow_left₀ hδr.le (hdist ρ hρ) _
    have hnorm : ‖f w‖ = ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ‖ * ‖F w‖ := by
      rw [hFfac w, norm_mul]
    have hMw := hM w (Metric.sphere_subset_closedBall hw)
    rw [le_div_iff₀ (pow_pos hδr N)]
    calc ‖F w‖ * (δ * r) ^ N ≤ ‖F w‖ * ‖∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖f w‖ := by rw [hnorm, mul_comm]
      _ ≤ M * ‖f z₀‖ := hMw
  -- L2: the maximum modulus principle on the closed ball
  have hmax : ∀ w ∈ Metric.closedBall z₀ r, ‖F w‖ ≤ M * ‖f z₀‖ / (δ * r) ^ N := by
    intro w hw
    have hdc : DiffContOnCl ℂ F (Metric.ball z₀ r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z₀ hr.ne']
      exact hFa.differentiableOn
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
      (fun u hu => ?_) (by rw [closure_ball z₀ hr.ne']; exact hw)
    rw [frontier_ball z₀ hr.ne'] at hu
    exact hsph u hu
  -- the value at the centre
  have hFz₀ : ‖f z₀‖ ≤ ((1 - δ) * r) ^ N * ‖F z₀‖ := by
    have hP0 : ‖∏ ρ ∈ Z, (z₀ - ρ) ^ analyticOrderNatAt f ρ‖ ≤ ((1 - δ) * r) ^ N := by
      rw [hnormP, hN, ← Finset.prod_pow_eq_pow_sum]
      apply prod_le_prod_of_nonneg_cpx
      · intro ρ _
        exact pow_nonneg (norm_nonneg _) _
      · intro ρ hρ
        have hρb := hZb ρ hρ
        rw [Metric.mem_closedBall, dist_eq_norm] at hρb
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) hρb _
    rw [hFfac z₀, norm_mul]
    exact mul_le_mul_of_nonneg_right hP0 (norm_nonneg _)
  have hFbd : ∀ w ∈ Metric.ball z₀ ((1 - δ) * r),
      ‖F w‖ ≤ M * (((1 - δ) * r) / (δ * r)) ^ N * ‖F z₀‖ := by
    intro w hw
    have hwr : w ∈ Metric.closedBall z₀ r :=
      Metric.closedBall_subset_closedBall hR₁r.le (Metric.ball_subset_closedBall hw)
    calc ‖F w‖ ≤ M * ‖f z₀‖ / (δ * r) ^ N := hmax w hwr
      _ ≤ M * (((1 - δ) * r) ^ N * ‖F z₀‖) / (δ * r) ^ N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFz₀ hM0.le)
            (pow_pos hδr N).le
      _ = M * (((1 - δ) * r) / (δ * r)) ^ N * ‖F z₀‖ := by
          rw [div_pow]
          ring
  -- L5: Jensen bounds the number of zeros
  have hJ : (∑ ρ ∈ Z, (analyticOrderNatAt (fun w => (f z₀)⁻¹ * f w) ρ : ℝ)) *
      Real.log (r / ((1 - δ) * r)) ≤ Real.log M - Real.log ‖(f z₀)⁻¹ * f z₀‖ :=
    jensen_count (f := fun w => (f z₀)⁻¹ * f w) (c := z₀) (r := (1 - δ) * r) (R := r) (M := M)
      hR₁ hR₁r (fun u hu => analyticAt_const.mul (hf u hu))
      (by
        show (f z₀)⁻¹ * f z₀ ≠ 0
        rw [inv_mul_cancel₀ hfz₀]
        exact one_ne_zero)
      hM1
      (fun w hw => by
        have h := hM w (Metric.sphere_subset_closedBall hw)
        show ‖(f z₀)⁻¹ * f w‖ ≤ M
        rw [norm_mul, norm_inv]
        calc ‖f z₀‖⁻¹ * ‖f w‖ ≤ ‖f z₀‖⁻¹ * (M * ‖f z₀‖) :=
              mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
          _ = M := by rw [mul_comm M, ← mul_assoc, inv_mul_cancel₀ hfz₀n.ne', one_mul])
      Z hZb
  have hsumJ : (∑ ρ ∈ Z, (analyticOrderNatAt (fun w => (f z₀)⁻¹ * f w) ρ : ℝ)) = (N : ℝ) := by
    rw [hN, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h := analyticOrderAt_const_mul_eq (hf ρ (hZU ρ hρ)) (inv_ne_zero hfz₀)
    unfold analyticOrderNatAt
    rw [h]
  have hNL : (N : ℝ) * Real.log (r / ((1 - δ) * r)) ≤ Real.log M := by
    have h1 : ‖(f z₀)⁻¹ * f z₀‖ = 1 := by rw [inv_mul_cancel₀ hfz₀, norm_one]
    rw [hsumJ, h1, Real.log_one, sub_zero] at hJ
    exact hJ
  -- run 50's zero-free lemma for `F`
  have hFdiff : DifferentiableOn ℂ F (Metric.ball z₀ ((1 - δ) * r)) :=
    hFa.differentiableOn.mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hR₁r.le))
  have hLZ := norm_logDeriv_le_of_zeroFree hR₂ hR₂R₁ hFdiff
    (fun w hw => hFnz w (Metric.ball_subset_closedBall hw)) hFbd hz
  -- `logDeriv f = ∑ m_ρ/(z - ρ) + logDeriv F` at `z`
  have hzB : z ∈ Metric.closedBall z₀ r := Metric.closedBall_subset_closedBall hR₂r hz
  have hzZ : ∀ ρ ∈ Z, z ≠ ρ := by
    intro ρ hρ hzρ
    apply hfz
    rw [hzρ]
    exact ((hZ ρ).mp hρ).2
  have hFz : F z ≠ 0 := hFnz z (Metric.closedBall_subset_closedBall hR₂R₁.le hz)
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hzZ ρ hρ))
  have hfeq : f = fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * F w := funext hFfac
  have hlog : logDeriv f z =
      logDeriv (fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * F w) z :=
    congrArg (fun φ : ℂ → ℂ => logDeriv φ z) hfeq
  have hmul : logDeriv (fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * F w) z =
      logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) z + logDeriv F z :=
    logDeriv_mul z hPz hFz (differentiable_prod_sub_pow Z (analyticOrderNatAt f) z)
      (hFa z hzB).differentiableAt
  have hprod : logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) z =
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) :=
    logDeriv_prod_sub_pow Z (analyticOrderNatAt f) z hzZ
  have hkey : logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) =
      logDeriv F z := by
    rw [hlog, hmul, hprod]
    ring
  rw [hkey]
  -- the constant
  have hlogM' : Real.log (M * (((1 - δ) * r) / (δ * r)) ^ N) ≤
      Real.log M * (1 + Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) := by
    have hq : ((1 - δ) * r) / (δ * r) = (1 - δ) / δ := mul_div_mul_right (1 - δ) δ hr.ne'
    rw [Real.log_mul hM0.ne' (pow_pos (div_pos hR₁ hδr) N).ne', Real.log_pow, hq]
    have e : (N : ℝ) * Real.log (r / ((1 - δ) * r)) *
        (Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) =
        (N : ℝ) * Real.log ((1 - δ) / δ) := by
      calc (N : ℝ) * Real.log (r / ((1 - δ) * r)) *
            (Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r)))
          = (N : ℝ) * (Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r)) *
            Real.log (r / ((1 - δ) * r))) := by ring
        _ = (N : ℝ) * Real.log ((1 - δ) / δ) := by rw [div_mul_cancel₀ _ hL.ne']
    have hNq : (N : ℝ) * Real.log ((1 - δ) / δ) ≤
        Real.log M * (Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right hNL (div_nonneg hlq.le hL.le)
    have e2 : Real.log M * (1 + Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) =
        Real.log M + Real.log M * (Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) := by
      ring
    rw [e2]
    linarith
  calc ‖logDeriv F z‖ ≤ 8 * Real.log (M * (((1 - δ) * r) / (δ * r)) ^ N) * ((1 - δ) * r) /
        ((1 - δ) * r - (1 - 2 * δ) * r) ^ 2 := hLZ
    _ = 8 * ((1 - δ) * r) / (δ * r) ^ 2 * Real.log (M * (((1 - δ) * r) / (δ * r)) ^ N) := by
        rw [hdiff]
        ring
    _ ≤ 8 * ((1 - δ) * r) / (δ * r) ^ 2 *
        (Real.log M * (1 + Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r)))) :=
        mul_le_mul_of_nonneg_left hlogM'
          (div_nonneg (mul_pos (by norm_num) hR₁).le (sq_nonneg _))
    _ = 8 * ((1 - δ) * r) / (δ * r) ^ 2 *
        (1 + Real.log ((1 - δ) / δ) / Real.log (r / ((1 - δ) * r))) * Real.log M := by ring

/-! ## Consequences -/

/-- **Ingham's explicit formula for `ψ₁`** (Ingham, ch. IV, Thm 28), as `PsiOneExplicitStatement`
(stated under RH): no stated input remains. -/
theorem psiOneExplicit_holds : PsiOneExplicitStatement :=
  psiOneExplicit_of_landau landauLemma_holds

/-- **Von Koch's bound** `|ψ(x) - x| ≤ C √x log² x` under RH, as `VonKochStatement`. -/
theorem vonKoch_holds : VonKochStatement :=
  vonKoch_of_landau landauLemma_holds

/-- **The backbone without Landau's lemma.** For `0 < η < 1`, `ExplicitFormulaLemmaStatement`,
`SaffariVaughanBoundStatement` and the open hypothesis `AvgPairHyp η` give `F ≈ 1` on
`[1, 1 + η']` for every `η' ∈ (0, η)` (all under RH, which the statements carry). -/
theorem fNearOne_of_avgPair_ef_sv (hEF : ExplicitFormulaLemmaStatement)
    (hSV : SaffariVaughanBoundStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_landau hEF landauLemma_holds hSV hη0 hη1 hP

end MPCClean


#print axioms MPCClean.analyticOrderAt_eq_of_mul
#print axioms MPCClean.analyticOrderAt_const_mul_eq
#print axioms MPCClean.exists_eq_sub_pow_mul
#print axioms MPCClean.exists_eq_prod_mul
#print axioms MPCClean.differentiable_prod_sub_pow
#print axioms MPCClean.logDeriv_sub_pow
#print axioms MPCClean.prod_le_prod_of_nonneg_cpx
#print axioms MPCClean.logDeriv_prod_sub_pow
#print axioms MPCClean.landauLemma_holds
#print axioms MPCClean.psiOneExplicit_holds
#print axioms MPCClean.vonKoch_holds
#print axioms MPCClean.fNearOne_of_avgPair_ef_sv
