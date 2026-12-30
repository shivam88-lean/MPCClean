import Mathlib
import MPCClean.GMDirect
import MPCClean.SVAvgReduce
import MPCClean.SVUnsmooth
import MPCClean.ContVarSmall

/-!
# Angle 16 (run 66): `SVRelToFixedStatement` from a window asymptotic, by unsmoothing

Run 65 reduced the converse of the backbone to three stated inputs; the one not in the sources is
`SVRelToFixedStatement` (`GMDirect.lean`): under RH, for `0 < B₁ < 1`, `RelVarAsympOn B₁ 1`
(Goldston's (9.1) for `X^(-1) ≤ δ ≤ X^(-B₁)`) gives `ContVarAsymp θ` for every `0 < θ < 1 - B₁`.

This file proves the last step of that passage, the unsmoothing in the window length, and states
the rest as two Props:

* `WindowAsymp θ`: for every fixed window ratio `0 < r ≤ 1`,
  `∫_h^{(1+r)h} J(X, u) du = ∫_h^{(1+r)h} uX log(X/u) du + o(rh · hX log X)` uniformly for
  `2 ≤ h ≤ X^θ`. `SVWindowStatement` says that under RH, `RelVarAsympOn B₁ 1` gives
  `WindowAsymp θ` for every `0 < θ < 1 - B₁`. Its paper route (run 66 notes, R1, R2, R4, R5):
  average `I(Y, δ) - I(Y', δ)` over `δ` in a sector, compare the sector with rectangles in
  `(y, u)` on blocks `[Y/(1 + μ), Y]` with `μ ≪ r` (two scales), sum the blocks, and bound the
  bottom range `y ≤ Y₀ = max(c h^(1/(1-B₁)), X^(1/2))` by Saffari–Vaughan's fixed-`h` bound under
  RH (Saffari–Vaughan 1977, Part II, Lemma 6, eq. (6.20)). It is NOT proved here; run 69 proves it
  under RH (`svWindow_holds`, `SVWindow.lean`). It carries all the analytic content of the link: `SVRelToFixedStatement`
  gives `SVWindowStatement` back by integrating `ContVarAsymp θ''` for `θ < θ'' < 1 - B₁`, so the
  reduction below is lossless and only the averaged form is new.
* `ContVarNearOneStatement`: `ContVarAsymp`'s asymptotic for `1 ≤ h ≤ 2`. No hypothesis about
  `ζ` is needed: a window of length at most `2` holds at most two consecutive integers `n + 1`,
  `n + 2`, and `Λ(n + 1)Λ(n + 2) ≠ 0` forces one of them to be a power of `2`, so the pair sum is
  `O(log² X)` (the even member contributes `log 2`); with `∑ Λ² ~ X log X` this gives
  `J(X, h) = hX log X + o(X log X)`. Not proved here; proved in run 67 (`contVarNearOne_holds`,
  `SVNearOne.lean`, with the cruder `O(X)` bound on the pair sum), so `SVWindowStatement` alone
  gives `SVRelToFixedStatement` (`svRelToFixed_of_window`).

PROVED here (no hypothesis about `ζ`):

* R3, the unsmoothing inequalities: `ψ(y + u) - ψ(y) - u = f(y, h) + f(y + h, u - h)`, so for
  every real `t`, `t w(y, h) ≤ t(1 + t) w(y, u) + (1 + t) w(y + h, u - h)` and the same with `h`
  and `u` exchanged on the left, where `w(y, u) = winSq u y`; integrated over `y ∈ [0, X]`
  (`contVar_split_le`, `contVar_split_le'`).
* R3′, a pointwise bound from window averages:
  `l J(Y, l) ≤ 2 ∫_{2l}^{3l} J(Y, k) dk + 2 ∫_l^{2l} J(Y + l, m) dm` (`contVar_le_avg`), with the
  measurability and interval integrability of `u ↦ J(X, u)`.
* The a priori bound: `WindowAsymp θ'` for some `θ' ∈ (θ, 1)` and `ContVarNearOneStatement`
  give `K` with `J(Y, l) ≤ K lY log Y` for `0 ≤ l ≤ Y^θ` (`contVar_apriori_of_window`).
* The unsmoothing: `WindowAsymp θ`, that a priori bound and `ContVarNearOneStatement` give
  `ContVarAsymp θ` (`contVarAsymp_of_window`), with window ratio `r = t²` and weight `t → 0`.
* The composition: `SVWindowStatement` and `ContVarNearOneStatement` give
  `SVRelToFixedStatement` (`svRelToFixed_of_steps`), hence, with run 65's other inputs,
  `GMDirectStatement` (`gmDirect_of_window`).

Everything here is the classical Saffari–Vaughan technique (Saffari–Vaughan 1977, Part II, §6;
Goldston–Montgomery 1987; Chan, arXiv math/0409530, Theorem 4.1, which passes from relative to
fixed intervals on the full range with power savings). Nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## R3: the unsmoothing inequalities -/

/-- **The window splits**: `f(y, u) = f(y, h) + f(y + h, u - h)`, `f(y, h) = ψ(y + h) - ψ(y) - h`. -/
theorem winDev_add (y h u : ℝ) : winDev y u = winDev y h + winDev (y + h) (u - h) := by
  unfold winDev
  rw [show y + h + (u - h) = y + u by ring]
  ring

/-- **R3, pointwise**: for every real `t`,
`t w(y, h) ≤ t(1 + t) w(y, u) + (1 + t) w(y + h, u - h)`. -/
theorem winSq_split_le (y h u t : ℝ) :
    t * winSq h y ≤ t * (1 + t) * winSq u y + (1 + t) * winSq (u - h) (y + h) := by
  have e : winDev y h = winDev y u - winDev (y + h) (u - h) := by
    rw [winDev_add y h u]
    ring
  rw [winSq_eq_winDev_sq h y, winSq_eq_winDev_sq u y, winSq_eq_winDev_sq (u - h) (y + h), e]
  exact (sq_sandwich (winDev y u) (winDev (y + h) (u - h)) t).1

/-- **R3, pointwise, reversed**: for every real `t`,
`t w(y, u) ≤ t(1 + t) w(y, h) + (1 + t) w(y + h, u - h)`. -/
theorem winSq_split_le' (y h u t : ℝ) :
    t * winSq u y ≤ t * (1 + t) * winSq h y + (1 + t) * winSq (u - h) (y + h) := by
  rw [winSq_eq_winDev_sq u y, winSq_eq_winDev_sq h y, winSq_eq_winDev_sq (u - h) (y + h),
    winDev_add y h u]
  nlinarith [sq_nonneg (t * winDev y h - winDev (y + h) (u - h))]

/-- The shifted integrand `y ↦ w(y + h, l)` is interval integrable on `[0, X]`. -/
theorem shift_intervalIntegrable {X h l : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hl : 0 ≤ l) :
    IntervalIntegrable (fun y => winSq l (y + h)) MeasureTheory.volume 0 X :=
  svIntervalIntegrable_of_bound (M := (Chebyshev.psi (X + h + l) + l) ^ 2) hX
    ((measurable_winSq l).comp (measurable_add_const h))
    (fun y hy => by
      show |winSq l (y + h)| ≤ (Chebyshev.psi (X + h + l) + l) ^ 2
      rw [abs_of_nonneg (winSq_nonneg l (y + h))]
      exact winSq_le_of_le hl le_rfl (by linarith [hy.1]) (by linarith [hy.2]))

/-- `∫₀^X w(y + h, l) dy = ∫_h^{X+h} w(z, l) dz ≤ J(X + h, l)`. -/
theorem shift_integral_le {X h l : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hl : 0 ≤ l) :
    ∫ y in (0 : ℝ)..X, winSq l (y + h) ≤ contVar (X + h) l := by
  have e : ∫ y in (0 : ℝ)..X, winSq l (y + h) = ∫ z in h..(X + h), winSq l z := by
    rw [intervalIntegral.integral_comp_add_right (winSq l) h, zero_add]
  rw [e]
  have i1 : IntervalIntegrable (winSq l) MeasureTheory.volume 0 h :=
    winSq_intervalIntegrable l hl hh
  have i0 : IntervalIntegrable (winSq l) MeasureTheory.volume 0 (X + h) :=
    winSq_intervalIntegrable l hl (by linarith)
  have i2 : IntervalIntegrable (winSq l) MeasureTheory.volume h (X + h) := i1.symm.trans i0
  have hsplit : contVar (X + h) l
      = (∫ z in (0 : ℝ)..h, winSq l z) + ∫ z in h..(X + h), winSq l z := by
    unfold contVar
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..h, winSq l z :=
    intervalIntegral.integral_nonneg hh (fun z _ => winSq_nonneg l z)
  linarith

/-- **R3, integrated**: for `X, h ≥ 0`, `h ≤ u` and `t ≥ 0`,
`t J(X, h) ≤ t(1 + t) J(X, u) + (1 + t) J(X + h, u - h)`. -/
theorem contVar_split_le {X h u t : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hhu : h ≤ u) (ht : 0 ≤ t) :
    t * contVar X h ≤ t * (1 + t) * contVar X u + (1 + t) * contVar (X + h) (u - h) := by
  have hu : 0 ≤ u := le_trans hh hhu
  have hl : 0 ≤ u - h := by linarith
  have ih : IntervalIntegrable (winSq h) MeasureTheory.volume 0 X :=
    winSq_intervalIntegrable h hh hX
  have iu : IntervalIntegrable (winSq u) MeasureTheory.volume 0 X :=
    winSq_intervalIntegrable u hu hX
  have isf : IntervalIntegrable (fun y => winSq (u - h) (y + h)) MeasureTheory.volume 0 X :=
    shift_intervalIntegrable hX hh hl
  have hmono : ∫ y in (0 : ℝ)..X, t * winSq h y
      ≤ ∫ y in (0 : ℝ)..X, (t * (1 + t) * winSq u y + (1 + t) * winSq (u - h) (y + h)) :=
    intervalIntegral.integral_mono_on hX (ih.const_mul t)
      ((iu.const_mul (t * (1 + t))).add (isf.const_mul (1 + t)))
      (fun y _ => winSq_split_le y h u t)
  have c1 : ∫ y in (0 : ℝ)..X, t * winSq h y = t * contVar X h := by
    unfold contVar
    rw [intervalIntegral.integral_const_mul]
  have c2 : ∫ y in (0 : ℝ)..X, (t * (1 + t) * winSq u y + (1 + t) * winSq (u - h) (y + h))
      = t * (1 + t) * contVar X u + (1 + t) * ∫ y in (0 : ℝ)..X, winSq (u - h) (y + h) := by
    unfold contVar
    rw [intervalIntegral.integral_add (iu.const_mul (t * (1 + t))) (isf.const_mul (1 + t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [c1, c2] at hmono
  have hsh := shift_integral_le hX hh hl
  have h3 := mul_le_mul_of_nonneg_left hsh (show (0 : ℝ) ≤ 1 + t by linarith)
  linarith

/-- **R3, integrated, reversed**: for `X, h ≥ 0`, `h ≤ u` and `t ≥ 0`,
`t J(X, u) ≤ t(1 + t) J(X, h) + (1 + t) J(X + h, u - h)`. -/
theorem contVar_split_le' {X h u t : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hhu : h ≤ u) (ht : 0 ≤ t) :
    t * contVar X u ≤ t * (1 + t) * contVar X h + (1 + t) * contVar (X + h) (u - h) := by
  have hu : 0 ≤ u := le_trans hh hhu
  have hl : 0 ≤ u - h := by linarith
  have ih : IntervalIntegrable (winSq h) MeasureTheory.volume 0 X :=
    winSq_intervalIntegrable h hh hX
  have iu : IntervalIntegrable (winSq u) MeasureTheory.volume 0 X :=
    winSq_intervalIntegrable u hu hX
  have isf : IntervalIntegrable (fun y => winSq (u - h) (y + h)) MeasureTheory.volume 0 X :=
    shift_intervalIntegrable hX hh hl
  have hmono : ∫ y in (0 : ℝ)..X, t * winSq u y
      ≤ ∫ y in (0 : ℝ)..X, (t * (1 + t) * winSq h y + (1 + t) * winSq (u - h) (y + h)) :=
    intervalIntegral.integral_mono_on hX (iu.const_mul t)
      ((ih.const_mul (t * (1 + t))).add (isf.const_mul (1 + t)))
      (fun y _ => winSq_split_le' y h u t)
  have c1 : ∫ y in (0 : ℝ)..X, t * winSq u y = t * contVar X u := by
    unfold contVar
    rw [intervalIntegral.integral_const_mul]
  have c2 : ∫ y in (0 : ℝ)..X, (t * (1 + t) * winSq h y + (1 + t) * winSq (u - h) (y + h))
      = t * (1 + t) * contVar X h + (1 + t) * ∫ y in (0 : ℝ)..X, winSq (u - h) (y + h) := by
    unfold contVar
    rw [intervalIntegral.integral_add (ih.const_mul (t * (1 + t))) (isf.const_mul (1 + t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [c1, c2] at hmono
  have hsh := shift_integral_le hX hh hl
  have h3 := mul_le_mul_of_nonneg_left hsh (show (0 : ℝ) ≤ 1 + t by linarith)
  linarith

/-! ## `u ↦ J(X, u)` is measurable and locally bounded -/

/-- `J(X, u) ≥ 0` for `X ≥ 0`. -/
theorem contVar_nonneg {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ contVar X u :=
  intervalIntegral.integral_nonneg hX (fun y _ => winSq_nonneg u y)

/-- For `X ≥ 0` and `0 ≤ u ≤ D`: `J(X, u) ≤ X (ψ(X + D) + D)²`. -/
theorem contVar_le_of_le {X u D : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) (huD : u ≤ D) :
    contVar X u ≤ X * (Chebyshev.psi (X + D) + D) ^ 2 := by
  have h1 : ∫ y in (0 : ℝ)..X, winSq u y ≤ ∫ _ in (0 : ℝ)..X, (Chebyshev.psi (X + D) + D) ^ 2 :=
    intervalIntegral.integral_mono_on hX (winSq_intervalIntegrable u hu hX)
      intervalIntegrable_const (fun y hy => winSq_le_of_le hu huD hy.1 hy.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  exact h1

/-- `u ↦ J(X, u)` is measurable (`X ≥ 0`). -/
theorem measurable_contVar_h {X : ℝ} (hX : 0 ≤ X) : Measurable fun u => contVar X u := by
  have hm : Measurable (Function.uncurry fun (u y : ℝ) => winSq u y) := by
    have e : (Function.uncurry fun (u y : ℝ) => winSq u y)
        = (fun p : ℝ × ℝ => winSq p.2 p.1) ∘ Prod.swap := by
      funext p
      rfl
    rw [e]
    exact measurable_uncurry_winSq.comp measurable_swap
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict (Set.Ioc 0 X)) hm.stronglyMeasurable
  have e : (fun u => contVar X u) = fun u =>
      ∫ y, winSq u y ∂(MeasureTheory.volume.restrict (Set.Ioc 0 X)) := by
    funext u
    unfold contVar
    rw [intervalIntegral.integral_of_le hX]
  rw [e]
  exact h.measurable

/-- `u ↦ J(X, u)` is interval integrable on `[a, b]` for `X ≥ 0`, `0 ≤ a ≤ b`. -/
theorem contVar_intervalIntegrable_h {X a b : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => contVar X u) MeasureTheory.volume a b :=
  svIntervalIntegrable_of_bound (M := X * (Chebyshev.psi (X + b) + b) ^ 2) hab
    (measurable_contVar_h hX)
    (fun u hu => by
      show |contVar X u| ≤ X * (Chebyshev.psi (X + b) + b) ^ 2
      rw [abs_of_nonneg (contVar_nonneg hX u)]
      exact contVar_le_of_le hX (le_trans ha hu.1) hu.2)

/-! ## R3′: a pointwise bound from window averages -/

/-- **R3′**: for `Y, l ≥ 0`,
`l J(Y, l) ≤ 2 ∫_{2l}^{3l} J(Y, k) dk + 2 ∫_l^{2l} J(Y + l, m) dm`. Each `k ∈ [2l, 3l]` gives
`J(Y, l) ≤ 2 J(Y, k) + 2 J(Y + l, k - l)` (R3 with `t = 1`); integrate in `k`. -/
theorem contVar_le_avg {Y l : ℝ} (hY : 0 ≤ Y) (hl : 0 ≤ l) :
    l * contVar Y l ≤ 2 * (∫ k in (2 * l)..(3 * l), contVar Y k)
      + 2 * ∫ m in l..(2 * l), contVar (Y + l) m := by
  have h23 : 2 * l ≤ 3 * l := by linarith
  have hYl : 0 ≤ Y + l := by linarith
  have hpt : ∀ k ∈ Set.Icc (2 * l) (3 * l),
      contVar Y l ≤ 2 * contVar Y k + 2 * contVar (Y + l) (k - l) := by
    intro k hk
    have h := contVar_split_le (t := 1) hY hl (show l ≤ k by linarith [hk.1]) zero_le_one
    linarith
  have i1 : IntervalIntegrable (fun k => contVar Y k) MeasureTheory.volume (2 * l) (3 * l) :=
    contVar_intervalIntegrable_h hY (by linarith) h23
  have i2 : IntervalIntegrable (fun k => contVar (Y + l) (k - l)) MeasureTheory.volume
      (2 * l) (3 * l) :=
    svIntervalIntegrable_of_bound (M := (Y + l) * (Chebyshev.psi (Y + l + 3 * l) + 3 * l) ^ 2)
      h23 ((measurable_contVar_h hYl).comp (measurable_sub_const l))
      (fun k hk => by
        show |contVar (Y + l) (k - l)| ≤ (Y + l) * (Chebyshev.psi (Y + l + 3 * l) + 3 * l) ^ 2
        rw [abs_of_nonneg (contVar_nonneg hYl _)]
        exact contVar_le_of_le hYl (by linarith [hk.1]) (by linarith [hk.2]))
  have hmono : ∫ k in (2 * l)..(3 * l), contVar Y l
      ≤ ∫ k in (2 * l)..(3 * l), (2 * contVar Y k + 2 * contVar (Y + l) (k - l)) :=
    intervalIntegral.integral_mono_on h23 intervalIntegrable_const
      ((i1.const_mul 2).add (i2.const_mul 2)) hpt
  have c1 : ∫ k in (2 * l)..(3 * l), contVar Y l = l * contVar Y l := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have c2 : ∫ k in (2 * l)..(3 * l), (2 * contVar Y k + 2 * contVar (Y + l) (k - l))
      = 2 * (∫ k in (2 * l)..(3 * l), contVar Y k)
        + 2 * ∫ m in l..(2 * l), contVar (Y + l) m := by
    rw [intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (contVar (Y + l)) l,
      show 2 * l - l = l by ring, show 3 * l - l = 2 * l by ring]
  rw [c1, c2] at hmono
  exact hmono

/-! ## The main term `uX log(X/u)` on a window -/

theorem mainTerm_continuousOn {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => u * X * Real.log (X / u)) (Set.Icc a b) := by
  have hpos : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu => lt_of_lt_of_le ha hu.1
  have h1 : ContinuousOn (fun u : ℝ => X / u) (Set.Icc a b) :=
    continuousOn_const.div₀ continuousOn_id (fun u hu => (hpos u hu).ne')
  have h2 : ContinuousOn (fun u : ℝ => Real.log (X / u)) (Set.Icc a b) :=
    h1.log (fun u hu => (div_pos hX (hpos u hu)).ne')
  have h3 : ContinuousOn (fun u : ℝ => u * X) (Set.Icc a b) :=
    continuousOn_id.mul continuousOn_const
  exact h3.mul h2

theorem mainTerm_intervalIntegrable {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => u * X * Real.log (X / u)) MeasureTheory.volume a b :=
  (mainTerm_continuousOn hX ha).intervalIntegrable_of_Icc hab

/-- `∫_a^b uX log(X/u) du ≤ (b - a) · bX log(X/a)` for `0 < a ≤ b`, `a ≤ X`. -/
theorem mainInt_le {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hab : a ≤ b) (haX : a ≤ X) :
    ∫ u in a..b, u * X * Real.log (X / u) ≤ (b - a) * (b * X * Real.log (X / a)) := by
  have hla : 0 ≤ Real.log (X / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hpt : ∀ u ∈ Set.Icc a b, u * X * Real.log (X / u) ≤ b * X * Real.log (X / a) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    have hlu : Real.log (X / u) ≤ Real.log (X / a) := by
      rw [Real.log_div hX.ne' hu0.ne', Real.log_div hX.ne' ha.ne']
      linarith [Real.log_le_log ha hu.1]
    have p1 : 0 ≤ (b - u) * X * Real.log (X / a) :=
      mul_nonneg (mul_nonneg (by linarith [hu.2]) hX.le) hla
    have p2 : 0 ≤ u * X * (Real.log (X / a) - Real.log (X / u)) :=
      mul_nonneg (mul_nonneg hu0.le hX.le) (by linarith)
    nlinarith [p1, p2]
  have h := intervalIntegral.integral_mono_on hab (mainTerm_intervalIntegrable hX ha hab)
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

/-- `(b - a) · aX log(X/b) ≤ ∫_a^b uX log(X/u) du` for `0 < a ≤ b ≤ X`. -/
theorem mainInt_ge {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X) :
    (b - a) * (a * X * Real.log (X / b)) ≤ ∫ u in a..b, u * X * Real.log (X / u) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlb : 0 ≤ Real.log (X / b) := Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  have hpt : ∀ u ∈ Set.Icc a b, a * X * Real.log (X / b) ≤ u * X * Real.log (X / u) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    have hlu : Real.log (X / b) ≤ Real.log (X / u) := by
      rw [Real.log_div hX.ne' hu0.ne', Real.log_div hX.ne' hb.ne']
      linarith [Real.log_le_log hu0 hu.2]
    have p1 : 0 ≤ (u - a) * X * Real.log (X / b) :=
      mul_nonneg (mul_nonneg (by linarith [hu.1]) hX.le) hlb
    have p2 : 0 ≤ u * X * (Real.log (X / u) - Real.log (X / b)) :=
      mul_nonneg (mul_nonneg hu0.le hX.le) (by linarith)
    nlinarith [p1, p2]
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (mainTerm_intervalIntegrable hX ha hab) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

/-! ## The stated inputs -/

/-- **The window asymptotic** for one exponent `θ`: for every window ratio `0 < r ≤ 1` and every
`ε > 0`, for all large `X` and all `2 ≤ h ≤ X^θ`,
`|∫_h^{(1+r)h} J(X, u) du - ∫_h^{(1+r)h} uX log(X/u) du| ≤ ε (rh) h X log X`.
`u ↦ J(X, u)` is interval integrable (`contVar_intervalIntegrable_h`), so the first integral is
not Mathlib's junk value. -/
def WindowAsymp (θ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ h : ℝ, 2 ≤ h → h ≤ X ^ θ →
    |(∫ u in h..((1 + r) * h), contVar X u)
        - ∫ u in h..((1 + r) * h), u * X * Real.log (X / u)|
      ≤ ε * (r * h) * h * X * Real.log X

/-- STATEMENT, not proved in this file (proved in run 69: `svWindow_holds`, `SVWindow.lean`) and not in
the sources in this form (run 66 notes, R1, R2, R4, R5):
under RH, for `0 < B₁ < 1`, Goldston's (9.1) uniformly for `X^(-1) ≤ δ ≤ X^(-B₁)` gives the window
asymptotic `WindowAsymp θ` for every `0 < θ < 1 - B₁`. Route (run 66 review found no error):
R1, the sector identity `∫_a^b (I(Y, δ) - I(Y', δ)) dδ = ∫_{Y'}^Y y⁻¹ ∫_{ay}^{by} w(y, u) du dy`,
with inner and outer rectangles (`SVSector.lean`); R2, on blocks `[Y/(1 + μ), Y]` with `μ < r`
the sector integrals have the main term with relative error `O(μ/r + μ + ε'/μ + 1/log X)`, valid
while `h ≥ 1 + μ` and `(1 + r)(1 + μ)h ≤ Y^(1-B₁)`, with `μ = rε₀` and `ε' = rε₀²` (so
`ε' < μ/2`); R5, the sum over the blocks down to `Y₀ = max(c·h^(1/(1-B₁)), X^(1/2))`,
`c ≥ 4^(1/(1-B₁))`; R4, the bottom range by Saffari–Vaughan's fixed-`h` bound under RH,
`∫₁^Y (ψ(y + u) - ψ(y) - u)² dy ≪ uY log²(2Y/u)` for `0 < u ≤ Y` (Saffari–Vaughan 1977, Part II,
Lemma 6, eq. (6.20), read through OCR; quoted in Chan, arXiv math/0206292, eq. (3)), which is
`o(uX log X)` at `Y₀` because `θ < 1 - B₁`. RH enters only through R4. Deriving R4 from
`saffariVaughanBound_holds` alone (`δ ≤ 1`) leaves `y ≲ 2u` to Chebyshev's bound, enough only for
`θ < 1/2`; the general case needs von Koch's bound (`vonKoch_holds`) there. Run 67 proves R4
under RH in a weaker form that suffices for R5, `J(Y, l) ≤ C l Y log⁴(2Y)` for `Y ≥ 2` and
`1 ≤ l ≤ Y` (`svFixedBound_holds`, `SVFixedBound.lean`). Run 69 formalizes R2 and R5 and proves
this statement (`svWindow_holds`, `SVWindow.lean`). -/
def SVWindowStatement : Prop :=
  ∀ B₁ : ℝ, 0 < B₁ → B₁ < 1 → RiemannHypothesis → RelVarAsympOn B₁ 1 →
    ∀ θ : ℝ, 0 < θ → θ < 1 - B₁ → WindowAsymp θ

/-- STATEMENT, elementary, not proved in this file; proved in run 67 (`contVarNearOne_holds`,
`SVNearOne.lean`): `ContVarAsymp`'s asymptotic on `1 ≤ h ≤ 2`, with no
hypothesis about `ζ`. A window `(y, y + h]` with `h ≤ 2` holds at most the two integers
`n + 1, n + 2` (`n = ⌊y⌋`), and `Λ(n + 1)Λ(n + 2) ≠ 0` forces one of them to be a power of `2`, so
`∑_{n ≤ X} Λ(n + 1)Λ(n + 2) = O(log² X)`; with `∑_{n ≤ X} Λ(n)² ~ X log X` and `ψ(X) = O(X)` this
gives `J(X, h) = hX log X + o(X log X)`, and `hX log h = O(X)`. (For `h > 2` the pairs
`Λ(n)Λ(n + 2)` enter and this argument fails; a sieve upper bound would cover bounded `h`, but it
is not needed here.) -/
def ContVarNearOneStatement : Prop :=
  ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ h : ℝ, 1 ≤ h → h ≤ 2 →
    |contVar X h - h * X * Real.log (X / h)| ≤ ε * h * X * Real.log X

/-! ## The a priori bound -/

/-- Windows shorter than `1`, with no hypothesis about `ζ`: `J(Y, h) ≤ K₀ hY log Y` for all large
`Y` and `0 ≤ h < 1` (the `h < 1` case of `contVar_upper`, `SVAvgReduce.lean`, unchanged). -/
theorem contVar_small_upper : ∃ K₀ Y₀ : ℝ, 0 ≤ K₀ ∧ ∀ Y ≥ Y₀, ∀ h : ℝ, 0 ≤ h → h < 1 →
    contVar Y h ≤ K₀ * h * Y * Real.log Y := by
  obtain ⟨N₀, hN₀⟩ := contVar_nat_small_bounds (one_pos : (0 : ℝ) < 1)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hsC := smallC_pos
  refine ⟨8 + 2 * smallC, max ((N₀ : ℝ) + 1) (max X₂ 2), by linarith, ?_⟩
  intro Y hY h hh0 h1
  have hY' : max ((N₀ : ℝ) + 1) (max X₂ 2) ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨hYN, hYX₂, hY2⟩ := hY'
  have hL1 : 1 ≤ Real.log Y := hX₂ Y hYX₂
  have hY0 : 0 < Y := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊Y⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ Y := by
    rw [hNdef]
    exact Nat.floor_le hY0.le
  have hNN₀ : N₀ ≤ N := by
    rw [hNdef]
    exact Nat.le_floor (by linarith)
  obtain ⟨-, hsw⟩ := contVar_floor_sandwich h hh0 Y hY0.le
  rw [← hNdef] at hsw
  obtain ⟨-, up⟩ := hN₀ (N + 1) (by omega) h hh0 h1
  push_cast at up
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log Y + 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * Y) := Real.log_le_log hNp (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne'] at h2
    linarith
  have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (2 * Y) * (2 * Real.log Y) :=
    mul_le_mul (by linarith) (by linarith) hLN1' (by linarith)
  have u2 : h * ((1 + 1) * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)))
      ≤ h * ((1 + 1) * ((2 * Y) * (2 * Real.log Y))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1 (by norm_num)) hh0
  have u3 : h * smallC * ((N : ℝ) + 1) ≤ h * smallC * (2 * Y * Real.log Y) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh0 hsC.le)
    nlinarith [mul_le_mul_of_nonneg_left hL1 hY0.le]
  have e : (8 + 2 * smallC) * h * Y * Real.log Y
      = h * ((1 + 1) * ((2 * Y) * (2 * Real.log Y))) + h * smallC * (2 * Y * Real.log Y) := by
    ring
  rw [e]
  linarith

/-- `(Y + l) log(Y + l) ≤ 4 Y log Y` for `0 ≤ l ≤ Y`, `log Y ≥ 1`. -/
theorem shift_log_le {Y l : ℝ} (hY0 : 0 < Y) (hl0 : 0 ≤ l) (hlY : l ≤ Y)
    (hL1 : 1 ≤ Real.log Y) : (Y + l) * Real.log (Y + l) ≤ 4 * (Y * Real.log Y) := by
  have hYl : Y + l ≤ 2 * Y := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1 : Real.log (Y + l) ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) hYl
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne'] at h1
  have h2 : Real.log (Y + l) ≤ 2 * Real.log Y := by linarith
  have h3 : 0 ≤ Real.log (Y + l) := by
    have := Real.log_le_log hY0 (show Y ≤ Y + l by linarith)
    linarith
  have h4 := mul_le_mul hYl h2 h3 (by linarith)
  linarith

/-- **The a priori bound from the window asymptotic**: for `0 < θ < θ' < 1`, `WindowAsymp θ'` and
`ContVarNearOneStatement` give `K ≥ 0` and `Y₀` with `J(Y, l) ≤ K lY log Y` for all `Y ≥ Y₀`
and `0 ≤ l ≤ Y^θ`. Windows `l < 1`: no hypothesis (`contVar_small_upper`); `1 ≤ l ≤ 2`:
`ContVarNearOneStatement`; `l ≥ 2`: R3′ with the window asymptotic on `[2l, 3l]` at `Y` and on
`[l, 2l]` at `Y + l`, both with `ε = 1`. -/
theorem contVar_apriori_of_window {θ θ' : ℝ} (hθ0 : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' < 1)
    (hW : WindowAsymp θ') (hN : ContVarNearOneStatement) :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ ∀ Y ≥ Y₀, ∀ l : ℝ, 0 ≤ l → l ≤ Y ^ θ →
      contVar Y l ≤ K * l * Y * Real.log Y := by
  obtain ⟨K₀, Y₁, hK₀, hsmall⟩ := contVar_small_upper
  obtain ⟨X₁, hX₁⟩ := hN 1 one_pos
  obtain ⟨X₂, hX₂⟩ := hW (1 / 2) (by norm_num) (by norm_num) 1 one_pos
  obtain ⟨X₃, hX₃⟩ := hW 1 one_pos le_rfl 1 one_pos
  have hd : 0 < θ' - θ := by linarith
  obtain ⟨X₄, hX₄⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨X₅, hX₅⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨K₀ + 36, max (max (max Y₁ X₁) (max X₂ X₃)) (max (max X₄ X₅) 2), by linarith, ?_⟩
  intro Y hY l hl0 hlY
  have hY' : max (max (max Y₁ X₁) (max X₂ X₃)) (max (max X₄ X₅) 2) ≤ Y := hY
  simp only [max_le_iff] at hY'
  obtain ⟨⟨⟨hYY₁, hYX₁⟩, hYX₂, hYX₃⟩, ⟨hYX₄, hYX₅⟩, hY2⟩ := hY'
  have hY0 : 0 < Y := by linarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hL1 : 1 ≤ Real.log Y := hX₅ Y hYX₅
  have hLpos : 0 < Real.log Y := by linarith
  have hQ : 0 ≤ l * Y * Real.log Y := mul_nonneg (mul_nonneg hl0 hY0.le) hLpos.le
  have hKQ : 0 ≤ K₀ * (l * Y * Real.log Y) := mul_nonneg hK₀ hQ
  have hθ'Y : Y ^ θ' ≤ Y := by
    have h1 : Y ^ θ' ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 hθ'1.le
    rwa [Real.rpow_one] at h1
  have hθθY : Y ^ θ ≤ Y ^ θ' := Real.rpow_le_rpow_of_exponent_le hY1 hθθ'.le
  have hlY' : l ≤ Y := le_trans hlY (le_trans hθθY hθ'Y)
  by_cases hl1 : l < 1
  · have h := hsmall Y hYY₁ l hl0 hl1
    linarith
  have hl1' : 1 ≤ l := not_lt.mp hl1
  have hlpos : 0 < l := by linarith
  by_cases hl2 : l ≤ 2
  · have h := hX₁ Y hYX₁ l hl1' hl2
    rw [abs_le] at h
    have hlog : Real.log (Y / l) ≤ Real.log Y := by
      rw [Real.log_div hY0.ne' hlpos.ne']
      linarith [Real.log_nonneg hl1']
    have h2 : l * Y * Real.log (Y / l) ≤ l * Y * Real.log Y :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hl0 hY0.le)
    linarith [h.2]
  have hl2' : 2 ≤ l := (not_le.mp hl2).le
  -- `2 Y^θ ≤ Y^θ'`
  have hpow : Y ^ θ' = Y ^ θ * Y ^ (θ' - θ) := by
    rw [← Real.rpow_add hY0, show θ + (θ' - θ) = θ' by ring]
  have h2pow : 2 * Y ^ θ ≤ Y ^ θ' := by
    have h4 := hX₄ Y hYX₄
    have h0 : 0 ≤ Y ^ θ := Real.rpow_nonneg hY0.le θ
    have h6 := mul_le_mul_of_nonneg_left h4 h0
    rw [hpow]
    linarith
  have h2l : 2 * l ≤ Y ^ θ' := by linarith
  -- R3′
  have hR := contVar_le_avg hY0.le hl0
  -- the window `[2l, 3l]` at `Y`
  have hw1 := hX₂ Y hYX₂ (2 * l) (by linarith) h2l
  rw [show (1 + 1 / 2 : ℝ) * (2 * l) = 3 * l by ring, abs_le] at hw1
  have hw1' := le_of_le_of_eq hw1.2
    (show (1 : ℝ) * (1 / 2 * (2 * l)) * (2 * l) * Y * Real.log Y = 2 * (l * l * Y * Real.log Y)
      by ring)
  have hm1 := mainInt_le hY0 (show (0 : ℝ) < 2 * l by linarith) (show 2 * l ≤ 3 * l by linarith)
    (show 2 * l ≤ Y by linarith)
  have hlog1 : Real.log (Y / (2 * l)) ≤ Real.log Y := by
    rw [Real.log_div hY0.ne' (by linarith : (2 * l : ℝ) ≠ 0)]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * l by linarith)]
  have b1 : (3 * l - 2 * l) * (3 * l * Y * Real.log (Y / (2 * l)))
      ≤ (3 * l - 2 * l) * (3 * l * Y * Real.log Y) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog1 (mul_nonneg (by linarith) hY0.le)) (by linarith)
  -- the window `[l, 2l]` at `Y + l`
  have hYl0 : 0 < Y + l := by linarith
  have hlYl : l ≤ (Y + l) ^ θ' :=
    le_trans hlY (le_trans hθθY (Real.rpow_le_rpow hY0.le (by linarith) (by linarith)))
  have hw2 := hX₃ (Y + l) (by linarith) l hl2' hlYl
  rw [show (1 + 1 : ℝ) * l = 2 * l by ring, abs_le] at hw2
  have hm2 := mainInt_le hYl0 hlpos (show l ≤ 2 * l by linarith) (show l ≤ Y + l by linarith)
  have hlog2 : Real.log ((Y + l) / l) ≤ Real.log (Y + l) := by
    rw [Real.log_div hYl0.ne' hlpos.ne']
    linarith [Real.log_nonneg hl1']
  have b2 : (2 * l - l) * (2 * l * (Y + l) * Real.log ((Y + l) / l))
      ≤ (2 * l - l) * (2 * l * (Y + l) * Real.log (Y + l)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (by linarith) hYl0.le)) (by linarith)
  have hS := shift_log_le hY0 hl0 hlY' hL1
  have b3 : l * l * ((Y + l) * Real.log (Y + l)) ≤ l * l * (4 * (Y * Real.log Y)) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hl0 hl0)
  -- combine
  have hfin : l * contVar Y l ≤ l * (34 * (l * Y * Real.log Y)) := by
    linarith [hR, hw1', hm1, b1, hw2.2, hm2, b2, b3]
  have h34 : contVar Y l ≤ 34 * (l * Y * Real.log Y) := le_of_mul_le_mul_left hfin hlpos
  linarith

/-! ## The unsmoothing -/

/-- **The unsmoothing**: for `0 < θ < 1`, the window asymptotic `WindowAsymp θ`, an a priori bound
`J(Y, l) ≤ K lY log Y` on `0 ≤ l ≤ Y^θ` and `ContVarNearOneStatement` give `ContVarAsymp θ`.
For `2 ≤ h ≤ X^θ` and `u ∈ [h, (1 + r)h]`, R3 gives
`t J(X, h) ≤ t(1 + t) J(X, u) + (1 + t) J(X + h, u - h)` and the reverse; the a priori bound makes
the last term at most `(1 + t) K rh (X + h) log(X + h)`; integrating over `u` and using the window
asymptotic with `r = t²` gives `|J(X, h) - hX log(X/h)| ≤ (3t + 2ε₁ + 8Kt) hX log X`. Windows
`h < 1` need no hypothesis (`contVarAsymp_small`). -/
theorem contVarAsymp_of_window {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hW : WindowAsymp θ)
    (hA : ∃ K Y₀ : ℝ, 0 ≤ K ∧ ∀ Y ≥ Y₀, ∀ l : ℝ, 0 ≤ l → l ≤ Y ^ θ →
      contVar Y l ≤ K * l * Y * Real.log Y)
    (hN : ContVarNearOneStatement) : ContVarAsymp θ := by
  obtain ⟨K, Y₀, hK, hAK⟩ := hA
  intro ε hε
  have hc : 0 < 4 * (3 + 8 * K) := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min 1 (ε / (4 * (3 + 8 * K))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact lt_min one_pos (div_pos hε hc)
  have ht1 : t ≤ 1 := by rw [htdef]; exact min_le_left _ _
  have htε : t * (4 * (3 + 8 * K)) ≤ ε := by
    have h1 : t ≤ ε / (4 * (3 + 8 * K)) := by rw [htdef]; exact min_le_right _ _
    rwa [le_div_iff₀ hc] at h1
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / 4 := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = t * t := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrdef]; exact mul_pos ht0 ht0
  have htt : t * t ≤ t := by nlinarith
  have hr1 : r ≤ 1 := by rw [hrdef]; linarith
  have hrt : r ≤ t := by rw [hrdef]; exact htt
  obtain ⟨X₁, hX₁⟩ := hW r hr0 hr1 ε₁ hε₁
  obtain ⟨X₂, hX₂⟩ := contVarAsymp_small hε
  obtain ⟨X₃, hX₃⟩ := hN ε hε
  obtain ⟨X₄, hX₄⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hd : 0 < 1 - θ := by linarith
  obtain ⟨X₅, hX₅⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ Y₀) 2), ?_⟩
  intro X hX h hhlo hhhi
  have hX' : max (max (max X₁ X₂) (max X₃ X₄)) (max (max X₅ Y₀) 2) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨⟨⟨hXX₁, hXX₂⟩, hXX₃, hXX₄⟩, ⟨hXX₅, hXY₀⟩, hX2⟩ := hX'
  by_cases hh1 : h < 1
  · exact hX₂ X hXX₂ h hhlo hh1
  have hh1' : 1 ≤ h := not_lt.mp hh1
  by_cases hh2 : h ≤ 2
  · exact hX₃ X hXX₃ h hh1' hh2
  have hh2' : 2 ≤ h := (not_le.mp hh2).le
  -- the size facts
  have hX0 : 0 < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hh0 : 0 < h := by linarith
  have hL1 : 1 ≤ Real.log X := hX₄ X hXX₄
  have hLpos : 0 < Real.log X := by linarith
  have hθX : X ^ θ ≤ X := by
    have h1 : X ^ θ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hθ1.le
    rwa [Real.rpow_one] at h1
  have hhX : h ≤ X := le_trans hhhi hθX
  have h2hX : 2 * h ≤ X := by
    have hpow : X = X ^ θ * X ^ (1 - θ) := by
      rw [← Real.rpow_add hX0, show θ + (1 - θ) = (1 : ℝ) by ring, Real.rpow_one]
    have h5 := hX₅ X hXX₅
    have h0 : 0 ≤ X ^ θ := Real.rpow_nonneg hX0.le θ
    have h6 := mul_le_mul_of_nonneg_left h5 h0
    linarith
  have hrhh : r * h ≤ h := mul_le_of_le_one_left hh0.le hr1
  have hrhX : (1 + r) * h ≤ X := by linarith
  have hw0 : 0 < (1 + r) * h - h := by
    have := mul_pos hr0 hh0
    linarith
  have hrh : (1 + r) * h - h = r * h := by ring
  -- `M = hX log(X/h)` and `P = hX log X`
  have hlogXh : Real.log (X / h) = Real.log X - Real.log h := Real.log_div hX0.ne' hh0.ne'
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg hh1'
  have hlh : Real.log h ≤ Real.log X := Real.log_le_log hh0 hhX
  have hM0 : 0 ≤ h * X * Real.log (X / h) := by
    rw [hlogXh]
    exact mul_nonneg (mul_nonneg hh0.le hX0.le) (by linarith)
  have hMP : h * X * Real.log (X / h) ≤ h * X * Real.log X := by
    rw [hlogXh]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh0.le hX0.le)
  have hP0 : 0 ≤ h * X * Real.log X := mul_nonneg (mul_nonneg hh0.le hX0.le) hLpos.le
  have h4KtP : 0 ≤ 4 * K * t * (h * X * Real.log X) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) ht0.le) hP0
  -- the a priori bound on the shifted windows
  have hZ := shift_log_le hX0 hh0.le hhX hL1
  have hZ0 : 0 ≤ (X + h) * Real.log (X + h) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hshift : ∀ u ∈ Set.Icc h ((1 + r) * h),
      contVar (X + h) (u - h) ≤ K * (r * h) * ((X + h) * Real.log (X + h)) := by
    intro u hu
    have hul : u - h ≤ r * h := by linarith [hu.2]
    have hul0 : 0 ≤ u - h := by linarith [hu.1]
    have hXhθ : u - h ≤ (X + h) ^ θ := by
      exact le_trans hul (le_trans hrhh (le_trans hhhi
        (Real.rpow_le_rpow hX0.le (by linarith) hθ0.le)))
    have h1 := hAK (X + h) (by linarith) (u - h) hul0 hXhθ
    have h2 : K * (u - h) * (X + h) * Real.log (X + h)
        = (K * ((X + h) * Real.log (X + h))) * (u - h) := by ring
    have h3 : K * (r * h) * ((X + h) * Real.log (X + h))
        = (K * ((X + h) * Real.log (X + h))) * (r * h) := by ring
    rw [h2] at h1
    rw [h3]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hul (mul_nonneg hK hZ0))
  -- integrability on the window
  have hwle : h ≤ (1 + r) * h := by linarith
  have iJ : IntervalIntegrable (fun u => contVar X u) MeasureTheory.volume h ((1 + r) * h) :=
    contVar_intervalIntegrable_h hX0.le hh0.le hwle
  -- the window asymptotic
  have hw := hX₁ X hXX₁ h hh2' hhhi
  rw [abs_le] at hw
  have hmU := mainInt_le hX0 hh0 hwle hhX
  have hmL := mainInt_ge hX0 hh0 hwle hrhX
  -- abbreviations
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∫ u in h..((1 + r) * h), contVar X u := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = K * (r * h) * ((X + h) * Real.log (X + h)) := ⟨_, rfl⟩
  rw [← hAdef] at hw
  rw [← hCdef] at hshift
  have hC : C ≤ K * r * (4 * (h * X * Real.log X)) := by
    rw [hCdef]
    have h1 := mul_le_mul_of_nonneg_left hZ (mul_nonneg hK hr0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
    linarith [h2]
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg (mul_nonneg hK (mul_nonneg hr0.le hh0.le)) hZ0
  -- the upper bound
  have hup : contVar X h - h * X * Real.log (X / h) ≤ ε * h * X * Real.log X := by
    have hpt : ∀ u ∈ Set.Icc h ((1 + r) * h),
        t * contVar X h ≤ t * (1 + t) * contVar X u + (1 + t) * C := by
      intro u hu
      have h1 := contVar_split_le hX0.le hh0.le hu.1 ht0.le
      have h2 := mul_le_mul_of_nonneg_left (hshift u hu) (show (0 : ℝ) ≤ 1 + t by linarith)
      linarith
    have hint : ∫ u in h..((1 + r) * h), t * contVar X h
        ≤ ∫ u in h..((1 + r) * h), (t * (1 + t) * contVar X u + (1 + t) * C) :=
      intervalIntegral.integral_mono_on hwle intervalIntegrable_const
        ((iJ.const_mul (t * (1 + t))).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const (t * contVar X h),
      intervalIntegral.integral_add (iJ.const_mul (t * (1 + t)))
        (intervalIntegrable_const (c := (1 + t) * C)),
      intervalIntegral.integral_const_mul (t * (1 + t)) (contVar X),
      intervalIntegral.integral_const ((1 + t) * C), smul_eq_mul,
      smul_eq_mul, ← hAdef] at hint
    -- `A ≤ w((1 + r)M + ε₁P)`
    have hAw : A ≤ ((1 + r) * h - h)
        * ((1 + r) * (h * X * Real.log (X / h)) + ε₁ * (h * X * Real.log X)) := by
      linarith [hw.2, hmU]
    have hAw' := mul_le_mul_of_nonneg_left hAw
      (show (0 : ℝ) ≤ t * (1 + t) from mul_nonneg ht0.le (by linarith))
    have hdiv1 : ((1 + r) * h - h) * (t * contVar X h)
        ≤ ((1 + r) * h - h) * (t * (1 + t)
          * ((1 + r) * (h * X * Real.log (X / h)) + ε₁ * (h * X * Real.log X)) + (1 + t) * C) := by
      linarith [hint, hAw']
    have hd1 := le_of_mul_le_mul_left hdiv1 hw0
    have hC' := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 1 + t by linarith)
    rw [hrdef] at hd1 hC'
    have hdiv2 : t * contVar X h ≤ t * ((1 + t)
        * ((1 + t * t) * (h * X * Real.log (X / h)) + ε₁ * (h * X * Real.log X))
        + (1 + t) * (4 * K * t * (h * X * Real.log X))) := by
      linarith [hd1, hC']
    have hJ := le_of_mul_le_mul_left hdiv2 ht0
    have m1 : t * (h * X * Real.log (X / h)) ≤ t * (h * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hMP ht0.le
    have m2 : t * t * (h * X * Real.log (X / h)) ≤ t * (h * X * Real.log X) :=
      le_trans (mul_le_mul_of_nonneg_right htt hM0) m1
    have m3 : t * t * t * (h * X * Real.log (X / h)) ≤ t * (h * X * Real.log X) := by
      have h0 := mul_le_of_le_one_left (mul_nonneg ht0.le ht0.le) ht1
      have h1 : t * t * t ≤ t := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 hM0) m1
    have m4 : t * (ε₁ * (h * X * Real.log X)) ≤ ε₁ * (h * X * Real.log X) :=
      mul_le_of_le_one_left (mul_nonneg hε₁.le hP0) ht1
    have m5 : t * (4 * K * t * (h * X * Real.log X)) ≤ 4 * K * t * (h * X * Real.log X) :=
      mul_le_of_le_one_left h4KtP ht1
    have hfin : (3 * t + 2 * ε₁ + 8 * K * t) * (h * X * Real.log X)
        ≤ ε * (h * X * Real.log X) :=
      mul_le_mul_of_nonneg_right (by rw [hε₁def]; linarith [htε]) hP0
    linarith [hJ, m1, m2, m3, m4, m5, hfin]
  -- the lower bound
  have hlo : -(ε * h * X * Real.log X) ≤ contVar X h - h * X * Real.log (X / h) := by
    have hpt : ∀ u ∈ Set.Icc h ((1 + r) * h),
        t * contVar X u ≤ t * (1 + t) * contVar X h + (1 + t) * C := by
      intro u hu
      have h1 := contVar_split_le' hX0.le hh0.le hu.1 ht0.le
      have h2 := mul_le_mul_of_nonneg_left (hshift u hu) (show (0 : ℝ) ≤ 1 + t by linarith)
      linarith
    have hint : ∫ u in h..((1 + r) * h), t * contVar X u
        ≤ ∫ u in h..((1 + r) * h), (t * (1 + t) * contVar X h + (1 + t) * C) :=
      intervalIntegral.integral_mono_on hwle (iJ.const_mul t) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const_mul t (contVar X),
      intervalIntegral.integral_const (t * (1 + t) * contVar X h + (1 + t) * C), smul_eq_mul,
      ← hAdef] at hint
    -- `log(X/((1 + r)h)) ≥ log(X/h) - r`
    have hlr : Real.log (1 + r) ≤ r := by
      have := log_le_sub_one_of_pos' (show (0 : ℝ) < 1 + r by linarith)
      linarith
    have hlog : Real.log (X / h) - r ≤ Real.log (X / ((1 + r) * h)) := by
      rw [Real.log_div hX0.ne' (mul_pos (show (0 : ℝ) < 1 + r by linarith) hh0).ne',
        Real.log_mul (show (0 : ℝ) < 1 + r by linarith).ne' hh0.ne', hlogXh]
      linarith
    have hmL' : ((1 + r) * h - h) * (h * X * (Real.log (X / h) - r))
        ≤ ((1 + r) * h - h) * (h * X * Real.log (X / ((1 + r) * h))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (mul_nonneg hh0.le hX0.le)) hw0.le
    have hrP : r * (h * X) ≤ r * (h * X * Real.log X) := by
      have h1 : h * X ≤ h * X * Real.log X := by
        have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hh0.le hX0.le)
        linarith
      exact mul_le_mul_of_nonneg_left h1 hr0.le
    -- `A ≥ w(M - rP - ε₁P)`
    have hAw : ((1 + r) * h - h)
        * (h * X * Real.log (X / h) - r * (h * X * Real.log X) - ε₁ * (h * X * Real.log X))
        ≤ A := by
      have hw0' := hw0.le
      have h3 : ((1 + r) * h - h) * (r * (h * X)) ≤ ((1 + r) * h - h) * (r * (h * X * Real.log X)) :=
        mul_le_mul_of_nonneg_left hrP hw0'
      linarith [hw.1, hmL, hmL', h3]
    have hAw' := mul_le_mul_of_nonneg_left hAw ht0.le
    have hdiv1 : ((1 + r) * h - h) * (t * (h * X * Real.log (X / h)
          - r * (h * X * Real.log X) - ε₁ * (h * X * Real.log X)))
        ≤ ((1 + r) * h - h) * (t * (1 + t) * contVar X h + (1 + t) * C) := by
      linarith [hint, hAw']
    have hd1 := le_of_mul_le_mul_left hdiv1 hw0
    have hC' := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 1 + t by linarith)
    rw [hrdef] at hd1 hC'
    have hdiv2 : t * (h * X * Real.log (X / h) - t * t * (h * X * Real.log X)
          - ε₁ * (h * X * Real.log X))
        ≤ t * ((1 + t) * contVar X h + (1 + t) * (4 * K * t * (h * X * Real.log X))) := by
      linarith [hd1, hC']
    have hJ := le_of_mul_le_mul_left hdiv2 ht0
    have hJ0 : 0 ≤ contVar X h := contVar_nonneg hX0.le h
    have m1 : t * t * (h * X * Real.log X) ≤ t * (h * X * Real.log X) :=
      mul_le_mul_of_nonneg_right htt hP0
    have m2 : t * (4 * K * t * (h * X * Real.log X)) ≤ 4 * K * t * (h * X * Real.log X) :=
      mul_le_of_le_one_left h4KtP ht1
    have m3 : t * (h * X * Real.log (X / h)) ≤ t * (h * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hMP ht0.le
    have hE0 : 0 ≤ t * t * (h * X * Real.log X) + ε₁ * (h * X * Real.log X)
        + (1 + t) * (4 * K * t * (h * X * Real.log X)) :=
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ht0.le ht0.le) hP0) (mul_nonneg hε₁.le hP0))
        (mul_nonneg (by linarith) h4KtP)
    -- `(1 + t)(M - tM - E) ≤ (1 + t) J`
    have hfac : (1 + t) * (h * X * Real.log (X / h) - t * (h * X * Real.log (X / h))
          - (t * t * (h * X * Real.log X) + ε₁ * (h * X * Real.log X)
            + (1 + t) * (4 * K * t * (h * X * Real.log X))))
        ≤ (1 + t) * contVar X h := by
      have hq : 0 ≤ t * t * (h * X * Real.log (X / h)) := mul_nonneg (mul_nonneg ht0.le ht0.le) hM0
      have hq2 : 0 ≤ t * (t * t * (h * X * Real.log X) + ε₁ * (h * X * Real.log X)
          + (1 + t) * (4 * K * t * (h * X * Real.log X))) := mul_nonneg ht0.le hE0
      linarith [hJ, hq, hq2]
    have hJ2 := le_of_mul_le_mul_left hfac (show (0 : ℝ) < 1 + t by linarith)
    have hfin : (3 * t + 2 * ε₁ + 8 * K * t) * (h * X * Real.log X)
        ≤ ε * (h * X * Real.log X) :=
      mul_le_mul_of_nonneg_right (by rw [hε₁def]; linarith [htε]) hP0
    have htP : 0 ≤ t * (h * X * Real.log X) := mul_nonneg ht0.le hP0
    have hεP : 0 ≤ ε₁ * (h * X * Real.log X) := mul_nonneg hε₁.le hP0
    linarith [hJ2, m1, m2, m3, hfin, htP, hεP]
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ## The composition -/

/-- **`SVRelToFixedStatement` from the window asymptotic**: `SVWindowStatement` and
`ContVarNearOneStatement` give `SVRelToFixedStatement`. For `θ < 1 - B₁`, take
`θ' = (θ + 1 - B₁)/2`; the window asymptotic at `θ'` gives the a priori bound at `θ`
(`contVar_apriori_of_window`), and the unsmoothing gives `ContVarAsymp θ`
(`contVarAsymp_of_window`). -/
theorem svRelToFixed_of_steps (hW : SVWindowStatement) (hN : ContVarNearOneStatement) :
    SVRelToFixedStatement := by
  intro B₁ hB0 hB1 hRH hR θ hθ0 hθ
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : ℝ, θ' = (θ + (1 - B₁)) / 2 := ⟨_, rfl⟩
  have hθθ' : θ < θ' := by rw [hθ'def]; linarith
  have hθ'B : θ' < 1 - B₁ := by rw [hθ'def]; linarith
  have hθ'1 : θ' < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hW' := hW B₁ hB0 hB1 hRH hR θ' (by linarith) hθ'B
  have hWθ := hW B₁ hB0 hB1 hRH hR θ hθ0 hθ
  exact contVarAsymp_of_window hθ0 hθ1 hWθ (contVar_apriori_of_window hθ0 hθθ' hθ'1 hW' hN) hN

/-- **`GMDirectStatement` from the window asymptotic**: with run 65's split,
`GMThm7DirectStatement`, `SVWindowStatement`, `ContVarNearOneStatement` and
`MontgomerySmallAlphaStatement` give `GMDirectStatement`. -/
theorem gmDirect_of_window (hT7 : GMThm7DirectStatement) (hW : SVWindowStatement)
    (hN : ContVarNearOneStatement) (hM : MontgomerySmallAlphaStatement) : GMDirectStatement :=
  gmDirect_of_split hT7 (svRelToFixed_of_steps hW hN) hM

end MPCClean

#print axioms MPCClean.winDev_add
#print axioms MPCClean.winSq_split_le
#print axioms MPCClean.winSq_split_le'
#print axioms MPCClean.shift_intervalIntegrable
#print axioms MPCClean.shift_integral_le
#print axioms MPCClean.contVar_split_le
#print axioms MPCClean.contVar_split_le'
#print axioms MPCClean.contVar_nonneg
#print axioms MPCClean.contVar_le_of_le
#print axioms MPCClean.measurable_contVar_h
#print axioms MPCClean.contVar_intervalIntegrable_h
#print axioms MPCClean.contVar_le_avg
#print axioms MPCClean.mainTerm_continuousOn
#print axioms MPCClean.mainTerm_intervalIntegrable
#print axioms MPCClean.mainInt_le
#print axioms MPCClean.mainInt_ge
#print axioms MPCClean.contVar_small_upper
#print axioms MPCClean.shift_log_le
#print axioms MPCClean.contVar_apriori_of_window
#print axioms MPCClean.contVarAsymp_of_window
#print axioms MPCClean.svRelToFixed_of_steps
#print axioms MPCClean.gmDirect_of_window
