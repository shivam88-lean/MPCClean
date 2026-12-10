import MPCClean.DiscreteToCont

/-!
# Angle 13 step 9 (run 19): the exact pieces of the Saffari–Vaughan passage

`SaffariVaughanStatement` (`GMSplit.lean`) was one of the two unproved named inputs left in the
backbone `fNearOne_of_avgPair_two_split` (`DiscreteToCont.lean`); run 23 proves it
(`saffariVaughan_holds` in `SVAvgMain.lean`). It asks that the fixed-`h`
asymptotic `ContVarAsymp θ`,
`J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy = hX log(X/h) + o(hX log X)`,
give Goldston's relative-`δ` asymptotic `RelVarAsymp A₂` (notes, arXiv math/0412313, eq. 9.1) when
`1 - 1/A₂ < θ`. Chan proves this direction under RH with secondary terms (arXiv math/0206292,
Theorem 2.1); run 18 derived the leading-order form without RH, on paper.

Write `f(y, h) = ψ(y + h) - ψ(y) - h`,
`B(Y, δ) = ∫_{Y/2}^{Y} f(y, δy)² dy` (one dyadic block of `I(X, δ)`) and
`A(Y, Δ) = ∫₀^Δ B(Y, δ) dδ`.

Proved here (exact statements, no hypotheses beyond those displayed):

* `winDev_shift`: the window identity `f(y, δy) - f(y, Δy) = f(y(1 + Δ), (δ - Δ)y)`, which drives
  the unsmoothing step.
* `relVar_eq`: `I(X, δ) = ∫₁^X f(y, δy)² dy`, i.e. the integrand of `relVar` is `winSq (δy) y`.
* `quad_step`: `|a - x| ≤ k √(a + x)` gives `|a - x| ≤ k √(2a) + k²` (for `a, x, k ≥ 0`); an
  alternative to the next lemma for the unsmoothing step, not used by the statements below.
* `sq_sub_le_of_abs_sqrt_sub_le`: `|√x - √a| ≤ √b` gives `|x - a| ≤ 2√a√b + b`; with
  Minkowski's inequality in `L²` this is the unsmoothing estimate `|B - a| ≤ 2√(ab) + b`.
* `integral_div_eq_of_primitive`: for `g` integrable on `[0, b]`, measurable and right-continuous
  on `(a, b)`, and `J(t) = ∫₀^t g`, the integration by parts
  `∫_a^b g(y)/y dy = J(b)/b - J(a)/a + ∫_a^b J(t)/t² dt` (`0 < a ≤ b`).
* `winSq_integral_div_eq`: the same for `g = f(·, h)²`, `h ≥ 0`, so `J = J(·, h)` is `contVar`:
  `∫_a^b f(y, h)² dy/y = J(b, h)/b - J(a, h)/a + ∫_a^b J(t, h) t⁻² dt`. The inputs are that `ψ` is
  measurable and right-continuous (it is a step function in `⌊y⌋`).

Stated here as `Prop`s, with the ranges the run 18 review asked for (`SVAvgStatement` is proved in run 23,
`svAvg_holds` in `SVAvgMain.lean`;
`SVUnsmoothStatement` is proved in run 21, `svUnsmooth_holds` in `SVUnsmooth.lean`, and
`SVDyadicStatement` in run 20, `svDyadic_holds` in `SVDyadic.lean`):

* `SVAvgStatement`: `ContVarAsymp θ` gives `AvgBlockAsymp θ`, the averaged asymptotic
  `A(Y, Δ) = (3/16)Δ²Y² log(1/Δ) + o(Δ²Y² log Y)` for `(log Y)⁻⁴ ≤ ΔY ≤ (Y/2)^θ`, plus the
  upper bound `A(Y, Δ) ≤ C Δ²Y² log Y` for all `0 ≤ ΔY ≤ (Y/2)^θ`. (Tonelli with `h = δy`, then
  `winSq_integral_div_eq`; windows shorter than `(log Y)⁻⁴` use the unconditional bounds of
  `ContVarSmall.lean`.)
* `SVUnsmoothStatement`: `AvgBlockAsymp θ` gives `BlockAsymp θ`,
  `B(Y, Δ) = (3/8)ΔY² log(1/Δ) + o(ΔY² log Y)` for `(log Y)⁻⁴ ≤ ΔY` and `2ΔY ≤ (Y/2)^θ`, plus
  `B(Y, Δ) ≤ C ΔY² log Y` for `0 ≤ Δ`, `2ΔY ≤ (Y/2)^θ`. (Average `winDev_shift` over
  `δ ∈ [Δ, Δ(1 + η)]`; the shifted term is exactly `A((1 + Δ)Y, ηΔ/(1 + Δ))`; then
  `sq_sub_le_of_abs_sqrt_sub_le`.)
* `SVDyadicStatement`: `BlockAsymp θ` gives `RelVarAsymp A₂` when `1 - 1/A₂ < θ`. (Sum the blocks
  `Y = X/2^k`, `k < K`; the rest is `O(4^{-K} δX² log X)` by the upper bound, plus a constant
  `M(Y₁)` from `y ≤ 2Y₁`, which `δX² log(1/δ) ≥ X/(log X)³` absorbs.)

`saffariVaughan_of_split` Lean-checks that the three compose to `SaffariVaughanStatement`, and
`fNearOne_of_avgPair_sv_split` is the backbone with these inputs in its place.

Nothing here is new mathematics, and nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## The window deviation and the shift identity -/

/-- `f(y, h) = ψ(y + h) - ψ(y) - h`. -/
noncomputable def winDev (y h : ℝ) : ℝ := Chebyshev.psi (y + h) - Chebyshev.psi y - h

theorem winSq_eq_winDev_sq (h y : ℝ) : winSq h y = winDev y h ^ 2 := rfl

/-- **The window identity**: `f(y, δy) - f(y, Δy) = f(y(1 + Δ), (δ - Δ)y)`. -/
theorem winDev_shift (y δ Δ : ℝ) :
    winDev y (δ * y) - winDev y (Δ * y) = winDev (y * (1 + Δ)) ((δ - Δ) * y) := by
  unfold winDev
  rw [show y * (1 + Δ) + (δ - Δ) * y = y + δ * y by ring,
    show y * (1 + Δ) = y + Δ * y by ring]
  ring

/-- The integrand of `relVar` is `winSq (δy) y`: `I(X, δ) = ∫₁^X f(y, δy)² dy`. -/
theorem relVar_eq (X δ : ℝ) : relVar X δ = ∫ y in (1 : ℝ)..X, winSq (δ * y) y := by
  have e : (fun y : ℝ => (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2)
      = fun y => winSq (δ * y) y := by
    funext y
    unfold winSq
    rw [show (1 + δ) * y = y + δ * y by ring]
  unfold relVar
  rw [e]

/-! ## Two real-number steps -/

/-- **The quadratic step**: for `a, x, k ≥ 0`, `|a - x| ≤ k √(a + x)` gives
`|a - x| ≤ k √(2a) + k²`. -/
theorem quad_step {a x k : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (h : |a - x| ≤ k * Real.sqrt (a + x)) : |a - x| ≤ k * Real.sqrt (2 * a) + k ^ 2 := by
  have hq : 0 ≤ Real.sqrt (a + x) := Real.sqrt_nonneg _
  have hqq : Real.sqrt (a + x) ^ 2 = a + x := Real.sq_sqrt (by linarith)
  have hs : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hss : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  rcases le_total x a with hxa | hax
  · have h1 : Real.sqrt (a + x) ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith)
    have h2 : k * Real.sqrt (a + x) ≤ k * Real.sqrt (2 * a) := mul_le_mul_of_nonneg_left h1 hk
    linarith
  · have habs : |a - x| = x - a := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    rw [habs] at h ⊢
    have hd : 0 ≤ x - a := by linarith
    have hsq : (x - a) * (x - a) ≤ (k * Real.sqrt (a + x)) * (k * Real.sqrt (a + x)) :=
      mul_le_mul h h hd (mul_nonneg hk hq)
    have E1 : k ^ 2 * Real.sqrt (a + x) ^ 2 = k ^ 2 * (a + x) := by rw [hqq]
    have E2 : k ^ 2 * Real.sqrt (2 * a) ^ 2 = k ^ 2 * (2 * a) := by rw [hss]
    by_contra hcon
    rw [not_le] at hcon
    have hm : 0 ≤ k * Real.sqrt (2 * a) := mul_nonneg hk hs
    have P1 : 0 < (x - a) * (x - a - (k * Real.sqrt (2 * a) + k ^ 2)) :=
      mul_pos (by linarith) (by linarith)
    have P2 : 0 ≤ (k * Real.sqrt (2 * a)) * (x - a - k * Real.sqrt (2 * a)) :=
      mul_nonneg hm (by linarith)
    nlinarith [P1, P2, E1, E2, hsq]

/-- **The unsmoothing step**: for `a, b, x ≥ 0`, `|√x - √a| ≤ √b` gives
`|x - a| ≤ 2 √a √b + b`. With `x = ‖u - v‖²`, `a = ‖u‖²`, `b = ‖v‖²` in `L²`, the hypothesis is
Minkowski's inequality. -/
theorem sq_sub_le_of_abs_sqrt_sub_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : |Real.sqrt x - Real.sqrt a| ≤ Real.sqrt b) :
    |x - a| ≤ 2 * (Real.sqrt a * Real.sqrt b) + b := by
  have hp : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hq : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hr : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have ep : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have eq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have er : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hpq : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg hp hq
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · rcases le_total (Real.sqrt b) (Real.sqrt a) with hqp | hpq'
    · have hlow : 0 ≤ Real.sqrt a - Real.sqrt b := by linarith
      have hm : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a - Real.sqrt b)
          ≤ Real.sqrt x * Real.sqrt x := mul_self_le_mul_self hlow (by linarith)
      nlinarith [hm, ep, eq2, er, hpq, hb]
    · have hm : Real.sqrt a * Real.sqrt a ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_left hpq' hp
      nlinarith [hm, ep, eq2, er, hpq, hb, hx]
  · have hup : Real.sqrt x ≤ Real.sqrt a + Real.sqrt b := by linarith
    have hm : Real.sqrt x * Real.sqrt x
        ≤ (Real.sqrt a + Real.sqrt b) * (Real.sqrt a + Real.sqrt b) :=
      mul_self_le_mul_self hr hup
    nlinarith [hm, ep, eq2, er]

/-! ## Integration by parts against the primitive -/

/-- **Integration by parts against `J`**: if `g` is integrable on `[0, b]`, measurable, and
right-continuous at every point of `(a, b)`, and `J(t) = ∫₀^t g`, then for `0 < a ≤ b`
`∫_a^b g(y)/y dy = J(b)/b - J(a)/a + ∫_a^b J(t)/t² dt`.
(`J` has right derivative `g` on `(a, b)`, and the fundamental theorem of calculus with right
derivatives applies to `J(t)/t`.) -/
theorem integral_div_eq_of_primitive {g J : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hJ : ∀ t, J t = ∫ y in (0 : ℝ)..t, g y)
    (hint : IntervalIntegrable g MeasureTheory.volume 0 b) (hmeas : Measurable g)
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ioi x) x) :
    ∫ y in a..b, g y / y = J b / b - J a / a + ∫ t in a..b, J t / t ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hJf : J = fun t => ∫ y in (0 : ℝ)..t, g y := funext hJ
  have hsub : ∀ x ∈ Set.Icc a b, IntervalIntegrable g MeasureTheory.volume 0 x := by
    intro x hx
    apply hint.mono_set
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ x by linarith [hx.1]), Set.uIcc_of_le hb.le]
    exact Set.Icc_subset_Icc le_rfl hx.2
  have hint_ab : IntervalIntegrable g MeasureTheory.volume a b := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb.le]
    exact Set.Icc_subset_Icc ha.le le_rfl
  -- `J` is continuous on `[a, b]`.
  have hJc : ContinuousOn J (Set.Icc a b) := by
    have hI : MeasureTheory.IntegrableOn g (Set.uIcc 0 b) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hb.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp hint
    have h0 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, g t) (Set.uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval hI
    rw [Set.uIcc_of_le hb.le] at h0
    rw [hJf]
    exact h0.mono (Set.Icc_subset_Icc ha.le le_rfl)
  -- `J` has right derivative `g x` at every `x ∈ (a, b)`.
  have hJd : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt J (g x) (Set.Ioi x) x := by
    intro x hx
    have hx0 : IntervalIntegrable g MeasureTheory.volume 0 x := hsub x ⟨hx.1.le, hx.2.le⟩
    have hm : StronglyMeasurableAtFilter g (𝓝[Set.Ioi x] x) :=
      hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    have h1 : HasDerivWithinAt (fun u => ∫ y in (0 : ℝ)..u, g y) (g x) (Set.Ici x) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hx0 hm (hrc x hx)
    rw [hJf]
    exact h1.mono Set.Ioi_subset_Ici_self
  -- `J(t)/t` has right derivative `g x / x - J x / x²`.
  have hΦd : ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (fun t => J t / t) (g x / x - J x / x ^ 2) (Set.Ioi x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans ha hx.1).ne'
    have h1 : HasDerivWithinAt (fun y => J y / id y) ((g x * id x - J x * 1) / id x ^ 2)
        (Set.Ioi x) x := (hJd x hx).div (hasDerivWithinAt_id x (Set.Ioi x)) hx0
    have e : (g x * id x - J x * 1) / id x ^ 2 = g x / x - J x / x ^ 2 := by
      simp only [id_eq]
      rw [sub_div, mul_one, pow_two, mul_div_mul_right _ _ hx0]
    rw [e] at h1
    exact h1
  have hΦc : ContinuousOn (fun t => J t / t) (Set.Icc a b) := by
    apply hJc.div continuousOn_id
    intro x hx
    exact (lt_of_lt_of_le ha hx.1).ne'
  -- Integrability of the two pieces.
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono
      (fun x hx => Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le ha hx.1).ne')
  have hdiv_int : IntervalIntegrable (fun y => g y / y) MeasureTheory.volume a b := by
    simpa only [div_eq_mul_inv] using hint_ab.mul_continuousOn hinv
  have hJ2c : ContinuousOn (fun t => J t / t ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    apply hJc.div (continuous_pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'
  have hJ2_int : IntervalIntegrable (fun t => J t / t ^ 2) MeasureTheory.volume a b :=
    hJ2c.intervalIntegrable
  have hftc : ∫ y in a..b, (g y / y - J y / y ^ 2) = J b / b - J a / a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hΦc hΦd
      (hdiv_int.sub hJ2_int)
  rw [intervalIntegral.integral_sub hdiv_int hJ2_int] at hftc
  linarith

/-! ## The case `g = f(·, h)²` -/

/-- `ψ` is measurable: it is a function of `⌊y⌋₊`. -/
theorem measurable_psi : Measurable Chebyshev.psi := by
  have e : Chebyshev.psi = fun y => psiN ⌊y⌋₊ := funext psi_eq_psiN
  rw [e]
  have hp : Measurable psiN := measurable_from_nat
  exact hp.comp Nat.measurable_floor

theorem measurable_winSq (h : ℝ) : Measurable (winSq h) := by
  have e : winSq h = fun y => (Chebyshev.psi (y + h) - Chebyshev.psi y - h) ^ 2 := by
    funext y
    rfl
  rw [e]
  exact (((measurable_psi.comp (measurable_add_const h)).sub measurable_psi).sub
    measurable_const).pow_const 2

/-- `y ↦ f(y, h)²` is right-continuous at every `x ≥ 0` (for `h ≥ 0`): it is constant on
`[x, c)` with `c = min(⌊x⌋ + 1, ⌊x + h⌋ + 1 - h)`. -/
theorem winSq_rightCont (h : ℝ) (hh : 0 ≤ h) (x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt (winSq h) (Set.Ioi x) x := by
  set c : ℝ := min ((⌊x⌋₊ : ℝ) + 1) ((⌊x + h⌋₊ : ℝ) + 1 - h) with hc
  have hxc : x < c := by
    rw [hc, lt_min_iff]
    constructor
    · exact Nat.lt_floor_add_one x
    · have := Nat.lt_floor_add_one (x + h)
      linarith
  have hU : Set.Ioo x c ∈ 𝓝[Set.Ioi x] x := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (x - 1) c, isOpen_Ioo, ⟨by linarith, hxc⟩, ?_⟩
    intro z hz
    exact ⟨hz.2, hz.1.2⟩
  have heq : ∀ z ∈ Set.Ioo x c, winSq h z = winSq h x := by
    intro z hz
    have hz0 : 0 ≤ z := by linarith [hz.1]
    have hzc1 : z < (⌊x⌋₊ : ℝ) + 1 := lt_of_lt_of_le hz.2 (min_le_left _ _)
    have hzc2 : z < (⌊x + h⌋₊ : ℝ) + 1 - h := lt_of_lt_of_le hz.2 (min_le_right _ _)
    have f1 : ⌊z⌋₊ = ⌊x⌋₊ := by
      rw [Nat.floor_eq_iff hz0]
      exact ⟨le_trans (Nat.floor_le hx) hz.1.le, hzc1⟩
    have f2 : ⌊z + h⌋₊ = ⌊x + h⌋₊ := by
      rw [Nat.floor_eq_iff (by linarith)]
      have := Nat.floor_le (show 0 ≤ x + h by linarith)
      constructor
      · linarith [hz.1]
      · linarith
    unfold winSq
    rw [psi_eq_psiN (z + h), psi_eq_psiN z, psi_eq_psiN (x + h), psi_eq_psiN x, f1, f2]
  have hev : (winSq h) =ᶠ[𝓝[Set.Ioi x] x] (fun _ => winSq h x) :=
    Filter.eventually_of_mem hU heq
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

theorem winSq_intervalIntegrable (h : ℝ) (hh : 0 ≤ h) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (winSq h) MeasureTheory.volume 0 b := by
  have hN := (contVar_aux h hh (⌊b⌋₊ + 1)).1
  apply hN.mono_set
  rw [Set.uIcc_of_le hb, Set.uIcc_of_le (Nat.cast_nonneg _)]
  apply Set.Icc_subset_Icc le_rfl
  push_cast
  exact (Nat.lt_floor_add_one b).le

/-- **Integration by parts for `f(·, h)²`**: for `h ≥ 0` and `0 < a ≤ b`,
`∫_a^b f(y, h)² dy/y = J(b, h)/b - J(a, h)/a + ∫_a^b J(t, h) t⁻² dt`. -/
theorem winSq_integral_div_eq (h : ℝ) (hh : 0 ≤ h) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, winSq h y / y
      = contVar b h / b - contVar a h / a + ∫ t in a..b, contVar t h / t ^ 2 :=
  integral_div_eq_of_primitive (g := winSq h) (J := fun t => contVar t h) ha hab
    (fun _ => rfl) (winSq_intervalIntegrable h hh (by linarith))
    (measurable_winSq h) (fun x hx => winSq_rightCont h hh x (by linarith [hx.1]))

/-! ## The blocks and the three named steps -/

/-- `B(Y, δ) = ∫_{Y/2}^{Y} f(y, δy)² dy`, one dyadic block of `I(X, δ)`. -/
noncomputable def svB (Y δ : ℝ) : ℝ := ∫ y in (Y / 2)..Y, winSq (δ * y) y

/-- `A(Y, Δ) = ∫₀^Δ B(Y, δ) dδ`. For `Y ≥ 0`, `δ ↦ B(Y, δ)` is measurable and bounded on every
`[a, b] ⊆ [0, ∞)`, hence interval integrable there (run 21: `measurable_svB`,
`svB_intervalIntegrable` in `SVUnsmooth.lean`), so for `Y, Δ ≥ 0` this is a genuine integral and not
Mathlib's junk value `0`. (`δ ↦ B(Y, δ)` is also continuous, by bounded convergence, but that is not
proved and not needed.) -/
noncomputable def svA (Y Δ : ℝ) : ℝ := ∫ δ in (0 : ℝ)..Δ, svB Y δ

/-- The averaged block asymptotic:
`A(Y, Δ) = (3/16) Δ² Y² log(1/Δ) + o(Δ² Y² log Y)` uniformly for
`(log Y)⁻⁴ ≤ ΔY ≤ (Y/2)^θ`, and `A(Y, Δ) ≤ C Δ² Y² log Y` for all `0 ≤ Δ`, `ΔY ≤ (Y/2)^θ`.
(The main term is `(3/8) Y² · ½ Δ² log(1/Δ)`; terms of size `O(Δ² Y²)` are below the error.) -/
def AvgBlockAsymp (θ : ℝ) : Prop :=
  (∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, (Real.log Y)⁻¹ ^ 4 ≤ Δ * Y → Δ * Y ≤ (Y / 2) ^ θ →
    |svA Y Δ - 3 / 16 * Δ ^ 2 * Y ^ 2 * Real.log (1 / Δ)|
      ≤ ε * Δ ^ 2 * Y ^ 2 * Real.log Y) ∧
  (∃ C Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, 0 ≤ Δ → Δ * Y ≤ (Y / 2) ^ θ →
    svA Y Δ ≤ C * Δ ^ 2 * Y ^ 2 * Real.log Y)

/-- The block asymptotic: `B(Y, Δ) = (3/8) Δ Y² log(1/Δ) + o(Δ Y² log Y)` uniformly for
`(log Y)⁻⁴ ≤ ΔY` and `2ΔY ≤ (Y/2)^θ`, and `B(Y, Δ) ≤ C Δ Y² log Y` for all `0 ≤ Δ`,
`2ΔY ≤ (Y/2)^θ`. -/
def BlockAsymp (θ : ℝ) : Prop :=
  (∀ ε > 0, ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, (Real.log Y)⁻¹ ^ 4 ≤ Δ * Y →
    2 * (Δ * Y) ≤ (Y / 2) ^ θ →
    |svB Y Δ - 3 / 8 * Δ * Y ^ 2 * Real.log (1 / Δ)| ≤ ε * Δ * Y ^ 2 * Real.log Y) ∧
  (∃ C Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ Δ : ℝ, 0 ≤ Δ → 2 * (Δ * Y) ≤ (Y / 2) ^ θ →
    svB Y Δ ≤ C * Δ * Y ^ 2 * Real.log Y)

/-- STATEMENT, proved in run 23 (`svAvg_holds` in `SVAvgMain.lean`): the averaging step of Chan's
proof of his Theorem 2.1
(arXiv math/0206292, under RH there), at leading order and without RH (run 18 derivation,
steps 1–2). Run 22 (`SVAvgReduce.lean`) proves the exact reduction below (`svA_eq_reduced`,
`svA_eq_contVar`) and the upper clause (`avgBlock_upper`), and reduces this statement to its
asymptotic clause (`svAvg_of_main : SVAvgMainStatement → SVAvgStatement`). Averaging over `δ` and substituting `h = δy` (Tonelli) gives
`A(Y, Δ) = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^{Y} f(y, h)² dy/y dh`; `winSq_integral_div_eq` turns the
inner integral into values of `J(·, h)`. `ContVarAsymp θ` applies for `(log t)⁻⁴ ≤ h ≤ t^θ`.
Smaller `h` need the two-sided bounds `contVar_nat_small_bounds` with `contVar_floor_sandwich`
(`ContVarSmall.lean`), which hold for every `0 ≤ h < 1`, plus the main-term mismatch
`h t log(1/h)`, which is `O((log Y)⁻⁸ log log Y)` after integrating in `h`; `contVarAsymp_small`
alone does not suffice, since it stops at `h = (log X)⁻⁴`. -/
def SVAvgStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ContVarAsymp θ → AvgBlockAsymp θ

/-- STATEMENT, proved in run 21 (`svUnsmooth_holds` in `SVUnsmooth.lean`): the unsmoothing step of
Chan's proof of Theorem 2.1 (there under RH, by Cauchy–Schwarz with `η = (log 1/Δ)⁻⁴` and secondary
terms), at leading order and without RH: for `δ ∈ [Δ, Δ(1 + η)]`, `winDev_shift` writes
`f(y, Δy) = u - v` with `u = f(y, δy)`, `v = f(y(1 + Δ), (δ - Δ)y)`; over
`[Y/2, Y] × [Δ, Δ(1 + η)]`, `‖u‖² = A(Y, Δ(1 + η)) - A(Y, Δ)` and, by the substitution
`w = (1 + Δ)y`, `‖v‖² = A((1 + Δ)Y, ηΔ/(1 + Δ))` exactly. The proof uses the pointwise bounds
`t(u - v)² ≤ t(1 + t)u² + (1 + t)v²` and `t(1 - t)u² - (1 - t)v² ≤ t(u - v)²` with `η = t²`, not
Minkowski. -/
def SVUnsmoothStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → AvgBlockAsymp θ → BlockAsymp θ

/-- STATEMENT, proved in run 20 (`svDyadic_holds` in `SVDyadic.lean`; run 18 derivation, step 4):
`I(X, δ) = ∑_{k<K} B(X/2^k, δ)
+ ∫₁^{X/2^K} f(y, δy)² dy`; the blocks give `½(1 - 4^{-K}) δX² log(1/δ) + o(δX² log X)`, the
rest is `O(4^{-K} δX² log X) + M(Y₁)` with `M(Y₁)` independent of `δ` and `X` (absorbed since
`δX² log(1/δ) ≥ X/(log X)³`), and `log X = O(log(1/δ))` on the range of
`RelVarAsymp A₂`. `K` is fixed from `ε` before `X₀` is chosen, so that `δY ≥ (log Y)⁻⁴` holds for
the blocks `k < K` at the bottom of the `δ`-range. `1 - 1/A₂ < θ` makes `2δY ≤ (Y/2)^θ` hold for
every `Y ≤ X` once `X` is large. -/
def SVDyadicStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A₂ : ℝ, 1 ≤ A₂ → 1 - 1 / A₂ < θ → BlockAsymp θ → RelVarAsymp A₂

/-- **The Saffari–Vaughan split composes**: the three steps give `SaffariVaughanStatement`. -/
theorem saffariVaughan_of_split (h1 : SVAvgStatement) (h2 : SVUnsmoothStatement)
    (h3 : SVDyadicStatement) : SaffariVaughanStatement := by
  intro θ hθ0 hθ2 A₂ hA hθA hC
  have hθ1 : θ < 1 := by linarith
  exact h3 θ hθ0 hθ1 A₂ hA hθA (h2 θ hθ0 hθ1 (h1 θ hθ0 hθ1 hC))

/-- **The backbone with the Saffari–Vaughan split**: under RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η`, the three Saffari–Vaughan steps and `GMConverseStatement` give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_sv_split (h1 : SVAvgStatement) (h2 : SVUnsmoothStatement)
    (h3 : SVDyadicStatement) (h4 : GMConverseStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_two_split (saffariVaughan_of_split h1 h2 h3) h4 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.winSq_eq_winDev_sq
#print axioms MPCClean.winDev_shift
#print axioms MPCClean.relVar_eq
#print axioms MPCClean.quad_step
#print axioms MPCClean.sq_sub_le_of_abs_sqrt_sub_le
#print axioms MPCClean.integral_div_eq_of_primitive
#print axioms MPCClean.measurable_psi
#print axioms MPCClean.measurable_winSq
#print axioms MPCClean.winSq_rightCont
#print axioms MPCClean.winSq_intervalIntegrable
#print axioms MPCClean.winSq_integral_div_eq
#print axioms MPCClean.saffariVaughan_of_split
#print axioms MPCClean.fNearOne_of_avgPair_sv_split
