import Mathlib
import MPCClean.SVRelFixed

/-!
# Angle 16 (run 66): R1, the sector identity and its rectangle sandwich

Tools for the proof of `SVWindowStatement` (`SVRelFixed.lean`; proved in run 69, `svWindow_holds`,
`SVWindow.lean`). With `w(y, u) = winSq u y`,
`J(Y, u) = contVar Y u` and `I(Y, δ) = relVar Y δ`, for `0 ≤ a ≤ b` and `1 ≤ Y' ≤ Y`:

* R1, the sector identity (`sector_eq`):
  `∫_a^b (I(Y, δ) - I(Y', δ)) dδ = ∫_{Y'}^Y y⁻¹ ∫_{ay}^{by} w(y, u) du dy`
  (Tonelli on `[a, b] × [Y', Y]`, then `u = δy`).
* The rectangle sandwich: the sector `{ay ≤ u ≤ by, Y' ≤ y ≤ Y}` contains `[Y', Y] × [p, q]`
  when `aY ≤ p ≤ q ≤ bY'`, and lies in `[Y', Y] × [p, q]` when `p ≤ aY'` and `bY ≤ q`. Since
  `w ≥ 0` and `Y⁻¹ ≤ y⁻¹ ≤ Y'⁻¹`,
  `Y⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du ≤ ∫_a^b (I(Y, δ) - I(Y', δ)) dδ` (`sector_lower`) and
  `∫_a^b (I(Y, δ) - I(Y', δ)) dδ ≤ Y'⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du` (`sector_upper`).

Run 66's R2 uses both with blocks `Y' = Y/(1 + μ)` and windows `[h, (1 + r)h]`, `μ ≪ r`, so that
the inner and outer rectangles differ by `O(μ/r)` in relative measure. No hypothesis about `ζ`.
This is the classical Saffari–Vaughan device (Saffari–Vaughan 1977, Part II, §6, eq. (6.21)),
only formalized; nothing here bears on whether `AvgPairHyp η` holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-- `I(Y, δ) - I(Y', δ) = ∫_{Y'}^Y w(y, δy) dy` for `1 ≤ Y' ≤ Y` and `δ ≥ 0`. -/
theorem relVar_sub_eq {Y' Y δ : ℝ} (h1 : 1 ≤ Y') (hYY : Y' ≤ Y) (hδ : 0 ≤ δ) :
    relVar Y δ - relVar Y' δ = ∫ y in Y'..Y, relSq δ y := by
  rw [relVar_eq_relSq, relVar_eq_relSq]
  exact intervalIntegral.integral_interval_sub_left
    (relSq_intervalIntegrable hδ zero_le_one (by linarith))
    (relSq_intervalIntegrable hδ zero_le_one (by linarith))

/-- `J(Y, u) - J(Y', u) = ∫_{Y'}^Y w(y, u) dy` for `0 ≤ Y' ≤ Y` and `u ≥ 0`. -/
theorem contVar_sub_eq {Y' Y u : ℝ} (h0 : 0 ≤ Y') (hYY : Y' ≤ Y) (hu : 0 ≤ u) :
    contVar Y u - contVar Y' u = ∫ y in Y'..Y, winSq u y := by
  unfold contVar
  exact intervalIntegral.integral_interval_sub_left
    (winSq_intervalIntegrable u hu (by linarith)) (winSq_intervalIntegrable u hu h0)

/-- `(u, y) ↦ w(y, u)` is jointly measurable. -/
theorem measurable_uncurry_winSq_uy : Measurable (Function.uncurry fun (u y : ℝ) => winSq u y) := by
  have e : (Function.uncurry fun (u y : ℝ) => winSq u y)
      = (fun p : ℝ × ℝ => winSq p.2 p.1) ∘ Prod.swap := by
    funext p
    rfl
  rw [e]
  exact measurable_uncurry_winSq.comp measurable_swap

/-! ## The inner integrals as functions of `y` -/

/-- `y ↦ ∫_a^b w(y, δy) dδ` is measurable (`a ≤ b`). -/
theorem measurable_relSq_inner {a b : ℝ} (hab : a ≤ b) :
    Measurable fun y => ∫ δ in a..b, relSq δ y := by
  have h := MeasureTheory.StronglyMeasurable.integral_prod_left
    (μ := MeasureTheory.volume.restrict (Set.Ioc a b)) measurable_uncurry_relSq.stronglyMeasurable
  have e : (fun y => ∫ δ in a..b, relSq δ y) = fun y =>
      ∫ δ, relSq δ y ∂(MeasureTheory.volume.restrict (Set.Ioc a b)) := by
    funext y
    rw [intervalIntegral.integral_of_le hab]
  rw [e]
  exact h.measurable

/-- `y ↦ ∫_p^q w(y, u) du` is measurable (`p ≤ q`). -/
theorem measurable_winSq_inner {p q : ℝ} (hpq : p ≤ q) :
    Measurable fun y => ∫ u in p..q, winSq u y := by
  have h := MeasureTheory.StronglyMeasurable.integral_prod_left
    (μ := MeasureTheory.volume.restrict (Set.Ioc p q)) measurable_uncurry_winSq_uy.stronglyMeasurable
  have e : (fun y => ∫ u in p..q, winSq u y) = fun y =>
      ∫ u, winSq u y ∂(MeasureTheory.volume.restrict (Set.Ioc p q)) := by
    funext y
    rw [intervalIntegral.integral_of_le hpq]
  rw [e]
  exact h.measurable

/-- `y ↦ ∫_a^b w(y, δy) dδ` is interval integrable on `[Y', Y]` (`0 ≤ a ≤ b`, `0 ≤ Y' ≤ Y`). -/
theorem relSq_inner_intervalIntegrable {a b Y' Y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ Y')
    (hYY : Y' ≤ Y) :
    IntervalIntegrable (fun y => ∫ δ in a..b, relSq δ y) MeasureTheory.volume Y' Y :=
  svIntervalIntegrable_of_bound
    (M := (Chebyshev.psi (Y + b * Y) + b * Y) ^ 2 * |b - a|) hYY (measurable_relSq_inner hab)
    (fun y hy => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (Chebyshev.psi (Y + b * Y) + b * Y) ^ 2) (f := fun δ => relSq δ y) (a := a) (b := b)
        (fun δ hδ => by
          rw [Set.uIoc_of_le hab] at hδ
          show ‖relSq δ y‖ ≤ (Chebyshev.psi (Y + b * Y) + b * Y) ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (relSq_nonneg δ y)]
          exact relSq_le_of_le (by linarith [hδ.1]) hδ.2 (by linarith [hy.1]) hy.2)
      rw [Real.norm_eq_abs] at h
      exact h)

/-- `y ↦ ∫_p^q w(y, u) du` is interval integrable on `[Y', Y]` (`0 ≤ p ≤ q`, `0 ≤ Y' ≤ Y`). -/
theorem winSq_inner_intervalIntegrable {p q Y' Y : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (h0 : 0 ≤ Y')
    (hYY : Y' ≤ Y) :
    IntervalIntegrable (fun y => ∫ u in p..q, winSq u y) MeasureTheory.volume Y' Y :=
  svIntervalIntegrable_of_bound
    (M := (Chebyshev.psi (Y + q) + q) ^ 2 * |q - p|) hYY (measurable_winSq_inner hpq)
    (fun y hy => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (Chebyshev.psi (Y + q) + q) ^ 2) (f := fun u => winSq u y) (a := p) (b := q)
        (fun u hu => by
          rw [Set.uIoc_of_le hpq] at hu
          show ‖winSq u y‖ ≤ (Chebyshev.psi (Y + q) + q) ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (winSq_nonneg u y)]
          exact winSq_le_of_le (by linarith [hu.1]) hu.2 (by linarith [hy.1]) hy.2)
      rw [Real.norm_eq_abs] at h
      exact h)

/-- `u ↦ w(y, u)` is measurable. -/
theorem measurable_winSq_u (y : ℝ) : Measurable fun u => winSq u y := by
  have e : (fun u => winSq u y) = fun u => (Chebyshev.psi (y + u) - Chebyshev.psi y - u) ^ 2 := by
    funext u
    rfl
  rw [e]
  exact (((measurable_psi.comp (measurable_const_add y)).sub measurable_const).sub
    measurable_id).pow_const 2

/-- `u ↦ w(y, u)` is interval integrable on `[p, q]` (`y ≥ 0`, `0 ≤ p ≤ q`). -/
theorem winSq_u_intervalIntegrable {y p q : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p) (hpq : p ≤ q) :
    IntervalIntegrable (fun u => winSq u y) MeasureTheory.volume p q :=
  svIntervalIntegrable_of_bound (M := (Chebyshev.psi (y + q) + q) ^ 2) hpq
    (measurable_winSq_u y)
    (fun u hu => by
      show |winSq u y| ≤ (Chebyshev.psi (y + q) + q) ^ 2
      rw [abs_of_nonneg (winSq_nonneg u y)]
      exact winSq_le_of_le (by linarith [hu.1]) hu.2 hy le_rfl)

/-- Monotonicity in the `u`-interval: `∫_p^q w(y, u) du ≤ ∫_{p'}^{q'} w(y, u) du` for
`0 ≤ p' ≤ p ≤ q ≤ q'` and `y ≥ 0`. -/
theorem winSq_inner_mono {y p q p' q' : ℝ} (hy : 0 ≤ y) (hp' : 0 ≤ p') (hpp : p' ≤ p)
    (hpq : p ≤ q) (hqq : q ≤ q') :
    ∫ u in p..q, winSq u y ≤ ∫ u in p'..q', winSq u y :=
  intervalIntegral.integral_mono_interval hpp hpq hqq
    (MeasureTheory.ae_of_all _ (fun u => winSq_nonneg u y))
    (winSq_u_intervalIntegrable hy hp' (le_trans hpp (le_trans hpq hqq)))

/-! ## R1 -/

/-- **The swap**: `∫_a^b (I(Y, δ) - I(Y', δ)) dδ = ∫_{Y'}^Y ∫_a^b w(y, δy) dδ dy`. -/
theorem sector_swap {a b Y' Y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h1 : 1 ≤ Y') (hYY : Y' ≤ Y) :
    ∫ δ in a..b, (relVar Y δ - relVar Y' δ) = ∫ y in Y'..Y, ∫ δ in a..b, relSq δ y := by
  have e1 : ∫ δ in a..b, (relVar Y δ - relVar Y' δ) = ∫ δ in a..b, ∫ y in Y'..Y, relSq δ y := by
    apply intervalIntegral.integral_congr
    intro δ hδ
    rw [Set.uIcc_of_le hab] at hδ
    exact relVar_sub_eq h1 hYY (le_trans ha hδ.1)
  rw [e1]
  exact intervalIntegral_swap_of_bound (F := relSq)
    (M := (Chebyshev.psi (Y + b * Y) + b * Y) ^ 2) hab hYY measurable_uncurry_relSq
    (fun δ hδ y hy => by
      rw [abs_of_nonneg (relSq_nonneg δ y)]
      exact relSq_le_of_le (le_trans ha hδ.1) hδ.2 (by linarith [hy.1]) hy.2)

/-- **The substitution `u = δy`**: `∫_a^b w(y, δy) dδ = y⁻¹ ∫_{ay}^{by} w(y, u) du` (`y > 0`). -/
theorem relSq_inner_eq {a b y : ℝ} (hy : 0 < y) :
    ∫ δ in a..b, relSq δ y = y⁻¹ * ∫ u in (a * y)..(b * y), winSq u y := by
  have h1 : (∫ δ in a..b, winSq (δ * y) y) = y⁻¹ • ∫ u in (a * y)..(b * y), winSq u y :=
    intervalIntegral.integral_comp_mul_right (fun u => winSq u y) hy.ne'
  rw [smul_eq_mul] at h1
  exact h1

/-- **R1, the sector identity**: for `0 ≤ a ≤ b` and `1 ≤ Y' ≤ Y`,
`∫_a^b (I(Y, δ) - I(Y', δ)) dδ = ∫_{Y'}^Y y⁻¹ ∫_{ay}^{by} w(y, u) du dy`. -/
theorem sector_eq {a b Y' Y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h1 : 1 ≤ Y') (hYY : Y' ≤ Y) :
    ∫ δ in a..b, (relVar Y δ - relVar Y' δ)
      = ∫ y in Y'..Y, y⁻¹ * ∫ u in (a * y)..(b * y), winSq u y := by
  rw [sector_swap ha hab h1 hYY]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hYY] at hy
  exact relSq_inner_eq (by linarith [hy.1])

/-- **The rectangle swap**: `∫_p^q (J(Y, u) - J(Y', u)) du = ∫_{Y'}^Y ∫_p^q w(y, u) du dy`
(`0 ≤ p ≤ q`, `0 ≤ Y' ≤ Y`). -/
theorem rect_swap {p q Y' Y : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (h0 : 0 ≤ Y') (hYY : Y' ≤ Y) :
    ∫ u in p..q, (contVar Y u - contVar Y' u) = ∫ y in Y'..Y, ∫ u in p..q, winSq u y := by
  have e1 : ∫ u in p..q, (contVar Y u - contVar Y' u) = ∫ u in p..q, ∫ y in Y'..Y, winSq u y := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    exact contVar_sub_eq h0 hYY (le_trans hp hu.1)
  rw [e1]
  exact intervalIntegral_swap_of_bound (F := fun u y => winSq u y)
    (M := (Chebyshev.psi (Y + q) + q) ^ 2) hpq hYY measurable_uncurry_winSq_uy
    (fun u hu y hy => by
      show |winSq u y| ≤ (Chebyshev.psi (Y + q) + q) ^ 2
      rw [abs_of_nonneg (winSq_nonneg u y)]
      exact winSq_le_of_le (le_trans hp hu.1) hu.2 (by linarith [hy.1]) hy.2)

/-! ## The rectangle sandwich -/

/-- **Inner rectangle**: for `0 ≤ a ≤ b`, `1 ≤ Y' ≤ Y` and `0 ≤ p ≤ q` with `aY ≤ p` and
`q ≤ bY'`: `Y⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du ≤ ∫_a^b (I(Y, δ) - I(Y', δ)) dδ`. -/
theorem sector_lower {a b p q Y' Y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h1 : 1 ≤ Y') (hYY : Y' ≤ Y)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hap : a * Y ≤ p) (hqb : q ≤ b * Y') :
    Y⁻¹ * ∫ u in p..q, (contVar Y u - contVar Y' u)
      ≤ ∫ δ in a..b, (relVar Y δ - relVar Y' δ) := by
  have h0 : (0 : ℝ) ≤ Y' := by linarith
  rw [rect_swap hp hpq h0 hYY, sector_swap ha hab h1 hYY, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hYY
    ((winSq_inner_intervalIntegrable hp hpq h0 hYY).const_mul Y⁻¹)
    (relSq_inner_intervalIntegrable ha hab h0 hYY)
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [relSq_inner_eq hy0]
  have hb : 0 ≤ b := le_trans ha hab
  have hay : a * y ≤ p := le_trans (mul_le_mul_of_nonneg_left hy.2 ha) hap
  have hqy : q ≤ b * y := le_trans hqb (mul_le_mul_of_nonneg_left hy.1 hb)
  have hm : ∫ u in p..q, winSq u y ≤ ∫ u in (a * y)..(b * y), winSq u y :=
    winSq_inner_mono hy0.le (mul_nonneg ha hy0.le) hay hpq hqy
  have hinv : Y⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 hy.2
  have hnn : 0 ≤ ∫ u in p..q, winSq u y :=
    intervalIntegral.integral_nonneg hpq (fun u _ => winSq_nonneg u y)
  calc Y⁻¹ * ∫ u in p..q, winSq u y ≤ y⁻¹ * ∫ u in p..q, winSq u y :=
        mul_le_mul_of_nonneg_right hinv hnn
    _ ≤ y⁻¹ * ∫ u in (a * y)..(b * y), winSq u y :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hy0.le)

/-- **Outer rectangle**: for `0 ≤ a ≤ b`, `1 ≤ Y' ≤ Y` and `0 ≤ p` with `p ≤ aY'` and `bY ≤ q`:
`∫_a^b (I(Y, δ) - I(Y', δ)) dδ ≤ Y'⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du`. -/
theorem sector_upper {a b p q Y' Y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h1 : 1 ≤ Y') (hYY : Y' ≤ Y)
    (hp : 0 ≤ p) (hpa : p ≤ a * Y') (hbq : b * Y ≤ q) :
    ∫ δ in a..b, (relVar Y δ - relVar Y' δ)
      ≤ Y'⁻¹ * ∫ u in p..q, (contVar Y u - contVar Y' u) := by
  have h0 : (0 : ℝ) ≤ Y' := by linarith
  have hb : 0 ≤ b := le_trans ha hab
  have hpq : p ≤ q := by
    have h2 : a * Y' ≤ b * Y := mul_le_mul hab hYY h0 hb
    linarith
  rw [rect_swap hp hpq h0 hYY, sector_swap ha hab h1 hYY, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hYY
    (relSq_inner_intervalIntegrable ha hab h0 hYY)
    ((winSq_inner_intervalIntegrable hp hpq h0 hYY).const_mul Y'⁻¹)
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [relSq_inner_eq hy0]
  have hpy : p ≤ a * y := le_trans hpa (mul_le_mul_of_nonneg_left hy.1 ha)
  have hby : b * y ≤ q := le_trans (mul_le_mul_of_nonneg_left hy.2 hb) hbq
  have hay : a * y ≤ b * y := mul_le_mul_of_nonneg_right hab hy0.le
  have hm : ∫ u in (a * y)..(b * y), winSq u y ≤ ∫ u in p..q, winSq u y :=
    winSq_inner_mono hy0.le hp hpy hay hby
  have hinv : y⁻¹ ≤ Y'⁻¹ := inv_anti₀ (by linarith) hy.1
  have hnn : 0 ≤ ∫ u in p..q, winSq u y :=
    intervalIntegral.integral_nonneg hpq (fun u _ => winSq_nonneg u y)
  calc y⁻¹ * ∫ u in (a * y)..(b * y), winSq u y ≤ y⁻¹ * ∫ u in p..q, winSq u y :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hy0.le)
    _ ≤ Y'⁻¹ * ∫ u in p..q, winSq u y := mul_le_mul_of_nonneg_right hinv hnn

end MPCClean

#print axioms MPCClean.relVar_sub_eq
#print axioms MPCClean.contVar_sub_eq
#print axioms MPCClean.measurable_uncurry_winSq_uy
#print axioms MPCClean.measurable_relSq_inner
#print axioms MPCClean.measurable_winSq_inner
#print axioms MPCClean.relSq_inner_intervalIntegrable
#print axioms MPCClean.winSq_inner_intervalIntegrable
#print axioms MPCClean.measurable_winSq_u
#print axioms MPCClean.winSq_u_intervalIntegrable
#print axioms MPCClean.winSq_inner_mono
#print axioms MPCClean.sector_swap
#print axioms MPCClean.relSq_inner_eq
#print axioms MPCClean.sector_eq
#print axioms MPCClean.rect_swap
#print axioms MPCClean.sector_lower
#print axioms MPCClean.sector_upper
