import Mathlib
import MPCClean.FejerKernel
import MPCClean.MeanValue
import MPCClean.GMSplit

/-!
# Angle 13 step 23 (run 34): the Fejér–Plancherel identity, the Fourier part of G2

G2 (`PrimesToFejerStatement`, `GMConverseSplit.lean`) is the one named input left in the backbone
`fNearOne_of_avgPair_g2` (`ZetaGrowth.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Its route (Goldston–Montgomery 1987; Goldston's notes, arXiv math/0412313, §9, eqs. 9.6–9.9;
Chan, arXiv math/0206292, §4) passes from the zeros to the primes by the explicit formula and then
from a Fejér integral of a Dirichlet series to short-interval mean squares by Plancherel. This file
proves the Plancherel step, in a form general enough for the explicit formula's mixture of prime
atoms and a continuous main term.

With `K_κ(t) = (sin κt / t)²` (`fejerKer`) and the window `1{u < y ≤ u + 2κ}` (`winInd`):

* `integral_fejerKer_mul_cos`: `∫_{t>0} K_κ(t) cos(ut) dt = (π/4) (2κ - |u|)₊` for `κ ≥ 0`, from
  `sin²(κt) cos(ut) = ¼(1 - cos((2κ - u)t)) + ¼(1 - cos((2κ + u)t)) - ½(1 - cos(ut))`
  (`fejerKer_mul_cos_eq`) and `∫_{t>0} (1 - cos at)/t² dt = π|a|/2` (`integral_oneCosKer`, from
  run 25's `fejerKernelIntegral_holds`).
* `integral_winInd_mul`: `∫_ℝ 1{u < a ≤ u + 2κ} 1{u < b ≤ u + 2κ} du = (2κ - |a - b|)₊`.
* `fejerPlancherel_finite`: for a finite sum with real coefficients `c_i` and real frequencies `y_i`,
  `∫_{t>0} K_κ(t) ((∑ c_i cos(y_i t))² + (∑ c_i sin(y_i t))²) dt
    = (π/4) ∫_ℝ (∑_{u < y_i ≤ u + 2κ} c_i)² du`.
  Both sides equal `(π/4) ∑_{i,j} c_i c_j (2κ - |y_i - y_j|)₊`.
* `fejerPlancherel_measure`: the same for `∫ ρ(a) e^{-iφ(a)t} dμ(a)` with `μ` s-finite, `ρ ∈ L¹(μ)`
  real and `φ` measurable, by Fubini (`integral_integral_swap`) on both sides.
* `fejerPlancherel_dirichlet`: for a Dirichlet polynomial with real coefficients,
  `fejerInt |∑ c_n n^{-it}|² κ = (π/4) ∫_ℝ (∑_{u < log n ≤ u + 2κ} c_n)² du`; by `winInd_log_eq`
  the window is `e^u < n ≤ e^{2κ} e^u`, the relative window `(Y, (1 + δ)Y]` with `Y = e^u` and
  `1 + δ = e^{2κ}`, as in `PrimesToFejerStatement`.

`VonKochStatement` and `SelbergVarianceStatement` are stated (not proved) here: the two classical RH
inputs that the rest of G2 needs besides `ExplicitFormulaLemmaStatement` (run 34's notes give the
chain). All of this is classical mathematics, only formalized; nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## The kernel `(1 - cos at)/t²` and the cosine transform of the Fejér kernel -/

/-- `(1 - cos(at))/t²` (value `0` at `t = 0`, Lean's `x / 0 = 0`). -/
noncomputable def oneCosKer (a t : ℝ) : ℝ := (1 - Real.cos (a * t)) / t ^ 2

/-- `(1 - cos at)/t² = 2 (sin(at/2)/t)²`. -/
theorem oneCosKer_eq (a t : ℝ) : oneCosKer a t = 2 * fejerKer (a / 2) t := by
  unfold oneCosKer fejerKer
  have h := fejer_sin_sq_eq (a / 2 * t)
  rw [show 2 * (a / 2 * t) = a * t by ring] at h
  rw [div_pow, h]
  ring

/-- The Fejér kernel is even in its frequency. -/
theorem fejerKer_neg_freq (κ t : ℝ) : fejerKer (-κ) t = fejerKer κ t := by
  unfold fejerKer
  rw [neg_mul, Real.sin_neg, neg_div, neg_sq]

theorem integrableOn_oneCosKer (a : ℝ) : IntegrableOn (oneCosKer a) (Ioi (0 : ℝ)) := by
  have h : oneCosKer a = fun t => 2 * fejerKer (a / 2) t := funext (oneCosKer_eq a)
  rw [h]
  exact Integrable.const_mul (integrableOn_fejerKer (a / 2)) 2

/-- `∫_{t>0} (1 - cos at)/t² dt = π|a|/2` for every real `a`. -/
theorem integral_oneCosKer (a : ℝ) : ∫ t in Ioi (0 : ℝ), oneCosKer a t = π / 2 * |a| := by
  have h : ∀ t, oneCosKer a t = 2 * fejerKer (|a| / 2) t := by
    intro t
    rw [oneCosKer_eq]
    rcases abs_choice a with ha | ha
    · rw [ha]
    · rw [ha, show -a / 2 = -(a / 2) by ring, fejerKer_neg_freq]
  simp only [h]
  rw [integral_const_mul]
  rcases (abs_nonneg a).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [fejerKer]
  · rw [fejerKernelIntegral_holds (|a| / 2) (half_pos hpos)]
    ring

/-- The product-to-sum identity behind the cosine transform. -/
theorem fejerKer_mul_cos_eq (κ u t : ℝ) :
    fejerKer κ t * Real.cos (u * t)
      = 1 / 4 * oneCosKer (2 * κ - u) t + 1 / 4 * oneCosKer (2 * κ + u) t
        - 1 / 2 * oneCosKer u t := by
  have h1 : Real.cos ((2 * κ - u) * t)
      = Real.cos (2 * (κ * t)) * Real.cos (u * t)
        + Real.sin (2 * (κ * t)) * Real.sin (u * t) := by
    rw [show (2 * κ - u) * t = 2 * (κ * t) - u * t by ring, Real.cos_sub]
  have h2 : Real.cos ((2 * κ + u) * t)
      = Real.cos (2 * (κ * t)) * Real.cos (u * t)
        - Real.sin (2 * (κ * t)) * Real.sin (u * t) := by
    rw [show (2 * κ + u) * t = 2 * (κ * t) + u * t by ring, Real.cos_add]
  have h3 : Real.cos (2 * (κ * t)) = 1 - 2 * Real.sin (κ * t) ^ 2 := by
    have := fejer_sin_sq_eq (κ * t)
    linarith
  have key : Real.sin (κ * t) ^ 2 * Real.cos (u * t)
      = 1 / 4 * (1 - Real.cos ((2 * κ - u) * t)) + 1 / 4 * (1 - Real.cos ((2 * κ + u) * t))
        - 1 / 2 * (1 - Real.cos (u * t)) := by
    rw [h1, h2, h3]
    ring
  unfold fejerKer oneCosKer
  rw [div_pow]
  calc Real.sin (κ * t) ^ 2 / t ^ 2 * Real.cos (u * t)
      = (Real.sin (κ * t) ^ 2 * Real.cos (u * t)) / t ^ 2 := by ring
    _ = (1 / 4 * (1 - Real.cos ((2 * κ - u) * t)) + 1 / 4 * (1 - Real.cos ((2 * κ + u) * t))
        - 1 / 2 * (1 - Real.cos (u * t))) / t ^ 2 := by rw [key]
    _ = _ := by ring

theorem integrableOn_fejerKer_mul_cos (κ u : ℝ) :
    IntegrableOn (fun t => fejerKer κ t * Real.cos (u * t)) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrableOn_fejerKer κ) ?_ (ae_of_all _ (fun t => ?_))
  · exact ((measurable_fejerKer κ).mul
      (by fun_prop : Continuous fun t : ℝ => Real.cos (u * t)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKer_nonneg κ t)]
    exact mul_le_of_le_one_right (fejerKer_nonneg κ t) (Real.abs_cos_le_one _)

/-- The triangle `(2κ - |d|)₊`: the overlap of two windows of length `2κ` whose ends differ by `d`,
and (times `π/4`) the cosine transform of the Fejér kernel on `t > 0`. -/
noncomputable def triW (κ d : ℝ) : ℝ := max (2 * κ - |d|) 0

theorem abs_combo {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    |2 * κ - u| + |2 * κ + u| - 2 * |u| = 2 * triW κ u := by
  unfold triW
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith : 0 ≤ 2 * κ + u)]
    by_cases h : u ≤ 2 * κ
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2 * κ - u), max_eq_left (by linarith)]
      ring
    · have h' : 2 * κ < u := not_le.mp h
      rw [abs_of_neg (by linarith : 2 * κ - u < 0), max_eq_right (by linarith)]
      ring
  · have hu' : u < 0 := not_le.mp hu
    rw [abs_of_neg hu', abs_of_nonneg (by linarith : 0 ≤ 2 * κ - u)]
    by_cases h : -u ≤ 2 * κ
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2 * κ + u), max_eq_left (by linarith)]
      ring
    · have h' : 2 * κ < -u := not_le.mp h
      rw [abs_of_neg (by linarith : 2 * κ + u < 0), max_eq_right (by linarith)]
      ring

/-- **The cosine transform of the Fejér kernel**: for `κ ≥ 0` and real `u`,
`∫_{t>0} (sin κt/t)² cos(ut) dt = (π/4)(2κ - |u|)₊`. -/
theorem integral_fejerKer_mul_cos {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    ∫ t in Ioi (0 : ℝ), fejerKer κ t * Real.cos (u * t) = π / 4 * triW κ u := by
  have hA : Integrable (fun t => 1 / 4 * oneCosKer (2 * κ - u) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (integrableOn_oneCosKer (2 * κ - u)) (1 / 4)
  have hB : Integrable (fun t => 1 / 4 * oneCosKer (2 * κ + u) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (integrableOn_oneCosKer (2 * κ + u)) (1 / 4)
  have hC : Integrable (fun t => 1 / 2 * oneCosKer u t) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (integrableOn_oneCosKer u) (1 / 2)
  have hAB : Integrable (fun t => 1 / 4 * oneCosKer (2 * κ - u) t
      + 1 / 4 * oneCosKer (2 * κ + u) t) (volume.restrict (Ioi (0 : ℝ))) := hA.add hB
  simp only [fejerKer_mul_cos_eq]
  rw [integral_sub hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_oneCosKer, integral_oneCosKer, integral_oneCosKer]
  linear_combination (π / 8) * abs_combo hκ u

/-! ## Windows -/

/-- The window indicator `1{u < a ≤ u + 2κ}`: `a` lies in the window `(u, u + 2κ]`. -/
noncomputable def winInd (κ a u : ℝ) : ℝ := if u < a ∧ a ≤ u + 2 * κ then 1 else 0

theorem winInd_nonneg (κ a u : ℝ) : 0 ≤ winInd κ a u := by
  unfold winInd
  split_ifs <;> norm_num

theorem winInd_le_one (κ a u : ℝ) : winInd κ a u ≤ 1 := by
  unfold winInd
  split_ifs <;> norm_num

/-- Two windows overlap on an interval: `1{u < a ≤ u + 2κ} 1{u < b ≤ u + 2κ}` is the indicator of
`[max a b - 2κ, min a b)`. -/
theorem winInd_mul_eq (κ a b u : ℝ) :
    winInd κ a u * winInd κ b u
      = (Set.Ico (max a b - 2 * κ) (min a b)).indicator (fun _ => (1 : ℝ)) u := by
  have key : ((u < a ∧ a ≤ u + 2 * κ) ∧ (u < b ∧ b ≤ u + 2 * κ))
      ↔ u ∈ Set.Ico (max a b - 2 * κ) (min a b) := by
    rw [Set.mem_Ico, sub_le_iff_le_add, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h2, h4⟩, h1, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3, h1⟩, h4, h2⟩
  rw [Set.indicator_apply]
  unfold winInd
  by_cases hm : u ∈ Set.Ico (max a b - 2 * κ) (min a b)
  · have h := key.mpr hm
    rw [if_pos hm, if_pos h.1, if_pos h.2, mul_one]
  · rw [if_neg hm]
    by_cases ha : u < a ∧ a ≤ u + 2 * κ
    · have hb : ¬(u < b ∧ b ≤ u + 2 * κ) := fun hb => hm (key.mp ⟨ha, hb⟩)
      rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

theorem winInd_eq_indicator (κ a u : ℝ) :
    winInd κ a u = (Set.Ico (a - 2 * κ) a).indicator (fun _ => (1 : ℝ)) u := by
  have h := winInd_mul_eq κ a a u
  rw [max_self, min_self] at h
  rw [← h]
  unfold winInd
  split_ifs <;> norm_num

theorem measurable_winInd_comp {β : Type*} [MeasurableSpace β] {f g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) (κ : ℝ) :
    Measurable (fun b => winInd κ (f b) (g b)) := by
  unfold winInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt hg hf).inter (measurableSet_le hf (hg.add_const _))

theorem integrable_winInd_mul (κ a b : ℝ) :
    Integrable (fun u => winInd κ a u * winInd κ b u) := by
  have e : (fun u => winInd κ a u * winInd κ b u)
      = (Set.Ico (max a b - 2 * κ) (min a b)).indicator (fun _ => (1 : ℝ)) :=
    funext (winInd_mul_eq κ a b)
  rw [e, integrable_indicator_iff measurableSet_Ico]
  exact Measure.integrableOn_of_bounded (M := 1) measure_Ico_lt_top.ne aestronglyMeasurable_const
    (ae_of_all _ (fun _ => by norm_num))

theorem integrable_winInd (κ a : ℝ) : Integrable (winInd κ a) := by
  have e : winInd κ a = (Set.Ico (a - 2 * κ) a).indicator (fun _ => (1 : ℝ)) :=
    funext (winInd_eq_indicator κ a)
  rw [e, integrable_indicator_iff measurableSet_Ico]
  exact Measure.integrableOn_of_bounded (M := 1) measure_Ico_lt_top.ne aestronglyMeasurable_const
    (ae_of_all _ (fun _ => by norm_num))

/-- **The window overlap**: `∫_ℝ 1{u < a ≤ u + 2κ} 1{u < b ≤ u + 2κ} du = (2κ - |a - b|)₊`. -/
theorem integral_winInd_mul (κ a b : ℝ) :
    ∫ u, winInd κ a u * winInd κ b u = triW κ (a - b) := by
  simp only [winInd_mul_eq]
  rw [integral_indicator measurableSet_Ico]
  have hvol : ∫ _ in Set.Ico (max a b - 2 * κ) (min a b), (1 : ℝ)
      = max (min a b - (max a b - 2 * κ)) 0 := by
    first
      | (rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico])
      | (rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
          ENNReal.toReal_ofReal'])
      | (rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_Ico, ENNReal.toReal_ofReal'])
  rw [hvol]
  unfold triW
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring

/-- A single window has length `2κ`. -/
theorem integral_winInd {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) : ∫ u, winInd κ a u = 2 * κ := by
  have e : ∀ u, winInd κ a u = winInd κ a u * winInd κ a u := by
    intro u
    unfold winInd
    split_ifs <;> norm_num
  calc ∫ u, winInd κ a u = ∫ u, winInd κ a u * winInd κ a u := integral_congr_ae (ae_of_all _ e)
    _ = triW κ (a - a) := integral_winInd_mul κ a a
    _ = 2 * κ := by
      unfold triW
      rw [sub_self, abs_zero, sub_zero, max_eq_left (by linarith)]

/-! ## Finite sums -/

/-- A finite sum of integrable functions is integrable (by induction on `s`). -/
theorem integrable_fsum {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
    (s : Finset ι) (f : ι → β → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    first
      | exact integrable_zero _ _ _
      | simp
  · intro i s hi ih hf
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- `∫ ∑_{i∈s} f_i = ∑_{i∈s} ∫ f_i` for integrable `f_i` (by induction on `s`). -/
theorem integral_fsum {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
    (s : Finset ι) (f : ι → β → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (integrable_fsum s f hfs), ih hfs]

theorem trig_sum_sq {ι : Type*} (s : Finset ι) (c y : ι → ℝ) (t : ℝ) :
    (∑ i ∈ s, c i * Real.cos (y i * t)) ^ 2 + (∑ i ∈ s, c i * Real.sin (y i * t)) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.cos ((y i - y j) * t) := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show (y i - y j) * t = y i * t - y j * t by ring, Real.cos_sub]
  ring

theorem sum_sq_eq_double {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [sq, Finset.sum_mul_sum]

/-- **Fejér–Plancherel for finite sums.** For real coefficients `c_i`, real frequencies `y_i` and
`κ ≥ 0`, with `|D(t)|² = (∑ c_i cos(y_i t))² + (∑ c_i sin(y_i t))²` for `D(t) = ∑ c_i e^{-i y_i t}`:
`∫_{t>0} (sin κt/t)² |D(t)|² dt = (π/4) ∫_ℝ (∑_{u < y_i ≤ u + 2κ} c_i)² du`. -/
theorem fejerPlancherel_finite {ι : Type*} (s : Finset ι) (c y : ι → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ t in Ioi (0 : ℝ), fejerKer κ t
        * ((∑ i ∈ s, c i * Real.cos (y i * t)) ^ 2 + (∑ i ∈ s, c i * Real.sin (y i * t)) ^ 2)
      = π / 4 * ∫ u, (∑ i ∈ s, c i * winInd κ (y i) u) ^ 2 := by
  classical
  have hL : ∫ t in Ioi (0 : ℝ), fejerKer κ t
        * ((∑ i ∈ s, c i * Real.cos (y i * t)) ^ 2 + (∑ i ∈ s, c i * Real.sin (y i * t)) ^ 2)
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (π / 4 * triW κ (y i - y j)) := by
    have e : ∀ t : ℝ, fejerKer κ t
        * ((∑ i ∈ s, c i * Real.cos (y i * t)) ^ 2 + (∑ i ∈ s, c i * Real.sin (y i * t)) ^ 2)
        = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (fejerKer κ t * Real.cos ((y i - y j) * t)) := by
      intro t
      rw [trig_sum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    simp only [e]
    rw [integral_fsum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_fsum]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_const_mul, integral_fejerKer_mul_cos hκ]
      · intro j _
        exact Integrable.const_mul (integrableOn_fejerKer_mul_cos κ (y i - y j)) (c i * c j)
    · intro i _
      exact integrable_fsum _ _ (fun j _ =>
        Integrable.const_mul (integrableOn_fejerKer_mul_cos κ (y i - y j)) (c i * c j))
  have hR : ∫ u, (∑ i ∈ s, c i * winInd κ (y i) u) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * triW κ (y i - y j) := by
    have e : ∀ u : ℝ, (∑ i ∈ s, c i * winInd κ (y i) u) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (winInd κ (y i) u * winInd κ (y j) u) := by
      intro u
      rw [sum_sq_eq_double]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    simp only [e]
    rw [integral_fsum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_fsum]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_const_mul, integral_winInd_mul]
      · intro j _
        exact (integrable_winInd_mul κ (y i) (y j)).const_mul (c i * c j)
    · intro i _
      exact integrable_fsum _ _ (fun j _ =>
        (integrable_winInd_mul κ (y i) (y j)).const_mul (c i * c j))
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-! ## Measures: `∫ ρ e^{-iφt} dμ` for `ρ ∈ L¹(μ)` -/

section MeasureVersion

variable {α : Type*} [MeasurableSpace α]

/-- `C(t) = ∫ ρ(a) cos(φ(a) t) dμ(a)`, the real part of `D(t) = ∫ ρ(a) e^{-iφ(a)t} dμ(a)`. -/
noncomputable def fCos (μ : Measure α) (ρ φ : α → ℝ) (t : ℝ) : ℝ :=
  ∫ a, ρ a * Real.cos (φ a * t) ∂μ

/-- `S(t) = ∫ ρ(a) sin(φ(a) t) dμ(a)`, minus the imaginary part of `D(t)`. -/
noncomputable def fSin (μ : Measure α) (ρ φ : α → ℝ) (t : ℝ) : ℝ :=
  ∫ a, ρ a * Real.sin (φ a * t) ∂μ

/-- The window mass `W(u) = ∫_{u < φ(a) ≤ u + 2κ} ρ dμ`. -/
noncomputable def fWin (μ : Measure α) (ρ φ : α → ℝ) (κ u : ℝ) : ℝ :=
  ∫ a, ρ a * winInd κ (φ a) u ∂μ

theorem integrable_mul_bdd {μ : Measure α} {ρ g : α → ℝ} (hρ : Integrable ρ μ)
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ a, |g a| ≤ 1) :
    Integrable (fun a => ρ a * g a) μ := by
  refine Integrable.mono' hρ.norm (hρ.1.mul hg) (ae_of_all _ (fun a => ?_))
  rw [norm_mul, Real.norm_eq_abs (g a)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hgb a)

theorem sq_integral_eq_prod {μ : Measure α} [SFinite μ] (f : α → ℝ) :
    (∫ a, f a ∂μ) ^ 2 = ∫ p, f p.1 * f p.2 ∂(μ.prod μ) := by
  rw [sq, integral_prod_mul]

/-- `f ∘ Prod.fst` is a.e. strongly measurable for the product measure. -/
theorem aesm_comp_fst {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure β}
    {ν : Measure γ} [SFinite μ] [SFinite ν] {f : β → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : β × γ => f p.1) (μ.prod ν) := by
  first
    | exact hf.comp_fst
    | exact hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

/-- `f ∘ Prod.snd` is a.e. strongly measurable for the product measure. -/
theorem aesm_comp_snd {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure β}
    {ν : Measure γ} [SFinite μ] [SFinite ν] {f : γ → ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun p : β × γ => f p.2) (μ.prod ν) := by
  first
    | exact hf.comp_snd
    | exact hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd

/-- **Fejér–Plancherel for measures.** For `μ` s-finite, `ρ ∈ L¹(μ)` real, `φ` measurable and
`κ ≥ 0`, with `|D(t)|² = C(t)² + S(t)²` for `D(t) = ∫ ρ(a) e^{-iφ(a)t} dμ(a)`:
`∫_{t>0} (sin κt/t)² |D(t)|² dt = (π/4) ∫_ℝ W(u)² du`, `W(u) = ∫_{u < φ(a) ≤ u + 2κ} ρ dμ`. -/
theorem fejerPlancherel_measure {μ : Measure α} [SFinite μ] {ρ φ : α → ℝ}
    (hρ : Integrable ρ μ) (hφ : Measurable φ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ t in Ioi (0 : ℝ), fejerKer κ t * (fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2)
      = π / 4 * ∫ u, fWin μ ρ φ κ u ^ 2 := by
  have hcos : ∀ t : ℝ, Integrable (fun a => ρ a * Real.cos (φ a * t)) μ := fun t =>
    integrable_mul_bdd hρ (Real.measurable_cos.comp (hφ.mul_const t)).aestronglyMeasurable
      (fun a => Real.abs_cos_le_one _)
  have hsin : ∀ t : ℝ, Integrable (fun a => ρ a * Real.sin (φ a * t)) μ := fun t =>
    integrable_mul_bdd hρ (Real.measurable_sin.comp (hφ.mul_const t)).aestronglyMeasurable
      (fun a => Real.abs_sin_le_one _)
  -- the left side as a double integral
  have hsq : ∀ t : ℝ, fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2
      = ∫ p, ρ p.1 * ρ p.2 * Real.cos ((φ p.1 - φ p.2) * t) ∂(μ.prod μ) := by
    intro t
    unfold fCos fSin
    rw [sq_integral_eq_prod, sq_integral_eq_prod,
      ← integral_add ((hcos t).mul_prod (hcos t)) ((hsin t).mul_prod (hsin t))]
    congr 1
    funext p
    rw [show (φ p.1 - φ p.2) * t = φ p.1 * t - φ p.2 * t by ring, Real.cos_sub]
    ring
  have hFint : Integrable (Function.uncurry fun (t : ℝ) (p : α × α) =>
      fejerKer κ t * (ρ p.1 * ρ p.2 * Real.cos ((φ p.1 - φ p.2) * t)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (μ.prod μ)) := by
    have hG : Integrable (fun z : ℝ × (α × α) => fejerKer κ z.1 * (‖ρ z.2.1‖ * ‖ρ z.2.2‖))
        ((volume.restrict (Ioi (0 : ℝ))).prod (μ.prod μ)) :=
      Integrable.mul_prod (integrableOn_fejerKer κ) (hρ.norm.mul_prod hρ.norm)
    have h1 : AEStronglyMeasurable (fun z : ℝ × (α × α) => fejerKer κ z.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (μ.prod μ)) :=
      ((measurable_fejerKer κ).comp measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : ℝ × (α × α) => ρ z.2.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (μ.prod μ)) := aesm_comp_snd (aesm_comp_fst hρ.1)
    have h3 : AEStronglyMeasurable (fun z : ℝ × (α × α) => ρ z.2.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (μ.prod μ)) := aesm_comp_snd (aesm_comp_snd hρ.1)
    have h4 : Measurable (fun z : ℝ × (α × α) => Real.cos ((φ z.2.1 - φ z.2.2) * z.1)) :=
      Real.measurable_cos.comp (((hφ.comp (measurable_fst.comp measurable_snd)).sub
        (hφ.comp (measurable_snd.comp measurable_snd))).mul measurable_fst)
    refine hG.mono' (h1.mul ((h2.mul h3).mul h4.aestronglyMeasurable))
      (ae_of_all _ (fun z => ?_))
    show ‖fejerKer κ z.1 * (ρ z.2.1 * ρ z.2.2 * Real.cos ((φ z.2.1 - φ z.2.2) * z.1))‖
      ≤ fejerKer κ z.1 * (‖ρ z.2.1‖ * ‖ρ z.2.2‖)
    have hc : ‖Real.cos ((φ z.2.1 - φ z.2.2) * z.1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (fejerKer_nonneg κ z.1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc)
      (fejerKer_nonneg κ z.1)
  have hL : ∫ t in Ioi (0 : ℝ), fejerKer κ t * (fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2)
      = ∫ p, ρ p.1 * ρ p.2 * (π / 4 * triW κ (φ p.1 - φ p.2)) ∂(μ.prod μ) := by
    have e : ∀ t : ℝ, fejerKer κ t * (fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2)
        = ∫ p, fejerKer κ t * (ρ p.1 * ρ p.2 * Real.cos ((φ p.1 - φ p.2) * t))
            ∂(μ.prod μ) := by
      intro t
      rw [hsq t, integral_const_mul]
    simp only [e]
    rw [integral_integral_swap hFint]
    congr 1
    funext p
    have e2 : ∀ t : ℝ, fejerKer κ t * (ρ p.1 * ρ p.2 * Real.cos ((φ p.1 - φ p.2) * t))
        = ρ p.1 * ρ p.2 * (fejerKer κ t * Real.cos ((φ p.1 - φ p.2) * t)) := fun t => by ring
    simp only [e2]
    rw [integral_const_mul, integral_fejerKer_mul_cos hκ]
  -- the right side as a double integral
  have hwsq : ∀ u : ℝ, fWin μ ρ φ κ u ^ 2
      = ∫ p, ρ p.1 * winInd κ (φ p.1) u * (ρ p.2 * winInd κ (φ p.2) u) ∂(μ.prod μ) := by
    intro u
    unfold fWin
    rw [sq_integral_eq_prod]
  have hGint : Integrable (Function.uncurry fun (p : α × α) (u : ℝ) =>
      ρ p.1 * winInd κ (φ p.1) u * (ρ p.2 * winInd κ (φ p.2) u)) ((μ.prod μ).prod volume) := by
    have hw1 : Measurable (fun z : (α × α) × ℝ => winInd κ (φ z.1.1) z.2) :=
      measurable_winInd_comp (hφ.comp (measurable_fst.comp measurable_fst)) measurable_snd κ
    have hw2 : Measurable (fun z : (α × α) × ℝ => winInd κ (φ z.1.2) z.2) :=
      measurable_winInd_comp (hφ.comp (measurable_snd.comp measurable_fst)) measurable_snd κ
    have hn1 : AEStronglyMeasurable (fun z : (α × α) × ℝ => ‖ρ z.1.1‖) ((μ.prod μ).prod volume) :=
      aesm_comp_fst (aesm_comp_fst hρ.1.norm)
    have hn2 : AEStronglyMeasurable (fun z : (α × α) × ℝ => ‖ρ z.1.2‖) ((μ.prod μ).prod volume) :=
      aesm_comp_fst (aesm_comp_snd hρ.1.norm)
    have hr1 : AEStronglyMeasurable (fun z : (α × α) × ℝ => ρ z.1.1) ((μ.prod μ).prod volume) :=
      aesm_comp_fst (aesm_comp_fst hρ.1)
    have hr2 : AEStronglyMeasurable (fun z : (α × α) × ℝ => ρ z.1.2) ((μ.prod μ).prod volume) :=
      aesm_comp_fst (aesm_comp_snd hρ.1)
    have hBm : AEStronglyMeasurable
        (fun z : (α × α) × ℝ => ‖ρ z.1.1‖ * ‖ρ z.1.2‖ * winInd κ (φ z.1.1) z.2)
        ((μ.prod μ).prod volume) := (hn1.mul hn2).mul hw1.aestronglyMeasurable
    have hB : Integrable (fun z : (α × α) × ℝ => ‖ρ z.1.1‖ * ‖ρ z.1.2‖ * winInd κ (φ z.1.1) z.2)
        ((μ.prod μ).prod volume) := by
      rw [integrable_prod_iff hBm]
      constructor
      · exact ae_of_all _ (fun p => (integrable_winInd κ (φ p.1)).const_mul (‖ρ p.1‖ * ‖ρ p.2‖))
      · show Integrable (fun p : α × α => ∫ u, ‖‖ρ p.1‖ * ‖ρ p.2‖ * winInd κ (φ p.1) u‖)
          (μ.prod μ)
        have e : (fun p : α × α => ∫ u, ‖‖ρ p.1‖ * ‖ρ p.2‖ * winInd κ (φ p.1) u‖)
            = fun p => ‖ρ p.1‖ * ‖ρ p.2‖ * (2 * κ) := by
          funext p
          have e1 : ∀ u, ‖‖ρ p.1‖ * ‖ρ p.2‖ * winInd κ (φ p.1) u‖
              = ‖ρ p.1‖ * ‖ρ p.2‖ * winInd κ (φ p.1) u := fun u =>
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (winInd_nonneg _ _ _))
          simp only [e1]
          rw [integral_const_mul, integral_winInd hκ]
        rw [e]
        exact (hρ.norm.mul_prod hρ.norm).mul_const _
    refine hB.mono' ((hr1.mul hw1.aestronglyMeasurable).mul (hr2.mul hw2.aestronglyMeasurable))
      (ae_of_all _ (fun z => ?_))
    show ‖ρ z.1.1 * winInd κ (φ z.1.1) z.2 * (ρ z.1.2 * winInd κ (φ z.1.2) z.2)‖
      ≤ ‖ρ z.1.1‖ * ‖ρ z.1.2‖ * winInd κ (φ z.1.1) z.2
    have w1 := winInd_nonneg κ (φ z.1.1) z.2
    have w2 := winInd_nonneg κ (φ z.1.2) z.2
    have w2' := winInd_le_one κ (φ z.1.2) z.2
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg w1, Real.norm_of_nonneg w2]
    calc ‖ρ z.1.1‖ * winInd κ (φ z.1.1) z.2 * (‖ρ z.1.2‖ * winInd κ (φ z.1.2) z.2)
        ≤ ‖ρ z.1.1‖ * winInd κ (φ z.1.1) z.2 * (‖ρ z.1.2‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w2' (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) w1)
      _ = ‖ρ z.1.1‖ * ‖ρ z.1.2‖ * winInd κ (φ z.1.1) z.2 := by ring
  have hR : ∫ u, fWin μ ρ φ κ u ^ 2
      = ∫ p, ρ p.1 * ρ p.2 * triW κ (φ p.1 - φ p.2) ∂(μ.prod μ) := by
    simp only [hwsq]
    rw [← integral_integral_swap hGint]
    congr 1
    funext p
    have e2 : ∀ u : ℝ, ρ p.1 * winInd κ (φ p.1) u * (ρ p.2 * winInd κ (φ p.2) u)
        = ρ p.1 * ρ p.2 * (winInd κ (φ p.1) u * winInd κ (φ p.2) u) := fun u => by ring
    simp only [e2]
    rw [integral_const_mul, integral_winInd_mul]
  rw [hL, hR, ← integral_const_mul]
  congr 1
  funext p
  ring

end MeasureVersion

/-! ## Dirichlet polynomials -/

/-- For real coefficients, `|∑ c_n n^{-it}|² = (∑ c_n cos(t log n))² + (∑ c_n sin(t log n))²`. -/
theorem normSq_dirichlet_real (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℝ) (t : ℝ) :
    Complex.normSq (∑ n ∈ s, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))
      = (∑ n ∈ s, c n * Real.cos (Real.log n * t)) ^ 2
        + (∑ n ∈ s, c n * Real.sin (Real.log n * t)) ^ 2 := by
  have e : ∀ n ∈ s, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
      = ((c n * Real.cos (Real.log n * t) : ℝ) : ℂ)
        + ((-(c n * Real.sin (Real.log n * t)) : ℝ) : ℂ) * Complex.I := by
    intro n hn
    rw [natCast_cpow_neg_mul_I (hs n hn)]
    first
      | (rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg]
         push_cast
         ring)
      | (apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Real.cos_neg, Real.sin_neg])
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, Complex.normSq_add_mul_I, Finset.sum_neg_distrib, neg_sq]

/-- **Fejér–Plancherel for Dirichlet polynomials** with real coefficients, in G2's normalization
(`fejerInt`, `t > 0`): `I_{|D|²}(κ) = (π/4) ∫_ℝ (∑_{u < log n ≤ u + 2κ} c_n)² du`. -/
theorem fejerPlancherel_dirichlet (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    fejerInt (fun t => Complex.normSq (∑ n ∈ s, (c n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))) κ
      = π / 4 * ∫ u, (∑ n ∈ s, c n * winInd κ (Real.log n) u) ^ 2 := by
  unfold fejerInt
  simp only [normSq_dirichlet_real s hs c]
  exact fejerPlancherel_finite s c (fun n => Real.log n) hκ

/-- In the variable `Y = e^u` the window `u < log n ≤ u + 2κ` is the relative window
`Y < n ≤ e^{2κ} Y`, i.e. `(Y, (1 + δ)Y]` with `1 + δ = e^{2κ}`. -/
theorem winInd_log_eq (κ u : ℝ) {n : ℕ} (hn : 0 < n) :
    winInd κ (Real.log n) u
      = if Real.exp u < n ∧ (n : ℝ) ≤ Real.exp (2 * κ) * Real.exp u then 1 else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : u < Real.log n ↔ Real.exp u < n := Real.lt_log_iff_exp_lt hn'
  have h2 : Real.log n ≤ u + 2 * κ ↔ (n : ℝ) ≤ Real.exp (2 * κ) * Real.exp u := by
    rw [Real.log_le_iff_le_exp hn', Real.exp_add, mul_comm (Real.exp u)]
  unfold winInd
  by_cases h : u < Real.log n ∧ Real.log n ≤ u + 2 * κ
  · rw [if_pos h, if_pos ⟨h1.mp h.1, h2.mp h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h1.mpr h'.1, h2.mpr h'.2⟩)]

/-! ## The two classical RH inputs the rest of G2 needs (statements only) -/

/-- STATEMENT of a classical theorem (von Koch 1901; Davenport, *Multiplicative Number Theory*,
ch. 18): under RH, `|ψ(x) - x| ≤ C √x log² x` for `x ≥ 2`. Needed in run 34's chain for G2 to
replace `a_n(X)` by `a(Y/X)` on a short window (weight removal; Goldston's notes, eq. 9.9).
Not proved here; Mathlib v4.36.0 has no explicit formula for `ψ`. -/
def VonKochStatement : Prop :=
  RiemannHypothesis → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- STATEMENT of a known theorem (Saffari–Vaughan 1977, Ann. Inst. Fourier 27; quoted as eq. (2)
of Chan, arXiv math/0206292, and used by Goldston–Montgomery 1987): under RH,
`I(X, δ) = ∫₁^X (ψ((1 + δ)y) - ψ(y) - δy)² dy ≤ C δ X² log²(2/δ)` for `0 < δ ≤ 1`. Needed in run
34's chain for G2 for the tail `Y ≥ X (log X)^{A₂}` of `4X³ ∫_X^∞ I(Y, δ) Y⁻⁵ dY`, where
`RelVarAsymp A₂` no longer applies. Not proved here. -/
def SelbergVarianceStatement : Prop :=
  RiemannHypothesis → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    relVar X δ ≤ C * δ * X ^ 2 * Real.log (2 / δ) ^ 2

end MPCClean

#print axioms MPCClean.oneCosKer_eq
#print axioms MPCClean.fejerKer_neg_freq
#print axioms MPCClean.integrableOn_oneCosKer
#print axioms MPCClean.integral_oneCosKer
#print axioms MPCClean.fejerKer_mul_cos_eq
#print axioms MPCClean.integrableOn_fejerKer_mul_cos
#print axioms MPCClean.abs_combo
#print axioms MPCClean.integral_fejerKer_mul_cos
#print axioms MPCClean.winInd_nonneg
#print axioms MPCClean.winInd_le_one
#print axioms MPCClean.winInd_mul_eq
#print axioms MPCClean.winInd_eq_indicator
#print axioms MPCClean.measurable_winInd_comp
#print axioms MPCClean.integrable_winInd_mul
#print axioms MPCClean.integrable_winInd
#print axioms MPCClean.integral_winInd_mul
#print axioms MPCClean.integral_winInd
#print axioms MPCClean.integrable_fsum
#print axioms MPCClean.integral_fsum
#print axioms MPCClean.trig_sum_sq
#print axioms MPCClean.sum_sq_eq_double
#print axioms MPCClean.fejerPlancherel_finite
#print axioms MPCClean.integrable_mul_bdd
#print axioms MPCClean.aesm_comp_fst
#print axioms MPCClean.aesm_comp_snd
#print axioms MPCClean.sq_integral_eq_prod
#print axioms MPCClean.fejerPlancherel_measure
#print axioms MPCClean.normSq_dirichlet_real
#print axioms MPCClean.fejerPlancherel_dirichlet
#print axioms MPCClean.winInd_log_eq
