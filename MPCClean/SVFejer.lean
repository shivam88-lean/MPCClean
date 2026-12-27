import Mathlib
import MPCClean.FejerPlancherel
import MPCClean.FejerSandwich
import MPCClean.SVLeftEdge

/-!
# Angle 13 step 50, SV3a (run 59): the Fejér mean value on the whole line

Run 58's SV3 bounds the block mean square of the differenced zero sum `D₊Z(y) = y^{1/2} S(log y)`,
`S(u) = ∑_j d_j e^{iλ_j u}`, by a Fejér majorant whose Fourier transform is supported in `[-1, 1]`.
This file proves the analytic tool, for any finite family of complex coefficients and real
frequencies, with no hypothesis about ζ:

* `∫_ℝ K_κ(t) cos(ξt) dt = (π/2)(2κ - |ξ|)₊` for `κ ≥ 0` (`integral_fejerKer_mul_cos_real`, from
  run 34's half-line identity `integral_fejerKer_mul_cos` and evenness, `integral_comp_abs`), and
  `∫_ℝ K_κ(t) sin(ξt) dt = 0` by oddness (`integral_fejerKer_mul_sin`), with `K_κ(t) = (sin κt/t)²`
  (`fejerKer`) integrable on `ℝ` (`integrable_fejerKer_real`).
* `|∑_j c_j e^{iλ_j u}|² = ∑_{j,k} Re(c_j c̄_k e^{i(λ_j - λ_k)u})` (`norm_sq_expSum`).
* **SV3a, the mean value identity** (`fejer_meanValue`):
  `∫_ℝ K_κ(u) |∑_j c_j e^{iλ_j u}|² du = (π/2) ∑_{j,k} Re(c_j c̄_k) (2κ - |λ_j - λ_k|)₊`,
  hence `≤ (π/2) ∑_{j,k} |c_j||c_k| (2κ - |λ_j - λ_k|)₊` (`fejer_meanValue_le`), and the same bound
  for the kernel centred at any `u₀` (`fejer_meanValue_shift_le`). With `κ = 1/2` only pairs with
  `|λ_j - λ_k| < 1` contribute.
* **The majorant** (`one_le_five_fejerKer_half`): `1 ≤ 5 K_{1/2}(s)` for `0 < |s| ≤ 1/2`, from
  `sin x > x - x³/6`. A block `[log Y, log 2Y]` has half-length `(log 2)/2 < 1/2`. In Lean
  `K_κ(0) = 0`, so the majorant holds away from the centre only, which is a null set.

Classical (the large sieve / Gallagher-type mean value with a Fejér weight; Montgomery,
*Topics in Multiplicative Number Theory*, ch. 1; Saffari–Vaughan 1977, Part II), only formalized.
Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory Set
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## The Fejér kernel on the whole line -/

theorem fejerKer_abs (κ x : ℝ) : fejerKer κ |x| = fejerKer κ x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h, fejerKer_neg]

theorem integrable_fejerKer_real (κ : ℝ) : Integrable (fejerKer κ) := by
  have h := integrable_comp_abs_of_integrableOn (integrableOn_fejerKer κ)
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact fejerKer_abs κ x

theorem integrable_fejerKer_mul_cos (κ ξ : ℝ) :
    Integrable (fun t => fejerKer κ t * Real.cos (ξ * t)) := by
  refine Integrable.mono' (integrable_fejerKer_real κ) ?_ (ae_of_all _ (fun t => ?_))
  · exact ((measurable_fejerKer κ).mul
      (by fun_prop : Continuous fun t : ℝ => Real.cos (ξ * t)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKer_nonneg κ t)]
    exact mul_le_of_le_one_right (fejerKer_nonneg κ t) (Real.abs_cos_le_one _)

theorem integrable_fejerKer_mul_sin (κ ξ : ℝ) :
    Integrable (fun t => fejerKer κ t * Real.sin (ξ * t)) := by
  refine Integrable.mono' (integrable_fejerKer_real κ) ?_ (ae_of_all _ (fun t => ?_))
  · exact ((measurable_fejerKer κ).mul
      (by fun_prop : Continuous fun t : ℝ => Real.sin (ξ * t)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKer_nonneg κ t)]
    exact mul_le_of_le_one_right (fejerKer_nonneg κ t) (Real.abs_sin_le_one _)

/-- `∫_ℝ (sin κt/t)² cos(ξt) dt = (π/2)(2κ - |ξ|)₊` for `κ ≥ 0`. -/
theorem integral_fejerKer_mul_cos_real {κ : ℝ} (hκ : 0 ≤ κ) (ξ : ℝ) :
    ∫ t, fejerKer κ t * Real.cos (ξ * t) = π / 2 * triW κ ξ := by
  have hpt : ∀ t : ℝ, fejerKer κ t * Real.cos (ξ * t) = fejerKer κ |t| * Real.cos (ξ * |t|) := by
    intro t
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, fejerKer_neg, mul_neg, Real.cos_neg]
  have e : ∫ t, fejerKer κ t * Real.cos (ξ * t) = ∫ t, fejerKer κ |t| * Real.cos (ξ * |t|) :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [e, integral_comp_abs (f := fun t => fejerKer κ t * Real.cos (ξ * t)),
    integral_fejerKer_mul_cos hκ]
  ring

/-- `∫_ℝ (sin κt/t)² sin(ξt) dt = 0`, by oddness. -/
theorem integral_fejerKer_mul_sin (κ ξ : ℝ) : ∫ t, fejerKer κ t * Real.sin (ξ * t) = 0 := by
  have h := integral_neg_eq_self (fun t => fejerKer κ t * Real.sin (ξ * t)) volume
  have e : ∀ t : ℝ, fejerKer κ (-t) * Real.sin (ξ * -t) = -(fejerKer κ t * Real.sin (ξ * t)) := by
    intro t
    rw [fejerKer_neg, mul_neg, Real.sin_neg, mul_neg]
  simp only [e, integral_neg] at h
  linarith

/-! ## Exponential sums -/

/-- `Re(w e^{iθ}) = Re w cos θ - Im w sin θ`. -/
theorem re_mul_exp_ofReal (w : ℂ) (θ : ℝ) :
    (w * Complex.exp ((θ : ℂ) * I)).re = w.re * Real.cos θ - w.im * Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `|∑_j c_j e^{iλ_j u}|² = ∑_{j,k} Re(c_j c̄_k e^{i(λ_j - λ_k)u})`. -/
theorem norm_sq_expSum {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) (u : ℝ) :
    ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, ((c j * (starRingEnd ℂ) (c k)) *
        Complex.exp ((((lam j - lam k) * u : ℝ) : ℂ) * I)).re := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## SV3a: the mean value -/

/-- **The Fejér mean value identity.** For a finite family of complex `c_j` and real `λ_j`, `κ ≥ 0`:
`∫_ℝ K_κ(u) |∑_j c_j e^{iλ_j u}|² du = (π/2) ∑_{j,k} Re(c_j c̄_k) (2κ - |λ_j - λ_k|)₊`. -/
theorem fejer_meanValue {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∫ u : ℝ, fejerKer κ u * ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 =
      π / 2 * ∑ j ∈ s, ∑ k ∈ s, (c j * (starRingEnd ℂ) (c k)).re * triW κ (lam j - lam k) := by
  classical
  have e : ∀ u : ℝ,
      fejerKer κ u * ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 =
        ∑ j ∈ s, ∑ k ∈ s, ((c j * (starRingEnd ℂ) (c k)).re *
          (fejerKer κ u * Real.cos ((lam j - lam k) * u)) -
          (c j * (starRingEnd ℂ) (c k)).im * (fejerKer κ u * Real.sin ((lam j - lam k) * u))) := by
    intro u
    rw [norm_sq_expSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [re_mul_exp_ofReal]
    ring
  simp only [e]
  rw [integral_fsum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_fsum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_sub, integral_const_mul, integral_const_mul,
        integral_fejerKer_mul_cos_real hκ, integral_fejerKer_mul_sin]
      · ring
      · exact (integrable_fejerKer_mul_cos κ _).const_mul _
      · exact (integrable_fejerKer_mul_sin κ _).const_mul _
    · intro k _
      exact ((integrable_fejerKer_mul_cos κ _).const_mul _).sub
        ((integrable_fejerKer_mul_sin κ _).const_mul _)
  · intro j _
    exact integrable_fsum _ _ (fun k _ => ((integrable_fejerKer_mul_cos κ _).const_mul _).sub
      ((integrable_fejerKer_mul_sin κ _).const_mul _))

/-- **SV3a, the bound**: `∫_ℝ K_κ(u) |∑_j c_j e^{iλ_j u}|² du ≤
(π/2) ∑_{j,k} |c_j||c_k| (2κ - |λ_j - λ_k|)₊`. -/
theorem fejer_meanValue_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∫ u : ℝ, fejerKer κ u * ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 ≤
      π / 2 * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * triW κ (lam j - lam k) := by
  rw [fejer_meanValue s lam c hκ]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_) (by positivity)
  have ht : 0 ≤ triW κ (lam j - lam k) := le_max_right _ _
  have hr : (c j * (starRingEnd ℂ) (c k)).re ≤ ‖c j‖ * ‖c k‖ := by
    calc (c j * (starRingEnd ℂ) (c k)).re ≤ ‖c j * (starRingEnd ℂ) (c k)‖ := Complex.re_le_norm _
      _ = ‖c j‖ * ‖c k‖ := by rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right hr ht

/-- **SV3a, centred at `u₀`**: the same bound for `∫_ℝ K_κ(u - u₀) |∑_j c_j e^{iλ_j u}|² du`. -/
theorem fejer_meanValue_shift_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) {κ : ℝ}
    (hκ : 0 ≤ κ) (u₀ : ℝ) :
    ∫ u : ℝ, fejerKer κ (u - u₀) *
        ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 ≤
      π / 2 * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * triW κ (lam j - lam k) := by
  set c' : ι → ℂ := fun j => c j * Complex.exp (((lam j * u₀ : ℝ) : ℂ) * I) with hc'
  have h := fejer_meanValue_le s lam c' hκ
  have hn : ∀ j, ‖c' j‖ = ‖c j‖ := fun j => by
    simp only [hc']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [hn] at h
  have hs : ∀ u : ℝ, ∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I) =
      ∑ j ∈ s, c' j * Complex.exp (((lam j * (u - u₀) : ℝ) : ℂ) * I) := by
    intro u
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hc']
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have e : ∫ u : ℝ, fejerKer κ (u - u₀) *
        ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 =
      ∫ v : ℝ, fejerKer κ v * ‖∑ j ∈ s, c' j * Complex.exp (((lam j * v : ℝ) : ℂ) * I)‖ ^ 2 := by
    rw [← integral_sub_right_eq_self (fun v : ℝ => fejerKer κ v *
      ‖∑ j ∈ s, c' j * Complex.exp (((lam j * v : ℝ) : ℂ) * I)‖ ^ 2) u₀]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hs u]
  rw [e]
  exact h

/-! ## The majorant -/

/-- **The Fejér majorant on a block**: `1 ≤ 5 (sin(s/2)/s)²` for `0 < |s| ≤ 1/2`. -/
theorem one_le_five_fejerKer_half {s : ℝ} (hs : s ≠ 0) (hs2 : |s| ≤ 1 / 2) :
    1 ≤ 5 * fejerKer (1 / 2) s := by
  rw [← fejerKer_abs]
  have ht : 0 < |s| := abs_pos.mpr hs
  generalize |s| = t at ht hs2 ⊢
  have hsin := Real.sin_gt_sub_cube (x := 1 / 2 * t) (mul_pos (by norm_num) ht)
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ t / 4 := by nlinarith [mul_le_mul_of_nonneg_left ht2 ht.le]
  have hlow : 63 / 128 * t ≤ Real.sin (1 / 2 * t) := by nlinarith
  have hq : 63 / 128 ≤ Real.sin (1 / 2 * t) / t := by
    rw [le_div_iff₀ ht]
    linarith
  have hq2 : (63 / 128 : ℝ) ^ 2 ≤ (Real.sin (1 / 2 * t) / t) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hq 2
  unfold fejerKer
  nlinarith

end MPCClean

#print axioms MPCClean.fejerKer_abs
#print axioms MPCClean.integrable_fejerKer_real
#print axioms MPCClean.integrable_fejerKer_mul_cos
#print axioms MPCClean.integrable_fejerKer_mul_sin
#print axioms MPCClean.integral_fejerKer_mul_cos_real
#print axioms MPCClean.integral_fejerKer_mul_sin
#print axioms MPCClean.re_mul_exp_ofReal
#print axioms MPCClean.norm_sq_expSum
#print axioms MPCClean.fejer_meanValue
#print axioms MPCClean.fejer_meanValue_le
#print axioms MPCClean.fejer_meanValue_shift_le
#print axioms MPCClean.one_le_five_fejerKer_half
