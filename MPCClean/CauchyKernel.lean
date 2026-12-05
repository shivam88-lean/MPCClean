import MPCClean.MeanSquare

/-!
# The Cauchy-kernel identity (run 12, angle 13 step 2)

Montgomery's proof of `F(α) = α + o(1)` on `[0, 1]` starts from an exact identity (Goldston's
notes, arXiv math/0412313, eq. 4.2): for a finite multiset `Γ` of ordinates and `x > 0`,
`∑_{γ,γ'∈Γ} x^{i(γ-γ')} w(γ - γ') = (2/π) ∫_ℝ |∑_{γ∈Γ} x^{iγ}/(1 + (t - γ)²)|² dt`,
with `w(u) = 4/(4 + u²)` (`mWeight`). This file proves it, in real form, with no hypotheses
beyond those displayed:

* `integral_cauchy_pair`: `∫_ℝ dt / ((1 + (t - a)²)(1 + (t - b)²)) = 2π / (4 + (a - b)²)` for all
  real `a, b`. For `a ≠ b` the antiderivative is
  `((log(1 + (t-a)²) - log(1 + (t-b)²))/(b - a) + arctan(t - a) + arctan(t - b)) / (4 + (b-a)²)`;
  for `a = b` it is `((t-a)/(1 + (t-a)²) + arctan(t - a))/2`. The limits at `±∞` use the
  substitution `v = 1/t`, and `integral_of_hasDerivAt_of_tendsto` gives the integral.
* `cauchy_pair_sum_eq`: `∑_{γ,γ'} cos(y(γ - γ')) · 1/((1 + (t-γ)²)(1 + (t-γ')²)) = C(t)² + S(t)²`,
  with `C(t) = ∑ cos(yγ)/(1 + (t-γ)²)` and `S(t) = ∑ sin(yγ)/(1 + (t-γ)²)`. So `C² + S²` is
  `|∑ e^{iyγ}/(1 + (t-γ)²)|²` in real form.
* `integral_cauchy_sq_eq`: `∫_ℝ (C(t)² + S(t)²) dt = (π/2) · ∑_{γ,γ'} cos(y(γ - γ')) w(γ - γ')`.
  With `y = log x` this is eq. 4.2.
* `montgomeryF_eq_pairSumW`, `montgomeryF_eq_integral`: `F(α, T)` is the normalized pair sum,
  and `F(α, T) = (T/2π · log T)⁻¹ · (2/π) ∫_ℝ (C² + S²) dt` with `y = α log T`.
* `montgomeryF_nonneg'`: positivity again (`T > 1`), now as a corollary of the integral form; it
  agrees with run 11's Laplace-transform proof `montgomeryF_nonneg`.

All of this is classical (Montgomery 1973) and is only formalized here. It is the first, exact
step of the `α ≤ 1` side. The analytic inputs that follow it are stated in
`MontgomeryInputs.lean`.
-/

namespace MPCClean

open Real Filter Topology MeasureTheory

/-! ## Limits at `±∞`, through `v = 1/t` -/

/-- `t⁻² + (1 - c t⁻¹)² = t⁻² (1 + (t - c)²)` for `t ≠ 0`. -/
theorem inv_sq_add_sq_eq {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    t⁻¹ ^ 2 + (1 - c * t⁻¹) ^ 2 = t⁻¹ ^ 2 * (1 + (t - c) ^ 2) := by
  have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have e : 1 - c * t⁻¹ = t⁻¹ * (t - c) := by
    rw [mul_sub, hinv]
    ring
  rw [e]
  ring

/-- `R_{a,b}(v) = (v² + (1 - av)²)/(v² + (1 - bv)²)`. -/
noncomputable def ratioAux (a b v : ℝ) : ℝ :=
  (v ^ 2 + (1 - a * v) ^ 2) / (v ^ 2 + (1 - b * v) ^ 2)

theorem ratioAux_inv {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    ratioAux a b t⁻¹ = (1 + (t - a) ^ 2) / (1 + (t - b) ^ 2) := by
  unfold ratioAux
  rw [inv_sq_add_sq_eq ht a, inv_sq_add_sq_eq ht b]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero ht))

theorem log_ratioAux_zero (a b : ℝ) : Real.log (ratioAux a b 0) = 0 := by
  norm_num [ratioAux]

theorem continuousAt_log_ratioAux (a b : ℝ) :
    ContinuousAt (fun v : ℝ => Real.log (ratioAux a b v)) 0 := by
  have hn : ContinuousAt (fun v : ℝ => v ^ 2 + (1 - a * v) ^ 2) 0 := by fun_prop
  have hd : ContinuousAt (fun v : ℝ => v ^ 2 + (1 - b * v) ^ 2) 0 := by fun_prop
  have hdi : ContinuousAt (fun v : ℝ => (v ^ 2 + (1 - b * v) ^ 2)⁻¹) 0 :=
    hd.inv₀ (by norm_num)
  have hm : ContinuousAt (fun v : ℝ => (v ^ 2 + (1 - a * v) ^ 2) * (v ^ 2 + (1 - b * v) ^ 2)⁻¹) 0 :=
    hn.mul hdi
  have e : (fun v : ℝ => ratioAux a b v)
      = (fun v : ℝ => (v ^ 2 + (1 - a * v) ^ 2) * (v ^ 2 + (1 - b * v) ^ 2)⁻¹) := by
    funext v
    rw [ratioAux, div_eq_mul_inv]
  have h1 : ContinuousAt (fun v : ℝ => ratioAux a b v) 0 := by
    rw [e]
    exact hm
  exact h1.log (by norm_num [ratioAux])

/-- `log(1 + (t - a)²) - log(1 + (t - b)²) → 0` as `t → +∞`. -/
theorem tendsto_log_ratio_atTop (a b : ℝ) :
    Tendsto (fun t : ℝ => Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2))
      atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log (ratioAux a b t⁻¹)) atTop
      (𝓝 (Real.log (ratioAux a b 0))) :=
    (continuousAt_log_ratioAux a b).tendsto.comp tendsto_inv_atTop_zero
  rw [log_ratioAux_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpa : (1 + (t - a) ^ 2) ≠ 0 := by positivity
  have hpb : (1 + (t - b) ^ 2) ≠ 0 := by positivity
  show Real.log (ratioAux a b t⁻¹) = Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2)
  rw [ratioAux_inv ht.ne' a b, Real.log_div hpa hpb]

/-- `log(1 + (t - a)²) - log(1 + (t - b)²) → 0` as `t → -∞`. -/
theorem tendsto_log_ratio_atBot (a b : ℝ) :
    Tendsto (fun t : ℝ => Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2))
      atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log (ratioAux a b t⁻¹)) atBot
      (𝓝 (Real.log (ratioAux a b 0))) :=
    (continuousAt_log_ratioAux a b).tendsto.comp tendsto_inv_atBot_zero
  rw [log_ratioAux_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  have hpa : (1 + (t - a) ^ 2) ≠ 0 := by positivity
  have hpb : (1 + (t - b) ^ 2) ≠ 0 := by positivity
  show Real.log (ratioAux a b t⁻¹) = Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2)
  rw [ratioAux_inv ht.ne a b, Real.log_div hpa hpb]

/-- `S_c(v) = v(1 - cv)/(v² + (1 - cv)²)`. -/
noncomputable def ratAux (c v : ℝ) : ℝ :=
  v * (1 - c * v) / (v ^ 2 + (1 - c * v) ^ 2)

theorem ratAux_inv {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    ratAux c t⁻¹ = (t - c) / (1 + (t - c) ^ 2) := by
  unfold ratAux
  have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have e1 : 1 - c * t⁻¹ = t⁻¹ * (t - c) := by
    rw [mul_sub, hinv]
    ring
  have e : t⁻¹ * (1 - c * t⁻¹) = t⁻¹ ^ 2 * (t - c) := by
    rw [e1]
    ring
  rw [e, inv_sq_add_sq_eq ht c]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero ht))

theorem ratAux_zero (c : ℝ) : ratAux c 0 = 0 := by
  norm_num [ratAux]

theorem continuousAt_ratAux (c : ℝ) : ContinuousAt (fun v : ℝ => ratAux c v) 0 := by
  have hn : ContinuousAt (fun v : ℝ => v * (1 - c * v)) 0 := by fun_prop
  have hd : ContinuousAt (fun v : ℝ => v ^ 2 + (1 - c * v) ^ 2) 0 := by fun_prop
  have hdi : ContinuousAt (fun v : ℝ => (v ^ 2 + (1 - c * v) ^ 2)⁻¹) 0 :=
    hd.inv₀ (by norm_num)
  have hm : ContinuousAt (fun v : ℝ => v * (1 - c * v) * (v ^ 2 + (1 - c * v) ^ 2)⁻¹) 0 :=
    hn.mul hdi
  have e : (fun v : ℝ => ratAux c v)
      = (fun v : ℝ => v * (1 - c * v) * (v ^ 2 + (1 - c * v) ^ 2)⁻¹) := by
    funext v
    rw [ratAux, div_eq_mul_inv]
  rw [e]
  exact hm

/-- `(t - c)/(1 + (t - c)²) → 0` as `t → +∞`. -/
theorem tendsto_sub_div_atTop (c : ℝ) :
    Tendsto (fun t : ℝ => (t - c) / (1 + (t - c) ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ratAux c t⁻¹) atTop (𝓝 (ratAux c 0)) :=
    (continuousAt_ratAux c).tendsto.comp tendsto_inv_atTop_zero
  rw [ratAux_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact ratAux_inv ht.ne' c

/-- `(t - c)/(1 + (t - c)²) → 0` as `t → -∞`. -/
theorem tendsto_sub_div_atBot (c : ℝ) :
    Tendsto (fun t : ℝ => (t - c) / (1 + (t - c) ^ 2)) atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ratAux c t⁻¹) atBot (𝓝 (ratAux c 0)) :=
    (continuousAt_ratAux c).tendsto.comp tendsto_inv_atBot_zero
  rw [ratAux_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  exact ratAux_inv ht.ne c

theorem tendsto_arctan_sub_atTop (c : ℝ) :
    Tendsto (fun t : ℝ => Real.arctan (t - c)) atTop (𝓝 (π / 2)) := by
  have h1 : Tendsto (fun t : ℝ => t - c) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b + c, fun t ht => by linarith⟩)
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1

theorem tendsto_arctan_sub_atBot (c : ℝ) :
    Tendsto (fun t : ℝ => Real.arctan (t - c)) atBot (𝓝 (-(π / 2))) := by
  have h1 : Tendsto (fun t : ℝ => t - c) atBot atBot :=
    tendsto_atBot_atBot.mpr (fun b => ⟨b + c, fun t ht => by linarith⟩)
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1

/-! ## Derivatives -/

theorem hasDerivAt_one_add_sub_sq (c t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + (t - c) ^ 2) (2 * (t - c)) t := by
  have h : HasDerivAt (fun y : ℝ => (y - c) * (y - c)) (1 * (t - c) + (t - c) * 1) t :=
    ((hasDerivAt_id' t).sub_const c).mul ((hasDerivAt_id' t).sub_const c)
  have e : (fun t : ℝ => 1 + (t - c) ^ 2) = (fun y : ℝ => 1 + (y - c) * (y - c)) := by
    funext y
    ring
  rw [e]
  convert h.const_add 1 using 1
  ring

/-! ## The scalar integral -/

theorem integrable_cauchy_pair (a b : ℝ) :
    Integrable (fun t : ℝ => 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))) := by
  have hg : Integrable (fun t : ℝ => (1 + (t - a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_sub_right a
  have hc : Continuous (fun t : ℝ => 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))) := by
    have hD : Continuous (fun t : ℝ => (1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) := by fun_prop
    have hI : Continuous (fun t : ℝ => ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))⁻¹) :=
      hD.inv₀ (fun t => by positivity)
    simpa only [one_div] using hI
  refine hg.mono' hc.aestronglyMeasurable (ae_of_all _ (fun t => ?_))
  have h1 : 0 < 1 + (t - a) ^ 2 := by positivity
  have h2 : 0 ≤ (t - b) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) := by positivity
  show ‖1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))‖ ≤ (1 + (t - a) ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg h3]
  calc 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) ≤ 1 / (1 + (t - a) ^ 2) :=
        one_div_le_one_div_of_le h1 (by nlinarith [mul_nonneg h1.le h2])
    _ = (1 + (t - a) ^ 2)⁻¹ := one_div _

/-- The case `a ≠ b`. -/
theorem integral_cauchy_pair_ne {a b : ℝ} (hab : a ≠ b) :
    ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) = 2 * π / (4 + (a - b) ^ 2) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h4 : 4 + (b - a) ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ((Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2)) / (b - a)
        + Real.arctan (t - a) + Real.arctan (t - b)) / (4 + (b - a) ^ 2))
      (1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))) t := by
    intro t
    have hqa0 : (1 + (t - a) ^ 2) ≠ 0 := by positivity
    have hqb0 : (1 + (t - b) ^ 2) ≠ 0 := by positivity
    have hla : HasDerivAt (fun t : ℝ => Real.log (1 + (t - a) ^ 2))
        (2 * (t - a) / (1 + (t - a) ^ 2)) t := (hasDerivAt_one_add_sub_sq a t).log hqa0
    have hlb : HasDerivAt (fun t : ℝ => Real.log (1 + (t - b) ^ 2))
        (2 * (t - b) / (1 + (t - b) ^ 2)) t := (hasDerivAt_one_add_sub_sq b t).log hqb0
    have haa : HasDerivAt (fun t : ℝ => Real.arctan (t - a)) (1 / (1 + (t - a) ^ 2) * 1) t :=
      ((hasDerivAt_id' t).sub_const a).arctan
    have hab' : HasDerivAt (fun t : ℝ => Real.arctan (t - b)) (1 / (1 + (t - b) ^ 2) * 1) t :=
      ((hasDerivAt_id' t).sub_const b).arctan
    have key := ((((hla.sub hlb).div_const (b - a)).add haa).add hab').div_const (4 + (b - a) ^ 2)
    convert key using 1
    first
      | (field_simp; ring)
      | field_simp
  have htop : Tendsto
      (fun t : ℝ => ((Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2)) / (b - a)
        + Real.arctan (t - a) + Real.arctan (t - b)) / (4 + (b - a) ^ 2))
      atTop (𝓝 (((0 : ℝ) / (b - a) + π / 2 + π / 2) / (4 + (b - a) ^ 2))) :=
    ((((tendsto_log_ratio_atTop a b).div_const (b - a)).add (tendsto_arctan_sub_atTop a)).add
      (tendsto_arctan_sub_atTop b)).div_const (4 + (b - a) ^ 2)
  have hbot : Tendsto
      (fun t : ℝ => ((Real.log (1 + (t - a) ^ 2) - Real.log (1 + (t - b) ^ 2)) / (b - a)
        + Real.arctan (t - a) + Real.arctan (t - b)) / (4 + (b - a) ^ 2))
      atBot (𝓝 (((0 : ℝ) / (b - a) + -(π / 2) + -(π / 2)) / (4 + (b - a) ^ 2))) :=
    ((((tendsto_log_ratio_atBot a b).div_const (b - a)).add (tendsto_arctan_sub_atBot a)).add
      (tendsto_arctan_sub_atBot b)).div_const (4 + (b - a) ^ 2)
  have key : ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))
      = ((0 : ℝ) / (b - a) + π / 2 + π / 2) / (4 + (b - a) ^ 2)
        - ((0 : ℝ) / (b - a) + -(π / 2) + -(π / 2)) / (4 + (b - a) ^ 2) :=
    integral_of_hasDerivAt_of_tendsto hderiv (integrable_cauchy_pair a b) hbot htop
  rw [key, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
  ring

/-- The case `a = b`: `∫ dt/(1 + (t - a)²)² = π/2`. -/
theorem integral_cauchy_pair_self (a : ℝ) :
    ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - a) ^ 2)) = 2 * π / (4 + (a - a) ^ 2) := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ((t - a) / (1 + (t - a) ^ 2) + Real.arctan (t - a)) / 2)
      (1 / ((1 + (t - a) ^ 2) * (1 + (t - a) ^ 2))) t := by
    intro t
    have hq0 : (1 + (t - a) ^ 2) ≠ 0 := by positivity
    have hl : HasDerivAt (fun t : ℝ => t - a) 1 t := (hasDerivAt_id' t).sub_const a
    have hdiv : HasDerivAt (fun t : ℝ => (t - a) / (1 + (t - a) ^ 2))
        ((1 * (1 + (t - a) ^ 2) - (t - a) * (2 * (t - a))) / (1 + (t - a) ^ 2) ^ 2) t :=
      hl.div (hasDerivAt_one_add_sub_sq a t) hq0
    have harc : HasDerivAt (fun t : ℝ => Real.arctan (t - a)) (1 / (1 + (t - a) ^ 2) * 1) t :=
      hl.arctan
    have key := (hdiv.add harc).div_const 2
    convert key using 1
    first
      | (field_simp; ring)
      | field_simp
  have htop : Tendsto (fun t : ℝ => ((t - a) / (1 + (t - a) ^ 2) + Real.arctan (t - a)) / 2)
      atTop (𝓝 (((0 : ℝ) + π / 2) / 2)) :=
    ((tendsto_sub_div_atTop a).add (tendsto_arctan_sub_atTop a)).div_const 2
  have hbot : Tendsto (fun t : ℝ => ((t - a) / (1 + (t - a) ^ 2) + Real.arctan (t - a)) / 2)
      atBot (𝓝 (((0 : ℝ) + -(π / 2)) / 2)) :=
    ((tendsto_sub_div_atBot a).add (tendsto_arctan_sub_atBot a)).div_const 2
  have key : ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - a) ^ 2))
      = ((0 : ℝ) + π / 2) / 2 - ((0 : ℝ) + -(π / 2)) / 2 :=
    integral_of_hasDerivAt_of_tendsto hderiv (integrable_cauchy_pair a a) hbot htop
  rw [key]
  ring

/-- **The Cauchy-kernel integral.** `∫_ℝ dt/((1 + (t-a)²)(1 + (t-b)²)) = 2π/(4 + (a-b)²)`, that is,
`(π/2) · w(a - b)`. -/
theorem integral_cauchy_pair (a b : ℝ) :
    ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) = 2 * π / (4 + (a - b) ^ 2) := by
  by_cases hab : a = b
  · subst hab
    exact integral_cauchy_pair_self _
  · exact integral_cauchy_pair_ne hab

theorem integral_cauchy_pair_eq_mWeight (a b : ℝ) :
    ∫ t : ℝ, 1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) = π / 2 * mWeight (a - b) := by
  rw [integral_cauchy_pair]
  unfold mWeight
  ring

/-! ## Finite sums over the ordinates -/

/-- A sum over the pair multiset `s ×ˢ t` is an iterated sum. -/
theorem multiset_sum_product (s t : Multiset ℝ) (g : ℝ → ℝ → ℝ) :
    ((s ×ˢ t).map (fun p : ℝ × ℝ => g p.1 p.2)).sum
      = (s.map (fun a => (t.map (fun b => g a b)).sum)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp [Multiset.cons_product, ih]

theorem integrable_msum_map {ι : Type*} (s : Multiset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : ℝ => (s.map (fun i => f i x)).sum) := by
  refine Multiset.induction_on s ?_ ?_
  · first
      | (simp; done)
      | (simp only [Multiset.map_zero, Multiset.sum_zero]; exact integrable_zero _ _ _)
  · intro i s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf i).add ih

/-- Integrals over `ℝ` commute with finite multiset sums of integrable functions. -/
theorem integral_msum_map {ι : Type*} (s : Multiset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) :
    ∫ x : ℝ, (s.map (fun i => f i x)).sum = (s.map (fun i => ∫ x : ℝ, f i x)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro i s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hf i) (integrable_msum_map s f hf), ih]

/-- `C(t) = ∑_{γ∈Γ} cos(yγ)/(1 + (t - γ)²)`. -/
noncomputable def cauchyCos (Γ : Multiset ℝ) (y t : ℝ) : ℝ :=
  (Γ.map (fun γ => Real.cos (y * γ) / (1 + (t - γ) ^ 2))).sum

/-- `S(t) = ∑_{γ∈Γ} sin(yγ)/(1 + (t - γ)²)`. -/
noncomputable def cauchySin (Γ : Multiset ℝ) (y t : ℝ) : ℝ :=
  (Γ.map (fun γ => Real.sin (y * γ) / (1 + (t - γ) ^ 2))).sum

/-- `∑_{γ,γ'} cos(y(γ - γ')) / ((1 + (t-γ)²)(1 + (t-γ')²)) = C(t)² + S(t)²`. -/
theorem cauchy_pair_sum_eq (Γ : Multiset ℝ) (y t : ℝ) :
    ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * (p.1 - p.2)) *
        (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum
      = cauchyCos Γ y t ^ 2 + cauchySin Γ y t ^ 2 := by
  have h : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * (p.1 - p.2)) *
        (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum
      = (Γ.map (fun a => (Γ.map (fun b => Real.cos (y * (a - b)) *
          (1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))))).sum)).sum :=
    multiset_sum_product Γ Γ
      (fun a b => Real.cos (y * (a - b)) * (1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))))
  have e : ∀ a b : ℝ, Real.cos (y * (a - b)) * (1 / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)))
      = Real.cos (y * a) / (1 + (t - a) ^ 2) * (Real.cos (y * b) / (1 + (t - b) ^ 2))
        + Real.sin (y * a) / (1 + (t - a) ^ 2) * (Real.sin (y * b) / (1 + (t - b) ^ 2)) := by
    intro a b
    rw [mul_sub, Real.cos_sub]
    ring
  rw [h]
  simp only [e, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  unfold cauchyCos cauchySin
  ring

/-- Goldston's `F(x, T)` in real form: `∑_{γ,γ'∈Γ} cos(y(γ - γ')) w(γ - γ')`, with `y = log x`. -/
noncomputable def pairSumW (Γ : Multiset ℝ) (y : ℝ) : ℝ :=
  ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * (p.1 - p.2)) * mWeight (p.1 - p.2))).sum

/-- **The Cauchy-kernel identity** (Goldston's notes, eq. 4.2, real form):
`∫_ℝ (C(t)² + S(t)²) dt = (π/2) ∑_{γ,γ'} cos(y(γ - γ')) w(γ - γ')`. -/
theorem integral_cauchy_sq_eq (Γ : Multiset ℝ) (y : ℝ) :
    ∫ t : ℝ, (cauchyCos Γ y t ^ 2 + cauchySin Γ y t ^ 2) = π / 2 * pairSumW Γ y := by
  have h1 : (∫ t : ℝ, (cauchyCos Γ y t ^ 2 + cauchySin Γ y t ^ 2))
      = ∫ t : ℝ, ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * (p.1 - p.2)) *
          (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum := by
    congr 1
    funext t
    exact (cauchy_pair_sum_eq Γ y t).symm
  have h2 : (∫ t : ℝ, ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (y * (p.1 - p.2)) *
          (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum)
      = ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => ∫ t : ℝ, Real.cos (y * (p.1 - p.2)) *
          (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))).sum :=
    integral_msum_map (Γ ×ˢ Γ)
      (fun p t => Real.cos (y * (p.1 - p.2)) * (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))
      (fun p => (integrable_cauchy_pair p.1 p.2).const_mul _)
  have h3 : ∀ p : ℝ × ℝ, (∫ t : ℝ, Real.cos (y * (p.1 - p.2)) *
          (1 / ((1 + (t - p.1) ^ 2) * (1 + (t - p.2) ^ 2))))
      = π / 2 * (Real.cos (y * (p.1 - p.2)) * mWeight (p.1 - p.2)) := by
    intro p
    rw [integral_const_mul, integral_cauchy_pair_eq_mWeight]
    ring
  rw [h1, h2, Multiset.map_congr rfl (fun p _ => h3 p), Multiset.sum_map_mul_left]
  rfl

/-- `F(α, T)` is the normalized pair sum: `F(α, T) = (T/2π · log T)⁻¹ · pairSumW Γ (α log T)`. -/
theorem montgomeryF_eq_pairSumW (Γ : Multiset ℝ) (T α : ℝ) :
    montgomeryF Γ T α = (T / (2 * π) * Real.log T)⁻¹ * pairSumW Γ (α * Real.log T) := by
  unfold montgomeryF pairSumW
  have e : (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
      = (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (α * Real.log T * (p.1 - p.2)) * mWeight (p.1 - p.2)) := by
    refine Multiset.map_congr rfl (fun p _ => ?_)
    rw [show α * (p.1 - p.2) * Real.log T = α * Real.log T * (p.1 - p.2) by ring]
  rw [e]

/-- `F(α, T) = (T/2π · log T)⁻¹ · (2/π) ∫_ℝ (C(t)² + S(t)²) dt` with `y = α log T`. -/
theorem montgomeryF_eq_integral (Γ : Multiset ℝ) (T α : ℝ) :
    montgomeryF Γ T α = (T / (2 * π) * Real.log T)⁻¹ * (2 / π) *
      ∫ t : ℝ, (cauchyCos Γ (α * Real.log T) t ^ 2 + cauchySin Γ (α * Real.log T) t ^ 2) := by
  have hc : (2 : ℝ) / π * (π / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 π, div_self (show (π * 2 : ℝ) ≠ 0 by positivity)]
  rw [montgomeryF_eq_pairSumW, integral_cauchy_sq_eq,
    mul_assoc (T / (2 * π) * Real.log T)⁻¹ (2 / π), ← mul_assoc (2 / π) (π / 2), hc, one_mul]

/-- Positivity from the integral form: `F(α, T) ≥ 0` for `T > 1`. -/
theorem montgomeryF_nonneg' (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) (α : ℝ) :
    0 ≤ montgomeryF Γ T α := by
  rw [montgomeryF_eq_integral]
  have h1 : 0 < Real.log T := Real.log_pos hT
  have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by positivity
  have hI : 0 ≤ ∫ t : ℝ,
      (cauchyCos Γ (α * Real.log T) t ^ 2 + cauchySin Γ (α * Real.log T) t ^ 2) :=
    integral_nonneg (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_nonneg (mul_nonneg hC (by positivity)) hI

end MPCClean

#print axioms MPCClean.tendsto_log_ratio_atTop
#print axioms MPCClean.tendsto_log_ratio_atBot
#print axioms MPCClean.tendsto_sub_div_atTop
#print axioms MPCClean.tendsto_sub_div_atBot
#print axioms MPCClean.integrable_cauchy_pair
#print axioms MPCClean.integral_cauchy_pair_ne
#print axioms MPCClean.integral_cauchy_pair_self
#print axioms MPCClean.integral_cauchy_pair
#print axioms MPCClean.integral_cauchy_pair_eq_mWeight
#print axioms MPCClean.cauchy_pair_sum_eq
#print axioms MPCClean.integral_msum_map
#print axioms MPCClean.integral_cauchy_sq_eq
#print axioms MPCClean.montgomeryF_eq_pairSumW
#print axioms MPCClean.montgomeryF_eq_integral
#print axioms MPCClean.montgomeryF_nonneg'
