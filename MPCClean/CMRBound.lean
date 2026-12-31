import MPCClean.PCCStatement
import MPCClean.FejerSide
import MPCClean.FejerWidth
import MPCClean.TailAsymptotic
import MPCClean.MeanSquare

/-!
# Upper bounds for long averages of `F(α)` past `α = 1` (run 71, angle 4)

For every finite multiset `Γ` of reals, every `T > 1`, `b ∈ ℝ` and `n ∈ ℕ`, with no hypothesis
about `ζ`:

* `integral_le_fejer1`: `∫_b^{b+n} F(α, T) dα ≤ (n + 1) ∫_{-1}^{1} (1 - |α|) F(α, T) dα`;
* `integral_le_fejer1_real`: for real `ℓ ≥ 0`, the same with `ℓ + 2` in place of `n + 1`.

The majorant is the trapezoid `trapW` with plateau `[b, b + n]` and ramps of width `1`, the sum
of the `n + 1` unit Fejér triangles centred at `b, b + 1, …, b + n`. With `x = D/2` its cosine
transform is `4 cos(cD) sin((n + 1)x) sin x / D²`, and `|sin((n + 1)x)| ≤ (n + 1)|sin x|`.
`F ≥ 0` does the rest.

With Montgomery's theorem on `[0, 1]` as the stated input `MontgomeryFullStatement` (only its upper
half is used, and no zero count):

* `fejer1_le_of_montgomery`: `∫_{-1}^{1} (1 - |α|) F(α, T) dα ≤ 4/3 + ε` for all large `T`;
* `integral_window_le_of_montgomery`: `∫_b^{b+n} F ≤ (n + 1)(4/3 + ε)` for all large `T`;
* `avgUpper_four_thirds_uniform`, `avgUpperBound_four_thirds`: `(1/ℓ) ∫_b^{b+ℓ} F ≤ 4/3 + ε` for
  `ℓ ≥ ℓ₀(ε)` and `T ≥ T₀(ε)`, uniformly in `b`; `AvgUpperBound (4/3)` in CMR's form.

All of this is known and not optimal. It is the Fejér case of Carneiro–Chandee–Chirre–Milinovich
(CCCM, arXiv 2108.09258): their §2.4.1 says the Fejér test function gives `4/3`, the trapezoid is
their §2.2 sum-of-translates majorant at `(n, δ) = (ℓ - 1, 1)`, and their Theorem 9 is sharper at
every finite `ℓ` (`(4/3)ℓ + 13/12` against `(4/3)ℓ + 4/3`; at `ℓ = 1`, `29/12` against `8/3`, and
Goldston's notes, Lemma 1, give `3`). The long-average constant is `1.3302` in CCCM (Corollary 2)
and `C₁ < 1.3208` in Carneiro–Milinovich–Ramos (CMR, arXiv 2310.01913, Theorem 1 and
Corollary 2), whose continuous majorant `ĝ * χ_[-L, L]` gives the real-`ℓ` form above.
`CMRUpperStatement` states CMR's constant in the form `AvgUpperBound`, weaker than their theorem;
it is not proved here, and it implies the `4/3` bound (`avgUpperBound_four_thirds_of_cmr`).
Nothing here bears on `F(α)` at a single point past `α = 1`, and no long-average bound can
separate PCC from the Alternative Hypothesis, since both give long-range average `1` (run 4).
-/

namespace MPCClean

open Real

/-! ### The trapezoid weight -/

/-- The trapezoid weight centred at `c`: `1` for `|α - c| ≤ s`, linear on the two ramps of width
`1`, and `0` for `|α - c| ≥ s + 1`. -/
noncomputable def trapW (c s α : ℝ) : ℝ := max 0 (min 1 (s + 1 - |α - c|))

theorem trapW_nonneg (c s α : ℝ) : 0 ≤ trapW c s α := le_max_left _ _

theorem trapW_eq_one {c s α : ℝ} (h : |α - c| ≤ s) : trapW c s α = 1 := by
  unfold trapW
  rw [min_eq_left (show (1 : ℝ) ≤ s + 1 - |α - c| by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]

theorem trapW_left {c s α : ℝ} (hs : 0 ≤ s) (h1 : c - s - 1 ≤ α) (h2 : α ≤ c - s) :
    trapW c s α = α - (c - s - 1) := by
  unfold trapW
  have habs : |α - c| = c - α := by
    rw [abs_of_nonpos (show α - c ≤ 0 by linarith)]
    ring
  rw [habs, min_eq_right (show s + 1 - (c - α) ≤ 1 by linarith),
    max_eq_right (show (0 : ℝ) ≤ s + 1 - (c - α) by linarith)]
  ring

theorem trapW_right {c s α : ℝ} (hs : 0 ≤ s) (h1 : c + s ≤ α) (h2 : α ≤ c + s + 1) :
    trapW c s α = (c + s + 1) - α := by
  unfold trapW
  have habs : |α - c| = α - c := abs_of_nonneg (show 0 ≤ α - c by linarith)
  rw [habs, min_eq_right (show s + 1 - (α - c) ≤ 1 by linarith),
    max_eq_right (show (0 : ℝ) ≤ s + 1 - (α - c) by linarith)]
  ring

theorem continuous_trapW (c s : ℝ) : Continuous (fun α => trapW c s α) := by
  unfold trapW
  fun_prop

/-! ### Cosine integrals of the three pieces -/

/-- `∫_a^b (α - a) cos(αD) dα = (b - a) sin(bD)/D + (cos(bD) - cos(aD))/D²` for `D ≠ 0`. -/
theorem integral_rampUp_cos {D : ℝ} (hD : D ≠ 0) (a b : ℝ) :
    ∫ α in a..b, (α - a) * Real.cos (α * D)
      = (b - a) * Real.sin (b * D) / D + (Real.cos (b * D) - Real.cos (a * D)) / D ^ 2 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun α : ℝ => (α - a) * Real.sin (α * D) / D + Real.cos (α * D) / D ^ 2)
      ((x - a) * Real.cos (x * D)) x := by
    intro x _
    have hlin : HasDerivAt (fun α : ℝ => α * D) (1 * D) x := (hasDerivAt_id' x).mul_const D
    have h1 := ((((hasDerivAt_id' x).sub_const a).mul hlin.sin).div_const D).add
      (hlin.cos.div_const (D ^ 2))
    convert h1 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => (α - a) * Real.cos (α * D)).intervalIntegrable a b)]
  ring

/-- `∫_a^b (b - α) cos(αD) dα = -(b - a) sin(aD)/D + (cos(aD) - cos(bD))/D²` for `D ≠ 0`. -/
theorem integral_rampDown_cos {D : ℝ} (hD : D ≠ 0) (a b : ℝ) :
    ∫ α in a..b, (b - α) * Real.cos (α * D)
      = -((b - a) * Real.sin (a * D) / D) + (Real.cos (a * D) - Real.cos (b * D)) / D ^ 2 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun α : ℝ => (b - α) * Real.sin (α * D) / D - Real.cos (α * D) / D ^ 2)
      ((b - x) * Real.cos (x * D)) x := by
    intro x _
    have hlin : HasDerivAt (fun α : ℝ => α * D) (1 * D) x := (hasDerivAt_id' x).mul_const D
    have h1 := ((((hasDerivAt_id' x).const_sub b).mul hlin.sin).div_const D).sub
      (hlin.cos.div_const (D ^ 2))
    convert h1 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => (b - α) * Real.cos (α * D)).intervalIntegrable a b)]
  ring

/-- `∫_a^b cos(αD) dα = (sin(bD) - sin(aD))/D` for `D ≠ 0`. -/
theorem integral_trapMid_cos {D : ℝ} (hD : D ≠ 0) (a b : ℝ) :
    ∫ α in a..b, Real.cos (α * D) = (Real.sin (b * D) - Real.sin (a * D)) / D := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun α : ℝ => Real.sin (α * D) / D)
      (Real.cos (x * D)) x := by
    intro x _
    have hlin : HasDerivAt (fun α : ℝ => α * D) (1 * D) x := (hasDerivAt_id' x).mul_const D
    have h1 := hlin.sin.div_const D
    convert h1 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => Real.cos (α * D)).intervalIntegrable a b)]
  ring

/-- `∫_a^b (α - a) cos(α · 0) dα = (b - a)²/2`. -/
theorem integral_rampUp_zero (a b : ℝ) :
    ∫ α in a..b, (α - a) * Real.cos (α * 0) = (b - a) ^ 2 / 2 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun α : ℝ => (α - a) * (α - a) / 2)
      ((x - a) * Real.cos (x * 0)) x := by
    intro x _
    have h1 := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const a)).div_const 2
    convert h1 using 1
    rw [mul_zero, Real.cos_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => (α - a) * Real.cos (α * 0)).intervalIntegrable a b)]
  ring

/-- `∫_a^b (b - α) cos(α · 0) dα = (b - a)²/2`. -/
theorem integral_rampDown_zero (a b : ℝ) :
    ∫ α in a..b, (b - α) * Real.cos (α * 0) = (b - a) ^ 2 / 2 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun α : ℝ => -((b - α) * (b - α)) / 2)
      ((b - x) * Real.cos (x * 0)) x := by
    intro x _
    have h1 := ((((hasDerivAt_id' x).const_sub b).mul
      ((hasDerivAt_id' x).const_sub b)).neg).div_const 2
    convert h1 using 1
    rw [mul_zero, Real.cos_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun α : ℝ => (b - α) * Real.cos (α * 0)).intervalIntegrable a b)]
  ring

/-- `∫_a^b cos(α · 0) dα = b - a`. -/
theorem integral_trapMid_zero (a b : ℝ) : ∫ α in a..b, Real.cos (α * 0) = b - a := by
  simp

/-- The integral of `trapW c s · f` over its support, split into the left ramp, the plateau
and the right ramp. -/
theorem integral_trapW_split (c s : ℝ) (hs : 0 ≤ s) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ α in (c - s - 1)..(c + s + 1), trapW c s α * f α
      = (∫ α in (c - s - 1)..(c - s), (α - (c - s - 1)) * f α)
        + (∫ α in (c - s)..(c + s), f α)
        + ∫ α in (c + s)..(c + s + 1), ((c + s + 1) - α) * f α := by
  have hcont : Continuous (fun α => trapW c s α * f α) := (continuous_trapW c s).mul hf
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (c - s - 1) (c - s))
      (hcont.intervalIntegrable (c - s) (c + s + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (c - s) (c + s))
      (hcont.intervalIntegrable (c + s) (c + s + 1))]
  have e1 : ∫ α in (c - s - 1)..(c - s), trapW c s α * f α
      = ∫ α in (c - s - 1)..(c - s), (α - (c - s - 1)) * f α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (show c - s - 1 ≤ c - s by linarith)] at hα
    simp only [trapW_left hs hα.1 hα.2]
  have e2 : ∫ α in (c - s)..(c + s), trapW c s α * f α = ∫ α in (c - s)..(c + s), f α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (show c - s ≤ c + s by linarith)] at hα
    have h : |α - c| ≤ s := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    simp only [trapW_eq_one h, one_mul]
  have e3 : ∫ α in (c + s)..(c + s + 1), trapW c s α * f α
      = ∫ α in (c + s)..(c + s + 1), ((c + s + 1) - α) * f α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (show c + s ≤ c + s + 1 by linarith)] at hα
    simp only [trapW_right hs hα.1 hα.2]
  rw [e1, e2, e3]
  ring

/-- The trapezoid's cosine transform for `D ≠ 0`. -/
theorem integral_trapW_cos_ne {D : ℝ} (hD : D ≠ 0) (c s : ℝ) (hs : 0 ≤ s) :
    ∫ α in (c - s - 1)..(c + s + 1), trapW c s α * Real.cos (α * D)
      = (Real.cos ((c - s) * D) - Real.cos ((c - s - 1) * D) + Real.cos ((c + s) * D)
          - Real.cos ((c + s + 1) * D)) / D ^ 2 := by
  rw [integral_trapW_split c s hs _ (by fun_prop : Continuous fun α : ℝ => Real.cos (α * D)),
    integral_rampUp_cos hD, integral_trapMid_cos hD, integral_rampDown_cos hD]
  ring

/-- The trapezoid's cosine transform at `D = 0` is its area `2s + 1`. -/
theorem integral_trapW_cos_zero (c s : ℝ) (hs : 0 ≤ s) :
    ∫ α in (c - s - 1)..(c + s + 1), trapW c s α * Real.cos (α * 0) = 2 * s + 1 := by
  rw [integral_trapW_split c s hs _ (by fun_prop : Continuous fun α : ℝ => Real.cos (α * 0)),
    integral_rampUp_zero, integral_trapMid_zero, integral_rampDown_zero]
  ring

/-! ### Domination by the Fejér transform for integer plateau length -/

/-- `|sin(m x)| ≤ m |sin x|` for every natural `m`. -/
theorem abs_sin_nat_mul_le (m : ℕ) (x : ℝ) : |Real.sin (m * x)| ≤ m * |Real.sin x| := by
  induction m with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by
      push_cast
      ring
    rw [e, Real.sin_add]
    have h1 : |Real.sin (k * x) * Real.cos x| ≤ |Real.sin (k * x)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.cos (k * x) * Real.sin x| ≤ |Real.sin x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have h3 := abs_add_le (Real.sin (k * x) * Real.cos x) (Real.cos (k * x) * Real.sin x)
    have h4 : ((k + 1 : ℕ) : ℝ) * |Real.sin x| = k * |Real.sin x| + |Real.sin x| := by
      push_cast
      ring
    rw [h4]
    linarith

/-- `cos(p - (q - r)) - cos(p - (q + r)) + cos(p + (q - r)) - cos(p + (q + r))
  = 4 cos p sin q sin r`. -/
theorem cos_four_combo (p q r : ℝ) :
    Real.cos (p - (q - r)) - Real.cos (p - (q + r)) + Real.cos (p + (q - r))
      - Real.cos (p + (q + r)) = 4 * Real.cos p * Real.sin q * Real.sin r := by
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

/-- For plateau length `n ∈ ℕ`, the trapezoid's cosine transform is at most `n + 1` times the
Fejér transform `sinc(D/2)²`, for every centre `c` and every `D`. -/
theorem integral_trapW_cos_le (n : ℕ) (c D : ℝ) :
    ∫ α in (c - n / 2 - 1)..(c + n / 2 + 1), trapW c (n / 2) α * Real.cos (α * D)
      ≤ ((n : ℝ) + 1) * Real.sinc (D / 2) ^ 2 := by
  have hs : (0 : ℝ) ≤ n / 2 := by positivity
  by_cases hD : D = 0
  · subst hD
    rw [integral_trapW_cos_zero c (n / 2) hs, zero_div, Real.sinc_zero]
    linarith
  · have hD' : D ≠ 0 := hD
    rw [integral_trapW_cos_ne hD' c (n / 2) hs]
    have hx0 : D / 2 ≠ 0 := div_ne_zero hD' two_ne_zero
    have e : Real.cos ((c - n / 2) * D) - Real.cos ((c - n / 2 - 1) * D)
          + Real.cos ((c + n / 2) * D) - Real.cos ((c + n / 2 + 1) * D)
        = 4 * Real.cos (c * D) * Real.sin (((n : ℝ) + 1) * (D / 2)) * Real.sin (D / 2) := by
      have h := cos_four_combo (c * D) (((n : ℝ) + 1) * (D / 2)) (D / 2)
      have e1 : (c - n / 2) * D = c * D - (((n : ℝ) + 1) * (D / 2) - D / 2) := by ring
      have e2 : (c - n / 2 - 1) * D = c * D - (((n : ℝ) + 1) * (D / 2) + D / 2) := by ring
      have e3 : (c + n / 2) * D = c * D + (((n : ℝ) + 1) * (D / 2) - D / 2) := by ring
      have e4 : (c + n / 2 + 1) * D = c * D + (((n : ℝ) + 1) * (D / 2) + D / 2) := by ring
      rw [e1, e2, e3, e4]
      exact h
    rw [e, Real.sinc_of_ne_zero hx0]
    have hu := abs_sin_nat_mul_le (n + 1) (D / 2)
    push_cast at hu
    have hc := Real.abs_cos_le_one (c * D)
    set u := Real.sin (((n : ℝ) + 1) * (D / 2)) with hu_def
    set v := Real.sin (D / 2) with hv_def
    have k1 : Real.cos (c * D) * u * v ≤ |Real.cos (c * D)| * |u| * |v| := by
      calc Real.cos (c * D) * u * v ≤ |Real.cos (c * D) * u * v| := le_abs_self _
        _ = |Real.cos (c * D)| * |u| * |v| := by rw [abs_mul, abs_mul]
    have k2 : |Real.cos (c * D)| * |u| * |v| ≤ 1 * |u| * |v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg u)) (abs_nonneg v)
    have k3 : |u| * |v| ≤ ((n : ℝ) + 1) * |v| * |v| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg v)
    have k4 : |v| * |v| = v ^ 2 := by rw [abs_mul_abs_self, sq]
    have key : 4 * Real.cos (c * D) * u * v ≤ 4 * (((n : ℝ) + 1) * v ^ 2) := by
      have k5 : ((n : ℝ) + 1) * |v| * |v| = ((n : ℝ) + 1) * v ^ 2 := by rw [mul_assoc, k4]
      linarith [k1, k2, k3, k5]
    have hR : ((n : ℝ) + 1) * (v / (D / 2)) ^ 2 = 4 * (((n : ℝ) + 1) * v ^ 2) / D ^ 2 := by
      field_simp
      ring
    rw [hR]
    exact div_le_div_of_nonneg_right key (sq_nonneg D)

/-! ### Montgomery's `F(α, T)` against the trapezoid and the Fejér weight -/

/-- The trapezoid integral of `F(α, T)` as a pair sum, exact at every `T`. -/
theorem integral_trapW_montgomeryF (c s : ℝ) (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (c - s - 1)..(c + s + 1), trapW c s α * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          (∫ α in (c - s - 1)..(c + s + 1),
              trapW c s α * Real.cos (α * ((p.1 - p.2) * Real.log T)))
            * mWeight (p.1 - p.2))).sum := by
  have h1 : ∀ α : ℝ, trapW c s α * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => trapW c s α *
          (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)))).sum := by
    intro α
    unfold montgomeryF
    rw [Multiset.sum_map_mul_left]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, integral_multiset_sum_map]
  · congr 1
    congr 1
    refine Multiset.map_congr rfl (fun p _ => ?_)
    have h2 : ∀ α : ℝ, trapW c s α *
        (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
        = trapW c s α * Real.cos (α * ((p.1 - p.2) * Real.log T)) * mWeight (p.1 - p.2) := by
      intro α
      rw [mul_assoc α]
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_mul_const]
  · intro p
    show Continuous (fun α : ℝ => trapW c s α *
      (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)))
    exact (continuous_trapW c s).mul (by fun_prop)

/-- The width-1 Fejér integral of `F(α, T)` as a pair sum, exact at every `T`
(`integral_fejerL_montgomeryF` at `L = 1`). -/
theorem integral_fejer1_montgomeryF (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2))).sum := by
  have h := integral_fejerL_montgomeryF (L := 1) one_pos Γ T
  simp only [div_one] at h
  rw [h]
  congr 1
  congr 1
  refine Multiset.map_congr rfl (fun p _ => ?_)
  unfold KL
  have e : π * 1 * ((p.1 - p.2) * Real.log T / (2 * π)) = (p.1 - p.2) * Real.log T / 2 := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [e, one_mul]

/-! ### The finite-`T` inequality, no hypothesis about `ζ` -/

/-- For every finite multiset `Γ`, `T > 1`, `b ∈ ℝ` and `n ∈ ℕ`:
`∫_b^{b+n} F(α, T) dα ≤ (n + 1) ∫_{-1}^{1} (1 - |α|) F(α, T) dα`. -/
theorem integral_le_fejer1 (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) (b : ℝ) (n : ℕ) :
    ∫ α in b..(b + n), montgomeryF Γ T α
      ≤ ((n : ℝ) + 1) * ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hF := montgomeryF_continuous Γ T
  have hFnn := montgomeryF_nonneg Γ hT
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 : 0 < Real.log T := Real.log_pos hT
    have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
    positivity
  have hcont : Continuous (fun α => trapW (b + n / 2) (n / 2) α * montgomeryF Γ T α) :=
    (continuous_trapW _ _).mul hF
  -- the window is the plateau of the trapezoid centred at `b + n/2`
  have h1 : ∫ α in b..(b + n), montgomeryF Γ T α
      = ∫ α in b..(b + n), trapW (b + n / 2) (n / 2) α * montgomeryF Γ T α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (show b ≤ b + n by linarith)] at hα
    have h : |α - (b + n / 2)| ≤ n / 2 := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    simp only [trapW_eq_one h, one_mul]
  -- enlarge to the support, using `F ≥ 0`
  have h2 : ∫ α in b..(b + n), trapW (b + n / 2) (n / 2) α * montgomeryF Γ T α
      ≤ ∫ α in (b + n / 2 - n / 2 - 1)..(b + n / 2 + n / 2 + 1),
          trapW (b + n / 2) (n / 2) α * montgomeryF Γ T α := by
    refine intervalIntegral.integral_mono_interval ?_ ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · linarith
    · exact Filter.Eventually.of_forall (fun α => mul_nonneg (trapW_nonneg _ _ _) (hFnn α))
    · exact hcont.intervalIntegrable _ _
  rw [integral_trapW_montgomeryF] at h2
  rw [integral_fejer1_montgomeryF]
  -- pair by pair
  have key : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        (∫ α in (b + n / 2 - n / 2 - 1)..(b + n / 2 + n / 2 + 1),
            trapW (b + n / 2) (n / 2) α * Real.cos (α * ((p.1 - p.2) * Real.log T)))
          * mWeight (p.1 - p.2))).sum
      ≤ ((n : ℝ) + 1) * ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          Real.sinc ((p.1 - p.2) * Real.log T / 2) ^ 2 * mWeight (p.1 - p.2))).sum := by
    rw [← Multiset.sum_map_mul_left]
    apply Multiset.sum_map_le_sum_map
    intro p _
    have hw : 0 ≤ mWeight (p.1 - p.2) := by
      unfold mWeight
      positivity
    have hb := integral_trapW_cos_le n (b + n / 2) ((p.1 - p.2) * Real.log T)
    exact (mul_le_mul_of_nonneg_right hb hw).trans_eq (by ring)
  rw [h1]
  exact h2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left key hC) (by ring))

/-- For real `ℓ ≥ 0`: `∫_b^{b+ℓ} F(α, T) dα ≤ (ℓ + 2) ∫_{-1}^{1} (1 - |α|) F(α, T) dα`. -/
theorem integral_le_fejer1_real (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) (b : ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    ∫ α in b..(b + ℓ), montgomeryF Γ T α
      ≤ (ℓ + 2) * ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α := by
  have hF := montgomeryF_continuous Γ T
  have hFnn := montgomeryF_nonneg Γ hT
  have hceil : ℓ ≤ (⌈ℓ⌉₊ : ℝ) := Nat.le_ceil ℓ
  have hceil' : (⌈ℓ⌉₊ : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one hℓ
  have hΦ : 0 ≤ ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α := by
    refine intervalIntegral.integral_nonneg (by norm_num) (fun α hα => ?_)
    have h : |α| ≤ 1 := abs_le.mpr ⟨hα.1, hα.2⟩
    exact mul_nonneg (by linarith) (hFnn α)
  have hmono : ∫ α in b..(b + ℓ), montgomeryF Γ T α
      ≤ ∫ α in b..(b + (⌈ℓ⌉₊ : ℝ)), montgomeryF Γ T α := by
    refine intervalIntegral.integral_mono_interval le_rfl ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · exact Filter.Eventually.of_forall (fun α => hFnn α)
    · exact hF.intervalIntegrable _ _
  have hfin := integral_le_fejer1 Γ hT b ⌈ℓ⌉₊
  have hcoef : ((⌈ℓ⌉₊ : ℝ) + 1) * ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α
      ≤ (ℓ + 2) * ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF Γ T α :=
    mul_le_mul_of_nonneg_right (by linarith) hΦ
  linarith

/-! ### The asymptotic reading, from Montgomery's theorem on `[0, 1]` -/

/-- From `MontgomeryFullStatement` (its upper half only):
`∫_{-1}^{1} (1 - |α|) F(α, T) dα ≤ 4/3 + ε` for all large `T`. -/
theorem fejer1_le_of_montgomery (hM : MontgomeryFullStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF (Γ T) T α ≤ 4 / 3 + ε := by
  intro ε hε
  set δ : ℝ := ε / 3 with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨T₂, hT₂⟩ := hM hRH Γ hΓ δ hδpos
  refine ⟨max T₂ 2, fun T hT => ?_⟩
  have hm1 := le_max_left T₂ 2
  have hm2 := le_max_right T₂ 2
  have hT2 : T₂ ≤ T := by linarith
  have hT3 : (1 : ℝ) < T := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos hT3
  have hsplit : ∫ α in (-1 : ℝ)..1, (1 - |α|) * montgomeryF (Γ T) T α
      = 2 * ∫ α in (0 : ℝ)..1, (1 - α) * montgomeryF (Γ T) T α := by
    have h := integral_fejerL_split (le_refl (1 : ℝ)) (Γ T) T
    simp only [div_one, intervalIntegral.integral_same, mul_zero, add_zero] at h
    exact h
  have hint : ∫ α in (0 : ℝ)..1, (1 - α) * montgomeryF (Γ T) T α
      ≤ ∫ α in (0 : ℝ)..1,
          ((1 - α / 1) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (Continuous.mul (by fun_prop : Continuous fun α : ℝ => 1 - α)
        (montgomeryF_continuous (Γ T) T)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun α : ℝ =>
        (1 - α / 1) * α + ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T) + δ)
        ).intervalIntegrable 0 1
    · intro α hα
      have h1 := hT₂ T hT2 α hα
      have hF : montgomeryF (Γ T) T α
          ≤ α + Real.exp (-(2 * α * Real.log T)) * Real.log T
            + δ * (1 + Real.exp (-(2 * α * Real.log T)) * Real.log T) := by
        linarith [(abs_le.mp h1).2]
      have hE : 0 ≤ Real.exp (-(2 * α * Real.log T)) * Real.log T :=
        mul_nonneg (Real.exp_pos _).le hlogpos.le
      have hw0 : 0 ≤ 1 - α := by linarith [hα.2]
      have k1 := mul_le_mul_of_nonneg_left hF hw0
      have k2 : 0 ≤ α * ((1 + δ) * (Real.exp (-(2 * α * Real.log T)) * Real.log T)) :=
        mul_nonneg hα.1 (mul_nonneg (by linarith) hE)
      have k3 : 0 ≤ α * δ := mul_nonneg hα.1 hδpos.le
      rw [div_one]
      nlinarith [k1, k2, k3]
  have hval := integral_tail_majorant (one_ne_zero) δ T
  have hexp : 0 ≤ (1 + δ) * Real.exp (-(2 * Real.log T)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hupper : (1 + δ) * ((1 - Real.exp (-(2 * Real.log T))) / 2) ≤ (1 + δ) / 2 := by
    nlinarith [hexp]
  have h13 : (1 : ℝ) / (3 * 1) = 1 / 3 := by norm_num
  linarith [hsplit, hint, hval, hupper, h13]

/-- From `MontgomeryFullStatement`, for every `b ∈ ℝ` and `n ∈ ℕ`:
`∫_b^{b+n} F(α, T) dα ≤ (n + 1)(4/3 + ε)` for all large `T`. -/
theorem integral_window_le_of_montgomery (hM : MontgomeryFullStatement)
    (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    (b : ℝ) (n : ℕ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∫ α in b..(b + n), montgomeryF (Γ T) T α ≤ ((n : ℝ) + 1) * (4 / 3 + ε) := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := fejer1_le_of_montgomery hM hRH Γ hΓ ε hε
  refine ⟨max T₀ 2, fun T hT => ?_⟩
  have hm1 := le_max_left T₀ 2
  have hm2 := le_max_right T₀ 2
  have hT1 : T₀ ≤ T := by linarith
  have hT2 : (1 : ℝ) < T := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  exact (integral_le_fejer1 (Γ T) hT2 b n).trans (mul_le_mul_of_nonneg_left (hT₀ T hT1) hn)

/-- From `MontgomeryFullStatement`, for every `b ∈ ℝ` and real `ℓ ≥ 0`:
`∫_b^{b+ℓ} F(α, T) dα ≤ (ℓ + 2)(4/3 + ε)` for all large `T`. -/
theorem integral_window_le_of_montgomery_real (hM : MontgomeryFullStatement)
    (hRH : RiemannHypothesis) (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    (b : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∫ α in b..(b + ℓ), montgomeryF (Γ T) T α ≤ (ℓ + 2) * (4 / 3 + ε) := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := fejer1_le_of_montgomery hM hRH Γ hΓ ε hε
  refine ⟨max T₀ 2, fun T hT => ?_⟩
  have hm1 := le_max_left T₀ 2
  have hm2 := le_max_right T₀ 2
  have hT1 : T₀ ≤ T := by linarith
  have hT2 : (1 : ℝ) < T := by linarith
  have hl : (0 : ℝ) ≤ ℓ + 2 := by linarith
  exact (integral_le_fejer1_real (Γ T) hT2 b hℓ).trans (mul_le_mul_of_nonneg_left (hT₀ T hT1) hl)

/-! ### CMR's form of the long-average upper bound -/

/-- A long-average upper bound `C` for `F` in the form of CMR's Theorem 1 (arXiv 2310.01913, upper
half, with Corollary 2's uniformity in `b`): under RH, for every `ε > 0` there is `ℓ₀` such that
for every `b ≥ 1` and every window length `ℓ ≥ ℓ₀`, `(1/ℓ) ∫_b^{b+ℓ} F(α, T) dα ≤ C + ε` for all
large `T`. Here `F` is normalized by `(T/2π) log T` (Montgomery 1973, Goldston's notes eq. (4.9),
CCCM); CMR normalize by `N(T)`. Under RH the two differ by a factor `1 + o(1)`
(Riemann–von Mangoldt), so for these averages the forms agree; that translation is not
formalized. -/
def AvgUpperBound (C : ℝ) : Prop :=
  RiemannHypothesis →
    ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
      ∀ ε > 0, ∃ ℓ₀ : ℝ, ∀ b ≥ (1 : ℝ), ∀ ℓ ≥ ℓ₀, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        (∫ α in b..(b + ℓ), montgomeryF (Γ T) T α) / ℓ ≤ C + ε

theorem AvgUpperBound.mono {C C' : ℝ} (hC : C ≤ C') (h : AvgUpperBound C) :
    AvgUpperBound C' := by
  intro hRH Γ hΓ ε hε
  obtain ⟨ℓ₀, hℓ₀⟩ := h hRH Γ hΓ ε hε
  refine ⟨ℓ₀, fun b hb ℓ hℓ => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hℓ₀ b hb ℓ hℓ
  exact ⟨T₀, fun T hT => (hT₀ T hT).trans (by linarith)⟩

/-- The Fejér constant `4/3`, uniformly: from `MontgomeryFullStatement`, for every `ε > 0` there
are `ℓ₀` and `T₀`, depending on `ε` only, such that `(1/ℓ) ∫_b^{b+ℓ} F(α, T) dα ≤ 4/3 + ε` for
every `b ∈ ℝ`, every `ℓ ≥ ℓ₀` and every `T ≥ T₀`. -/
theorem avgUpper_four_thirds_uniform (hM : MontgomeryFullStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∀ ε > 0, ∃ ℓ₀ T₀ : ℝ, ∀ b : ℝ, ∀ ℓ ≥ ℓ₀, ∀ T ≥ T₀,
      (∫ α in b..(b + ℓ), montgomeryF (Γ T) T α) / ℓ ≤ 4 / 3 + ε := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := fejer1_le_of_montgomery hM hRH Γ hΓ (ε / 2) (by positivity)
  refine ⟨6 / ε + 3, max T₁ 2, fun b ℓ hℓ T hT => ?_⟩
  have h6 : 0 < 6 / ε := by positivity
  have hℓpos : 0 < ℓ := by linarith
  have hm1 := le_max_left T₁ 2
  have hm2 := le_max_right T₁ 2
  have hT1 : T₁ ≤ T := by linarith
  have hT2 : (1 : ℝ) < T := by linarith
  have hl : (0 : ℝ) ≤ ℓ + 2 := by linarith
  have h : ∫ α in b..(b + ℓ), montgomeryF (Γ T) T α ≤ (ℓ + 2) * (4 / 3 + ε / 2) :=
    (integral_le_fejer1_real (Γ T) hT2 b hℓpos.le).trans
      (mul_le_mul_of_nonneg_left (hT₁ T hT1) hl)
  have hℓε : 6 + 3 * ε ≤ ℓ * ε := by
    have h1 : (6 / ε + 3) * ε ≤ ℓ * ε := mul_le_mul_of_nonneg_right hℓ hε.le
    have h2 : (6 / ε + 3) * ε = 6 + 3 * ε := by
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp
    linarith
  have hkey : (ℓ + 2) * (4 / 3 + ε / 2) ≤ ℓ * (4 / 3 + ε) := by
    nlinarith [hℓε, hε]
  rw [div_le_iff₀ hℓpos]
  nlinarith [h, hkey]

/-- `AvgUpperBound (4/3)` from `MontgomeryFullStatement`. CCCM's `1.3302` (arXiv 2108.09258,
Corollary 2) and CMR's `C₁ < 1.3208` are sharper. -/
theorem avgUpperBound_four_thirds (hM : MontgomeryFullStatement) : AvgUpperBound (4 / 3) := by
  intro hRH Γ hΓ ε hε
  obtain ⟨ℓ₀, T₀, h⟩ := avgUpper_four_thirds_uniform hM hRH Γ hΓ ε hε
  exact ⟨ℓ₀, fun b _ ℓ hℓ => ⟨T₀, fun T hT => h b ℓ hℓ T hT⟩⟩

/-- STATEMENT of a consequence of a known theorem (Carneiro–Milinovich–Ramos, arXiv 2310.01913,
Theorem 1 upper half with Corollary 2; the constant `C₁ < 1.3208` comes from the numerics of
Chirre–Gonçalves–de Laat, CMR's Lemma 14 and Proposition 15), in the form of `AvgUpperBound`.
It is weaker than their theorem: their argument (Lemma 7) does not use `b ≥ 1`, and passing to
this normalization needs Riemann–von Mangoldt. Not proved here. -/
def CMRUpperStatement : Prop := AvgUpperBound (13208 / 10000)

/-- CMR's constant implies the Fejér one, since `1.3208 ≤ 4/3`. -/
theorem avgUpperBound_four_thirds_of_cmr (h : CMRUpperStatement) : AvgUpperBound (4 / 3) :=
  AvgUpperBound.mono (by norm_num) h

end MPCClean

#print axioms MPCClean.trapW_nonneg
#print axioms MPCClean.trapW_eq_one
#print axioms MPCClean.trapW_left
#print axioms MPCClean.trapW_right
#print axioms MPCClean.continuous_trapW
#print axioms MPCClean.integral_rampUp_cos
#print axioms MPCClean.integral_rampDown_cos
#print axioms MPCClean.integral_trapMid_cos
#print axioms MPCClean.integral_rampUp_zero
#print axioms MPCClean.integral_rampDown_zero
#print axioms MPCClean.integral_trapMid_zero
#print axioms MPCClean.integral_trapW_split
#print axioms MPCClean.integral_trapW_cos_ne
#print axioms MPCClean.integral_trapW_cos_zero
#print axioms MPCClean.abs_sin_nat_mul_le
#print axioms MPCClean.cos_four_combo
#print axioms MPCClean.integral_trapW_cos_le
#print axioms MPCClean.integral_trapW_montgomeryF
#print axioms MPCClean.integral_fejer1_montgomeryF
#print axioms MPCClean.integral_le_fejer1
#print axioms MPCClean.integral_le_fejer1_real
#print axioms MPCClean.fejer1_le_of_montgomery
#print axioms MPCClean.integral_window_le_of_montgomery
#print axioms MPCClean.integral_window_le_of_montgomery_real
#print axioms MPCClean.AvgUpperBound.mono
#print axioms MPCClean.avgUpper_four_thirds_uniform
#print axioms MPCClean.avgUpperBound_four_thirds
#print axioms MPCClean.avgUpperBound_four_thirds_of_cmr
