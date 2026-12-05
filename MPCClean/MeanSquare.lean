import MPCClean.FejerSide

/-!
# Montgomery's positivity `F(α, T) ≥ 0` (run 11)

Montgomery's weight `w(u) = 4/(4 + u²)` (`mWeight`) is a Laplace transform:
`w(u) = 4 ∫₀^∞ e^{-2s} cos(us) ds`. With `cos(Ad)cos(sd) = ½(cos((A+s)d) + cos((A-s)d))` and
`∑_{γ,γ'} cos(t(γ - γ')) = (∑ cos tγ)² + (∑ sin tγ)² ≥ 0`, every pair sum
`∑_{γ,γ'} cos(A(γ - γ')) w(γ - γ')` is nonnegative, so `F(α, T) ≥ 0` for every finite multiset
of ordinates, every real `α` and every `T > 1` (`montgomeryF_nonneg`). This is classical
(Montgomery 1973); the file only formalizes it.

To avoid improper integrals the proof works on `[0, R]`: with the antiderivative
`G_d(s) = e^{-2s}(d sin(ds) - 2 cos(ds))/(4 + d²)` one has
`w(d) = 2 ∫₀^R e^{-2s} cos(ds) ds - 2 G_d(R)` exactly, and `|G_d(R)| ≤ e^{-2R}`, so the pair sum is
at least `-2 N e^{-2R}` for every `R ≥ 0` (`N` the number of pairs); letting `R → ∞` gives `≥ 0`.

Run 11's plan also asked for the Cauchy-kernel identity
`∑ x^{i(γ-γ')} w(γ-γ') = (2/π) ∫_ℝ |∑ x^{iγ}/(1 + (t-γ)²)|² dt` (Goldston's notes, eq. 4.2); that
identity is not formalized here.
-/

namespace MPCClean

open Real Filter Topology

/-- `∑_{γ,γ'} cos(t(γ - γ')) = (∑ cos tγ)² + (∑ sin tγ)²`. -/
theorem cos_pair_sum_eq (Γ : Multiset ℝ) (t : ℝ) :
    ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2)))).sum
      = (Γ.map (fun a => Real.cos (t * a))).sum ^ 2
        + (Γ.map (fun a => Real.sin (t * a))).sum ^ 2 := by
  have h : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2)))).sum
      = (Γ.map (fun a => (Γ.map (fun b => Real.cos (t * (a - b)))).sum)).sum :=
    multiset_sum_product_sub Γ Γ (fun u => Real.cos (t * u))
  have e : ∀ a b : ℝ, Real.cos (t * (a - b))
      = Real.cos (t * a) * Real.cos (t * b) + Real.sin (t * a) * Real.sin (t * b) := by
    intro a b
    rw [mul_sub, Real.cos_sub]
  rw [h]
  simp only [e, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  ring

/-- `G_d(s) = e^{-2s} (d sin(ds) - 2 cos(ds)) / (4 + d²)`, an antiderivative of
`e^{-2s} cos(ds)`. -/
noncomputable def lapG (d s : ℝ) : ℝ :=
  Real.exp (-(2 * s)) * (d * Real.sin (d * s) - 2 * Real.cos (d * s)) / (4 + d ^ 2)

theorem hasDerivAt_lapG (d s : ℝ) :
    HasDerivAt (fun s => lapG d s) (Real.exp (-(2 * s)) * Real.cos (d * s)) s := by
  have h4 : (4 + d ^ 2) ≠ 0 := by positivity
  have he : HasDerivAt (fun s : ℝ => Real.exp (-(2 * s)))
      (Real.exp (-(2 * s)) * (-(2 * 1))) s :=
    ((hasDerivAt_id' s).const_mul 2).neg.exp
  have hs : HasDerivAt (fun s : ℝ => Real.sin (d * s)) (Real.cos (d * s) * (d * 1)) s :=
    ((hasDerivAt_id' s).const_mul d).sin
  have hc : HasDerivAt (fun s : ℝ => Real.cos (d * s)) (-Real.sin (d * s) * (d * 1)) s :=
    ((hasDerivAt_id' s).const_mul d).cos
  have h2 : HasDerivAt (fun s : ℝ => d * Real.sin (d * s) - 2 * Real.cos (d * s))
      (d * (Real.cos (d * s) * (d * 1)) - 2 * (-Real.sin (d * s) * (d * 1))) s :=
    (hs.const_mul d).sub (hc.const_mul 2)
  have key : HasDerivAt (fun s => lapG d s)
      ((Real.exp (-(2 * s)) * (-(2 * 1)) * (d * Real.sin (d * s) - 2 * Real.cos (d * s))
        + Real.exp (-(2 * s)) * (d * (Real.cos (d * s) * (d * 1))
          - 2 * (-Real.sin (d * s) * (d * 1)))) / (4 + d ^ 2)) s :=
    (he.mul h2).div_const (4 + d ^ 2)
  convert key using 1
  field_simp
  ring

theorem lapG_zero (d : ℝ) : lapG d 0 = -2 / (4 + d ^ 2) := by
  unfold lapG
  simp only [mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul]
  ring

theorem abs_lapG_le (d R : ℝ) : |lapG d R| ≤ Real.exp (-(2 * R)) := by
  have h4 : 0 < 4 + d ^ 2 := by positivity
  have h4' : 4 + d ^ 2 ≠ 0 := h4.ne'
  have h1 : |d * Real.sin (d * R)| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg d) (Real.abs_sin_le_one _)
  have h2 : |2 * Real.cos (d * R)| ≤ 2 := by
    rw [abs_mul, abs_two]
    nlinarith [Real.abs_cos_le_one (d * R)]
  have h3 : |d| ≤ d ^ 2 + 2 := by
    nlinarith [sq_abs d, abs_nonneg d, sq_nonneg (|d| - 1), sq_nonneg d]
  have hb : |d * Real.sin (d * R) - 2 * Real.cos (d * R)| ≤ 4 + d ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  unfold lapG
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos h4]
  calc Real.exp (-(2 * R)) * |d * Real.sin (d * R) - 2 * Real.cos (d * R)| / (4 + d ^ 2)
      ≤ Real.exp (-(2 * R)) * (4 + d ^ 2) / (4 + d ^ 2) := by gcongr
    _ = Real.exp (-(2 * R)) := by field_simp

theorem integral_lap (d R : ℝ) :
    ∫ s in (0 : ℝ)..R, Real.exp (-(2 * s)) * Real.cos (d * s) = lapG d R - lapG d 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s _
    exact hasDerivAt_lapG d s
  · apply Continuous.intervalIntegrable
    fun_prop

/-- `w(d) = 2 ∫₀^R e^{-2s} cos(ds) ds - 2 G_d(R)`, exactly, for every `R`. -/
theorem mWeight_eq_lap (d R : ℝ) :
    mWeight d = 2 * (∫ s in (0 : ℝ)..R, Real.exp (-(2 * s)) * Real.cos (d * s))
      - 2 * lapG d R := by
  rw [integral_lap, lapG_zero]
  unfold mWeight
  ring

/-- The pair sums behind `F` are nonnegative: `∑_{γ,γ'} cos(A(γ - γ')) w(γ - γ') ≥ 0`. -/
theorem pair_sum_cos_mWeight_nonneg (Γ : Multiset ℝ) (A : ℝ) :
    0 ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
      Real.cos (A * (p.1 - p.2)) * mWeight (p.1 - p.2))).sum := by
  have key : ∀ R : ℝ, 0 ≤ R →
      -(2 * (((Γ ×ˢ Γ).card : ℕ) : ℝ) * Real.exp (-(2 * R)))
        ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
            Real.cos (A * (p.1 - p.2)) * mWeight (p.1 - p.2))).sum := by
    intro R hR
    have e1 : ∀ p : ℝ × ℝ, Real.cos (A * (p.1 - p.2)) * mWeight (p.1 - p.2)
        = 2 * (Real.cos (A * (p.1 - p.2)) *
            ∫ s in (0 : ℝ)..R, Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s))
          - 2 * (Real.cos (A * (p.1 - p.2)) * lapG (p.1 - p.2) R) := by
      intro p
      rw [mWeight_eq_lap (p.1 - p.2) R]
      ring
    simp only [e1, Multiset.sum_map_sub, Multiset.sum_map_mul_left]
    -- the integral part is nonnegative
    have hI : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (A * (p.1 - p.2)) *
          ∫ s in (0 : ℝ)..R, Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s))).sum
        = ∫ s in (0 : ℝ)..R, ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (A * (p.1 - p.2)) *
            (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s)))).sum := by
      rw [integral_multiset_sum_map (Γ ×ˢ Γ)
        (fun p s => Real.cos (A * (p.1 - p.2)) *
          (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s)))
        (fun p => by
          show Continuous (fun s : ℝ => Real.cos (A * (p.1 - p.2)) *
            (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s)))
          fun_prop) 0 R]
      congr 1
      refine Multiset.map_congr rfl (fun p _ => ?_)
      rw [intervalIntegral.integral_const_mul]
    have hnn : ∀ s : ℝ, 0 ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => Real.cos (A * (p.1 - p.2)) *
        (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s)))).sum := by
      intro s
      have e2 : ∀ p : ℝ × ℝ, Real.cos (A * (p.1 - p.2)) *
            (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s))
          = Real.exp (-(2 * s)) / 2 * Real.cos ((A + s) * (p.1 - p.2))
            + Real.exp (-(2 * s)) / 2 * Real.cos ((A - s) * (p.1 - p.2)) := by
        intro p
        have ea : (A + s) * (p.1 - p.2) = A * (p.1 - p.2) + (p.1 - p.2) * s := by ring
        have eb : (A - s) * (p.1 - p.2) = A * (p.1 - p.2) - (p.1 - p.2) * s := by ring
        rw [ea, eb, Real.cos_add, Real.cos_sub]
        ring
      simp only [e2, Multiset.sum_map_add, Multiset.sum_map_mul_left]
      rw [cos_pair_sum_eq Γ (A + s), cos_pair_sum_eq Γ (A - s)]
      positivity
    have hint : 0 ≤ ∫ s in (0 : ℝ)..R, ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (A * (p.1 - p.2)) *
          (Real.exp (-(2 * s)) * Real.cos ((p.1 - p.2) * s)))).sum :=
      intervalIntegral.integral_nonneg hR (fun s _ => hnn s)
    -- the boundary part is at most `N e^{-2R}`
    have hG : ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          Real.cos (A * (p.1 - p.2)) * lapG (p.1 - p.2) R)).sum
        ≤ (((Γ ×ˢ Γ).card : ℕ) : ℝ) * Real.exp (-(2 * R)) := by
      calc ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
            Real.cos (A * (p.1 - p.2)) * lapG (p.1 - p.2) R)).sum
          ≤ ((Γ ×ˢ Γ).map (fun _ : ℝ × ℝ => Real.exp (-(2 * R)))).sum := by
            apply Multiset.sum_map_le_sum_map
            intro p _
            have hg := abs_lapG_le (p.1 - p.2) R
            have hc := Real.abs_cos_le_one (A * (p.1 - p.2))
            calc Real.cos (A * (p.1 - p.2)) * lapG (p.1 - p.2) R
                ≤ |Real.cos (A * (p.1 - p.2)) * lapG (p.1 - p.2) R| := le_abs_self _
              _ = |Real.cos (A * (p.1 - p.2))| * |lapG (p.1 - p.2) R| := abs_mul _ _
              _ ≤ 1 * Real.exp (-(2 * R)) := mul_le_mul hc hg (abs_nonneg _) zero_le_one
              _ = Real.exp (-(2 * R)) := one_mul _
        _ = (((Γ ×ˢ Γ).card : ℕ) : ℝ) * Real.exp (-(2 * R)) := by simp
    rw [hI]
    linarith
  have h0 : Tendsto (fun R : ℝ => Real.exp (-(2 * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have ht : Tendsto (fun R : ℝ => -(2 * (((Γ ×ˢ Γ).card : ℕ) : ℝ) * Real.exp (-(2 * R))))
      atTop (𝓝 0) := by
    have := (h0.const_mul (2 * (((Γ ×ˢ Γ).card : ℕ) : ℝ))).neg
    simpa using this
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨0, fun R hR => key R hR⟩)

/-- **Montgomery's positivity.** `F(α, T) ≥ 0` for every finite multiset `Γ`, every real `α`
and every `T > 1`. -/
theorem montgomeryF_nonneg (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) (α : ℝ) :
    0 ≤ montgomeryF Γ T α := by
  unfold montgomeryF
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 : 0 < Real.log T := Real.log_pos hT
    have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
    positivity
  have e : (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
      = (Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
        Real.cos (α * Real.log T * (p.1 - p.2)) * mWeight (p.1 - p.2)) := by
    refine Multiset.map_congr rfl (fun p _ => ?_)
    rw [show α * (p.1 - p.2) * Real.log T = α * Real.log T * (p.1 - p.2) by ring]
  rw [e]
  exact mul_nonneg hC (pair_sum_cos_mWeight_nonneg Γ (α * Real.log T))

end MPCClean

#print axioms MPCClean.cos_pair_sum_eq
#print axioms MPCClean.hasDerivAt_lapG
#print axioms MPCClean.abs_lapG_le
#print axioms MPCClean.integral_lap
#print axioms MPCClean.mWeight_eq_lap
#print axioms MPCClean.pair_sum_cos_mWeight_nonneg
#print axioms MPCClean.montgomeryF_nonneg
