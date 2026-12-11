import Mathlib
import MPCClean.FejerTauber

/-!
# Angle 13 step 15 (run 25): the crude bound for the Fejér integral

Proves `FejerCrudeBoundStatement` (`FejerTauber.lean`), the bound run 24's step L5–L6 uses for
the part of `κ` below the window (`fejerCrudeBound_holds`): if `0 ≤ f(t) ≤ C₀ log²(t + 2)` then,
with `L = log(1/κ + 2)`,
`I_f(κ) ≤ C₀ (κ L² + κ (L² + 2L + 2))` for every `κ > 0`.

Split `(0, ∞)` at `A = 1/κ`:

* on `(0, A]`, `(sin κt/t)² ≤ κ²` and `f(t) ≤ C₀ L²`, which gives `C₀ κ L²`;
* on `(A, ∞)`, `(sin κt/t)² ≤ t⁻²` and `log(t + 2) ≤ L - log A + log t` (`log_add_two_le_crude`,
  from `A(t + 2) ≤ (A + 2)t`), and
  `∫_{t>A} (c + log t)²/t² dt = ((c + log A)² + 2(c + log A) + 2)/A` (`crude_integral_log_sq`,
  primitive `-((c + log t)² + 2(c + log t) + 2)/t`), which gives `C₀ κ (L² + 2L + 2)`.

Chan's proof of his Lemma 3.5 (arXiv math/0206292) uses the same bound in the form
`I(κ) ≪ κ log²(2 + 1/κ)`. Known mathematics; nothing here bears on `AvgPairHyp η`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-- Primitive of `(c + log t)²/t²` on `(0, ∞)`: `-((c + log t)² + 2(c + log t) + 2)/t`. -/
noncomputable def crudePrim (c t : ℝ) : ℝ :=
  -((c + Real.log t) * (c + Real.log t) + 2 * (c + Real.log t) + 2) / t

theorem hasDerivAt_crudePrim (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (crudePrim c) ((c + Real.log t) ^ 2 / t ^ 2) t := by
  have hl : HasDerivAt (fun x => c + Real.log x) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').const_add c
  have hP := (((hl.mul hl).add (hl.const_mul 2)).add_const 2).neg
  have h := hP.div (hasDerivAt_id' t) ht.ne'
  refine h.congr_deriv ?_
  have ht0 : t ≠ 0 := ht.ne'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
  first | (field_simp; done) | (field_simp; ring)

theorem tendsto_crudePrim (c : ℝ) : Tendsto (crudePrim c) atTop (𝓝 0) := by
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h := ((h2.add (h1.const_mul (2 * c + 2))).add (h0.const_mul (c ^ 2 + 2 * c + 2))).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  refine h.congr (fun x => ?_)
  simp only [crudePrim, one_mul, pow_zero, pow_one]
  ring

theorem crude_integrableOn_log_sq {A : ℝ} (hA : 0 < A) (c : ℝ) :
    IntegrableOn (fun t => (c + Real.log t) ^ 2 / t ^ 2) (Ioi A) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_crudePrim c hA).continuousAt.continuousWithinAt
    (fun t ht => hasDerivAt_crudePrim c (hA.trans ht))
    (fun t _ => by positivity) (tendsto_crudePrim c)

/-- `∫_{t>A} (c + log t)²/t² dt = ((c + log A)² + 2(c + log A) + 2)/A` for `A > 0`. -/
theorem crude_integral_log_sq {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∫ t in Ioi A, (c + Real.log t) ^ 2 / t ^ 2
      = ((c + Real.log A) * (c + Real.log A) + 2 * (c + Real.log A) + 2) / A := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_crudePrim c hA).continuousAt.continuousWithinAt
    (fun t ht => hasDerivAt_crudePrim c (hA.trans ht))
    (fun t _ => by positivity) (tendsto_crudePrim c)]
  unfold crudePrim
  ring

/-- For `0 < A ≤ t`: `log(t + 2) ≤ (log(A + 2) - log A) + log t`. -/
theorem log_add_two_le_crude {A t : ℝ} (hA : 0 < A) (ht : A ≤ t) :
    Real.log (t + 2) ≤ (Real.log (A + 2) - Real.log A) + Real.log t := by
  have ht0 : 0 < t := lt_of_lt_of_le hA ht
  have h1 : A * (t + 2) ≤ (A + 2) * t := by nlinarith
  have h2 := Real.log_le_log (mul_pos hA (by linarith)) h1
  rw [Real.log_mul hA.ne' (show (0 : ℝ) < t + 2 by linarith).ne',
    Real.log_mul (show (0 : ℝ) < A + 2 by linarith).ne' ht0.ne'] at h2
  linarith

/-- **The crude bound** (`FejerCrudeBoundStatement`). -/
theorem fejerCrudeBound_holds : FejerCrudeBoundStatement := by
  intro C₀ f hf κ hκ
  have hC := logSqBounded_C_nonneg hf
  have hI := fejer_integrableOn hf κ
  obtain ⟨_, hfb⟩ := hf
  have hA : 0 < 1 / κ := one_div_pos.mpr hκ
  have hsplit : fejerInt f κ = (∫ t in Ioc 0 (1 / κ), fejerKer κ t * f t)
      + ∫ t in Ioi (1 / κ), fejerKer κ t * f t := by
    unfold fejerInt
    rw [← Ioc_union_Ioi_eq_Ioi hA.le]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hA.le))
  -- the part `(0, 1/κ]`
  have hP1 : ∫ t in Ioc 0 (1 / κ), fejerKer κ t * f t
      ≤ C₀ * (κ * Real.log (1 / κ + 2) ^ 2) := by
    have hcint : IntegrableOn (fun _ : ℝ => κ ^ 2 * (C₀ * Real.log (1 / κ + 2) ^ 2))
        (Ioc 0 (1 / κ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp intervalIntegrable_const
    have hc : ∫ _ in Ioc 0 (1 / κ), κ ^ 2 * (C₀ * Real.log (1 / κ + 2) ^ 2)
        = C₀ * (κ * Real.log (1 / κ + 2) ^ 2) := by
      rw [← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_const, smul_eq_mul]
      have hκ0 : κ ≠ 0 := hκ.ne'
      first | (field_simp; done) | (field_simp; ring)
    rw [← hc]
    refine setIntegral_mono_on (hI.mono_set Ioc_subset_Ioi_self) hcint measurableSet_Ioc
      (fun t ht => ?_)
    obtain ⟨h0, h1⟩ := hfb t ht.1.le
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [ht.1])
    have hl : Real.log (t + 2) ≤ Real.log (1 / κ + 2) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hl2 : Real.log (t + 2) ^ 2 ≤ Real.log (1 / κ + 2) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have hf2 : f t ≤ C₀ * Real.log (1 / κ + 2) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left hl2 hC)
    exact mul_le_mul (fejerKer_le_sq κ t) hf2 h0 (sq_nonneg κ)
  -- the part `(1/κ, ∞)`
  have hP2 : ∫ t in Ioi (1 / κ), fejerKer κ t * f t
      ≤ C₀ * (κ * (Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2)) := by
    have hmaj : IntegrableOn (fun t => C₀ *
        ((Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2 / t ^ 2)) (Ioi (1 / κ)) :=
      Integrable.const_mul (crude_integrableOn_log_sq hA _) C₀
    have hval : ∫ t in Ioi (1 / κ), C₀ *
        ((Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2 / t ^ 2)
        = C₀ * (κ * (Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2)) := by
      rw [integral_const_mul, crude_integral_log_sq hA]
      have hcA : Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log (1 / κ)
          = Real.log (1 / κ + 2) := by ring
      rw [hcA]
      have hκ0 : κ ≠ 0 := hκ.ne'
      first | (field_simp; done) | (field_simp; ring)
    rw [← hval]
    refine setIntegral_mono_on (hI.mono_set (Ioi_subset_Ioi hA.le)) hmaj measurableSet_Ioi
      (fun t ht => ?_)
    have ht' : 1 / κ < t := ht
    have ht0 : 0 < t := hA.trans ht'
    obtain ⟨h0, h1⟩ := hfb t ht0.le
    have hlog := log_add_two_le_crude hA ht'.le
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    have hsq : Real.log (t + 2) ^ 2
        ≤ (Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2 :=
      pow_le_pow_left₀ hl0 hlog 2
    have hf2 : f t ≤ C₀ * (Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left hsq hC)
    have hk := fejerKer_le_inv_sq κ t
    calc fejerKer κ t * f t
        ≤ 1 / t ^ 2 * (C₀ * (Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2) :=
          mul_le_mul hk hf2 h0 (by positivity)
      _ = C₀ * ((Real.log (1 / κ + 2) - Real.log (1 / κ) + Real.log t) ^ 2 / t ^ 2) := by ring
  rw [hsplit]
  linarith [hP1, hP2]

end MPCClean

#print axioms MPCClean.hasDerivAt_crudePrim
#print axioms MPCClean.tendsto_crudePrim
#print axioms MPCClean.crude_integrableOn_log_sq
#print axioms MPCClean.crude_integral_log_sq
#print axioms MPCClean.log_add_two_le_crude
#print axioms MPCClean.fejerCrudeBound_holds
