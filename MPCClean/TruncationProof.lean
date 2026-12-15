import MPCClean.TruncationBounds

/-!
# Run 31, angle 13 step 20: `TruncationStatement` (G1) from the local zero count

`TruncationStatement` (`MontgomeryInputs.lean`; Goldston's notes, arXiv math/0412313, eq. 4.4,
with the passage to all zeros that eq. 4.5 uses) says: for zero data `Γ`, `T ≥ 2`, `x ≥ 1` and the
full zero sum `Z(t) = lim_{T'→∞} ∑_{0<γ≤T'} (x^{iγ}/(1 + (t - γ)²) + x^{-iγ}/(1 + (t + γ)²))`,
`|F(x, T) - (2/π) ∫₀ᵀ |Z(t)|² dt| ≤ C log³ T`, where `F(x, T) = pairSumW (Γ T) (log x)`.
It was an assumed input of the backbone since run 12. Here it is proved from
`LocalZeroCountStatement` alone (`truncation_of_localCount`). The `RiemannHypothesis →` hypothesis
of `TruncationStatement` is not used, but only because the zero data list critical-line zeros, so
`|x^{iγ}| = 1` by definition; this is not an unconditional truncation over all zeros (off the line
the weights would be `x^{ρ - 1/2}`).

Write `S(t) = ∑_{γ∈Γ T} x^{iγ}/(1 + (t - γ)²)` and `L = log(T + 2)`. By eq. 4.2
(`pairSumW_eq_integral_normSq`), `F(x, T) = (2/π) ∫_ℝ |S|²`. Split `ℝ = (0, T] ∪ (0, T]ᶜ`.

* **Tails** (`tail_integral_le_log`): for `t ≤ 0`, `|S(t)| ≤ A(t) ≤ A(0)` and
  `A(t) ≤ ∑_γ 2/((1 + γ)² + t²)`, with `A(t) = ∑_γ 1/(1 + (t - γ)²)`; so `|S(t)|² ≤ A(0) ∑_γ
  2/((1 + γ)² + t²)`, whose integral over `ℝ` is `A(0) ∑_γ 2π/(1 + γ)`. The same holds for `t > T`
  about `T`. With `A ≪ C L` and the weighted block sum `∑_γ 1/(1 + |γ - t|) ≪ C L²`, the tails
  cost `≤ 2048 π C² L³`.
* **Cross terms** (`cross_term_le`): for `0 ≤ t ≤ T`, `Z - S` is the reflected sum over `Γ T` plus
  the zeros above `T`; the decay bound gives `‖Z(t) - S(t)‖ ≤ 640 C L ((1 + t)⁻¹ + (1 + T - t)⁻¹)`
  (`norm_zeroSum_sub_le`, uniform in the truncation height, then the limit). With `‖S‖ ≤ 32 C L`,
  `||S|² - |Z|²| ≤ 860160 C² L² ((1 + t)⁻¹ + (1 + T - t)⁻¹)`, whose integral over `[0, T]` is
  `≤ 1720320 C² L³`.
* With `L ≤ 2 log T` for `T ≥ 2`, the constant is `14·10⁶ C²`, `C` the local-count constant.

The backbone then needs two named inputs besides RH and `AvgPairHyp η`:
`LocalZeroCountStatement` and `PrimesToFejerStatement` (G2) (`fNearOne_of_avgPair_lzc_g2`).
Known mathematics, only formalized here; nothing here bears on `AvgPairHyp η`.
-/

open Finset Filter Topology MeasureTheory
open scoped Real

namespace MPCClean

/-! ## The tails -/

/-- The integrable majorant of `|S|²` off `(0, T]`. -/
noncomputable def tailMaj (s : Multiset ℝ) (T t : ℝ) : ℝ :=
  (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum *
      (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum
    + (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
      (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum

theorem tailMaj_nonneg (s : Multiset ℝ) (T t : ℝ) : 0 ≤ tailMaj s T t := by
  unfold tailMaj
  refine add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    exact msum_nonneg (fun γ _ => by positivity)

/-- **Pointwise tail bound.** If `0 < γ ≤ T` on `s` and `t ∉ (0, T]`, then
`|S(s, x, t)|² ≤ tailMaj s T t`. -/
theorem normSq_oneSidedSum_le_tailMaj (s : Multiset ℝ) {T : ℝ} (hs : ∀ γ ∈ s, 0 < γ ∧ γ ≤ T)
    (x t : ℝ) (ht : t ∉ Set.Ioc 0 T) :
    Complex.normSq (oneSidedSum s x t) ≤ tailMaj s T t := by
  have hA : 0 ≤ (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum :=
    msum_nonneg (fun γ _ => by positivity)
  have hsq : Complex.normSq (oneSidedSum s x t)
      ≤ (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_oneSidedSum_le s x t) 2
  have hP1 : 0 ≤ (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum *
      (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum :=
    mul_nonneg (msum_nonneg (fun γ _ => by positivity)) (msum_nonneg (fun γ _ => by positivity))
  have hP2 : 0 ≤ (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
      (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum :=
    mul_nonneg (msum_nonneg (fun γ _ => by positivity)) (msum_nonneg (fun γ _ => by positivity))
  unfold tailMaj
  rcases le_or_gt t 0 with h0 | h0
  · have h1 : (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
        ≤ (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ (fun γ hγ => ?_)
      have hγ0 := (hs γ hγ).1
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -t) (by linarith : (0 : ℝ) ≤ 2 * γ - t)])
    have h2 : (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
        ≤ (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ (fun γ hγ => ?_)
      have hγ0 := (hs γ hγ).1
      have e1 : (t - γ) ^ 2 = (γ + -t) ^ 2 := by ring
      have e2 : (t - 0) ^ 2 = (-t) ^ 2 := by ring
      rw [e1, e2]
      exact inv_one_add_sq_add_le hγ0.le (by linarith)
    calc Complex.normSq (oneSidedSum s x t)
        ≤ (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum ^ 2 := hsq
      _ = (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum *
          (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum := sq _
      _ ≤ (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum *
          (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum :=
        mul_le_mul h1 h2 hA (le_trans hA h1)
      _ ≤ _ := le_add_of_nonneg_right hP2
  · have hT' : T < t := by
      by_contra hle
      push_neg at hle
      exact ht (Set.mem_Ioc.mpr ⟨h0, hle⟩)
    have h1 : (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
        ≤ (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ (fun γ hγ => ?_)
      have hγT := (hs γ hγ).2
      have hm := mul_nonneg (by linarith : (0 : ℝ) ≤ t - T) (by linarith : (0 : ℝ) ≤ t + T - 2 * γ)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hm])
    have h2 : (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
        ≤ (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum := by
      refine Multiset.sum_map_le_sum_map _ _ (fun γ hγ => ?_)
      have hγT := (hs γ hγ).2
      rw [show (t - γ) ^ 2 = ((T - γ) + (t - T)) ^ 2 by ring]
      exact inv_one_add_sq_add_le (by linarith) (by linarith)
    calc Complex.normSq (oneSidedSum s x t)
        ≤ (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum ^ 2 := hsq
      _ = (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum *
          (s.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum := sq _
      _ ≤ (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
          (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum :=
        mul_le_mul h1 h2 hA (le_trans hA h1)
      _ ≤ _ := le_add_of_nonneg_left hP1

/-- **The majorant is integrable, with an explicit integral.** -/
theorem integral_tailMaj (s : Multiset ℝ) {T : ℝ} (hs : ∀ γ ∈ s, 0 < γ ∧ γ ≤ T) :
    Integrable (tailMaj s T) ∧ ∫ t, tailMaj s T t
      = (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum * (s.map (fun γ => 2 * (π / (1 + γ)))).sum
        + (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
          (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum := by
  have hi1 : ∀ γ ∈ s, Integrable (fun t : ℝ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2))) :=
    fun γ hγ => (integrable_scaledCauchy (by linarith [(hs γ hγ).1] : (1 : ℝ) ≤ 1 + γ) 0).const_mul 2
  have hi2 : ∀ γ ∈ s, Integrable (fun t : ℝ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2))) :=
    fun γ hγ => (integrable_scaledCauchy
      (by linarith [(hs γ hγ).2] : (1 : ℝ) ≤ 1 + (T - γ)) T).const_mul 2
  have hB1 : Integrable (fun t : ℝ => (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum) :=
    integrable_msum_map_mem s (fun γ t => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2))) hi1
  have hB2 : Integrable
      (fun t : ℝ => (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum) :=
    integrable_msum_map_mem s (fun γ t => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2))) hi2
  have hval1 : ∫ t : ℝ, (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum
      = (s.map (fun γ => 2 * (π / (1 + γ)))).sum := by
    refine Eq.trans (integral_msum_map_mem s
      (fun γ t => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2))) hi1) ?_
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun γ hγ => ?_))
    show ∫ t : ℝ, 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)) = 2 * (π / (1 + γ))
    rw [integral_const_mul,
      integral_scaledCauchy (by linarith [(hs γ hγ).1] : (1 : ℝ) ≤ 1 + γ) 0]
  have hval2 : ∫ t : ℝ, (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum
      = (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum := by
    refine Eq.trans (integral_msum_map_mem s
      (fun γ t => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2))) hi2) ?_
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun γ hγ => ?_))
    show ∫ t : ℝ, 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)) = 2 * (π / (1 + (T - γ)))
    rw [integral_const_mul,
      integral_scaledCauchy (by linarith [(hs γ hγ).2] : (1 : ℝ) ≤ 1 + (T - γ)) T]
  have hI1 := hB1.const_mul ((s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum)
  have hI2 := hB2.const_mul ((s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum)
  refine ⟨hI1.add hI2, ?_⟩
  calc ∫ t, tailMaj s T t
      = ∫ t, ((s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum *
            (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum
          + (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
            (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum) := rfl
    _ = (∫ t, (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum *
            (s.map (fun γ => 2 * (1 / ((1 + γ) ^ 2 + (t - 0) ^ 2)))).sum)
          + ∫ t, (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
            (s.map (fun γ => 2 * (1 / ((1 + (T - γ)) ^ 2 + (t - T) ^ 2)))).sum :=
        integral_add hI1 hI2
    _ = _ := by rw [integral_const_mul, integral_const_mul, hval1, hval2]

/-- **The tail integral, exact form.** -/
theorem tail_integral_le (s : Multiset ℝ) {T : ℝ} (hs : ∀ γ ∈ s, 0 < γ ∧ γ ≤ T) (x : ℝ) :
    ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum s x t)
      ≤ (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum * (s.map (fun γ => 2 * (π / (1 + γ)))).sum
        + (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
          (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum := by
  obtain ⟨hMi, hMv⟩ := integral_tailMaj s hs
  have hf := integrable_normSq_oneSidedSum s x
  calc ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum s x t)
      ≤ ∫ t in (Set.Ioc 0 T)ᶜ, tailMaj s T t :=
        setIntegral_mono_on hf.integrableOn hMi.integrableOn measurableSet_Ioc.compl
          (fun t ht => normSq_oneSidedSum_le_tailMaj s hs x t ht)
    _ ≤ ∫ t, tailMaj s T t :=
        setIntegral_le_integral hMi (ae_of_all _ (fun t => tailMaj_nonneg s T t))
    _ = _ := hMv

/-- `∑_{γ∈s} 2π/(1 + |γ - t|) ≤ 32 π C log²(T + 2)` when `|γ - t| < ⌈T⌉₊ + 1` and
`|t| ≤ T`. -/
theorem sum_two_pi_le {s : Multiset ℝ} {C T t : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hJ : ∀ γ ∈ s, |γ - t| < ((⌈T⌉₊ + 1 : ℕ) : ℝ)) :
    2 * π * (s.map (fun γ => 1 / (1 + |γ - t|))).sum ≤ 32 * π * C * Real.log (T + 2) ^ 2 := by
  have hW := sum_inv_one_add_abs_le s hC0 hC t (⌈T⌉₊ + 1) hJ
  have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT
  have hJR : ((⌈T⌉₊ + 1 : ℕ) : ℝ) = (⌈T⌉₊ : ℝ) + 1 := by norm_num
  have hc0 : (0 : ℝ) ≤ (⌈T⌉₊ : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (|t| + ((⌈T⌉₊ + 1 : ℕ) : ℝ) + 2) ≤ 2 * Real.log (T + 2) :=
    log_le_two_log (by rw [hJR]; positivity) (by rw [hJR]; nlinarith [abs_nonneg t])
  have hl2 : Real.log (((⌈T⌉₊ + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.log (T + 2) :=
    log_le_two_log (by rw [hJR]; positivity) (by rw [hJR]; nlinarith)
  have hl20 : 0 ≤ Real.log (((⌈T⌉₊ + 1 : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by rw [hJR]; linarith)
  have hW' : (s.map (fun γ => 1 / (1 + |γ - t|))).sum
      ≤ 4 * C * (2 * Real.log (T + 2)) * (2 * Real.log (T + 2)) :=
    hW.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl1 (by linarith)) hl2 hl20
      (mul_nonneg (by linarith) (by linarith)))
  calc 2 * π * (s.map (fun γ => 1 / (1 + |γ - t|))).sum
      ≤ 2 * π * (4 * C * (2 * Real.log (T + 2)) * (2 * Real.log (T + 2))) :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
    _ = 32 * π * C * Real.log (T + 2) ^ 2 := by ring

/-- **The tails cost `O(log³ T)`**: for zero-like data `0 < γ ≤ T` with block counts
`≤ C log(|u| + 2)`, `∫_{t∉(0,T]} |S(t)|² dt ≤ 2048 π C² log³(T + 2)`. -/
theorem tail_integral_le_log (s : Multiset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ γ ∈ s, 0 < γ ∧ γ ≤ T) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (x : ℝ) :
    ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum s x t)
      ≤ 2048 * π * C ^ 2 * Real.log (T + 2) ^ 3 := by
  refine (tail_integral_le s hs x).trans ?_
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hA0 : (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum ≤ 32 * C * Real.log (T + 2) := by
    refine (cauchySum_le_of_blockCount s hC0 hC 0).trans ?_
    rw [abs_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
  have hAT : (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum ≤ 32 * C * Real.log (T + 2) := by
    refine (cauchySum_le_of_blockCount s hC0 hC T).trans ?_
    rw [abs_of_nonneg hT]
  have hS1 : (s.map (fun γ => 2 * (π / (1 + γ)))).sum ≤ 32 * π * C * Real.log (T + 2) ^ 2 := by
    have e : (s.map (fun γ => 2 * (π / (1 + γ)))).sum
        = 2 * π * (s.map (fun γ => 1 / (1 + |γ - 0|))).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun γ hγ => ?_))
      rw [sub_zero, abs_of_pos (hs γ hγ).1]
      ring
    rw [e]
    refine sum_two_pi_le hC0 hC hT (by rw [abs_zero]; exact hT) (fun γ hγ => ?_)
    rw [sub_zero, abs_of_pos (hs γ hγ).1]
    push_cast
    linarith [Nat.le_ceil T, (hs γ hγ).2]
  have hS2 : (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum
      ≤ 32 * π * C * Real.log (T + 2) ^ 2 := by
    have e : (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum
        = 2 * π * (s.map (fun γ => 1 / (1 + |γ - T|))).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun γ hγ => ?_))
      rw [abs_of_nonpos (by linarith [(hs γ hγ).2] : γ - T ≤ 0), neg_sub]
      ring
    rw [e]
    refine sum_two_pi_le hC0 hC hT (by rw [abs_of_nonneg hT]) (fun γ hγ => ?_)
    rw [abs_of_nonpos (by linarith [(hs γ hγ).2] : γ - T ≤ 0), neg_sub]
    push_cast
    linarith [Nat.le_ceil T, (hs γ hγ).1]
  have hS10 : 0 ≤ (s.map (fun γ => 2 * (π / (1 + γ)))).sum :=
    msum_nonneg (fun γ hγ => by
      have h1 : 0 < 1 + γ := by linarith [(hs γ hγ).1]
      exact mul_nonneg (by norm_num) (div_nonneg Real.pi_pos.le h1.le))
  have hS20 : 0 ≤ (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum :=
    msum_nonneg (fun γ hγ => by
      have h1 : 0 < 1 + (T - γ) := by linarith [(hs γ hγ).2]
      exact mul_nonneg (by norm_num) (div_nonneg Real.pi_pos.le h1.le))
  have hK : 0 ≤ 32 * C * Real.log (T + 2) := mul_nonneg (by linarith) hL0
  calc (s.map (fun γ => 1 / (1 + (0 - γ) ^ 2))).sum * (s.map (fun γ => 2 * (π / (1 + γ)))).sum
        + (s.map (fun γ => 1 / (1 + (T - γ) ^ 2))).sum *
          (s.map (fun γ => 2 * (π / (1 + (T - γ))))).sum
      ≤ (32 * C * Real.log (T + 2)) * (32 * π * C * Real.log (T + 2) ^ 2)
        + (32 * C * Real.log (T + 2)) * (32 * π * C * Real.log (T + 2) ^ 2) :=
        add_le_add (mul_le_mul hA0 hS1 hS10 hK) (mul_le_mul hAT hS2 hS20 hK)
    _ = 2048 * π * C ^ 2 * Real.log (T + 2) ^ 3 := by ring

/-! ## The cross terms -/

/-- **`Z - S` is small on `[0, T]`.** For `0 ≤ t ≤ T`, the full zero sum differs from the
one-sided truncation by the reflected sum over `Γ T` and the zeros above `T`, and
`‖Z(t) - S(t)‖ ≤ 640 C log(T + 2) ((1 + t)⁻¹ + (1 + T - t)⁻¹)`. -/
theorem norm_zeroSum_sub_le {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ C * Real.log (|u| + 2))
    {T x : ℝ} {Z : ℝ → ℂ}
    (hZ : ∀ t, Tendsto (fun T' : ℝ => zeroCauchySum (Γ T') x t) atTop (𝓝 (Z t)))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖Z t - oneSidedSum (Γ T) x t‖
      ≤ 640 * C * Real.log (T + 2) * ((1 + t)⁻¹ + (1 + T - t)⁻¹) := by
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hL3 : 2 ≤ 3 * Real.log (T + 2) := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log (T + 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlt : Real.log (t + 2) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
  have hlt1 : Real.log (t + 1) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
  have hlT1 : Real.log (T - t + 1) ≤ Real.log (T + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hi1 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  have hi2 : 0 ≤ (1 + T - t)⁻¹ := inv_nonneg.mpr (by linarith)
  -- the reflected sum over `Γ T`
  have hR : ‖reflSum (Γ T) x t‖ ≤ 640 * C * Real.log (T + 2) * (1 + t)⁻¹ := by
    refine (norm_reflSum_le (Γ T) x t).trans ?_
    have e : (Γ T).map (fun γ => 1 / (1 + (t + γ) ^ 2))
        = (Γ T).map (fun γ => 1 / (1 + (-t - γ) ^ 2)) :=
      Multiset.map_congr rfl (fun γ _ => by rw [show (t + γ) ^ 2 = (-t - γ) ^ 2 by ring])
    rw [e]
    have hfar : ∀ γ ∈ Γ T, t ≤ |γ - -t| := by
      intro γ hγ
      have hγ0 := mem_zeroData_pos (hΓ T) hγ
      rw [abs_of_pos (by linarith : (0 : ℝ) < γ - -t)]
      linarith
    have h := cauchySum_le_of_blockCount_dist (Γ T) hC0 (hC T) (-t) t ht0 hfar
    rw [abs_neg, abs_of_nonneg ht0, div_eq_mul_inv] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hi1)
    have hX : Real.log (t + 2) + Real.log (t + 1) + 2 ≤ 10 * Real.log (T + 2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hX hC0]
  -- the zeros above `T`, uniformly in the truncation height
  have hF : ∀ T' : ℝ, T ≤ T' → ∀ D : Multiset ℝ, Γ T' = Γ T + D →
      ‖zeroCauchySum D x t‖ ≤ 640 * C * Real.log (T + 2) * (1 + T - t)⁻¹ := by
    intro T' hTT' D hD
    have hDgt := zeroData_split_gt hΓ hTT' hD
    have hDpos : ∀ γ ∈ D, 0 < γ := fun γ hγ => by linarith [hDgt γ hγ]
    have hDblk : ∀ u : ℝ, (blockCount D u : ℝ) ≤ C * Real.log (|u| + 2) := fun u =>
      le_trans (by exact_mod_cast blockCount_le_of_split hD u) (hC T' u)
    have hfar : ∀ γ ∈ D, T - t ≤ |γ - t| := by
      intro γ hγ
      have h1 := hDgt γ hγ
      rw [abs_of_pos (by linarith : (0 : ℝ) < γ - t)]
      linarith
    have h := cauchySum_le_of_blockCount_dist D hC0 hDblk t (T - t) (by linarith) hfar
    rw [abs_of_nonneg ht0, show (1 : ℝ) + (T - t) = 1 + T - t by ring, div_eq_mul_inv] at h
    refine (norm_zeroCauchySum_le D x t).trans ((cauchyMaj_le_two_mul D hDpos ht0).trans ?_)
    have hX : Real.log (t + 2) + Real.log (T - t + 1) + 2 ≤ 5 * Real.log (T + 2) := by linarith
    have hY : 2 * (64 * C * (Real.log (t + 2) + Real.log (T - t + 1) + 2))
        ≤ 640 * C * Real.log (T + 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hX hC0]
    calc 2 * (D.map (fun γ => 1 / (1 + (t - γ) ^ 2))).sum
        ≤ 2 * (64 * C * (Real.log (t + 2) + Real.log (T - t + 1) + 2) * (1 + T - t)⁻¹) := by
          linarith [h]
      _ = 2 * (64 * C * (Real.log (t + 2) + Real.log (T - t + 1) + 2)) * (1 + T - t)⁻¹ := by
          ring
      _ ≤ 640 * C * Real.log (T + 2) * (1 + T - t)⁻¹ := mul_le_mul_of_nonneg_right hY hi2
  -- the limit `T' → ∞`
  have hlim : Tendsto (fun T' : ℝ => ‖zeroCauchySum (Γ T') x t - oneSidedSum (Γ T) x t‖)
      atTop (𝓝 ‖Z t - oneSidedSum (Γ T) x t‖) := ((hZ t).sub_const _).norm
  refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨T, fun T' hT' => ?_⟩)
  show ‖zeroCauchySum (Γ T') x t - oneSidedSum (Γ T) x t‖
    ≤ 640 * C * Real.log (T + 2) * ((1 + t)⁻¹ + (1 + T - t)⁻¹)
  obtain ⟨D, hD⟩ := zeroData_split hΓ hT'
  have e : zeroCauchySum (Γ T') x t - oneSidedSum (Γ T) x t
      = reflSum (Γ T) x t + zeroCauchySum D x t := by
    rw [hD, zeroCauchySum_add, zeroCauchySum_eq_add (Γ T) x t]
    ring
  rw [e]
  calc ‖reflSum (Γ T) x t + zeroCauchySum D x t‖
      ≤ ‖reflSum (Γ T) x t‖ + ‖zeroCauchySum D x t‖ := norm_add_le _ _
    _ ≤ 640 * C * Real.log (T + 2) * (1 + t)⁻¹
        + 640 * C * Real.log (T + 2) * (1 + T - t)⁻¹ := add_le_add hR (hF T' hT' D hD)
    _ = 640 * C * Real.log (T + 2) * ((1 + t)⁻¹ + (1 + T - t)⁻¹) := by ring

/-- **The cross terms cost `O(log³ T)`**:
`|∫₀ᵀ |S|² - ∫₀ᵀ |Z|²| ≤ 1720320 C² log³(T + 2)`. -/
theorem cross_term_le {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ C * Real.log (|u| + 2))
    {T x : ℝ} (hT : 0 ≤ T) {Z : ℝ → ℂ}
    (hZ : ∀ t, Tendsto (fun T' : ℝ => zeroCauchySum (Γ T') x t) atTop (𝓝 (Z t))) :
    |(∫ t in (0 : ℝ)..T, Complex.normSq (oneSidedSum (Γ T) x t))
        - ∫ t in (0 : ℝ)..T, Complex.normSq (Z t)|
      ≤ 1720320 * C ^ 2 * Real.log (T + 2) ^ 3 := by
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hpt : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      |Complex.normSq (oneSidedSum (Γ T) x t) - Complex.normSq (Z t)|
          ≤ 860160 * C ^ 2 * Real.log (T + 2) ^ 2 * ((1 + t)⁻¹ + (1 + T - t)⁻¹)
        ∧ ‖Z t‖ ≤ 1312 * C * Real.log (T + 2) := by
    intro t ht0 htT
    have hδ := norm_zeroSum_sub_le hΓ hC0 hC hZ ht0 htT
    have hS : ‖oneSidedSum (Γ T) x t‖ ≤ 32 * C * Real.log (T + 2) := by
      refine (norm_oneSidedSum_le (Γ T) x t).trans
        ((cauchySum_le_of_blockCount (Γ T) hC0 (hC T) t).trans ?_)
      rw [abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
        (by linarith)
    have hi1 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
    have hi2 : 0 ≤ (1 + T - t)⁻¹ := inv_nonneg.mpr (by linarith)
    have hi1' : (1 + t)⁻¹ ≤ 1 := by
      rw [← one_div]
      have h := one_div_le_one_div_of_le one_pos (by linarith : (1 : ℝ) ≤ 1 + t)
      rwa [div_one] at h
    have hi2' : (1 + T - t)⁻¹ ≤ 1 := by
      rw [← one_div]
      have h := one_div_le_one_div_of_le one_pos (by linarith : (1 : ℝ) ≤ 1 + T - t)
      rwa [div_one] at h
    have hg2 : (1 + t)⁻¹ + (1 + T - t)⁻¹ ≤ 2 := by linarith
    have hCL : 0 ≤ C * Real.log (T + 2) := mul_nonneg hC0 hL0
    have hδ2 : ‖Z t - oneSidedSum (Γ T) x t‖ ≤ 1280 * C * Real.log (T + 2) := by
      refine hδ.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hg2 hCL]
    have hZS := norm_sub_norm_le (Z t) (oneSidedSum (Γ T) x t)
    have hZn : ‖Z t‖ ≤ 1312 * C * Real.log (T + 2) := by linarith
    refine ⟨?_, hZn⟩
    have h1 : |‖oneSidedSum (Γ T) x t‖ - ‖Z t‖| ≤ ‖Z t - oneSidedSum (Γ T) x t‖ := by
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have e : ‖oneSidedSum (Γ T) x t‖ ^ 2 - ‖Z t‖ ^ 2
        = (‖oneSidedSum (Γ T) x t‖ - ‖Z t‖) * (‖oneSidedSum (Γ T) x t‖ + ‖Z t‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum : ‖oneSidedSum (Γ T) x t‖ + ‖Z t‖
        ≤ 64 * C * Real.log (T + 2) + 1280 * C * Real.log (T + 2) := by linarith
    have hpos : 0 ≤ 640 * C * Real.log (T + 2) * ((1 + t)⁻¹ + (1 + T - t)⁻¹) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hL0) (add_nonneg hi1 hi2)
    calc |‖oneSidedSum (Γ T) x t‖ - ‖Z t‖| * (‖oneSidedSum (Γ T) x t‖ + ‖Z t‖)
        ≤ (640 * C * Real.log (T + 2) * ((1 + t)⁻¹ + (1 + T - t)⁻¹))
          * (64 * C * Real.log (T + 2) + 1280 * C * Real.log (T + 2)) :=
          mul_le_mul (h1.trans hδ) hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) hpos
      _ = 860160 * C ^ 2 * Real.log (T + 2) ^ 2 * ((1 + t)⁻¹ + (1 + T - t)⁻¹) := by ring
  have hint1 : IntervalIntegrable (fun t => Complex.normSq (oneSidedSum (Γ T) x t)) volume 0 T :=
    (integrable_normSq_oneSidedSum (Γ T) x).intervalIntegrable
  have hZm : Measurable (fun t => Complex.normSq (Z t)) :=
    Complex.continuous_normSq.measurable.comp (measurable_of_isZeroSum hZ)
  have hint2 : IntervalIntegrable (fun t => Complex.normSq (Z t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Measure.integrableOn_of_bounded (M := (1312 * C * Real.log (T + 2)) ^ 2)
      measure_Ioc_lt_top.ne hZm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => ?_))
    show ‖Complex.normSq (Z t)‖ ≤ (1312 * C * Real.log (T + 2)) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt t ht.1.le ht.2).2 2
  have hgi := (intervalIntegrable_inv_pair hT).const_mul (860160 * C ^ 2 * Real.log (T + 2) ^ 2)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hb : ‖∫ t in (0 : ℝ)..T, (Complex.normSq (oneSidedSum (Γ T) x t) - Complex.normSq (Z t))‖
      ≤ ∫ t in (0 : ℝ)..T, 860160 * C ^ 2 * Real.log (T + 2) ^ 2 * ((1 + t)⁻¹ + (1 + T - t)⁻¹) :=
    intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ (fun t ht => by
      have ht' : 0 < t ∧ t ≤ T := by simpa [Set.uIoc_of_le hT] using ht
      exact (Real.norm_eq_abs _).trans_le (hpt t ht'.1.le ht'.2).1)) hgi
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_pair hT] at hb
  refine hb.trans ?_
  have hl : Real.log (1 + T) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
  have hK : 0 ≤ 860160 * C ^ 2 * Real.log (T + 2) ^ 2 := by positivity
  calc 860160 * C ^ 2 * Real.log (T + 2) ^ 2 * (2 * Real.log (1 + T))
      ≤ 860160 * C ^ 2 * Real.log (T + 2) ^ 2 * (2 * Real.log (T + 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = 1720320 * C ^ 2 * Real.log (T + 2) ^ 3 := by ring

/-! ## The assembly -/

/-- The final arithmetic: `F = (2/π)(I_S + I_c)` with `0 ≤ I_c ≤ 2048 π a` and
`|I_S - I_Z| ≤ b` give `|F - (2/π) I_Z| ≤ 4096 a + b`. -/
theorem truncation_arith {IS IZ Ic a b : ℝ} (hc0 : 0 ≤ Ic) (hc : Ic ≤ 2048 * π * a)
    (hx : |IS - IZ| ≤ b) :
    |2 / π * (IS + Ic) - 2 / π * IZ| ≤ 4096 * a + b := by
  have hπ : 0 < π := Real.pi_pos
  have hπne : π ≠ 0 := hπ.ne'
  have h2π : 0 < 2 / π := by positivity
  have h2π1 : 2 / π ≤ 1 := by
    rw [div_le_one hπ]
    linarith [Real.pi_gt_three]
  have e : 2 / π * (IS + Ic) - 2 / π * IZ = 2 / π * Ic + 2 / π * (IS - IZ) := by ring
  rw [e]
  have h1 : |2 / π * Ic| ≤ 4096 * a := by
    rw [abs_of_nonneg (mul_nonneg h2π.le hc0)]
    calc 2 / π * Ic ≤ 2 / π * (2048 * π * a) := mul_le_mul_of_nonneg_left hc h2π.le
      _ = 4096 * a := by
        rw [div_mul_eq_mul_div, div_eq_iff hπne]
        ring
  have h2 : |2 / π * (IS - IZ)| ≤ b := by
    rw [abs_mul, abs_of_pos h2π]
    calc 2 / π * |IS - IZ| ≤ 1 * |IS - IZ| := mul_le_mul_of_nonneg_right h2π1 (abs_nonneg _)
      _ ≤ b := by linarith
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **`TruncationStatement` (G1) from the local zero count.** The `RiemannHypothesis →` hypothesis
is not used (the zero data are critical-line ordinates); the constant is `14·10⁶ max(C, 0)²`, with
`C` the constant of `LocalZeroCountStatement`. -/
theorem truncation_of_localCount (h : LocalZeroCountStatement) : TruncationStatement := by
  intro _ Γ hΓ
  obtain ⟨C₀, hC₀⟩ := h Γ hΓ
  refine ⟨14000000 * (max C₀ 0) ^ 2, fun T hT x _ Z hZ => ?_⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ 0 := ⟨_, rfl⟩
  rw [← hCdef]
  have hC0 : 0 ≤ C := by rw [hCdef]; exact le_max_right C₀ 0
  have hC : ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ C * Real.log (|u| + 2) := by
    intro T u
    have hl : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
    rw [hCdef]
    exact (hC₀ T u).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hl)
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hs : ∀ γ ∈ Γ T, 0 < γ ∧ γ ≤ T := fun γ hγ =>
    ⟨mem_zeroData_pos (hΓ T) hγ, mem_zeroData_le (hΓ T) hγ⟩
  have hInt := integrable_normSq_oneSidedSum (Γ T) x
  have hP : pairSumW (Γ T) (Real.log x)
      = 2 / π * ∫ t, Complex.normSq (oneSidedSum (Γ T) x t) :=
    pairSumW_eq_integral_normSq (Γ T) x
  have hsplit : ∫ t, Complex.normSq (oneSidedSum (Γ T) x t)
      = (∫ t in (0 : ℝ)..T, Complex.normSq (oneSidedSum (Γ T) x t))
        + ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum (Γ T) x t) := by
    rw [intervalIntegral.integral_of_le hT0]
    exact (integral_add_compl measurableSet_Ioc hInt).symm
  have htail := tail_integral_le_log (Γ T) hT0 hs hC0 (hC T) x
  have hcross := cross_term_le hΓ hC0 hC hT0 hZ
  have hc0 : 0 ≤ ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum (Γ T) x t) :=
    setIntegral_nonneg measurableSet_Ioc.compl (fun t _ => Complex.normSq_nonneg _)
  rw [hP, hsplit]
  have htail' : ∫ t in (Set.Ioc 0 T)ᶜ, Complex.normSq (oneSidedSum (Γ T) x t)
      ≤ 2048 * π * (C ^ 2 * Real.log (T + 2) ^ 3) :=
    htail.trans_eq (by ring)
  have hmain := truncation_arith hc0 htail' hcross
  refine hmain.trans ?_
  have hL : Real.log (T + 2) ≤ 2 * Real.log T := by
    have h1 : T + 2 ≤ T ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T - 2) (by linarith : (0 : ℝ) ≤ T + 1)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hL3 : Real.log (T + 2) ^ 3 ≤ 8 * Real.log T ^ 3 := by
    calc Real.log (T + 2) ^ 3 ≤ (2 * Real.log T) ^ 3 := pow_le_pow_left₀ hL0 hL 3
      _ = 8 * Real.log T ^ 3 := by ring
  have hCl : 0 ≤ C ^ 2 * Real.log T ^ 3 := mul_nonneg (sq_nonneg C) (pow_nonneg hl0 3)
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have e1 := mul_le_mul_of_nonneg_left hL3 hC2
  nlinarith [e1, hCl]

/-- **`GMConverseStatement` from the local zero count and G2.** -/
theorem gmConverse_of_lzc_g2 (hL : LocalZeroCountStatement) (hG2 : PrimesToFejerStatement) :
    GMConverseStatement :=
  gmConverse_of_lzc (truncation_of_localCount hL) hL hG2

/-- **The backbone with two named inputs**: under RH (inside `FNearOne`), the open hypothesis
`AvgPairHyp η`, `LocalZeroCountStatement` (unconditional, classical) and `PrimesToFejerStatement`
(G2) give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_lzc_g2 (hL : LocalZeroCountStatement)
    (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_lzc (truncation_of_localCount hL) hL hG2 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.tailMaj_nonneg
#print axioms MPCClean.normSq_oneSidedSum_le_tailMaj
#print axioms MPCClean.integral_tailMaj
#print axioms MPCClean.tail_integral_le
#print axioms MPCClean.sum_two_pi_le
#print axioms MPCClean.tail_integral_le_log
#print axioms MPCClean.norm_zeroSum_sub_le
#print axioms MPCClean.cross_term_le
#print axioms MPCClean.truncation_arith
#print axioms MPCClean.truncation_of_localCount
#print axioms MPCClean.gmConverse_of_lzc_g2
#print axioms MPCClean.fNearOne_of_avgPair_lzc_g2
