import Mathlib
import MPCClean.SVFejer
import MPCClean.SVSmooth
import MPCClean.ZetaGrowth

/-!
# Angle 13 step 51, SV3 on a block (run 60)

Run 58's route SV0–SV4 to `SaffariVaughanBoundStatement` needs SV3: the mean square of the
differenced zero sum over a dyadic block `[Y, 2Y]`. This file proves SV3 for the truncated zero sums
`psiOneZeroSum s` over any finite multiset `s` of ordinates, and with the local zero count for the
zero data `Γ T` at every height `T`. Nothing here assumes RH or anything else about ζ.

* **(i) Integrability** (`integrable_fejerKer_shift_mul_normSq`): for a finite family,
  `u ↦ K_κ(u - u₀) |∑_j c_j e^{iλ_j u}|²` is integrable on `ℝ`, since `|∑_j c_j e^{iλ_j u}| ≤ ∑_j |c_j|`.
* **(ii) The block majorant** (`intervalIntegral_normSq_le_fejer`): for `a ≤ b ≤ a + 1` and
  `m = (a + b)/2`, `∫_a^b |S|² ≤ 5 ∫_ℝ K_{1/2}(u - m) |S|²`, from `1 ≤ 5 K_{1/2}(u - m)` off the
  null set `{m}`. With run 59's `fejer_meanValue_shift_le` this gives, on `[log Y, log 2Y]`
  (length `log 2 ≤ 1`), `∫ |S|² ≤ 5 (π/2) ∑_{j,k} |c_j||c_k| (1 - |λ_j - λ_k|)₊`
  (`intervalIntegral_normSq_dyadic_le`).
* **(iii) Back to `y`**: `y^ρ = √y e^{iγ log y}` for `y > 0` (`cpow_critPt_eq`), so
  `∑_{γ∈s} 2 Re(y^ρ c_γ) = √y Re W(log y)` with `W(u) = ∑_{γ∈s.toFinset} 2 m_γ c_γ e^{iγu}`, `m_γ` the
  multiplicity (`multiset_sum_re_cpow_eq`). The substitution `y = e^u` and `e^{2u} ≤ 4Y²` on the block
  give `∫_Y^{2Y} F² ≤ 4Y² ∫_{log Y}^{log 2Y} |W|²` for any `F` that equals `√y Re W(log y)` there
  (`intervalIntegral_sq_block_le`), hence `sq_block_zeroSum_le`.
* **SV3b, near pairs** (`sum_sum_mul_triW_le`, `nearCount_le`, `nearPair_sum_le`): from
  `ab ≤ (a² + b²)/2` and symmetry,
  `∑_{j,k} m_j b_j m_k b_k (1 - |λ_j - λ_k|)₊ ≤ ∑_j m_j b_j² ∑_{k : |λ_j - λ_k| < 1} m_k`, and the inner
  count is at most `blockCount s (γ - 1) + blockCount s γ ≤ 2C log(|γ| + 3)` under a local count
  `blockCount s u ≤ C log(|u| + 2)`.
* **SV3 on a block** (`sq_block_svDplus_zeroSum`, `sq_block_svDminus_zeroSum`): for `0 ≤ δ`,
  `0 < ε ≤ 1`, `Y > 0`,
  `∫_Y^{2Y} (D±Z_s(y))² dy ≤ 4Y² · 5 · (π/2) · ∑_{γ∈s} 8C |c±_γ|² log(|γ| + 3)`. For the zero data
  the constant comes from run 33's `localZeroCount_holds` (`sq_block_zeroData`), uniformly in `T`.

SV3c (`SVCoefSum.lean`) bounds the sum uniformly in `T`: if `δY ≥ 1` and `ε = √(δ/Y)` then
`ε ≤ δ`, so `|c±_γ| ≤ 4δ` by run 58's `norm_svCoefPlus_le_A` and `norm_svCoefMinus_le_A` (used for `|γ| ≤ 1/δ`),
and `|c±_γ| ≤ 12/(1 + |γ|)` by the `_B` bounds (used beyond); with the local count the sum is
`≪ δ log²(4/δ)`. Classical (Saffari–Vaughan 1977, Part II; the majorant mean value is of
Selberg–Gallagher type: Gallagher 1970; Montgomery, *Topics in Multiplicative Number Theory*, ch. 1),
only formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory Set
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## (i) Integrability of the Fejér-weighted mean square -/

/-- `|∑_j c_j e^{iλ_j u}| ≤ ∑_j |c_j|`. -/
theorem norm_expSum_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) (u : ℝ) :
    ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ≤ ∑ j ∈ s, ‖c j‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_expSum {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ) :
    Continuous fun u : ℝ => ∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I) := by
  fun_prop

/-- **SV3-block (i)**: `u ↦ K_κ(u - u₀) |∑_j c_j e^{iλ_j u}|²` is integrable on `ℝ`. -/
theorem integrable_fejerKer_shift_mul_normSq {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (c : ι → ℂ) (κ u₀ : ℝ) :
    Integrable (fun u : ℝ => fejerKer κ (u - u₀) *
      ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2) := by
  have hK : Integrable (fun u : ℝ => fejerKer κ (u - u₀)) :=
    (integrable_fejerKer_real κ).comp_sub_right u₀
  have hcont : Continuous fun u : ℝ =>
      ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 :=
    ((continuous_expSum s lam c).norm).pow 2
  have hmeas : Measurable fun u : ℝ => fejerKer κ (u - u₀) :=
    (measurable_fejerKer κ).comp (measurable_id.sub_const u₀)
  refine Integrable.mono' (hK.mul_const ((∑ j ∈ s, ‖c j‖) ^ 2))
    (hmeas.mul hcont.measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fejerKer_nonneg _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_expSum_le s lam c u) 2) (fejerKer_nonneg _ _)

/-! ## (ii) The block majorant -/

/-- **SV3-block (ii)**: for `a ≤ b ≤ a + 1`,
`∫_a^b |S(u)|² du ≤ 5 ∫_ℝ K_{1/2}(u - (a + b)/2) |S(u)|² du`, `S(u) = ∑_j c_j e^{iλ_j u}`. -/
theorem intervalIntegral_normSq_le_fejer {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ)
    {a b : ℝ} (hab : a ≤ b) (hba : b ≤ a + 1) :
    ∫ u in a..b, ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 ≤
      5 * ∫ u, fejerKer (1 / 2) (u - (a + b) / 2) *
        ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 := by
  have hint := integrable_fejerKer_shift_mul_normSq s lam c (1 / 2) ((a + b) / 2)
  have hcont : Continuous fun u : ℝ =>
      ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 :=
    ((continuous_expSum s lam c).norm).pow 2
  have hpt : ∀ᵐ u ∂(volume.restrict (Icc a b)),
      ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 ≤
        5 * (fejerKer (1 / 2) (u - (a + b) / 2) *
          ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := (a + b) / 2))]
      with u hu huI
    have hne : u - (a + b) / 2 ≠ 0 := by
      intro h
      exact hu (Set.mem_singleton_iff.mpr (by linarith))
    have habs : |u - (a + b) / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [huI.1, huI.2]
    have h1 := one_le_five_fejerKer_half hne habs
    have h2 := sq_nonneg ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖
    nlinarith
  calc ∫ u in a..b, ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2
      ≤ ∫ u in a..b, 5 * (fejerKer (1 / 2) (u - (a + b) / 2) *
          ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2) :=
        intervalIntegral.integral_mono_ae_restrict hab (hcont.intervalIntegrable a b)
          (hint.const_mul 5).intervalIntegrable hpt
    _ = 5 * ∫ u in a..b, fejerKer (1 / 2) (u - (a + b) / 2) *
          ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 5 * ∫ u, fejerKer (1 / 2) (u - (a + b) / 2) *
          ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral hint (Eventually.of_forall fun u =>
          mul_nonneg (fejerKer_nonneg _ _) (sq_nonneg _))

/-- **SV3-block (ii) on a dyadic block**: for `Y > 0`,
`∫_{log Y}^{log 2Y} |∑_j c_j e^{iλ_j u}|² du ≤ 5 (π/2) ∑_{j,k} |c_j||c_k| (1 - |λ_j - λ_k|)₊`. -/
theorem intervalIntegral_normSq_dyadic_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (c : ι → ℂ)
    {Y : ℝ} (hY : 0 < Y) :
    ∫ u in Real.log Y..Real.log (2 * Y),
        ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 ≤
      5 * (π / 2 * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * triW (1 / 2) (lam j - lam k)) := by
  have h2 : Real.log (2 * Y) = Real.log 2 + Real.log Y := Real.log_mul two_ne_zero hY.ne'
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hab : Real.log Y ≤ Real.log (2 * Y) := by rw [h2]; linarith
  have hba : Real.log (2 * Y) ≤ Real.log Y + 1 := by rw [h2]; linarith
  calc ∫ u in Real.log Y..Real.log (2 * Y),
        ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2
      ≤ 5 * ∫ u, fejerKer (1 / 2) (u - (Real.log Y + Real.log (2 * Y)) / 2) *
          ‖∑ j ∈ s, c j * Complex.exp (((lam j * u : ℝ) : ℂ) * I)‖ ^ 2 :=
        intervalIntegral_normSq_le_fejer s lam c hab hba
    _ ≤ 5 * (π / 2 * ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ * triW (1 / 2) (lam j - lam k)) :=
        mul_le_mul_of_nonneg_left (fejer_meanValue_shift_le s lam c (by norm_num) _)
          (by norm_num)

/-! ## (iii) From `y` to `u = log y` -/

/-- `y^ρ = √y e^{iγ log y}` for `y > 0` and `ρ = 1/2 + iγ`. -/
theorem cpow_critPt_eq {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    (y : ℂ) ^ critPt γ =
      ((Real.sqrt y : ℝ) : ℂ) * Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add]
  unfold critPt
  congr 1
  push_cast
  ring

/-- The coefficient `2 m_γ c_γ` of `e^{iγu}` in `W`, with `m_γ` the multiplicity of `γ` in `s`. -/
noncomputable def svBlockCoef (s : Multiset ℝ) (c : ℝ → ℂ) (γ : ℝ) : ℂ :=
  ((2 * (s.count γ : ℝ) : ℝ) : ℂ) * c γ

theorem norm_svBlockCoef (s : Multiset ℝ) (c : ℝ → ℂ) (γ : ℝ) :
    ‖svBlockCoef s c γ‖ = (s.count γ : ℝ) * (2 * ‖c γ‖) := by
  unfold svBlockCoef
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (s.count γ : ℝ))]
  ring

/-- `∑_{γ∈s} 2 Re(y^ρ c_γ) = √y Re(∑_{γ∈s.toFinset} 2 m_γ c_γ e^{iγ log y})` for `y > 0`. -/
theorem multiset_sum_re_cpow_eq (s : Multiset ℝ) (c : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (s.map fun γ => 2 * ((y : ℂ) ^ critPt γ * c γ).re).sum =
      Real.sqrt y * (∑ γ ∈ s.toFinset,
        svBlockCoef s c γ * Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I)).re := by
  rw [Finset.sum_multiset_map_count, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [nsmul_eq_mul, cpow_critPt_eq hy γ]
  unfold svBlockCoef
  have e1 : ((Real.sqrt y : ℝ) : ℂ) * Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I) * c γ =
      ((Real.sqrt y : ℝ) : ℂ) * (c γ * Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I)) := by ring
  have e2 : ((2 * (s.count γ : ℝ) : ℝ) : ℂ) * c γ *
        Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I) =
      ((2 * (s.count γ : ℝ) : ℝ) : ℂ) * (c γ * Complex.exp (((γ * Real.log y : ℝ) : ℂ) * I)) := by
    ring
  rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

/-- **SV3-block (iii)**: if `F(y) = √y Re W(log y)` for `y ≥ Y > 0`, with `W` continuous, then
`∫_Y^{2Y} F² ≤ 4Y² ∫_{log Y}^{log 2Y} |W|²`, by `y = e^u` and `e^{2u} ≤ 4Y²` on the block. -/
theorem intervalIntegral_sq_block_le (W : ℝ → ℂ) (hW : Continuous W) {Y : ℝ} (hY : 0 < Y)
    (F : ℝ → ℝ) (hF : ∀ y, Y ≤ y → F y = Real.sqrt y * (W (Real.log y)).re) :
    ∫ y in Y..2 * Y, F y ^ 2 ≤ 4 * Y ^ 2 * ∫ u in Real.log Y..Real.log (2 * Y), ‖W u‖ ^ 2 := by
  have hY2 : Y ≤ 2 * Y := by linarith
  have hY2' : 0 < 2 * Y := by linarith
  have hsub : Set.uIcc Y (2 * Y) ⊆ ({0}ᶜ : Set ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hY2] at hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt (lt_of_lt_of_le hY hy.1)
  have hlog : ContinuousOn Real.log (Set.uIcc Y (2 * Y)) := Real.continuousOn_log.mono hsub
  have hWn : Continuous fun u => ‖W u‖ ^ 2 := hW.norm.pow 2
  have e1 : ∫ y in Y..2 * Y, F y ^ 2 =
      ∫ y in Y..2 * Y, (Real.sqrt y * (W (Real.log y)).re) ^ 2 := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le hY2] at hy
    show F y ^ 2 = (Real.sqrt y * (W (Real.log y)).re) ^ 2
    rw [hF y hy.1]
  have h2 : ∫ y in Y..2 * Y, (Real.sqrt y * (W (Real.log y)).re) ^ 2 ≤
      ∫ y in Y..2 * Y, y * ‖W (Real.log y)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hY2 ?_ ?_ (fun y hy => ?_)
    · exact ContinuousOn.intervalIntegrable ((Real.continuous_sqrt.continuousOn.mul
        ((Complex.continuous_re.comp hW).comp_continuousOn hlog)).pow 2)
    · exact ContinuousOn.intervalIntegrable (continuousOn_id.mul (hWn.comp_continuousOn hlog))
    · have hy0 : 0 ≤ y := le_trans hY.le hy.1
      rw [mul_pow, Real.sq_sqrt hy0]
      exact mul_le_mul_of_nonneg_left (re_sq_le_norm_sq _) hy0
  have e3 : ∫ y in Y..2 * Y, y * ‖W (Real.log y)‖ ^ 2 =
      ∫ u in Real.log Y..Real.log (2 * Y), Real.exp u ^ 2 * ‖W u‖ ^ 2 := by
    have hs : Real.exp '' Set.uIcc (Real.log Y) (Real.log (2 * Y)) ⊆ ({0}ᶜ : Set ℝ) := by
      rintro _ ⟨u, _, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (Real.exp_pos u).ne'
    have hg : ContinuousOn (fun y => y * ‖W (Real.log y)‖ ^ 2)
        (Real.exp '' Set.uIcc (Real.log Y) (Real.log (2 * Y))) :=
      continuousOn_id.mul (hWn.comp_continuousOn (Real.continuousOn_log.mono hs))
    have key := intervalIntegral.integral_comp_mul_deriv' (a := Real.log Y)
      (b := Real.log (2 * Y)) (f := Real.exp) (f' := Real.exp)
      (g := fun y => y * ‖W (Real.log y)‖ ^ 2) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn hg
    rw [Real.exp_log hY, Real.exp_log hY2'] at key
    rw [← key]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Function.comp_apply, Real.log_exp]
    ring
  have hlogle : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY hY2
  have h4 : ∫ u in Real.log Y..Real.log (2 * Y), Real.exp u ^ 2 * ‖W u‖ ^ 2 ≤
      ∫ u in Real.log Y..Real.log (2 * Y), (2 * Y) ^ 2 * ‖W u‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hlogle ?_ ?_ (fun u hu => ?_)
    · exact ((Real.continuous_exp.pow 2).mul hWn).intervalIntegrable _ _
    · exact (continuous_const.mul hWn).intervalIntegrable _ _
    · have he : Real.exp u ≤ 2 * Y := by
        calc Real.exp u ≤ Real.exp (Real.log (2 * Y)) := Real.exp_le_exp.mpr hu.2
          _ = 2 * Y := Real.exp_log hY2'
      have he2 : Real.exp u ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (Real.exp_pos u).le he 2
      exact mul_le_mul_of_nonneg_right he2 (sq_nonneg _)
  calc ∫ y in Y..2 * Y, F y ^ 2
      = ∫ y in Y..2 * Y, (Real.sqrt y * (W (Real.log y)).re) ^ 2 := e1
    _ ≤ ∫ y in Y..2 * Y, y * ‖W (Real.log y)‖ ^ 2 := h2
    _ = ∫ u in Real.log Y..Real.log (2 * Y), Real.exp u ^ 2 * ‖W u‖ ^ 2 := e3
    _ ≤ ∫ u in Real.log Y..Real.log (2 * Y), (2 * Y) ^ 2 * ‖W u‖ ^ 2 := h4
    _ = (2 * Y) ^ 2 * ∫ u in Real.log Y..Real.log (2 * Y), ‖W u‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ = 4 * Y ^ 2 * ∫ u in Real.log Y..Real.log (2 * Y), ‖W u‖ ^ 2 := by ring

/-- **SV3-block for a finite zero sum**: if `F(y) = ∑_{γ∈s} 2 Re(y^ρ c_γ)` for `y > 0`, then
`∫_Y^{2Y} F² ≤ 4Y² · 5 · (π/2) ∑_{γ,γ'∈s.toFinset} |2m_γ c_γ||2m_γ' c_γ'| (1 - |γ - γ'|)₊`. -/
theorem sq_block_zeroSum_le (s : Multiset ℝ) (c : ℝ → ℂ) {Y : ℝ} (hY : 0 < Y) (F : ℝ → ℝ)
    (hF : ∀ y, 0 < y → F y = (s.map fun γ => 2 * ((y : ℂ) ^ critPt γ * c γ).re).sum) :
    ∫ y in Y..2 * Y, F y ^ 2 ≤
      4 * Y ^ 2 * (5 * (π / 2 * ∑ γ ∈ s.toFinset, ∑ γ' ∈ s.toFinset,
        ‖svBlockCoef s c γ‖ * ‖svBlockCoef s c γ'‖ * triW (1 / 2) (γ - γ'))) := by
  have hW := continuous_expSum s.toFinset (fun γ => γ) (svBlockCoef s c)
  have h1 := intervalIntegral_sq_block_le
    (fun u : ℝ => ∑ γ ∈ s.toFinset, svBlockCoef s c γ * Complex.exp (((γ * u : ℝ) : ℂ) * I))
    hW hY F (fun y hy => by
      rw [hF y (lt_of_lt_of_le hY hy), multiset_sum_re_cpow_eq s c (lt_of_lt_of_le hY hy)])
  have h2 := intervalIntegral_normSq_dyadic_le s.toFinset (fun γ => γ) (svBlockCoef s c) hY
  calc ∫ y in Y..2 * Y, F y ^ 2
      ≤ 4 * Y ^ 2 * ∫ u in Real.log Y..Real.log (2 * Y),
          ‖∑ γ ∈ s.toFinset, svBlockCoef s c γ * Complex.exp (((γ * u : ℝ) : ℂ) * I)‖ ^ 2 := h1
    _ ≤ 4 * Y ^ 2 * (5 * (π / 2 * ∑ γ ∈ s.toFinset, ∑ γ' ∈ s.toFinset,
          ‖svBlockCoef s c γ‖ * ‖svBlockCoef s c γ'‖ * triW (1 / 2) (γ - γ'))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## SV3b: near pairs and the local zero count -/

/-- **SV3b, symmetric form**: for `m_j, b_j ≥ 0`,
`∑_{j,k} m_j b_j m_k b_k (1 - |λ_j - λ_k|)₊ ≤ ∑_j m_j b_j² ∑_{k : |λ_j - λ_k| < 1} m_k`. -/
theorem sum_sum_mul_triW_le {ι : Type*} (t : Finset ι) (lam m b : ι → ℝ)
    (hm : ∀ j ∈ t, 0 ≤ m j) (hb : ∀ j ∈ t, 0 ≤ b j) :
    ∑ j ∈ t, ∑ k ∈ t, (m j * b j) * (m k * b k) * triW (1 / 2) (lam j - lam k) ≤
      ∑ j ∈ t, m j * b j ^ 2 * ∑ k ∈ t, (if |lam j - lam k| < 1 then m k else 0) := by
  have htri : ∀ d : ℝ, triW (1 / 2) d ≤ if |d| < 1 then 1 else 0 := by
    intro d
    unfold triW
    split_ifs with h
    · exact max_le (by linarith [abs_nonneg d]) (by norm_num)
    · exact max_le (by linarith [not_lt.mp h]) (le_refl 0)
  have htri0 : ∀ d : ℝ, 0 ≤ triW (1 / 2) d := fun d => le_max_right _ _
  have hpt : ∀ j ∈ t, ∀ k ∈ t,
      (m j * b j) * (m k * b k) * triW (1 / 2) (lam j - lam k) ≤
        (m j * b j ^ 2 * (if |lam j - lam k| < 1 then m k else 0) +
          m k * b k ^ 2 * (if |lam k - lam j| < 1 then m j else 0)) / 2 := by
    intro j hj k hk
    rw [abs_sub_comm (lam k) (lam j)]
    have hT := htri (lam j - lam k)
    have hmj := hm j hj
    have hmk := hm k hk
    have hbj := hb j hj
    have hbk := hb k hk
    split_ifs at hT ⊢ with h
    · have hmm : 0 ≤ m j * m k := mul_nonneg hmj hmk
      have hprod : 0 ≤ m j * b j * (m k * b k) :=
        mul_nonneg (mul_nonneg hmj hbj) (mul_nonneg hmk hbk)
      have hamgm : b j * b k ≤ (b j ^ 2 + b k ^ 2) / 2 := by nlinarith [sq_nonneg (b j - b k)]
      calc m j * b j * (m k * b k) * triW (1 / 2) (lam j - lam k)
          ≤ m j * b j * (m k * b k) * 1 := mul_le_mul_of_nonneg_left hT hprod
        _ = (m j * m k) * (b j * b k) := by ring
        _ ≤ (m j * m k) * ((b j ^ 2 + b k ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm hmm
        _ = (m j * b j ^ 2 * m k + m k * b k ^ 2 * m j) / 2 := by ring
    · have h0 : triW (1 / 2) (lam j - lam k) = 0 := le_antisymm hT (htri0 _)
      rw [h0]
      simp
  have key : ∀ f : ι → ι → ℝ,
      ∑ j ∈ t, ∑ k ∈ t, (f j k + f k j) / 2 = ∑ j ∈ t, ∑ k ∈ t, f j k := by
    intro f
    have hc : ∑ j ∈ t, ∑ k ∈ t, f k j = ∑ j ∈ t, ∑ k ∈ t, f j k := Finset.sum_comm
    have hsplit : ∑ j ∈ t, ∑ k ∈ t, (f j k + f k j) / 2 =
        (∑ j ∈ t, ∑ k ∈ t, f j k) / 2 + (∑ j ∈ t, ∑ k ∈ t, f k j) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [hsplit, hc]
    ring
  calc ∑ j ∈ t, ∑ k ∈ t, (m j * b j) * (m k * b k) * triW (1 / 2) (lam j - lam k)
      ≤ ∑ j ∈ t, ∑ k ∈ t,
          (m j * b j ^ 2 * (if |lam j - lam k| < 1 then m k else 0) +
            m k * b k ^ 2 * (if |lam k - lam j| < 1 then m j else 0)) / 2 :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpt j hj k hk
    _ = ∑ j ∈ t, ∑ k ∈ t, m j * b j ^ 2 * (if |lam j - lam k| < 1 then m k else 0) :=
        key (fun j k => m j * b j ^ 2 * (if |lam j - lam k| < 1 then m k else 0))
    _ = ∑ j ∈ t, m j * b j ^ 2 * ∑ k ∈ t, (if |lam j - lam k| < 1 then m k else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]

/-- **The near-pair count**: the zeros of `s` (with multiplicity) within distance `< 1` of `γ`
number at most `blockCount s (γ - 1) + blockCount s γ`. -/
theorem nearCount_le (s : Multiset ℝ) (γ : ℝ) :
    ∑ γ' ∈ s.toFinset, (if |γ - γ'| < 1 then (s.count γ' : ℝ) else 0) ≤
      (blockCount s (γ - 1) : ℝ) + (blockCount s γ : ℝ) := by
  have e : ∑ γ' ∈ s.toFinset, (if |γ - γ'| < 1 then (s.count γ' : ℝ) else 0) =
      (s.map fun γ' => if |γ - γ'| < 1 then (1 : ℝ) else 0).sum := by
    rw [Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl (fun γ' _ => ?_)
    rw [nsmul_eq_mul]
    split_ifs <;> simp
  rw [e, ← sum_map_blockInd s (γ - 1), ← sum_map_blockInd s γ, ← Multiset.sum_map_add]
  refine Multiset.sum_map_le_sum_map _ _ (fun γ' _ => ?_)
  have h0 := blockInd_nonneg (γ - 1) γ'
  have h1 := blockInd_nonneg γ γ'
  split_ifs with h
  · obtain ⟨hl, hr⟩ := abs_lt.mp h
    by_cases hle : γ' ≤ γ
    · have hb : blockInd (γ - 1) γ' = 1 := by
        unfold blockInd
        exact if_pos ⟨by linarith, by linarith⟩
      linarith
    · have hlt := not_le.mp hle
      have hb : blockInd γ γ' = 1 := by
        unfold blockInd
        exact if_pos ⟨hlt, by linarith⟩
      linarith
  · linarith

/-- **SV3b**: under a local count `blockCount s u ≤ C log(|u| + 2)` (`C ≥ 0`) and `b ≥ 0`,
`∑_{γ,γ'∈s.toFinset} m_γ b_γ m_γ' b_γ' (1 - |γ - γ'|)₊ ≤ ∑_{γ∈s} 2C b_γ² log(|γ| + 3)`. -/
theorem nearPair_sum_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) (b : ℝ → ℝ)
    (hb : ∀ γ, 0 ≤ b γ) :
    ∑ γ ∈ s.toFinset, ∑ γ' ∈ s.toFinset,
        ((s.count γ : ℝ) * b γ) * ((s.count γ' : ℝ) * b γ') * triW (1 / 2) (γ - γ') ≤
      (s.map fun γ => 2 * C * b γ ^ 2 * Real.log (|γ| + 3)).sum := by
  have h1 := sum_sum_mul_triW_le s.toFinset (fun γ => γ) (fun γ => (s.count γ : ℝ)) b
    (fun j _ => Nat.cast_nonneg _) (fun j _ => hb j)
  refine h1.trans ?_
  rw [Finset.sum_multiset_map_count]
  refine Finset.sum_le_sum (fun γ _ => ?_)
  rw [nsmul_eq_mul]
  have hN := nearCount_le s γ
  have habs1 : |γ - 1| ≤ |γ| + 1 := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le γ, le_abs_self γ]
  have hl1 : Real.log (|γ - 1| + 2) ≤ Real.log (|γ| + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl2 : Real.log (|γ| + 2) ≤ Real.log (|γ| + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hb1 : (blockCount s (γ - 1) : ℝ) ≤ C * Real.log (|γ| + 3) :=
    (hC _).trans (mul_le_mul_of_nonneg_left hl1 hC0)
  have hb2 : (blockCount s γ : ℝ) ≤ C * Real.log (|γ| + 3) :=
    (hC _).trans (mul_le_mul_of_nonneg_left hl2 hC0)
  have hNle : ∑ γ' ∈ s.toFinset, (if |γ - γ'| < 1 then (s.count γ' : ℝ) else 0) ≤
      2 * C * Real.log (|γ| + 3) := by linarith
  have hw : 0 ≤ (s.count γ : ℝ) * b γ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc (s.count γ : ℝ) * b γ ^ 2 *
        ∑ γ' ∈ s.toFinset, (if |γ - γ'| < 1 then (s.count γ' : ℝ) else 0)
      ≤ (s.count γ : ℝ) * b γ ^ 2 * (2 * C * Real.log (|γ| + 3)) :=
        mul_le_mul_of_nonneg_left hNle hw
    _ = (s.count γ : ℝ) * (2 * C * b γ ^ 2 * Real.log (|γ| + 3)) := by ring

/-! ## SV3 on a block -/

/-- **SV3 on a block, general coefficients**: under a local count with constant `C ≥ 0`, if
`F(y) = ∑_{γ∈s} 2 Re(y^ρ c_γ)` for `y > 0`, then for `Y > 0`
`∫_Y^{2Y} F² ≤ 4Y² · 5 · (π/2) · ∑_{γ∈s} 8C |c_γ|² log(|γ| + 3)`. -/
theorem sq_block_zeroSum_le_localCount (s : Multiset ℝ) (c : ℝ → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {Y : ℝ} (hY : 0 < Y)
    (F : ℝ → ℝ) (hF : ∀ y, 0 < y → F y = (s.map fun γ => 2 * ((y : ℂ) ^ critPt γ * c γ).re).sum) :
    ∫ y in Y..2 * Y, F y ^ 2 ≤
      4 * Y ^ 2 * (5 * (π / 2 * (s.map fun γ => 8 * C * ‖c γ‖ ^ 2 * Real.log (|γ| + 3)).sum)) := by
  have h1 := sq_block_zeroSum_le s c hY F hF
  have h2 := nearPair_sum_le s hC0 hC (fun γ => 2 * ‖c γ‖)
    (fun γ => mul_nonneg zero_le_two (norm_nonneg _))
  simp only [norm_svBlockCoef] at h1
  have e2 : (s.map fun γ => 2 * C * (2 * ‖c γ‖) ^ 2 * Real.log (|γ| + 3)).sum =
      (s.map fun γ => 8 * C * ‖c γ‖ ^ 2 * Real.log (|γ| + 3)).sum := by
    congr 1
    exact Multiset.map_congr rfl (fun γ _ => by ring)
  refine h1.trans ?_
  rw [← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)) (by positivity)

/-- **SV3 on a block for `D₊`**: `∫_Y^{2Y} (D₊Z_s(y))² dy ≤ 4Y² · 5 · (π/2) · ∑_{γ∈s} 8C |c⁺_γ|²
log(|γ| + 3)` for `0 ≤ δ`, `0 < ε ≤ 1`, `Y > 0`, under a local count with constant `C ≥ 0`. For one
finite `s` such a `C` always exists (`card s / log 2`); the content is a `C` uniform over the zero
data `Γ T`, as in `sq_block_zeroData`. -/
theorem sq_block_svDplus_zeroSum (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε Y : ℝ} (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hY : 0 < Y) :
    ∫ y in Y..2 * Y, svDplus (fun x => psiOneZeroSum s x) δ ε y ^ 2 ≤
      4 * Y ^ 2 * (5 * (π / 2 *
        (s.map fun γ => 8 * C * ‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum)) :=
  sq_block_zeroSum_le_localCount s (fun γ => svCoefPlus γ δ ε) hC0 hC hY
    (fun y => svDplus (fun x => psiOneZeroSum s x) δ ε y)
    (fun y hy => svDplus_zeroSum s hδ hε0 hε1 hy)

/-- **SV3 on a block for `D₋`**, the same bound with `c⁻_γ`. -/
theorem sq_block_svDminus_zeroSum (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε Y : ℝ} (hδ : 0 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hY : 0 < Y) :
    ∫ y in Y..2 * Y, svDminus (fun x => psiOneZeroSum s x) δ ε y ^ 2 ≤
      4 * Y ^ 2 * (5 * (π / 2 *
        (s.map fun γ => 8 * C * ‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum)) :=
  sq_block_zeroSum_le_localCount s (fun γ => svCoefMinus γ δ ε) hC0 hC hY
    (fun y => svDminus (fun x => psiOneZeroSum s x) δ ε y)
    (fun y hy => svDminus_zeroSum s hδ hε0 hε1 hy)

/-- **SV3 on a block for the zero data**: there is `C ≥ 0` such that for every height `T`, every
`0 ≤ δ`, `0 < ε ≤ 1` and `Y > 0`, `∫_Y^{2Y} (D±Z_{Γ T}(y))² dy ≤ 4Y² · 5 · (π/2) ·
∑_{γ∈Γ T} 8C |c±_γ|² log(|γ| + 3)`. The constant is run 33's local zero count
(`localZeroCount_holds`), chosen before `T, δ, ε, Y`; no hypothesis about ζ. The sum on the right
still depends on `T`; SV3c bounds it uniformly. -/
theorem sq_block_zeroData (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T δ ε Y : ℝ, 0 ≤ δ → 0 < ε → ε ≤ 1 → 0 < Y →
      ∫ y in Y..2 * Y, svDplus (fun x => psiOneZeroSum (Γ T) x) δ ε y ^ 2 ≤
          4 * Y ^ 2 * (5 * (π / 2 *
            ((Γ T).map fun γ => 8 * C * ‖svCoefPlus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum)) ∧
        ∫ y in Y..2 * Y, svDminus (fun x => psiOneZeroSum (Γ T) x) δ ε y ^ 2 ≤
          4 * Y ^ 2 * (5 * (π / 2 *
            ((Γ T).map fun γ => 8 * C * ‖svCoefMinus γ δ ε‖ ^ 2 * Real.log (|γ| + 3)).sum)) := by
  obtain ⟨C, hC⟩ := localZeroCount_holds Γ hΓ
  refine ⟨max C 0, le_max_right _ _, fun T δ ε Y hδ hε0 hε1 hY => ?_⟩
  have hC' : ∀ u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C 0 * Real.log (|u| + 2) := by
    intro u
    refine (hC T u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.log_nonneg (by linarith [abs_nonneg u])
  exact ⟨sq_block_svDplus_zeroSum (Γ T) (le_max_right _ _) hC' hδ hε0 hε1 hY,
    sq_block_svDminus_zeroSum (Γ T) (le_max_right _ _) hC' hδ hε0 hε1 hY⟩

end MPCClean

#print axioms MPCClean.norm_expSum_le
#print axioms MPCClean.continuous_expSum
#print axioms MPCClean.integrable_fejerKer_shift_mul_normSq
#print axioms MPCClean.intervalIntegral_normSq_le_fejer
#print axioms MPCClean.intervalIntegral_normSq_dyadic_le
#print axioms MPCClean.cpow_critPt_eq
#print axioms MPCClean.norm_svBlockCoef
#print axioms MPCClean.multiset_sum_re_cpow_eq
#print axioms MPCClean.re_sq_le_norm_sq
#print axioms MPCClean.intervalIntegral_sq_block_le
#print axioms MPCClean.sq_block_zeroSum_le
#print axioms MPCClean.sum_sum_mul_triW_le
#print axioms MPCClean.nearCount_le
#print axioms MPCClean.nearPair_sum_le
#print axioms MPCClean.sq_block_zeroSum_le_localCount
#print axioms MPCClean.sq_block_svDplus_zeroSum
#print axioms MPCClean.sq_block_svDminus_zeroSum
#print axioms MPCClean.sq_block_zeroData
