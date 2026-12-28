import Mathlib
import MPCClean.SVCoefSum
import MPCClean.SVLeftEdge

/-!
# Angle 13 step 52 (run 61): SV3d, the limit `T → ∞`, and SV4 on one dyadic block

Run 60's `sq_block_zeroData_uniform` bounds `∫_Y^{2Y} (D±Z_{Γ T}(y))² dy ≤ K δY² log²(4/δ)` for the
truncated zero sums at every height `T`. Run 58's exact formula (`psiOne_exact_re`) uses the full
zero sum `Z(x) = lim_{T→∞} psiOneZeroSum (Γ T) x`. This file passes to the limit and assembles one
block of run 58's route SV0–SV4 to `SaffariVaughanBoundStatement`.

* **Measurability** (`measurable_psiOneZeroSum`, `measurable_svDplus`, `measurable_svDminus`):
  the truncated zero sums are measurable in `y`, and so are their four-point differences.
* **A uniform pointwise bound** (`abs_svDplus_zeroSum_le`, `abs_svDminus_zeroSum_le`): under a
  local count `blockCount s u ≤ C log(|u| + 2)` with `C ≥ 0`, for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`,
  `y > 0`: `|D±Z_s(y)| ≤ 2√y (128/ε)(32 C log 2)`, from `|c±_γ| ≤ 128/(ε(1 + γ²))` (run 58) and
  `∑_{γ∈s} 1/(1 + γ²) ≤ 32 C log 2` (`cauchySum_le_of_blockCount` at `t = 0`).
* **The pointwise limit** (`tendsto_svDplus_trunc`, `tendsto_svDminus_trunc`): if the truncations
  converge to `Z(x)` for every `x ≥ 2`, then `D±Z_{Γ T}(y) → D±Z(y)` when `(1 - ε)y ≥ 2`.
* **Dominated convergence on a block** (`block_sq_limit`): measurable `G n`, bounded by `M` on
  `(Y, 2Y]`, converging pointwise there to `g`, with `∫_Y^{2Y} (G n)² ≤ B` for all `n`, give
  `g²` interval integrable on `[Y, 2Y]` and `∫_Y^{2Y} g² ≤ B`.
* **SV3d** (`sv3d_block`, no hypothesis about ζ beyond the convergence `hZ`): there is `K ≥ 0`
  such that for `0 < δ ≤ 1`, `0 < ε ≤ min(δ, 1/2)` and `Y ≥ 4`, `(D±Z)²` is interval integrable on
  `[Y, 2Y]` and `∫_Y^{2Y} (D±Z(y))² dy ≤ K δY² log²(4/δ)`.
* **SV4 on one block** (`sv4_block`, under RH): there is `C ≥ 0` such that for `0 < δ ≤ 1`, `Y ≥ 4`
  and `δY ≥ 1`, with `Δ(y) = ψ((1+δ)y) - ψ(y) - δy`, `Δ²` is interval integrable on `[Y, 2Y]` and
  `∫_Y^{2Y} Δ(y)² dy ≤ C δY² log²(4/δ)`. The step `ε = √(δ/Y)` satisfies `ε ≤ δ` because `δY ≥ 1`
  (`sqrt_div_le_self`) and `ε ≤ 1/2` because `Y ≥ 4` (run 59's `sqrt_div_mem`). Pointwise,
  `Δ² ≤ 5((εy)² + (D₊Z)² + (D₋Z)² + (D₊R)² + (D₋R)²)` (run 58's `sv_delta_sq_le`), with
  `(εy)² ≤ 4δY` on the block and `(D±R)² ≤ C′δY` (run 59's `sq_svDplus_leftR_block`), so only the
  measurability of `Δ²` (`ψ` is monotone) and the integrability of `(D±Z)²` from SV3d are needed.

Run 62 (`SVAssembly.lean`) closes what this file left open, by a different route for the bottom
range (a first-moment bound covering `δZ ≤ 8`, which includes SV0); `saffariVaughanBound_holds`.
As of run 61, still open before `SaffariVaughanBoundStatement`: the dyadic sum over blocks `[X/2^{k+1}, X/2^k]`
down to `Y₀ = max(4, 1/δ)` (`relSq_integral_dyadic`, with `relSq` written as `ψ(y + δy)`); the
bottom range `[1, 2Y₀]` when `δX ≥ 1`, which needs the pointwise bound
`ψ(b) - ψ(a) ≤ (b - a + 1) log b` (the crude remainder of `relSq_integral_le_of_blocks` is too big
there); SV0, the case `δX < 1`, by counting the integers in `(y, (1+δ)y]`; and the change from
`log²(4/δ)` to `log²(2/δ)` (`log(4/δ) ≤ 2 log(2/δ)` for `0 < δ ≤ 1`, since `log(2/δ) ≥ log 2`). Classical (Saffari–Vaughan 1977, Part II, §6, Lemma 5;
Ingham ch. IV), only formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory Set
open Complex (I)
open scoped Real Interval

namespace MPCClean

/-! ## Measurability -/

/-- `y ↦ 2 Re(y^{ρ+1}/(ρ(ρ+1)))` is measurable. -/
theorem measurable_psiOneZeroTerm (γ : ℝ) : Measurable fun y : ℝ => psiOneZeroTerm y γ := by
  have h1 : Measurable fun y : ℝ => (y : ℂ) ^ (critPt γ + 1) :=
    Complex.measurable_ofReal.pow_const _
  have h2 : Measurable fun y : ℝ => vkQuot y γ := by
    unfold vkQuot
    exact h1.div_const _
  unfold psiOneZeroTerm
  exact (Complex.measurable_re.comp h2).const_mul 2

/-- The truncated zero sum `y ↦ psiOneZeroSum s y` is measurable. -/
theorem measurable_psiOneZeroSum (s : Multiset ℝ) : Measurable fun y : ℝ => psiOneZeroSum s y := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [psiOneZeroSum, Multiset.map_zero, Multiset.sum_zero]
    exact measurable_const
  | cons a s ih =>
    have e : (fun y : ℝ => psiOneZeroSum (a ::ₘ s) y) =
        fun y => psiOneZeroTerm y a + psiOneZeroSum s y := by
      funext y
      simp only [psiOneZeroSum, Multiset.map_cons, Multiset.sum_cons]
    rw [e]
    exact (measurable_psiOneZeroTerm a).add ih

/-- `D₊f` is measurable when `f` is. -/
theorem measurable_svDplus {f : ℝ → ℝ} (hf : Measurable f) (δ ε : ℝ) :
    Measurable fun y => svDplus f δ ε y := by
  have h1 : Measurable fun y : ℝ => f ((1 + δ + ε) * y) := hf.comp (measurable_const_mul _)
  have h2 : Measurable fun y : ℝ => f ((1 + δ) * y) := hf.comp (measurable_const_mul _)
  have h4 : Measurable fun y : ℝ => f ((1 - ε) * y) := hf.comp (measurable_const_mul _)
  have h5 : Measurable fun y : ℝ => ε * y := measurable_const_mul _
  unfold svDplus
  exact (((h1.sub h2).sub hf).add h4).div h5

/-- `D₋f` is measurable when `f` is. -/
theorem measurable_svDminus {f : ℝ → ℝ} (hf : Measurable f) (δ ε : ℝ) :
    Measurable fun y => svDminus f δ ε y := by
  have h1 : Measurable fun y : ℝ => f ((1 + δ) * y) := hf.comp (measurable_const_mul _)
  have h2 : Measurable fun y : ℝ => f ((1 + δ - ε) * y) := hf.comp (measurable_const_mul _)
  have h3 : Measurable fun y : ℝ => f ((1 + ε) * y) := hf.comp (measurable_const_mul _)
  have h5 : Measurable fun y : ℝ => ε * y := measurable_const_mul _
  unfold svDminus
  exact (((h1.sub h2).sub h3).add hf).div h5

/-! ## A pointwise bound uniform in the height -/

/-- `‖y^ρ‖ = √y` for `y > 0` and `ρ = 1/2 + iγ`. -/
theorem norm_cpow_critPt {y : ℝ} (hy : 0 < y) (γ : ℝ) : ‖(y : ℂ) ^ critPt γ‖ = Real.sqrt y := by
  rw [cpow_critPt_eq hy γ, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `|2 Re(y^ρ c)| ≤ 2√y · (128/ε) · 1/(1 + (0 - γ)²)` when `‖c‖ ≤ 128/(ε(1 + γ²))`. -/
theorem abs_two_re_cpow_le {y ε γ : ℝ} (hy : 0 < y) (c : ℂ)
    (hc : ‖c‖ ≤ 128 / (ε * (1 + γ ^ 2))) :
    |2 * ((y : ℂ) ^ critPt γ * c).re| ≤ 2 * Real.sqrt y * (128 / ε) * (1 / (1 + (0 - γ) ^ 2)) := by
  have h1 : |((y : ℂ) ^ critPt γ * c).re| ≤ ‖(y : ℂ) ^ critPt γ * c‖ := Complex.abs_re_le_norm _
  have h2 : ‖(y : ℂ) ^ critPt γ * c‖ = Real.sqrt y * ‖c‖ := by rw [norm_mul, norm_cpow_critPt hy]
  have h3 : Real.sqrt y * ‖c‖ ≤ Real.sqrt y * (128 / (ε * (1 + γ ^ 2))) :=
    mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg y)
  have e : 128 / (ε * (1 + γ ^ 2)) = 128 / ε * (1 / (1 + (0 - γ) ^ 2)) := by
    rw [zero_sub, neg_sq, div_mul_div_comm, mul_one]
  rw [abs_mul, abs_two]
  calc 2 * |((y : ℂ) ^ critPt γ * c).re| ≤ 2 * (Real.sqrt y * (128 / (ε * (1 + γ ^ 2)))) := by
        linarith
    _ = 2 * Real.sqrt y * (128 / ε) * (1 / (1 + (0 - γ) ^ 2)) := by rw [e]; ring

/-- **`|D₊Z_s(y)| ≤ 2√y (128/ε)(32 C log 2)`** under a local count with constant `C ≥ 0`, for
`0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`, `y > 0`. -/
theorem abs_svDplus_zeroSum_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε y : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hy : 0 < y) :
    |svDplus (fun x => psiOneZeroSum s x) δ ε y| ≤
      2 * Real.sqrt y * (128 / ε) * (32 * C * Real.log 2) := by
  rw [svDplus_zeroSum s hδ0 hε0 (by linarith) hy]
  have hcs := cauchySum_le_of_blockCount s hC0 hC 0
  rw [abs_zero, zero_add] at hcs
  have hpt : ∀ γ ∈ s, |2 * ((y : ℂ) ^ critPt γ * svCoefPlus γ δ ε).re| ≤
      2 * Real.sqrt y * (128 / ε) * (1 / (1 + (0 - γ) ^ 2)) :=
    fun γ _ => abs_two_re_cpow_le hy _ (norm_svCoefPlus_le_C γ hδ0 hδ1 hε0 hε1)
  refine (vk_msum_abs_le _ _ s hpt).trans ?_
  rw [Multiset.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_left hcs
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg y)) (div_nonneg (by norm_num) hε0.le))

/-- **`|D₋Z_s(y)| ≤ 2√y (128/ε)(32 C log 2)`** under the same hypotheses. -/
theorem abs_svDminus_zeroSum_le (s : Multiset ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, (blockCount s u : ℝ) ≤ C * Real.log (|u| + 2)) {δ ε y : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hy : 0 < y) :
    |svDminus (fun x => psiOneZeroSum s x) δ ε y| ≤
      2 * Real.sqrt y * (128 / ε) * (32 * C * Real.log 2) := by
  rw [svDminus_zeroSum s hδ0 hε0 (by linarith) hy]
  have hcs := cauchySum_le_of_blockCount s hC0 hC 0
  rw [abs_zero, zero_add] at hcs
  have hpt : ∀ γ ∈ s, |2 * ((y : ℂ) ^ critPt γ * svCoefMinus γ δ ε).re| ≤
      2 * Real.sqrt y * (128 / ε) * (1 / (1 + (0 - γ) ^ 2)) :=
    fun γ _ => abs_two_re_cpow_le hy _ (norm_svCoefMinus_le_C γ hδ0 hδ1 hε0 hε1)
  refine (vk_msum_abs_le _ _ s hpt).trans ?_
  rw [Multiset.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_left hcs
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg y)) (div_nonneg (by norm_num) hε0.le))

/-! ## The pointwise limit `T → ∞` -/

/-- `D₊Z_{Γ T}(y) → D₊Z(y)` as `T → ∞` when the truncations converge to `Z(x)` for `x ≥ 2` and
`(1 - ε)y ≥ 2`. The same limit as `tendsto_svDplus_zeroSum` (`PsiOneExact.lean`), stated for
`svDplus` of the truncation instead of its multiset form, so it needs no `ε ≤ 1`. -/
theorem tendsto_svDplus_trunc {Γ : ℝ → Multiset ℝ} {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)))
    {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Tendsto (fun T : ℝ => svDplus (fun x => psiOneZeroSum (Γ T) x) δ ε y) atTop
      (𝓝 (svDplus Z δ ε y)) := by
  have hεy : 0 < ε * y := mul_pos hε0 hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ + ε) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ) * y := by nlinarith
  have p3 : 2 ≤ y := by nlinarith
  exact ((((hZ _ p1).sub (hZ _ p2)).sub (hZ _ p3)).add (hZ _ h2)).div_const (ε * y)

/-- The same for `D₋`. -/
theorem tendsto_svDminus_trunc {Γ : ℝ → Multiset ℝ} {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)))
    {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Tendsto (fun T : ℝ => svDminus (fun x => psiOneZeroSum (Γ T) x) δ ε y) atTop
      (𝓝 (svDminus Z δ ε y)) := by
  have hεy : 0 < ε * y := mul_pos hε0 hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ - ε) * y := by nlinarith
  have p3 : 2 ≤ (1 + ε) * y := by nlinarith
  have p4 : 2 ≤ y := by nlinarith
  exact ((((hZ _ p1).sub (hZ _ p2)).sub (hZ _ p3)).add (hZ _ p4)).div_const (ε * y)

/-! ## Dominated convergence on a block -/

/-- **Dominated convergence on a block.** If each `G n` is measurable, `|G n y| ≤ M` and
`G n y → g y` for `y ∈ (Y, 2Y]`, and `∫_Y^{2Y} (G n)² ≤ B` for every `n`, then `g²` is interval
integrable on `[Y, 2Y]` and `∫_Y^{2Y} g² ≤ B`. -/
theorem block_sq_limit {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {Y M B : ℝ} (hY : 0 < Y)
    (hG : ∀ n, Measurable (G n)) (hbd : ∀ n, ∀ y ∈ Ioc Y (2 * Y), |G n y| ≤ M)
    (hlim : ∀ y ∈ Ioc Y (2 * Y), Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    (hB : ∀ n, ∫ y in Y..2 * Y, G n y ^ 2 ≤ B) :
    IntervalIntegrable (fun y => g y ^ 2) volume Y (2 * Y) ∧ ∫ y in Y..2 * Y, g y ^ 2 ≤ B := by
  have hYY : Y ≤ 2 * Y := by linarith
  have hI : Ι Y (2 * Y) = Ioc Y (2 * Y) := uIoc_of_le hYY
  have hsq : ∀ n, ∀ y ∈ Ioc Y (2 * Y), ‖G n y ^ 2‖ ≤ M ^ 2 := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd n y hy) 2
  have hlim2 : ∀ y ∈ Ioc Y (2 * Y), Tendsto (fun n => G n y ^ 2) atTop (𝓝 (g y ^ 2)) :=
    fun y hy => (hlim y hy).pow 2
  have hmeasn : ∀ n, AEStronglyMeasurable (fun y => G n y ^ 2) (volume.restrict (Ι Y (2 * Y))) :=
    fun n => ((hG n).pow_const 2).aestronglyMeasurable
  have hT : Tendsto (fun n => ∫ y in Y..2 * Y, G n y ^ 2) atTop
      (𝓝 (∫ y in Y..2 * Y, g y ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
      (Eventually.of_forall hmeasn) (Eventually.of_forall fun n => ae_of_all _ fun y hy => ?_)
      intervalIntegrable_const (ae_of_all _ fun y hy => ?_)
    · rw [hI] at hy
      exact hsq n y hy
    · rw [hI] at hy
      exact hlim2 y hy
  refine ⟨?_, le_of_tendsto' hT hB⟩
  have hmeas : AEStronglyMeasurable (fun y => g y ^ 2) (volume.restrict (Ι Y (2 * Y))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeasn ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun y hy => ?_
    rw [hI] at hy
    exact hlim2 y hy
  refine IntervalIntegrable.mono_fun' (g := fun _ => M ^ 2) intervalIntegrable_const hmeas ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun y hy => ?_
  rw [hI] at hy
  exact le_of_tendsto' (hlim2 y hy).norm fun n => hsq n y hy

/-! ## SV3d: the block bound for the full zero sum -/

/-- **SV3d.** For zero data `Γ` and `Z(x) = lim_{T→∞} psiOneZeroSum (Γ T) x` for `x ≥ 2`, there is
`K ≥ 0` such that for `0 < δ ≤ 1`, `0 < ε ≤ δ`, `ε ≤ 1/2` and `Y ≥ 4`, `(D±Z)²` is interval integrable
on `[Y, 2Y]` and `∫_Y^{2Y} (D±Z(y))² dy ≤ K δY² log²(4/δ)`. No hypothesis about ζ beyond the
convergence `hZ`. Under RH `hZ` holds by `psiOneZeroSum_converges`; the truncations also converge
without RH, since `∑ γ⁻² < ∞`, but that is not proved here. -/
theorem sv3d_block (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ε Y : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ δ → ε ≤ 1 / 2 → 4 ≤ Y →
      (IntervalIntegrable (fun y => svDplus Z δ ε y ^ 2) volume Y (2 * Y) ∧
        ∫ y in Y..2 * Y, svDplus Z δ ε y ^ 2 ≤ K * δ * Y ^ 2 * Real.log (4 / δ) ^ 2) ∧
      (IntervalIntegrable (fun y => svDminus Z δ ε y ^ 2) volume Y (2 * Y) ∧
        ∫ y in Y..2 * Y, svDminus Z δ ε y ^ 2 ≤ K * δ * Y ^ 2 * Real.log (4 / δ) ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := sq_block_zeroData_uniform Γ hΓ
  obtain ⟨C₀, hC₀⟩ := localZeroCount_holds Γ hΓ
  have hC0 : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  have hcount : ∀ T u : ℝ, (blockCount (Γ T) u : ℝ) ≤ max C₀ 0 * Real.log (|u| + 2) := by
    intro T u
    refine (hC₀ T u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.log_nonneg (by linarith [abs_nonneg u])
  refine ⟨K, hK0, fun δ ε Y hδ0 hδ1 hε0 hεδ hε1 hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hc : 0 ≤ 128 / ε * (32 * max C₀ 0 * Real.log 2) :=
    mul_nonneg (div_nonneg (by norm_num) hε0.le)
      (mul_nonneg (mul_nonneg (by norm_num) hC0) (Real.log_nonneg (by norm_num)))
  have hroot : ∀ y ∈ Ioc Y (2 * Y), 0 < y ∧ 2 ≤ (1 - ε) * y ∧
      2 * Real.sqrt y * (128 / ε) * (32 * max C₀ 0 * Real.log 2) ≤
        2 * Real.sqrt (2 * Y) * (128 / ε) * (32 * max C₀ 0 * Real.log 2) := by
    intro y hy
    have hy0 : 0 < y := hY0.trans hy.1
    have hq : 0 ≤ (1 / 2 - ε) * y := mul_nonneg (by linarith) hy0.le
    refine ⟨hy0, by nlinarith [hy.1], ?_⟩
    have hs : Real.sqrt y ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hy.2
    calc 2 * Real.sqrt y * (128 / ε) * (32 * max C₀ 0 * Real.log 2)
        = 2 * Real.sqrt y * (128 / ε * (32 * max C₀ 0 * Real.log 2)) := by ring
      _ ≤ 2 * Real.sqrt (2 * Y) * (128 / ε * (32 * max C₀ 0 * Real.log 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hc
      _ = 2 * Real.sqrt (2 * Y) * (128 / ε) * (32 * max C₀ 0 * Real.log 2) := by ring
  refine ⟨block_sq_limit
      (G := fun n y => svDplus (fun x => psiOneZeroSum (Γ (n : ℝ)) x) δ ε y)
      (g := fun y => svDplus Z δ ε y) hY0
      (fun n => measurable_svDplus (measurable_psiOneZeroSum (Γ (n : ℝ))) δ ε)
      (fun n y hy => (abs_svDplus_zeroSum_le (Γ (n : ℝ)) hC0 (hcount n) hδ0.le hδ1 hε0 hε1
        (hroot y hy).1).trans (hroot y hy).2.2)
      (fun y hy => (tendsto_svDplus_trunc hZ hδ0.le hε0 (hroot y hy).1
        (hroot y hy).2.1).comp tendsto_natCast_atTop_atTop)
      (fun n => (hK n δ ε Y hδ0 hδ1 hε0 hεδ hε1 hY0).1),
    block_sq_limit
      (G := fun n y => svDminus (fun x => psiOneZeroSum (Γ (n : ℝ)) x) δ ε y)
      (g := fun y => svDminus Z δ ε y) hY0
      (fun n => measurable_svDminus (measurable_psiOneZeroSum (Γ (n : ℝ))) δ ε)
      (fun n y hy => (abs_svDminus_zeroSum_le (Γ (n : ℝ)) hC0 (hcount n) hδ0.le hδ1 hε0 hε1
        (hroot y hy).1).trans (hroot y hy).2.2)
      (fun y hy => (tendsto_svDminus_trunc hZ hδ0.le hε0 (hroot y hy).1
        (hroot y hy).2.1).comp tendsto_natCast_atTop_atTop)
      (fun n => (hK n δ ε Y hδ0 hδ1 hε0 hεδ hε1 hY0).2)⟩

/-! ## SV4 on one block -/

/-- `√(δ/Y) ≤ δ` when `0 < δ`, `Y > 0` and `δY ≥ 1`. -/
theorem sqrt_div_le_self {δ Y : ℝ} (hδ0 : 0 < δ) (hY0 : 0 < Y) (hδY : 1 ≤ δ * Y) :
    Real.sqrt (δ / Y) ≤ δ := by
  have h1 : δ / Y ≤ δ ^ 2 := by
    rw [div_le_iff₀ hY0]
    nlinarith
  calc Real.sqrt (δ / Y) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt h1
    _ = δ := Real.sqrt_sq hδ0.le

/-- `y ↦ (ψ((1+δ)y) - ψ(y) - δy)²` is measurable (`ψ` is monotone). -/
theorem measurable_svDelta_sq (δ : ℝ) :
    Measurable fun y : ℝ => (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 := by
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have h1 : Measurable fun y : ℝ => Chebyshev.psi ((1 + δ) * y) := hψ.comp (measurable_const_mul _)
  have h3 : Measurable fun y : ℝ => δ * y := measurable_const_mul _
  exact ((h1.sub hψ).sub h3).pow_const 2

/-- `1 ≤ log²(4/δ)` for `0 < δ ≤ 1`. -/
theorem one_le_log_four_div_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ Real.log (4 / δ) ^ 2 := by
  have h4 : 4 ≤ 4 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hl : 1 < Real.log (4 / δ) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) h4)
  nlinarith

/-- **SV4 on one block**, under RH: there is `C ≥ 0` such that for `0 < δ ≤ 1`, `Y ≥ 4` and
`δY ≥ 1`, with `Δ(y) = ψ((1+δ)y) - ψ(y) - δy`, `Δ²` is interval integrable on `[Y, 2Y]` and
`∫_Y^{2Y} Δ(y)² dy ≤ C δY² log²(4/δ)`. -/
theorem sv4_block (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ Y : ℝ, 0 < δ → δ ≤ 1 → 4 ≤ Y → 1 ≤ δ * Y →
      IntervalIntegrable (fun y => (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2)
          volume Y (2 * Y) ∧
        ∫ y in Y..2 * Y, (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
          C * δ * Y ^ 2 * Real.log (4 / δ) ^ 2 := by
  choose Γ hΓ using (zeroDataExists : ∀ T : ℝ, ∃ Γ : Multiset ℝ, IsCriticalOrdinates T Γ)
  choose! Z hZ using fun x (hx : 0 < x) => psiOneZeroSum_converges hRH hΓ hx
  have hZ2 : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)) :=
    fun x hx => hZ x (by linarith)
  obtain ⟨K, hK0, hK⟩ := sv3d_block Γ hΓ hZ2
  obtain ⟨C₁, hC₁0, hC₁⟩ := sq_svDplus_leftR_block
  obtain ⟨C₂, hC₂0, hC₂⟩ := sq_svDminus_leftR_block
  refine ⟨5 * (4 + C₁ + C₂ + 2 * K), mul_nonneg (by norm_num) (by linarith),
    fun δ Y hδ0 hδ1 hY hδY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hYY : Y ≤ 2 * Y := by linarith
  obtain ⟨hε0, hε1⟩ := sqrt_div_mem hδ0 hδ1 hY
  have hεδ := sqrt_div_le_self hδ0 hY0 hδY
  obtain ⟨⟨hIP, hP⟩, ⟨hIM, hM⟩⟩ := hK δ (Real.sqrt (δ / Y)) Y hδ0 hδ1 hε0 hεδ hε1 hY
  have hpt : ∀ y ∈ Icc Y (2 * Y),
      (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
        5 * ((4 + C₁ + C₂) * (δ * Y) + svDplus Z δ (Real.sqrt (δ / Y)) y ^ 2 +
          svDminus Z δ (Real.sqrt (δ / Y)) y ^ 2) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hq : 0 ≤ (1 / 2 - Real.sqrt (δ / Y)) * y := mul_nonneg (by linarith) hy0.le
    have h2 : 2 ≤ (1 - Real.sqrt (δ / Y)) * y := by nlinarith [hy.1]
    have hsq := sv_delta_sq_le (κ := (deriv riemannZeta 0 / riemannZeta 0).re)
      (fun x hx => psiOne_exact_re hRH hΓ hx (hZ2 x hx)) hδ0.le hε0 hy0 h2
    have hR1 := hC₁ δ Y y hδ0 hδ1 hY hδY hy.1
    have hR2 := hC₂ δ Y y hδ0 hδ1 hY hδY hy.1
    have he : Real.sqrt (δ / Y) ^ 2 = δ / Y := Real.sq_sqrt (div_pos hδ0 hY0).le
    have hyy : y ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    have hεy : (Real.sqrt (δ / Y) * y) ^ 2 ≤ 4 * (δ * Y) := by
      calc (Real.sqrt (δ / Y) * y) ^ 2 = Real.sqrt (δ / Y) ^ 2 * y ^ 2 := by ring
        _ = δ / Y * y ^ 2 := by rw [he]
        _ ≤ δ / Y * (2 * Y) ^ 2 := mul_le_mul_of_nonneg_left hyy (div_pos hδ0 hY0).le
        _ = 4 * (δ * Y) := by rw [div_mul_eq_mul_div, div_eq_iff hY0.ne']; ring
    linarith
  have hIg : IntervalIntegrable (fun y => 5 * ((4 + C₁ + C₂) * (δ * Y) +
      svDplus Z δ (Real.sqrt (δ / Y)) y ^ 2 + svDminus Z δ (Real.sqrt (δ / Y)) y ^ 2))
      volume Y (2 * Y) :=
    (((intervalIntegrable_const (c := (4 + C₁ + C₂) * (δ * Y))).add hIP).add hIM).const_mul 5
  have hIΔ : IntervalIntegrable
      (fun y => (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2) volume Y (2 * Y) := by
    refine IntervalIntegrable.mono_fun' hIg (measurable_svDelta_sq δ).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le hYY] at hy
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt y (Ioc_subset_Icc_self hy))
  refine ⟨hIΔ, ?_⟩
  have hmono := intervalIntegral.integral_mono_on hYY hIΔ hIg hpt
  have hcalc : ∫ y in Y..2 * Y, 5 * ((4 + C₁ + C₂) * (δ * Y) +
      svDplus Z δ (Real.sqrt (δ / Y)) y ^ 2 + svDminus Z δ (Real.sqrt (δ / Y)) y ^ 2) =
      5 * ((2 * Y - Y) * ((4 + C₁ + C₂) * (δ * Y)) +
        (∫ y in Y..2 * Y, svDplus Z δ (Real.sqrt (δ / Y)) y ^ 2) +
        ∫ y in Y..2 * Y, svDminus Z δ (Real.sqrt (δ / Y)) y ^ 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((intervalIntegrable_const (c := (4 + C₁ + C₂) * (δ * Y))).add hIP) hIM,
      intervalIntegral.integral_add (intervalIntegrable_const (c := (4 + C₁ + C₂) * (δ * Y))) hIP,
      intervalIntegral.integral_const, smul_eq_mul]
  have hL := one_le_log_four_div_sq hδ0 hδ1
  have hA0 : 0 ≤ (4 + C₁ + C₂) * (δ * Y ^ 2) := mul_nonneg (by linarith) (mul_nonneg hδ0.le (sq_nonneg Y))
  have hA : (4 + C₁ + C₂) * (δ * Y ^ 2) ≤ (4 + C₁ + C₂) * (δ * Y ^ 2) * Real.log (4 / δ) ^ 2 :=
    le_mul_of_one_le_right hA0 hL
  rw [hcalc] at hmono
  linarith [hmono, hP, hM, hA]

end MPCClean

#print axioms MPCClean.measurable_psiOneZeroTerm
#print axioms MPCClean.measurable_psiOneZeroSum
#print axioms MPCClean.measurable_svDplus
#print axioms MPCClean.measurable_svDminus
#print axioms MPCClean.norm_cpow_critPt
#print axioms MPCClean.abs_two_re_cpow_le
#print axioms MPCClean.abs_svDplus_zeroSum_le
#print axioms MPCClean.abs_svDminus_zeroSum_le
#print axioms MPCClean.tendsto_svDplus_trunc
#print axioms MPCClean.tendsto_svDminus_trunc
#print axioms MPCClean.block_sq_limit
#print axioms MPCClean.sv3d_block
#print axioms MPCClean.sqrt_div_le_self
#print axioms MPCClean.measurable_svDelta_sq
#print axioms MPCClean.one_le_log_four_div_sq
#print axioms MPCClean.sv4_block
