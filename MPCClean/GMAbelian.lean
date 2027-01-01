import Mathlib
import MPCClean.GMFejerToVar
import MPCClean.FejerAssembly
import MPCClean.FejerCrude
import MPCClean.FejerSandwich
import MPCClean.FejerKernel
import MPCClean.ZetaGrowth

/-!
# Angle 16 step 9 (run 74): T1, the Abelian step (`GMAbelianStatement`)

Run 70 split `GMThm7DirectStatement` (Goldston's notes, arXiv math/0412313, Theorem 7 part 1;
Goldston–Montgomery 1987) into T1–T4; run 73 proved T2–T3 (`gmFejerToVar_holds`). This file proves
T1: under RH, for `0 < B₁ ≤ B₂ ≤ 1`, `Thm7Hyp B₁ B₂` gives `FejerAsympOn B₁ B₂`
(`gmAbelian_holds`). So `GMThm7DirectStatement` is a theorem under RH (`gmThm7Direct_holds`), and
the converse of the backbone rests on `MontgomerySmallAlphaStatement` alone
(`avgPairHyp_of_fNearOne_small`).

Write `K(t) = (sin κt/t)²` (`fejerKer κ`), `g = f_X = 4|Z(X, ·)|²` (`montF Z`),
`G(t) = ∫₀ᵗ g` and `ℓ = log(1/κ)`.

* **A1, the ζ side** (`abel_A1`). From `Thm7Hyp` and G1 (`truncation_holds`), with
  `montgomeryF (Γ t) t (log X/log t) = (t/2π · log t)⁻¹ pairSumW (Γ t) (log X)`
  (`montgomeryF_eq_pairSumW`) and `G(t) = 4∫₀ᵗ |Z|²`: for every `ε' > 0` and all large `X`,
  `|G(t) - t log t| ≤ ε' t log t` on `X^(B₁) (log X)^(-3) ≤ t ≤ X^(B₂) (log X)^3`
  (the algebra is `abel_A1_alg`: G1's error `C log³ t` is `o(t log t)`).
* **A2, the Abelian lemma** (`abel_fejer_bound`, no hypothesis about `ζ`). For `g` with
  `0 ≤ g(t) ≤ C log²(t + 2)` (`LogSqBounded`) and `|G(t) - t log t| ≤ ε' t log t` on `[A, Q]`,
  where `1 ≤ A ≤ B ≤ Q`, `κA ≤ 1 ≤ κB`, the Fejér integral is split at `A` and `B`:
  - head `(0, A]`: `0 ≤ ∫ K g ≤ κ² G(A)` (`abel_head`);
  - middle `[A, B]`: integration by parts for absolutely continuous functions
    (`abel_ibp`, from Mathlib's `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`)
    with `H(s) = ∫_A^s (g - (log + 1)) = E(s) - E(A)`, `E(t) = G(t) - t log t`, so
    `|H(s)| ≤ 2ε' s log s` (`abel_H_bound`); the kernel derivative obeys
    `|K'(s)| ≤ 8κ²/(s(1 + κs))` (`abs_abelKerDeriv_le`), so the remainder is at most
    `2ε' log B/B + 16 ε' κ log B log(1 + κB)` (`abel_middle_bound`);
  - main term: `∫_A^B K (log t + 1) = ℓ ∫_A^B K + ∫_A^B K (log κt + 1)`, with
    `πκ/2 - κ²A - 1/B ≤ ∫_A^B K ≤ πκ/2` (`abel_kernel_mass`) and
    `|log κt + 1| ≤ 1 + log(1/(κA)) + log(κB)` on `[A, B]` (`abel_main_term`);
  - tail `(B, ∞)`: positivity, `K ≤ t⁻²`, integration by parts for `t⁻²` against `G` on `[B, Q]`
    (`abel_tail_interval`) and the crude bound beyond `Q` (`abel_tail_crude`).
  The positive majorant `t⁻²` on the tail is what removes the `log(κB)` loss that integration by
  parts alone would give: the cut `B = N/κ` has `N = 1/η` fixed.
* **Parameters** (`gmAbelian_holds`). `η = min(ε, 1)/20`, `N = 1/η`,
  `ε' = η/(4 + 32 log(1 + N))`, `A = (log X)^(-2)/κ`, `B = N/κ`, `Q = X^(B₂) (log X)^3`.
  On `X^(-B₂) (log X)⁻¹ ≤ κ ≤ X^(-B₁)`: `[A, Q]` lies in A1's range, `κQ ≥ (log X)²` and
  `ℓ ≥ B₁ log X`, and the error is at most `20 η κ ℓ ≤ ε κ ℓ` (`abel_err_le`).

This is the classical Abelian direction of Goldston–Montgomery (Goldston's notes, Theorem 7 and
§9, where this direction is the one that uses an Abelian theorem). A2 is in substance
Goldston–Montgomery 1987, Lemma 2, as cited by Chan (arXiv math/0206292, Lemma 3.2, which states a
windowed form with explicit rates and secondary terms); A1 is Goldston's eq. (4.4) with the
definition of `F`. What is not in the sources is this exact bookkeeping (qualitative error, this
`κ`-range, explicit cut points). `B₂ ≤ 1` is used only for `log Q ≤ 4 log X`. Nothing here bears
on whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real Interval

namespace MPCClean

/-! ## Elementary helpers -/

theorem ab_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

theorem abel_disj (a b : ℝ) : Disjoint (Ioc a b) (Ioi b) :=
  Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2))

/-- `[A, B] ⊆ ℝ \ {0}` for `0 < A ≤ B`. -/
theorem abel_uIcc_ne {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : ∀ x ∈ uIcc A B, x ≠ 0 := by
  intro x hx
  rw [uIcc_of_le hAB] at hx
  exact (hA.trans_le hx.1).ne'

theorem abel_uIcc_sub {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : uIcc A B ⊆ {0}ᶜ := fun x hx =>
  Set.mem_compl_singleton_iff.mpr (abel_uIcc_ne hA hAB x hx)

/-- Under the growth condition, `f` is interval integrable on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem logSq_intervalIntegrable {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (logSq_integrableOn_Ioc hf b).mono_set (Ioc_subset_Ioc_left ha)

/-- `t ↦ log t + 1` is continuous on `[A, B]` for `0 < A ≤ B`. -/
theorem abel_continuousOn_logAdd {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ContinuousOn (fun t => Real.log t + 1) (uIcc A B) := by
  intro t ht
  have ht0 : t ≠ 0 := abel_uIcc_ne hA hAB t ht
  have h : ContinuousAt (fun t => Real.log t + 1) t := by
    first
    | exact (Real.continuousAt_log ht0).add continuousAt_const
    | fun_prop (disch := assumption)
  exact h.continuousWithinAt

/-! ## The kernel derivative -/

/-- `K'(t)` for `K(t) = (sin κt/t)²`. -/
noncomputable def abelKerDeriv (κ t : ℝ) : ℝ :=
  2 * κ * Real.sin (κ * t) * Real.cos (κ * t) / t ^ 2 - 2 * Real.sin (κ * t) ^ 2 / t ^ 3

theorem fejerKer_eq_mul (κ : ℝ) :
    fejerKer κ = fun t => Real.sin (κ * t) / t * (Real.sin (κ * t) / t) := by
  funext t
  unfold fejerKer
  ring

/-- `K` is differentiable away from `0`, with derivative `abelKerDeriv`. -/
theorem hasDerivAt_fejerKer_t (κ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fejerKer κ) (abelKerDeriv κ t) t := by
  have h0 : HasDerivAt (fun s : ℝ => κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (κ * s)) (Real.cos (κ * t) * κ) t := h0.sin
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (κ * s) / s)
      ((Real.cos (κ * t) * κ * t - Real.sin (κ * t) * 1) / t ^ 2) t :=
    h1.fun_div (hasDerivAt_id' t) ht
  have h3 := h2.fun_mul h2
  rw [fejerKer_eq_mul]
  convert h3 using 1
  unfold abelKerDeriv
  field_simp
  try ring

/-- `K` is `C¹` on `[A, B]` for `0 < A ≤ B`. -/
theorem contDiffOn_fejerKer (κ : ℝ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ContDiffOn ℝ 1 (fejerKer κ) (uIcc A B) := by
  have hne := abel_uIcc_ne hA hAB
  have hs : ContDiffOn ℝ 1 (fun t : ℝ => Real.sin (κ * t)) (uIcc A B) := by
    have h : ContDiff ℝ 1 (fun t : ℝ => Real.sin (κ * t)) := by fun_prop
    exact h.contDiffOn
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc A B) := by
    first
    | exact contDiffOn_id.fun_inv hne
    | exact contDiffOn_id.inv hne
  have hu : ContDiffOn ℝ 1 (fun t : ℝ => Real.sin (κ * t) * t⁻¹) (uIcc A B) := hs.mul hi
  have hv := hu.pow 2
  refine hv.congr (fun x _ => ?_)
  unfold fejerKer
  rw [div_eq_mul_inv]

/-- The pointwise inequality behind the derivative bound: for `0 ≤ y ≤ min(1, x)`,
`(2xy + 2y²)(1 + x) ≤ 8x²`. -/
theorem abel_key_ineq {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hyx : y ≤ x) :
    (2 * x * y + 2 * y ^ 2) * (1 + x) ≤ 8 * x ^ 2 := by
  rcases le_total x 1 with h | h
  · have h1 : 2 * x * y + 2 * y ^ 2 ≤ 4 * x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hyx hx, mul_le_mul hyx hyx hy0 hx]
    have h2 : 4 * x ^ 2 * (1 + x) ≤ 8 * x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
    calc (2 * x * y + 2 * y ^ 2) * (1 + x) ≤ 4 * x ^ 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ 8 * x ^ 2 := h2
  · have h1 : 2 * x * y + 2 * y ^ 2 ≤ 4 * x := by
      nlinarith [mul_le_mul_of_nonneg_left hy1 hx, mul_le_mul hy1 hy1 hy0 zero_le_one]
    have h2 : 4 * x * (1 + x) ≤ 8 * x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h hx]
    calc (2 * x * y + 2 * y ^ 2) * (1 + x) ≤ 4 * x * (1 + x) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ 8 * x ^ 2 := h2

/-- **The derivative bound**: `|K'(t)| ≤ 8κ²/(t(1 + κt))` for `κ ≥ 0`, `t > 0`
(`≤ 4κ²/t` for `κt ≤ 1` and `≤ 4κ/t²` for `κt ≥ 1`). -/
theorem abs_abelKerDeriv_le {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) :
    |abelKerDeriv κ t| ≤ 8 * κ ^ 2 / (t * (1 + κ * t)) := by
  have hx0 : 0 ≤ κ * t := mul_nonneg hκ ht.le
  have hs1 : |Real.sin (κ * t)| ≤ 1 := Real.abs_sin_le_one _
  have hc1 : |Real.cos (κ * t)| ≤ 1 := Real.abs_cos_le_one _
  have hsx : |Real.sin (κ * t)| ≤ κ * t := by
    have h := sq_le_sq.mp (sin_sq_le_sq_self (κ * t))
    rwa [abs_of_nonneg hx0] at h
  have hkey := abel_key_ineq hx0 (abs_nonneg _) hs1 hsx
  have ht0 : t ≠ 0 := ht.ne'
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have h1x : 0 < 1 + κ * t := by linarith
  have h1x' : 1 + κ * t ≠ 0 := h1x.ne'
  have hD : abelKerDeriv κ t
      = (2 * (κ * t) * Real.sin (κ * t) * Real.cos (κ * t) - 2 * Real.sin (κ * t) ^ 2)
        / t ^ 3 := by
    unfold abelKerDeriv
    field_simp
    try ring
  have hR : 8 * κ ^ 2 / (t * (1 + κ * t)) = 8 * (κ * t) ^ 2 / (t ^ 3 * (1 + κ * t)) := by
    field_simp
    try ring
  have hnum : |2 * (κ * t) * Real.sin (κ * t) * Real.cos (κ * t) - 2 * Real.sin (κ * t) ^ 2|
      ≤ 2 * (κ * t) * |Real.sin (κ * t)| + 2 * |Real.sin (κ * t)| ^ 2 := by
    have e1 : |2 * (κ * t) * Real.sin (κ * t) * Real.cos (κ * t)|
        = 2 * (κ * t) * (|Real.sin (κ * t)| * |Real.cos (κ * t)|) := by
      rw [abs_mul (2 * (κ * t) * Real.sin (κ * t)), abs_mul (2 * (κ * t)), abs_mul 2,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx0]
      ring
    have e2 : |2 * Real.sin (κ * t) ^ 2| = 2 * |Real.sin (κ * t)| ^ 2 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : |Real.sin (κ * t)| * |Real.cos (κ * t)| ≤ |Real.sin (κ * t)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc1
    have h4 : 2 * (κ * t) * (|Real.sin (κ * t)| * |Real.cos (κ * t)|)
        ≤ 2 * (κ * t) * |Real.sin (κ * t)| :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 := ab_abs_sub (2 * (κ * t) * Real.sin (κ * t) * Real.cos (κ * t))
      (2 * Real.sin (κ * t) ^ 2)
    rw [e1, e2] at h5
    linarith
  rw [hD, hR, abs_div, abs_of_pos ht3, div_le_div_iff₀ ht3 (mul_pos ht3 h1x)]
  calc |2 * (κ * t) * Real.sin (κ * t) * Real.cos (κ * t) - 2 * Real.sin (κ * t) ^ 2|
        * (t ^ 3 * (1 + κ * t))
      ≤ (2 * (κ * t) * |Real.sin (κ * t)| + 2 * |Real.sin (κ * t)| ^ 2)
        * (t ^ 3 * (1 + κ * t)) :=
        mul_le_mul_of_nonneg_right hnum (mul_pos ht3 h1x).le
    _ = ((2 * (κ * t) * |Real.sin (κ * t)| + 2 * |Real.sin (κ * t)| ^ 2) * (1 + κ * t))
        * t ^ 3 := by ring
    _ ≤ 8 * (κ * t) ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_right hkey ht3.le

/-! ## Integration by parts against a primitive -/

/-- **Integration by parts against the primitive of an integrable function**: for `φ` of class
`C¹` on `[A, B]` with derivative `φ'` and `h` integrable on `[A, B]`,
`∫_A^B φ h = φ(B) ∫_A^B h - ∫_A^B φ'(s) (∫_A^s h) ds`. From Mathlib's integration by parts for
absolutely continuous functions (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`)
and the Lebesgue differentiation theorem for the primitive. -/
theorem abel_ibp {φ φ' h : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hφc : ContDiffOn ℝ 1 φ (uIcc A B))
    (hφ' : ∀ t ∈ uIcc A B, HasDerivAt φ (φ' t) t)
    (hh : IntervalIntegrable h volume A B) :
    ∫ t in A..B, φ t * h t
      = φ B * (∫ t in A..B, h t) - ∫ s in A..B, φ' s * (∫ t in A..s, h t) := by
  have hAC1 : AbsolutelyContinuousOnInterval φ A B := hφc.absolutelyContinuousOnInterval
  have hA : A ∈ uIcc A B := left_mem_uIcc
  have hAC2 : AbsolutelyContinuousOnInterval (fun x => ∫ v in A..x, h v) A B :=
    hh.absolutelyContinuousOnInterval_intervalIntegral hA
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hAC1 hAC2
  have hderivH : ∀ᵐ x, x ∈ Ι A B →
      φ x * deriv (fun x => ∫ v in A..x, h v) x = φ x * h x := by
    filter_upwards [hh.ae_hasDerivAt_integral] with x hx hxI
    have hxc : x ∈ uIcc A B := uIoc_subset_uIcc hxI
    rw [(hx hxc A hA).deriv]
  have h1 : ∫ x in A..B, φ x * deriv (fun x => ∫ v in A..x, h v) x = ∫ x in A..B, φ x * h x :=
    intervalIntegral.integral_congr_ae hderivH
  have h2 : ∫ x in A..B, deriv φ x * (∫ v in A..x, h v)
      = ∫ x in A..B, φ' x * (∫ v in A..x, h v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    show deriv φ x * (∫ v in A..x, h v) = φ' x * (∫ v in A..x, h v)
    rw [(hφ' x hx).deriv]
  rw [h1, h2] at hibp
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  exact hibp

/-! ## The head `(0, A]` -/

/-- **Head**: `0 ≤ ∫_{(0,A]} K g ≤ κ² G(A)`. -/
theorem abel_head {C₀ κ A : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hA : 0 ≤ A) :
    0 ≤ ∫ t in Ioc 0 A, fejerKer κ t * g t ∧
      ∫ t in Ioc 0 A, fejerKer κ t * g t ≤ κ ^ 2 * ∫ t in (0 : ℝ)..A, g t := by
  have hI : IntegrableOn (fun t => fejerKer κ t * g t) (Ioc 0 A) :=
    (fejer_integrableOn hg κ).mono_set Ioc_subset_Ioi_self
  have hgI := logSq_integrableOn_Ioc hg A
  have hgb := hg.2
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc
      (fun t ht => mul_nonneg (fejerKer_nonneg κ t) (hgb t ht.1.le).1)
  · rw [intervalIntegral.integral_of_le hA, ← integral_const_mul]
    exact setIntegral_mono_on hI (Integrable.const_mul hgI _) measurableSet_Ioc
      (fun t ht => mul_le_mul_of_nonneg_right (fejerKer_le_sq κ t) (hgb t ht.1.le).1)

/-! ## The main term on `[A, B]` -/

/-- **Kernel mass on `[A, B]`**: `πκ/2 - κ²A - 1/B ≤ ∫_A^B K ≤ πκ/2`. -/
theorem abel_kernel_mass {κ A B : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hAB : A ≤ B) :
    π / 2 * κ - κ ^ 2 * A - 1 / B ≤ ∫ t in A..B, fejerKer κ t ∧
      ∫ t in A..B, fejerKer κ t ≤ π / 2 * κ := by
  have hB : 0 < B := hA.trans_le hAB
  have hadd : (∫ t in (0 : ℝ)..A, fejerKer κ t) + ∫ t in A..B, fejerKer κ t
      = ∫ t in (0 : ℝ)..B, fejerKer κ t :=
    intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_fejerKer κ 0 A)
      (intervalIntegrable_fejerKer κ A B)
  have h0A : 0 ≤ ∫ t in (0 : ℝ)..A, fejerKer κ t :=
    intervalIntegral.integral_nonneg hA.le (fun t _ => fejerKer_nonneg κ t)
  have h0A' : ∫ t in (0 : ℝ)..A, fejerKer κ t ≤ κ ^ 2 * A := by
    have h := intervalIntegral.integral_mono_on hA.le (intervalIntegrable_fejerKer κ 0 A)
      (intervalIntegrable_const (c := κ ^ 2)) (fun t _ => fejerKer_le_sq κ t)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  have h0B : ∫ t in (0 : ℝ)..B, fejerKer κ t = ∫ t in Ioc 0 B, fejerKer κ t :=
    intervalIntegral.integral_of_le hB.le
  have hlow := integral_Ioc_fejerKer_ge hκ hB
  have hup : ∫ t in Ioc 0 B, fejerKer κ t ≤ π / 2 * κ := by
    rw [← fejerKernelIntegral_holds κ hκ]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => fejerKer κ t :=
      ae_of_all _ (fun t => fejerKer_nonneg κ t)
    have hsub : Ioc (0 : ℝ) B ≤ᵐ[volume] Ioi (0 : ℝ) :=
      Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
    exact setIntegral_mono_set (integrableOn_fejerKer κ) hnn hsub
  constructor <;> linarith

/-- **Main term on `[A, B]`**: for `0 < κA ≤ 1 ≤ κB`,
`|∫_A^B K (log t + 1) - ℓ ∫_A^B K| ≤ (1 + log(1/(κA)) + log(κB)) ∫_A^B K`, since
`log t + 1 - ℓ = log(κt) + 1` and `log(κA) ≤ log(κt) ≤ log(κB)`. -/
theorem abel_main_term {κ A B : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hAB : A ≤ B) (hκA : κ * A ≤ 1)
    (hκB : 1 ≤ κ * B) :
    |(∫ t in A..B, fejerKer κ t * (Real.log t + 1))
        - Real.log (1 / κ) * ∫ t in A..B, fejerKer κ t|
      ≤ (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * ∫ t in A..B, fejerKer κ t := by
  have hKi : IntervalIntegrable (fejerKer κ) volume A B := intervalIntegrable_fejerKer κ A B
  have hKm : IntervalIntegrable (fun t => fejerKer κ t * (Real.log t + 1)) volume A B :=
    hKi.mul_continuousOn (abel_continuousOn_logAdd hA hAB)
  have e : (∫ t in A..B, fejerKer κ t * (Real.log t + 1))
        - Real.log (1 / κ) * ∫ t in A..B, fejerKer κ t
      = ∫ t in A..B, fejerKer κ t * (Real.log t + 1 - Real.log (1 / κ)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hKm (hKi.const_mul _)]
    congr 1
    funext t
    ring
  rw [e, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hAB
    (Filter.Eventually.of_forall (fun t ht => ?_)) (hKi.const_mul _)
  have ht0 : 0 < t := hA.trans ht.1
  have hlog : Real.log t + 1 - Real.log (1 / κ) = Real.log (κ * t) + 1 := by
    rw [Real.log_mul hκ.ne' ht0.ne', one_div, Real.log_inv]
    ring
  have h1 : Real.log (κ * t) ≤ Real.log (κ * B) :=
    Real.log_le_log (mul_pos hκ ht0) (mul_le_mul_of_nonneg_left ht.2 hκ.le)
  have h2 : Real.log (κ * A) ≤ Real.log (κ * t) :=
    Real.log_le_log (mul_pos hκ hA) (mul_le_mul_of_nonneg_left ht.1.le hκ.le)
  have h3 : Real.log (1 / (κ * A)) = -Real.log (κ * A) := by rw [one_div, Real.log_inv]
  have h4 : 0 ≤ Real.log (κ * B) := Real.log_nonneg hκB
  have h5 : Real.log (κ * A) ≤ 0 := Real.log_nonpos (mul_pos hκ hA).le hκA
  have hb : |Real.log (κ * t) + 1| ≤ 1 + Real.log (1 / (κ * A)) + Real.log (κ * B) := by
    rw [abs_le]
    constructor <;> linarith
  rw [hlog, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKer_nonneg κ t)]
  calc fejerKer κ t * |Real.log (κ * t) + 1|
      ≤ fejerKer κ t * (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) :=
        mul_le_mul_of_nonneg_left hb (fejerKer_nonneg κ t)
    _ = (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * fejerKer κ t := mul_comm _ _

/-! ## The middle `[A, B]`: integration by parts -/

/-- `H(s) = ∫_A^s (g - (log + 1)) = (G(s) - s log s) - (G(A) - A log A)`. -/
theorem abel_H_eq {C₀ : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) {A s : ℝ} (hA : 0 < A)
    (hAs : A ≤ s) :
    ∫ t in A..s, (g t - (Real.log t + 1))
      = ((∫ t in (0 : ℝ)..s, g t) - s * Real.log s)
        - ((∫ t in (0 : ℝ)..A, g t) - A * Real.log A) := by
  have hs : 0 < s := hA.trans_le hAs
  have hm : IntervalIntegrable (fun t => Real.log t + 1) volume A s :=
    (abel_continuousOn_logAdd hA hAs).intervalIntegrable
  have hgA : IntervalIntegrable g volume A s := logSq_intervalIntegrable hg hA.le hAs
  rw [intervalIntegral.integral_sub hgA hm]
  have h1 : ∫ t in A..s, (Real.log t + 1) = s * Real.log s - A * Real.log A := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => t * Real.log t) (f' := fun t => Real.log t + 1)
      (fun t ht => Real.hasDerivAt_mul_log (abel_uIcc_ne hA hAs t ht)) hm
    exact h
  have h2 : ∫ t in A..s, g t = (∫ t in (0 : ℝ)..s, g t) - ∫ t in (0 : ℝ)..A, g t :=
    (intervalIntegral.integral_interval_sub_left (logSq_intervalIntegrable hg le_rfl hs.le)
      (logSq_intervalIntegrable hg le_rfl hA.le)).symm
  rw [h1, h2]
  ring

/-- `|H(s)| ≤ 2ε' s log s` on `[A, Q]`, from `|E| ≤ ε' t log t` at `s` and at `A`. -/
theorem abel_H_bound {C₀ ε' A Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hA1 : 1 ≤ A)
    (hG : ∀ t, A ≤ t → t ≤ Q → |(∫ s in (0 : ℝ)..t, g s) - t * Real.log t| ≤ ε' * t * Real.log t)
    {s : ℝ} (hAs : A ≤ s) (hsQ : s ≤ Q) (hε : 0 ≤ ε') :
    |∫ t in A..s, (g t - (Real.log t + 1))| ≤ 2 * ε' * (s * Real.log s) := by
  rw [abel_H_eq hg (by linarith) hAs]
  have h1 := hG s hAs hsQ
  have h2 := hG A le_rfl (hAs.trans hsQ)
  have hmono : A * Real.log A ≤ s * Real.log s :=
    mul_le_mul hAs (Real.log_le_log (by linarith) hAs) (Real.log_nonneg hA1) (by linarith)
  have h3 : ε' * (A * Real.log A) ≤ ε' * (s * Real.log s) := mul_le_mul_of_nonneg_left hmono hε
  have h4 := ab_abs_sub ((∫ t in (0 : ℝ)..s, g t) - s * Real.log s)
    ((∫ t in (0 : ℝ)..A, g t) - A * Real.log A)
  have e1 : ε' * s * Real.log s = ε' * (s * Real.log s) := by ring
  have e2 : ε' * A * Real.log A = ε' * (A * Real.log A) := by ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- The identity on `[A, B]`: `∫ K g - ∫ K (log + 1) = K(B) H(B) - ∫_A^B K'(s) H(s) ds`. -/
theorem abel_middle_identity {C₀ κ A B : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hA : 0 < A)
    (hAB : A ≤ B) :
    (∫ t in A..B, fejerKer κ t * g t) - ∫ t in A..B, fejerKer κ t * (Real.log t + 1)
      = fejerKer κ B * (∫ t in A..B, (g t - (Real.log t + 1)))
        - ∫ s in A..B, abelKerDeriv κ s * (∫ t in A..s, (g t - (Real.log t + 1))) := by
  have hm : IntervalIntegrable (fun t => Real.log t + 1) volume A B :=
    (abel_continuousOn_logAdd hA hAB).intervalIntegrable
  have hgi : IntervalIntegrable g volume A B := logSq_intervalIntegrable hg hA.le hAB
  have hhi : IntervalIntegrable (fun t => g t - (Real.log t + 1)) volume A B := hgi.sub hm
  have hKc : ContinuousOn (fejerKer κ) (uIcc A B) := (contDiffOn_fejerKer κ hA hAB).continuousOn
  have hK1 : IntervalIntegrable (fun t => fejerKer κ t * g t) volume A B :=
    hgi.continuousOn_mul hKc
  have hK2 : IntervalIntegrable (fun t => fejerKer κ t * (Real.log t + 1)) volume A B :=
    hm.continuousOn_mul hKc
  have hibp := abel_ibp (φ := fejerKer κ) (φ' := abelKerDeriv κ) hAB (contDiffOn_fejerKer κ hA hAB)
    (fun t ht => hasDerivAt_fejerKer_t κ (abel_uIcc_ne hA hAB t ht)) hhi
  have e : (∫ t in A..B, fejerKer κ t * g t) - ∫ t in A..B, fejerKer κ t * (Real.log t + 1)
      = ∫ t in A..B, fejerKer κ t * (g t - (Real.log t + 1)) := by
    rw [← intervalIntegral.integral_sub hK1 hK2]
    congr 1
    funext t
    ring
  rw [e]
  exact hibp

/-- **The middle remainder**: `|K(B) H(B) - ∫_A^B K' H| ≤ 2ε' log B/B + 16 ε' κ log B log(1 + κB)`. -/
theorem abel_middle_bound {C₀ ε' κ A B Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hκ : 0 < κ)
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBQ : B ≤ Q) (hε : 0 ≤ ε')
    (hG : ∀ t, A ≤ t → t ≤ Q → |(∫ s in (0 : ℝ)..t, g s) - t * Real.log t| ≤ ε' * t * Real.log t) :
    |fejerKer κ B * (∫ t in A..B, (g t - (Real.log t + 1)))
        - ∫ s in A..B, abelKerDeriv κ s * (∫ t in A..s, (g t - (Real.log t + 1)))|
      ≤ 2 * ε' * Real.log B / B + 16 * ε' * κ * Real.log B * Real.log (1 + κ * B) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hb1 : |fejerKer κ B * (∫ t in A..B, (g t - (Real.log t + 1)))|
      ≤ 2 * ε' * Real.log B / B := by
    rw [abs_mul, abs_of_nonneg (fejerKer_nonneg κ B)]
    have hH := abel_H_bound hg hA1 hG hAB hBQ hε
    have hK := fejerKer_le_inv_sq κ B
    have hc : 0 ≤ 2 * ε' * (B * Real.log B) :=
      mul_nonneg (mul_nonneg (by norm_num) hε) (mul_nonneg hB0.le hlogB)
    calc fejerKer κ B * |∫ t in A..B, (g t - (Real.log t + 1))|
        ≤ 1 / B ^ 2 * (2 * ε' * (B * Real.log B)) :=
          mul_le_mul hK hH (abs_nonneg _) (by positivity)
      _ = 2 * ε' * Real.log B / B := by
          field_simp
          try ring
  have hcB : 0 ≤ 16 * ε' * κ ^ 2 * Real.log B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) (sq_nonneg κ)) hlogB
  have hpos : ∀ s ∈ uIcc A B, 0 < 1 + κ * s := by
    intro s hs
    rw [uIcc_of_le hAB] at hs
    have : 0 ≤ κ * s := mul_nonneg hκ.le (hA0.le.trans hs.1)
    linarith
  have hint : IntervalIntegrable (fun s => 16 * ε' * κ ^ 2 * Real.log B / (1 + κ * s))
      volume A B := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.div₀ continuousOn_const
      ((by fun_prop : Continuous fun s : ℝ => 1 + κ * s).continuousOn)
      (fun s hs => (hpos s hs).ne')
  have hval : ∫ s in A..B, 16 * ε' * κ ^ 2 * Real.log B / (1 + κ * s)
      = 16 * ε' * κ * Real.log B * (Real.log (1 + κ * B) - Real.log (1 + κ * A)) := by
    have hder : ∀ s ∈ uIcc A B, HasDerivAt
        (fun s => 16 * ε' * κ * Real.log B * Real.log (1 + κ * s))
        (16 * ε' * κ ^ 2 * Real.log B / (1 + κ * s)) s := by
      intro s hs
      have hs0 := hpos s hs
      have hd : HasDerivAt (fun s : ℝ => 1 + κ * s) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).const_add 1
      have hs0' : 1 + κ * s ≠ 0 := hs0.ne'
      have h := (hd.log hs0').const_mul (16 * ε' * κ * Real.log B)
      convert h using 1
      field_simp
      try ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have e : 16 * ε' * κ * Real.log B * Real.log (1 + κ * B)
        - 16 * ε' * κ * Real.log B * Real.log (1 + κ * A)
        = 16 * ε' * κ * Real.log B * (Real.log (1 + κ * B) - Real.log (1 + κ * A)) := by ring
    exact h.trans e
  have hb2 : |∫ s in A..B, abelKerDeriv κ s * (∫ t in A..s, (g t - (Real.log t + 1)))|
      ≤ 16 * ε' * κ * Real.log B * Real.log (1 + κ * B) := by
    rw [← Real.norm_eq_abs]
    have hlogA : 0 ≤ Real.log (1 + κ * A) :=
      Real.log_nonneg (by nlinarith [mul_nonneg hκ.le hA0.le])
    have hc : 0 ≤ 16 * ε' * κ * Real.log B :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε) hκ.le) hlogB
    calc ‖∫ s in A..B, abelKerDeriv κ s * (∫ t in A..s, (g t - (Real.log t + 1)))‖
        ≤ ∫ s in A..B, 16 * ε' * κ ^ 2 * Real.log B / (1 + κ * s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hAB
            (Filter.Eventually.of_forall (fun s hs => ?_)) hint
          have hs0 : 0 < s := hA0.trans hs.1
          have hH := abel_H_bound hg hA1 hG hs.1.le (hs.2.trans hBQ) hε
          have hD := abs_abelKerDeriv_le hκ.le hs0
          have hlog : Real.log s ≤ Real.log B := Real.log_le_log hs0 hs.2
          have h1x : 0 < 1 + κ * s := by
            have : 0 ≤ κ * s := mul_nonneg hκ.le hs0.le
            linarith
          have hH' : |∫ t in A..s, (g t - (Real.log t + 1))| ≤ 2 * ε' * (s * Real.log B) :=
            hH.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hs0.le)
              (mul_nonneg (by norm_num) hε))
          rw [Real.norm_eq_abs, abs_mul]
          calc |abelKerDeriv κ s| * |∫ t in A..s, (g t - (Real.log t + 1))|
              ≤ 8 * κ ^ 2 / (s * (1 + κ * s)) * (2 * ε' * (s * Real.log B)) :=
                mul_le_mul hD hH' (abs_nonneg _)
                  (div_nonneg (by positivity) (mul_nonneg hs0.le h1x.le))
            _ = 16 * ε' * κ ^ 2 * Real.log B / (1 + κ * s) := by
                have hs0' : s ≠ 0 := hs0.ne'
                have h1x' : 1 + κ * s ≠ 0 := h1x.ne'
                field_simp
                try ring
      _ = 16 * ε' * κ * Real.log B * (Real.log (1 + κ * B) - Real.log (1 + κ * A)) := hval
      _ ≤ 16 * ε' * κ * Real.log B * Real.log (1 + κ * B) := by
          linarith [mul_nonneg hc hlogA]
  calc _ ≤ |fejerKer κ B * (∫ t in A..B, (g t - (Real.log t + 1)))|
        + |∫ s in A..B, abelKerDeriv κ s * (∫ t in A..s, (g t - (Real.log t + 1)))| :=
        ab_abs_sub _ _
    _ ≤ _ := add_le_add hb1 hb2

/-! ## The tail `(B, ∞)` -/

/-- `d/dt (1/t²) = -2/t³`. -/
theorem hasDerivAt_one_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-2 / t ^ 3) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t))
    (mul_ne_zero ht ht)
  have e : (fun s : ℝ => 1 / s ^ 2) = fun y => 1 / (y * y) := by
    funext y
    rw [sq]
  rw [e]
  convert h using 1
  field_simp
  try ring

theorem contDiffOn_one_div_sq {B Q : ℝ} (hB : 0 < B) (hBQ : B ≤ Q) :
    ContDiffOn ℝ 1 (fun s : ℝ => 1 / s ^ 2) (uIcc B Q) := by
  have hne := abel_uIcc_ne hB hBQ
  have hp : ContDiffOn ℝ 1 (fun t : ℝ => t ^ 2) (uIcc B Q) := contDiffOn_id.pow 2
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => (t ^ 2)⁻¹) (uIcc B Q) := by
    first
    | exact hp.fun_inv (fun x hx => pow_ne_zero 2 (hne x hx))
    | exact hp.inv (fun x hx => pow_ne_zero 2 (hne x hx))
  refine hi.congr (fun x _ => ?_)
  simp only [one_div]

/-- **Tail beyond `Q`**: `t ↦ g(t)/t²` is integrable on `(Q, ∞)` and
`∫_{t>Q} g/t² ≤ C₀ (L² + 2L + 2)/Q` with `L = log(Q + 2)`. -/
theorem abel_tail_crude {C₀ Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hQ : 0 < Q) :
    IntegrableOn (fun t => 1 / t ^ 2 * g t) (Ioi Q) ∧
      ∫ t in Ioi Q, 1 / t ^ 2 * g t
        ≤ C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q := by
  have hC := logSqBounded_C_nonneg hg
  obtain ⟨hgm, hgb⟩ := hg
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (Q + 2) - Real.log Q := ⟨_, rfl⟩
  have hmaj : ∀ t ∈ Ioi Q, 1 / t ^ 2 * g t ≤ C₀ * ((c + Real.log t) ^ 2 / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t := hQ.trans ht
    obtain ⟨h0, h1⟩ := hgb t ht0.le
    have hl : Real.log (t + 2) ≤ c + Real.log t := by
      rw [hc]
      exact log_add_two_le_crude hQ (le_of_lt ht)
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    have hsq : Real.log (t + 2) ^ 2 ≤ (c + Real.log t) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    calc 1 / t ^ 2 * g t ≤ 1 / t ^ 2 * (C₀ * (c + Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hsq hC))
            (by positivity)
      _ = C₀ * ((c + Real.log t) ^ 2 / t ^ 2) := by ring
  have hint : IntegrableOn (fun t => C₀ * ((c + Real.log t) ^ 2 / t ^ 2)) (Ioi Q) :=
    Integrable.const_mul (crude_integrableOn_log_sq hQ c) C₀
  have hmeas : Measurable fun t : ℝ => 1 / t ^ 2 * g t := by
    first
    | fun_prop
    | exact (measurable_const.div (measurable_id.pow_const 2)).mul hgm
  have hI : IntegrableOn (fun t => 1 / t ^ 2 * g t) (Ioi Q) := by
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht0 : 0 < t := hQ.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hgb t ht0.le).1)]
    exact hmaj t ht
  refine ⟨hI, ?_⟩
  have hcQ : c + Real.log Q = Real.log (Q + 2) := by
    rw [hc]
    ring
  calc ∫ t in Ioi Q, 1 / t ^ 2 * g t
      ≤ ∫ t in Ioi Q, C₀ * ((c + Real.log t) ^ 2 / t ^ 2) :=
        setIntegral_mono_on hI hint measurableSet_Ioi hmaj
    _ = C₀ * ∫ t in Ioi Q, (c + Real.log t) ^ 2 / t ^ 2 := integral_const_mul _ _
    _ = C₀ * (((c + Real.log Q) * (c + Real.log Q) + 2 * (c + Real.log Q) + 2) / Q) := by
        rw [crude_integral_log_sq hQ c]
    _ = C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q := by
        rw [hcQ]
        ring

/-- **Tail on `[B, Q]`**: integration by parts for `1/t²` against `G`, with
`0 ≤ ∫_B^s g ≤ G(s) ≤ 2 s log s`, gives `∫_B^Q g/t² ≤ 2 log Q/Q + 4(log B + 1)/B`. -/
theorem abel_tail_interval {C₀ ε' B Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hB1 : 1 ≤ B)
    (hBQ : B ≤ Q) (hε1 : ε' ≤ 1)
    (hG : ∀ t, B ≤ t → t ≤ Q → |(∫ s in (0 : ℝ)..t, g s) - t * Real.log t| ≤ ε' * t * Real.log t) :
    ∫ t in B..Q, 1 / t ^ 2 * g t ≤ 2 * Real.log Q / Q + 4 * (Real.log B + 1) / B := by
  have hB0 : 0 < B := by linarith
  have hQ0 : 0 < Q := by linarith
  have hgi : IntervalIntegrable g volume B Q := logSq_intervalIntegrable hg hB0.le hBQ
  have hne := abel_uIcc_ne hB0 hBQ
  have hibp := abel_ibp (φ := fun s : ℝ => 1 / s ^ 2) (φ' := fun s : ℝ => -2 / s ^ 3) hBQ
    (contDiffOn_one_div_sq hB0 hBQ) (fun t ht => hasDerivAt_one_div_sq (hne t ht)) hgi
  have key : ∫ t in B..Q, 1 / t ^ 2 * g t
      = 1 / Q ^ 2 * (∫ t in B..Q, g t) - ∫ s in B..Q, -2 / s ^ 3 * ∫ t in B..s, g t := hibp
  rw [key]
  have hgnn : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht => (hg.2 t ht).1
  have hGs : ∀ s, B ≤ s → s ≤ Q →
      0 ≤ ∫ t in B..s, g t ∧ ∫ t in B..s, g t ≤ 2 * (s * Real.log s) := by
    intro s hBs hsQ
    have hs0 : 0 < s := by linarith
    have hsl : 0 ≤ s * Real.log s := mul_nonneg hs0.le (Real.log_nonneg (by linarith))
    constructor
    · exact intervalIntegral.integral_nonneg hBs (fun t ht => hgnn t (by linarith [ht.1]))
    · have h1 := intervalIntegral.integral_interval_sub_left
        (logSq_intervalIntegrable hg le_rfl hs0.le) (logSq_intervalIntegrable hg le_rfl hB0.le)
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..B, g t :=
        intervalIntegral.integral_nonneg hB0.le (fun t ht => hgnn t ht.1)
      have h3 := hG s hBs hsQ
      rw [abs_le] at h3
      have h4 : ε' * s * Real.log s ≤ s * Real.log s := by
        have := mul_le_mul_of_nonneg_right hε1 hsl
        linarith
      linarith [h3.2]
  have hT1 : 1 / Q ^ 2 * ∫ t in B..Q, g t ≤ 2 * Real.log Q / Q := by
    obtain ⟨_, h⟩ := hGs Q hBQ le_rfl
    calc 1 / Q ^ 2 * ∫ t in B..Q, g t ≤ 1 / Q ^ 2 * (2 * (Q * Real.log Q)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * Real.log Q / Q := by
          have hQ' : Q ≠ 0 := hQ0.ne'
          field_simp
          try ring
  have hsub := abel_uIcc_sub hB0 hBQ
  have hlogc : ContinuousOn Real.log (uIcc B Q) := Real.continuousOn_log.mono hsub
  have hbound : IntervalIntegrable (fun s : ℝ => 4 * Real.log s / s ^ 2) volume B Q := by
    apply ContinuousOn.intervalIntegrable
    have h4 : ContinuousOn (fun s : ℝ => 4 * Real.log s) (uIcc B Q) := by
      first
      | fun_prop
      | exact continuousOn_const.mul hlogc
    exact h4.div₀ ((by fun_prop : Continuous fun s : ℝ => s ^ 2).continuousOn)
      (fun x hx => pow_ne_zero 2 (hne x hx))
  have hval : ∫ s in B..Q, 4 * Real.log s / s ^ 2
      = 4 * ((Real.log B + 1) / B - (Real.log Q + 1) / Q) := by
    have hder : ∀ s ∈ uIcc B Q, HasDerivAt (fun s : ℝ => -4 * ((Real.log s + 1) / s))
        (4 * Real.log s / s ^ 2) s := by
      intro s hs
      have hs0 : s ≠ 0 := hne s hs
      have h := (((Real.hasDerivAt_log hs0).add_const 1).fun_div (hasDerivAt_id' s) hs0).const_mul
        (-4 : ℝ)
      convert h using 1
      field_simp
      try ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hbound
    have e : -4 * ((Real.log Q + 1) / Q) - -4 * ((Real.log B + 1) / B)
        = 4 * ((Real.log B + 1) / B - (Real.log Q + 1) / Q) := by ring
    exact h.trans e
  have hnorm : ‖∫ s in B..Q, -2 / s ^ 3 * ∫ t in B..s, g t‖
      ≤ ∫ s in B..Q, 4 * Real.log s / s ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hBQ
      (Filter.Eventually.of_forall (fun s hs => ?_)) hbound
    have hs0 : 0 < s := hB0.trans hs.1
    obtain ⟨h0, h1⟩ := hGs s hs.1.le hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    have e : |(-2 : ℝ) / s ^ 3| = 2 / s ^ 3 := by
      rw [abs_div, abs_neg, abs_two, abs_of_pos (pow_pos hs0 3)]
    rw [e]
    calc 2 / s ^ 3 * ∫ t in B..s, g t ≤ 2 / s ^ 3 * (2 * (s * Real.log s)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * Real.log s / s ^ 2 := by
          have hs' : s ≠ 0 := hs0.ne'
          field_simp
          try ring
  have hQl : 0 ≤ (Real.log Q + 1) / Q :=
    div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Q by linarith)]) hQ0.le
  have hneg := neg_abs_le (∫ s in B..Q, -2 / s ^ 3 * ∫ t in B..s, g t)
  rw [Real.norm_eq_abs] at hnorm
  have e4 : 4 * (Real.log B + 1) / B = 4 * ((Real.log B + 1) / B) := by ring
  rw [e4]
  linarith

/-- **Tail `(B, ∞)`**: `0 ≤ ∫_{t>B} K g ≤ 2 log Q/Q + 4(log B + 1)/B + C₀ (L² + 2L + 2)/Q`. -/
theorem abel_tail {C₀ ε' κ B Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hB1 : 1 ≤ B)
    (hBQ : B ≤ Q) (hε1 : ε' ≤ 1)
    (hG : ∀ t, B ≤ t → t ≤ Q → |(∫ s in (0 : ℝ)..t, g s) - t * Real.log t| ≤ ε' * t * Real.log t) :
    0 ≤ ∫ t in Ioi B, fejerKer κ t * g t ∧
      ∫ t in Ioi B, fejerKer κ t * g t
        ≤ 2 * Real.log Q / Q + 4 * (Real.log B + 1) / B
          + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q := by
  have hB0 : 0 < B := by linarith
  have hQ0 : 0 < Q := by linarith
  have hKg : IntegrableOn (fun t => fejerKer κ t * g t) (Ioi B) :=
    (fejer_integrableOn hg κ).mono_set (Ioi_subset_Ioi hB0.le)
  obtain ⟨hIQ, hcrude⟩ := abel_tail_crude hg hQ0
  have hgi : IntervalIntegrable g volume B Q := logSq_intervalIntegrable hg hB0.le hBQ
  have hφc : ContinuousOn (fun s : ℝ => 1 / s ^ 2) (uIcc B Q) :=
    (contDiffOn_one_div_sq hB0 hBQ).continuousOn
  have hIBQ : IntegrableOn (fun t => 1 / t ^ 2 * g t) (Ioc B Q) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hBQ).mp (hgi.continuousOn_mul hφc)
  have hIB : IntegrableOn (fun t => 1 / t ^ 2 * g t) (Ioi B) := by
    rw [← Ioc_union_Ioi_eq_Ioi hBQ]
    exact hIBQ.union hIQ
  have hgb := hg.2
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi
      (fun t ht => mul_nonneg (fejerKer_nonneg κ t) (hgb t (hB0.trans ht).le).1)
  · have h1 : ∫ t in Ioi B, fejerKer κ t * g t ≤ ∫ t in Ioi B, 1 / t ^ 2 * g t :=
      setIntegral_mono_on hKg hIB measurableSet_Ioi
        (fun t ht => mul_le_mul_of_nonneg_right (fejerKer_le_inv_sq κ t) (hgb t (hB0.trans ht).le).1)
    have h2 : ∫ t in Ioi B, 1 / t ^ 2 * g t
        = (∫ t in Ioc B Q, 1 / t ^ 2 * g t) + ∫ t in Ioi Q, 1 / t ^ 2 * g t := by
      rw [← Ioc_union_Ioi_eq_Ioi hBQ]
      exact setIntegral_union
        (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
        measurableSet_Ioi hIBQ hIQ
    have h3 : ∫ t in Ioc B Q, 1 / t ^ 2 * g t = ∫ t in B..Q, 1 / t ^ 2 * g t :=
      (intervalIntegral.integral_of_le hBQ).symm
    have h4 := abel_tail_interval hg hB1 hBQ hε1 hG
    linarith

/-! ## A2: the Abelian lemma with explicit errors -/

/-- **A2, the Abelian lemma**, no hypothesis about `ζ`. For `g` with the growth condition and
`|G(t) - t log t| ≤ ε' t log t` on `[A, Q]`, where `1 ≤ A ≤ B ≤ Q`, `κA ≤ 1 ≤ κB`, `0 ≤ ε' ≤ 1`:
`|I_g(κ) - (π/2) κ ℓ|` is at most the sum of the head, middle, tail and main-term errors. -/
theorem abel_fejer_bound {C₀ ε' κ A B Q : ℝ} {g : ℝ → ℝ} (hg : LogSqBounded C₀ g) (hκ : 0 < κ)
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBQ : B ≤ Q) (hκA : κ * A ≤ 1) (hκB : 1 ≤ κ * B)
    (hε0 : 0 ≤ ε') (hε1 : ε' ≤ 1)
    (hG : ∀ t, A ≤ t → t ≤ Q → |(∫ s in (0 : ℝ)..t, g s) - t * Real.log t| ≤ ε' * t * Real.log t) :
    |fejerInt g κ - π / 2 * κ * Real.log (1 / κ)|
      ≤ κ ^ 2 * (2 * (A * Real.log A))
        + (2 * ε' * Real.log B / B + 16 * ε' * κ * Real.log B * Real.log (1 + κ * B))
        + (2 * Real.log Q / Q + 4 * (Real.log B + 1) / B
            + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q)
        + Real.log (1 / κ) * (κ ^ 2 * A + 1 / B)
        + (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * (π / 2 * κ) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hI := fejer_integrableOn hg κ
  have hsplit : fejerInt g κ = (∫ t in Ioc 0 A, fejerKer κ t * g t)
      + (∫ t in Ioc A B, fejerKer κ t * g t) + ∫ t in Ioi B, fejerKer κ t * g t := by
    unfold fejerInt
    rw [← Ioc_union_Ioi_eq_Ioi hA0.le, setIntegral_union (abel_disj 0 A)
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hA0.le))]
    rw [← Ioc_union_Ioi_eq_Ioi hAB, setIntegral_union (abel_disj A B)
      measurableSet_Ioi
      (hI.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hA0.le)))
      (hI.mono_set (Ioi_subset_Ioi hB0.le))]
    ring
  have hmidI : ∫ t in Ioc A B, fejerKer κ t * g t = ∫ t in A..B, fejerKer κ t * g t :=
    (intervalIntegral.integral_of_le hAB).symm
  rw [hmidI] at hsplit
  -- head
  obtain ⟨hh0, hh1⟩ := abel_head (κ := κ) hg hA0.le
  have hGA := hG A le_rfl (hAB.trans hBQ)
  have hAl : 0 ≤ A * Real.log A := mul_nonneg hA0.le (Real.log_nonneg hA1)
  have hGA' : ∫ t in (0 : ℝ)..A, g t ≤ 2 * (A * Real.log A) := by
    rw [abs_le] at hGA
    have : ε' * A * Real.log A ≤ A * Real.log A := by
      have := mul_le_mul_of_nonneg_right hε1 hAl
      linarith
    linarith [hGA.2]
  have hhead : ∫ t in Ioc 0 A, fejerKer κ t * g t ≤ κ ^ 2 * (2 * (A * Real.log A)) :=
    hh1.trans (mul_le_mul_of_nonneg_left hGA' (sq_nonneg κ))
  -- tail
  obtain ⟨ht0, ht1⟩ := abel_tail (κ := κ) hg (hA1.trans hAB) hBQ hε1
    (fun t hBt htQ => hG t (hAB.trans hBt) htQ)
  -- middle
  have hmid := abel_middle_identity (κ := κ) hg hA0 hAB
  have hmb := abel_middle_bound hg hκ hA1 hAB hBQ hε0 hG
  rw [← hmid] at hmb
  -- main term
  have hmain := abel_main_term hκ hA0 hAB hκA hκB
  obtain ⟨hW1, hW2⟩ := abel_kernel_mass hκ hA0 hAB
  have hκ1 : κ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hA1 hκ.le]
  have hℓ : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
  have hL0 : 0 ≤ 1 + Real.log (1 / (κ * A)) + Real.log (κ * B) := by
    have h1 : 0 ≤ Real.log (1 / (κ * A)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (mul_pos hκ hA0)]; linarith)
    have h2 : 0 ≤ Real.log (κ * B) := Real.log_nonneg hκB
    linarith
  have hℓW1 : Real.log (1 / κ) * (π / 2 * κ - κ ^ 2 * A - 1 / B)
      ≤ Real.log (1 / κ) * ∫ t in A..B, fejerKer κ t := mul_le_mul_of_nonneg_left hW1 hℓ
  have hℓW2 : Real.log (1 / κ) * ∫ t in A..B, fejerKer κ t
      ≤ Real.log (1 / κ) * (π / 2 * κ) := mul_le_mul_of_nonneg_left hW2 hℓ
  have hLW : (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * ∫ t in A..B, fejerKer κ t
      ≤ (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * (π / 2 * κ) :=
    mul_le_mul_of_nonneg_left hW2 hL0
  have hpos4 : 0 ≤ Real.log (1 / κ) * (κ ^ 2 * A + 1 / B) :=
    mul_nonneg hℓ (add_nonneg (mul_nonneg (sq_nonneg κ) hA0.le) (one_div_pos.mpr hB0).le)
  rw [abs_le] at hmb hmain
  rw [hsplit, abs_le]
  constructor <;> linarith [hmb.1, hmb.2, hmain.1, hmain.2]

/-! ## Bookkeeping: the error is `O(η κ ℓ)` -/

/-- **The error of A2 is at most `20 η κ ℓ`** under the size conditions (with `ℓ = log(1/κ)`):
`κA ≤ η`, `1 ≤ η κB`, `1 + log(1/(κA)) + log(κB) ≤ η ℓ`, `ε'(4 + 32 log(1 + κB)) ≤ η`,
`2 log Q + C₀(L² + 2L + 2) ≤ η κ ℓ Q` and `1 ≤ ℓ`. -/
theorem abel_err_le {C₀ ε' κ A B Q η : ℝ} (hκ : 0 < κ) (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBQ : B ≤ Q)
    (hε0 : 0 ≤ ε') (hη1 : η ≤ 1) (hℓ : 1 ≤ Real.log (1 / κ))
    (ha : κ * A ≤ η) (hN : 1 ≤ η * (κ * B))
    (hL₀ : 1 + Real.log (1 / (κ * A)) + Real.log (κ * B) ≤ η * Real.log (1 / κ))
    (hε : ε' * (4 + 32 * Real.log (1 + κ * B)) ≤ η)
    (hQ : 2 * Real.log Q + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2)
      ≤ η * κ * Real.log (1 / κ) * Q) :
    κ ^ 2 * (2 * (A * Real.log A))
        + (2 * ε' * Real.log B / B + 16 * ε' * κ * Real.log B * Real.log (1 + κ * B))
        + (2 * Real.log Q / Q + 4 * (Real.log B + 1) / B
            + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q)
        + Real.log (1 / κ) * (κ ^ 2 * A + 1 / B)
        + (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * (π / 2 * κ)
      ≤ 20 * η * κ * Real.log (1 / κ) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hQ0 : 0 < Q := by linarith
  set ℓ := Real.log (1 / κ) with hℓdef
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hη0 : 0 ≤ η := le_trans (mul_nonneg hκ.le hA0.le) ha
  -- 1/B ≤ η κ
  have hinvB : 1 / B ≤ η * κ := by
    rw [div_le_iff₀ hB0]
    linarith
  -- log A ≤ ℓ
  have hlogA : Real.log A ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log hA0
    rw [le_div_iff₀ hκ]
    linarith
  -- log(κB) ≤ η ℓ ≤ ℓ and log B = log(κB) + ℓ
  have hlogκA : 0 ≤ Real.log (1 / (κ * A)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (mul_pos hκ hA0)]; linarith)
  have hηℓ : η * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hη1 hℓ0
  have hlogN : Real.log (κ * B) ≤ ℓ := by linarith
  have hlogN0 : 0 ≤ Real.log (κ * B) := by
    apply Real.log_nonneg
    have : η * (κ * B) ≤ 1 * (κ * B) :=
      mul_le_mul_of_nonneg_right hη1 (mul_nonneg hκ.le hB0.le)
    linarith
  have hlogB : Real.log B = Real.log (κ * B) + ℓ := by
    rw [hℓdef, ← Real.log_mul (mul_pos hκ hB0).ne' (one_div_pos.mpr hκ).ne']
    congr 1
    have hκ' : κ ≠ 0 := hκ.ne'
    field_simp
    try ring
  have hlogB0 : 0 ≤ Real.log B := by rw [hlogB]; linarith
  have hlogB2 : Real.log B ≤ 2 * ℓ := by rw [hlogB]; linarith
  -- term 1: κ² · 2 A log A ≤ 2 η κ ℓ
  have t1 : κ ^ 2 * (2 * (A * Real.log A)) ≤ 2 * η * κ * ℓ := by
    have h1 : A * Real.log A ≤ A * ℓ := mul_le_mul_of_nonneg_left hlogA hA0.le
    have h2 : κ * A * ℓ ≤ η * ℓ := mul_le_mul_of_nonneg_right ha hℓ0
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg κ), mul_le_mul_of_nonneg_left h2 hκ.le]
  -- term 2: the middle remainder ≤ η κ ℓ
  have t2a : 2 * ε' * Real.log B / B ≤ 4 * ε' * κ * ℓ := by
    have h1 : 2 * ε' * Real.log B / B = 2 * ε' * Real.log B * (1 / B) := by ring
    rw [h1]
    have h2 : 0 ≤ 2 * ε' * Real.log B := mul_nonneg (mul_nonneg (by norm_num) hε0) hlogB0
    have hb0 : 0 ≤ 2 * ε' * (2 * ℓ) := mul_nonneg (mul_nonneg (by norm_num) hε0) (by linarith)
    have h3 : 2 * ε' * Real.log B * (1 / B) ≤ 2 * ε' * (2 * ℓ) * (η * κ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogB2 (mul_nonneg (by norm_num) hε0)) hinvB
        (one_div_pos.mpr hB0).le hb0
    have h4 : 2 * ε' * (2 * ℓ) * (η * κ) ≤ 2 * ε' * (2 * ℓ) * (1 * κ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη1 hκ.le) hb0
    linarith
  have hlog1 : 0 ≤ Real.log (1 + κ * B) :=
    Real.log_nonneg (by linarith [mul_nonneg hκ.le hB0.le])
  have t2b : 16 * ε' * κ * Real.log B * Real.log (1 + κ * B)
      ≤ 32 * ε' * Real.log (1 + κ * B) * κ * ℓ := by
    have h1 : 0 ≤ 16 * ε' * κ * Real.log (1 + κ * B) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0) hκ.le) hlog1
    linarith [mul_le_mul_of_nonneg_left hlogB2 h1]
  have t2 : 2 * ε' * Real.log B / B + 16 * ε' * κ * Real.log B * Real.log (1 + κ * B)
      ≤ η * κ * ℓ := by
    have h1 : (4 * ε' + 32 * ε' * Real.log (1 + κ * B)) * (κ * ℓ) ≤ η * (κ * ℓ) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hκ.le hℓ0)
      linarith
    linarith
  -- term 3: the tail ≤ 13 η κ ℓ
  have t3a : (2 * Real.log Q + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2)) / Q
      ≤ η * κ * ℓ := by
    rw [div_le_iff₀ hQ0]
    exact hQ
  have t3b : 4 * (Real.log B + 1) / B ≤ 12 * η * κ * ℓ := by
    have h1 : 4 * (Real.log B + 1) / B = 4 * (Real.log B + 1) * (1 / B) := by ring
    rw [h1]
    have h2 : 4 * (Real.log B + 1) ≤ 4 * (3 * ℓ) := by linarith
    have h3 : 4 * (Real.log B + 1) * (1 / B) ≤ 4 * (3 * ℓ) * (η * κ) :=
      mul_le_mul h2 hinvB (one_div_pos.mpr hB0).le (by linarith)
    linarith
  have t3 : 2 * Real.log Q / Q + 4 * (Real.log B + 1) / B
        + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q
      ≤ 13 * η * κ * ℓ := by
    have e : 2 * Real.log Q / Q + 4 * (Real.log B + 1) / B
          + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2) / Q
        = (2 * Real.log Q + C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2)) / Q
          + 4 * (Real.log B + 1) / B := by ring
    rw [e]
    linarith
  -- term 4: ℓ (κ² A + 1/B) ≤ 2 η κ ℓ
  have t4 : ℓ * (κ ^ 2 * A + 1 / B) ≤ 2 * η * κ * ℓ := by
    have h1 : κ ^ 2 * A ≤ η * κ := by nlinarith [mul_le_mul_of_nonneg_left ha hκ.le]
    have h2 : κ ^ 2 * A + 1 / B ≤ 2 * (η * κ) := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 hℓ0]
  -- term 5: L₀ (π/2) κ ≤ 2 η κ ℓ
  have t5 : (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * (π / 2 * κ) ≤ 2 * η * κ * ℓ := by
    have hπ : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
    have h1 : 0 ≤ 1 + Real.log (1 / (κ * A)) + Real.log (κ * B) := by linarith
    have h2 : (1 + Real.log (1 / (κ * A)) + Real.log (κ * B)) * (π / 2 * κ)
        ≤ (η * ℓ) * (π / 2 * κ) :=
          mul_le_mul_of_nonneg_right hL₀ (mul_nonneg (by positivity) hκ.le)
    have h3 : (η * ℓ) * (π / 2 * κ) ≤ (η * ℓ) * (2 * κ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ hκ.le) (mul_nonneg hη0 hℓ0)
    linarith
  linarith

/-! ## A1: the ζ side -/

/-- A1's algebra: with `P = F(x, t)`, `J = ∫₀ᵗ |Z|²` and `L = log t`, G1 (`|P - (2/π) J| ≤ C L³`),
`Thm7Hyp` (`|(t/2π · L)⁻¹ P - 1| ≤ e`) and `2π|C| L² ≤ e t` give `|4J - tL| ≤ 2e · tL`. -/
theorem abel_A1_alg {P J T L C e : ℝ} (hT : 0 < T) (hL : 0 < L)
    (hG1 : |P - 2 / π * J| ≤ C * L ^ 3) (hF : |(T / (2 * π) * L)⁻¹ * P - 1| ≤ e)
    (h4 : 2 * π * |C| * L ^ 2 ≤ e * T) :
    |4 * J - T * L| ≤ 2 * e * (T * L) := by
  have hπ : 0 < π := Real.pi_pos
  have hD : 0 < T / (2 * π) * L := by positivity
  have hF' : |P - T / (2 * π) * L| ≤ e * (T / (2 * π) * L) := by
    have hD' : T / (2 * π) * L ≠ 0 := hD.ne'
    have e1 : (T / (2 * π) * L)⁻¹ * P - 1 = (P - T / (2 * π) * L) / (T / (2 * π) * L) := by
      field_simp
    rw [e1, abs_div, abs_of_pos hD, div_le_iff₀ hD] at hF
    exact hF
  have hπ' : π ≠ 0 := hπ.ne'
  have e2 : 4 * J - T * L = 2 * π * (P - T / (2 * π) * L) - 2 * π * (P - 2 / π * J) := by
    field_simp
    try ring
  rw [e2]
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h5 : |2 * π * (P - T / (2 * π) * L) - 2 * π * (P - 2 / π * J)|
      ≤ 2 * π * |P - T / (2 * π) * L| + 2 * π * |P - 2 / π * J| := by
    have h := ab_abs_sub (2 * π * (P - T / (2 * π) * L)) (2 * π * (P - 2 / π * J))
    rwa [abs_mul (2 * π), abs_mul (2 * π), abs_of_pos h2π] at h
  have h6 : 2 * π * (e * (T / (2 * π) * L)) = e * (T * L) := by
    field_simp
    try ring
  have h7 : 2 * π * |P - T / (2 * π) * L| ≤ 2 * π * (e * (T / (2 * π) * L)) :=
    mul_le_mul_of_nonneg_left hF' h2π.le
  have h8 : 2 * π * |P - 2 / π * J| ≤ 2 * π * (C * L ^ 3) :=
    mul_le_mul_of_nonneg_left hG1 h2π.le
  have h9 : 2 * π * (C * L ^ 3) ≤ 2 * π * (|C| * L ^ 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      h2π.le
  have h10 : 2 * π * |C| * L ^ 2 * L ≤ e * T * L := mul_le_mul_of_nonneg_right h4 hL.le
  have e3 : 2 * π * (|C| * L ^ 3) = 2 * π * |C| * L ^ 2 * L := by ring
  have e4 : e * T * L = e * (T * L) := by ring
  linarith

/-- For `B > 0` and any `M`, eventually `1 ≤ X` and `M ≤ X^B (log X)^(-3)`. -/
theorem eventually_lower_large {B : ℝ} (hB : 0 < B) (M : ℝ) :
    ∀ᶠ X in atTop, 1 ≤ X ∧ M ≤ X ^ B * (Real.log X)⁻¹ ^ 3 := by
  have hM : 0 ≤ |M| + 1 := by positivity
  filter_upwards [eventually_rpow_neg_log_four hB hM one_pos,
    eventually_ge_atTop (Real.exp 1)] with X hX hXe
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hl1 : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at h1
  refine ⟨?_, ?_⟩
  · have he : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  · have hp : 0 < X ^ B := Real.rpow_pos_of_pos hX0 B
    have hneg : X ^ (-B) = (X ^ B)⁻¹ := Real.rpow_neg hX0.le B
    have h3 : Real.log X ^ 3 ≤ Real.log X ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
    rw [hneg] at hX
    have h5 : X ^ B * ((|M| + 1) * (X ^ B)⁻¹ * Real.log X ^ 4) ≤ X ^ B * 1 :=
      mul_le_mul_of_nonneg_left hX hp.le
    have hpne : X ^ B ≠ 0 := hp.ne'
    have e : X ^ B * ((|M| + 1) * (X ^ B)⁻¹ * Real.log X ^ 4) = (|M| + 1) * Real.log X ^ 4 := by
      field_simp
    rw [e, mul_one] at h5
    have h6 : (|M| + 1) * Real.log X ^ 3 ≤ X ^ B := by
      linarith [mul_le_mul_of_nonneg_left h3 hM]
    have hl3 : 0 < Real.log X ^ 3 := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hl3]
    have h7 : M * Real.log X ^ 3 ≤ (|M| + 1) * Real.log X ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hl3.le
    linarith

/-- **A1, the ζ side**: under RH and `Thm7Hyp B₁ B₂` with `B₁ > 0`, for every `ε' > 0` and all large
`X`, every full zero sum `Z` at `X` and `X^(B₁) (log X)^(-3) ≤ t ≤ X^(B₂) (log X)^3`:
`|∫₀ᵗ f_X - t log t| ≤ ε' t log t`. -/
theorem abel_A1 {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hRH : RiemannHypothesis) (hT7 : Thm7Hyp B₁ B₂)
    {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z → ∀ t : ℝ,
      X ^ B₁ * (Real.log X)⁻¹ ^ 3 ≤ t → t ≤ X ^ B₂ * Real.log X ^ 3 →
        |(∫ s in (0 : ℝ)..t, montF Z s) - t * Real.log t| ≤ ε' * t * Real.log t := by
  obtain ⟨C, hC⟩ := truncation_holds hRH Γ hΓ
  obtain ⟨X₂, hX₂⟩ := hT7 Γ hΓ (ε' / 2) (by linarith)
  obtain ⟨T₄, hT₄⟩ := exists_logSq_le (2 * π * |C|) (ε' / 2) (by positivity) (by linarith)
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp (eventually_lower_large hB₁ (max 3 T₄))
  refine ⟨max X₂ X₃, fun X hX Z hZ t ht1 ht2 => ?_⟩
  obtain ⟨hX1, hXT⟩ := hX₃ X (le_trans (le_max_right _ _) hX)
  have ht3 : 3 ≤ t := le_trans (le_trans (le_max_left _ _) hXT) ht1
  have htT4 : T₄ ≤ t := le_trans (le_trans (le_max_right _ _) hXT) ht1
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hF := hX₂ X (le_trans (le_max_left _ _) hX) t ht1 ht2
  rw [montgomeryF_eq_pairSumW, div_mul_cancel₀ _ hlt.ne'] at hF
  have hG1 := hC t (by linarith) X hX1 Z hZ
  have hI : (∫ s in (0 : ℝ)..t, montF Z s) = 4 * ∫ s in (0 : ℝ)..t, Complex.normSq (Z s) := by
    show (∫ s in (0 : ℝ)..t, 4 * Complex.normSq (Z s)) = _
    exact intervalIntegral.integral_const_mul 4 _
  rw [hI]
  have h := abel_A1_alg ht0 hlt hG1 hF (hT₄ t htT4)
  calc |4 * (∫ s in (0 : ℝ)..t, Complex.normSq (Z s)) - t * Real.log t|
      ≤ 2 * (ε' / 2) * (t * Real.log t) := h
    _ = ε' * t * Real.log t := by ring

/-! ## T1 -/

/-- The eventual conditions on `X` used by `gmAbelian_holds`. -/
theorem abel_eventually {B₁ η M : ℝ} (hB₁ : 0 < B₁) (hη : 0 < η) :
    ∀ᶠ X in atTop, 1 ≤ X ∧ M ≤ Real.log X ∧ Real.log X ^ 2 ≤ X ^ B₁ ∧
      Real.log (Real.log X) ≤ η * B₁ / 4 * Real.log X := by
  have hc : 0 < η * B₁ / 4 := by positivity
  have hll : ∀ᶠ X in atTop, Real.log (Real.log X) ≤ η * B₁ / 4 * Real.log X := by
    have h1 := Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.def hc)
    filter_upwards [h1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hX1
    have hl0 : 0 ≤ Real.log X := by linarith
    have h : ‖Real.log (Real.log X)‖ ≤ η * B₁ / 4 * ‖id (Real.log X)‖ := hX
    simp only [Real.norm_eq_abs, id_eq] at h
    rw [abs_of_nonneg hl0] at h
    exact (le_abs_self _).trans h
  have hrp : ∀ᶠ X in atTop, Real.log X ^ 2 ≤ X ^ B₁ := by
    filter_upwards [eventually_rpow_neg_log_four hB₁ zero_le_one one_pos,
      eventually_ge_atTop (Real.exp 1)] with X hX hXe
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
    have hl1 : 1 ≤ Real.log X := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hXe
      rwa [Real.log_exp] at h1
    have hp : 0 < X ^ B₁ := Real.rpow_pos_of_pos hX0 B₁
    have hneg : X ^ (-B₁) = (X ^ B₁)⁻¹ := Real.rpow_neg hX0.le B₁
    rw [hneg, one_mul] at hX
    have h5 : X ^ B₁ * ((X ^ B₁)⁻¹ * Real.log X ^ 4) ≤ X ^ B₁ * 1 :=
      mul_le_mul_of_nonneg_left hX hp.le
    have hpne : X ^ B₁ ≠ 0 := hp.ne'
    have e : X ^ B₁ * ((X ^ B₁)⁻¹ * Real.log X ^ 4) = Real.log X ^ 4 := by
      field_simp
    rw [e, mul_one] at h5
    have h3 : Real.log X ^ 2 ≤ Real.log X ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop M,
    hrp, hll] with X h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 1600000 in
/-- **T1, `GMAbelianStatement`**: under RH, for `0 < B₁ ≤ B₂ ≤ 1`, `Thm7Hyp B₁ B₂` gives
`FejerAsympOn B₁ B₂`. A1 (`abel_A1`) and A2 (`abel_fejer_bound`, `abel_err_le`) with the
parameters of the file header. -/
theorem gmAbelian_holds : GMAbelianStatement := by
  intro B₁ B₂ hB₁ hB₁₂ hB₂ hRH hT7 Γ hΓ ε hε
  obtain ⟨C₀, hC₀, hBd⟩ := zeroSumBound_holds hRH Γ hΓ
  -- parameters
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ε 1 / 20 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact div_pos (lt_min hε one_pos) (by norm_num)
  have hη1 : η ≤ 1 := by
    rw [hηdef]
    have := min_le_right ε 1
    linarith
  have h20 : 20 * η ≤ ε := by
    rw [hηdef]
    have := min_le_left ε 1
    linarith
  have hηne : η ≠ 0 := hη0.ne'
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = 1 / η := ⟨_, rfl⟩
  have hηN : η * N = 1 := by
    rw [hNdef]
    field_simp
  have hN1 : 1 ≤ N := by
    rw [hNdef, le_div_iff₀ hη0]
    linarith
  have hlogN0 : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = η / (4 + 32 * Real.log (1 + N)) := ⟨_, rfl⟩
  have hden : 0 < 4 + 32 * Real.log (1 + N) := by linarith
  have hdenne : 4 + 32 * Real.log (1 + N) ≠ 0 := hden.ne'
  have hε'0 : 0 < ε' := by rw [hε'def]; exact div_pos hη0 hden
  have hε'η : ε' * (4 + 32 * Real.log (1 + N)) = η := by
    rw [hε'def]
    field_simp
    try ring
  have hε'1 : ε' ≤ 1 := by
    have h1 : ε' * 4 ≤ ε' * (4 + 32 * Real.log (1 + N)) :=
      mul_le_mul_of_nonneg_left (by linarith) hε'0.le
    linarith
  have hB₁η : 0 < η * B₁ := mul_pos hη0 hB₁
  obtain ⟨X₁, hX₁⟩ := abel_A1 hB₁ hRH hT7 hΓ hε'0
  -- the threshold for log X
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (max 2 N) (max (1 / B₁)
      (max ((8 + 148 * C₀) / (η * B₁)) (2 * (1 + Real.log N) / (η * B₁)))) := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp (abel_eventually (M := M) hB₁ hη0)
  refine ⟨max X₁ X₃, fun X hX Z hZ κ hκ1 hκ2 => ?_⟩
  obtain ⟨hX1, hXM, hXrp, hXll⟩ := hX₃ X (le_trans (le_max_right _ _) hX)
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  -- u = log X
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = Real.log X := ⟨_, rfl⟩
  rw [← hudef] at hXM hXrp hXll hκ1
  rw [hMdef] at hXM
  simp only [max_le_iff] at hXM
  obtain ⟨⟨hM2, hMN⟩, hMB, hMC, hMl⟩ := hXM
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hune : u ≠ 0 := hu0.ne'
  have hX0 : 0 < X := by linarith
  have hB₁u : 1 ≤ B₁ * u := by
    have := (div_le_iff₀ hB₁).mp hMB
    linarith
  have hCu : 8 + 148 * C₀ ≤ η * B₁ * u := by
    have := (div_le_iff₀ hB₁η).mp hMC
    linarith
  have hlu : 2 * (1 + Real.log N) ≤ η * B₁ * u := by
    have := (div_le_iff₀ hB₁η).mp hMl
    linarith
  have huu : u ≤ u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu2one : 1 ≤ u ^ 2 := by nlinarith [mul_le_mul hu1 hu1 zero_le_one hu0.le]
  have hNu2 : N ≤ u ^ 2 := le_trans hMN huu
  -- κ
  have hp1 : 0 < X ^ B₁ := Real.rpow_pos_of_pos hX0 B₁
  have hp2 : 0 < X ^ B₂ := Real.rpow_pos_of_pos hX0 B₂
  have hp2ne : X ^ B₂ ≠ 0 := hp2.ne'
  have hκlow : 0 < X ^ (-B₂) * u⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hX0 _) (inv_pos.mpr hu0)
  have hκ0 : 0 < κ := lt_of_lt_of_le hκlow hκ1
  have hκne : κ ≠ 0 := hκ0.ne'
  have hκ2' : κ ≤ (X ^ B₁)⁻¹ := by rw [← Real.rpow_neg hX0.le]; exact hκ2
  have hXκ : X ^ B₁ * κ ≤ 1 := by
    calc X ^ B₁ * κ ≤ X ^ B₁ * (X ^ B₁)⁻¹ := mul_le_mul_of_nonneg_left hκ2' hp1.le
      _ = 1 := mul_inv_cancel₀ hp1.ne'
  have hinvκ : X ^ B₁ ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; exact hXκ
  have hℓlow : B₁ * u ≤ Real.log (1 / κ) := by
    have h := Real.log_le_log hp1 hinvκ
    rw [Real.log_rpow hX0, ← hudef] at h
    exact h
  have hℓ1 : 1 ≤ Real.log (1 / κ) := le_trans hB₁u hℓlow
  -- Q
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = X ^ B₂ * u ^ 3 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQdef]; exact mul_pos hp2 (pow_pos hu0 3)
  have hκQ : u ^ 2 ≤ κ * Q := by
    have h := mul_le_mul_of_nonneg_right hκ1 hQ0.le
    have e : X ^ (-B₂) * u⁻¹ * Q = u ^ 2 := by
      rw [hQdef, Real.rpow_neg hX0.le]
      field_simp
      try ring
    linarith
  -- A and B
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = u⁻¹ ^ 2 / κ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = N / κ := ⟨_, rfl⟩
  have hκA : κ * A = u⁻¹ ^ 2 := by
    rw [hAdef]
    field_simp
    try ring
  have hκB : κ * B = N := by
    rw [hBdef]
    field_simp
    try ring
  have hui : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
  have hui0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu0.le
  have hu2 : u⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hui0 hui
  have hu2η : u⁻¹ ^ 2 ≤ η := by
    rw [inv_pow, inv_le_comm₀ (pow_pos hu0 2) hη0]
    have h : 1 / η ≤ u ^ 2 := by rw [← hNdef]; exact hNu2
    rwa [one_div] at h
  have hA1 : 1 ≤ A := by
    rw [hAdef, le_div_iff₀ hκ0, one_mul]
    have h2 : (X ^ B₁)⁻¹ ≤ (u ^ 2)⁻¹ := inv_anti₀ (pow_pos hu0 2) hXrp
    rw [inv_pow]
    linarith
  have hAB : A ≤ B := by
    rw [hAdef, hBdef]
    exact div_le_div_of_nonneg_right (by linarith) hκ0.le
  have hBQ : B ≤ Q := by
    rw [hBdef, div_le_iff₀ hκ0]
    linarith
  -- the Abelian lemma
  have hZb := hBd X hX1 Z hZ
  have hgL := montF_logSqBounded hZ hZb
  have hAlow : X ^ B₁ * u⁻¹ ^ 3 ≤ A := by
    rw [hAdef, le_div_iff₀ hκ0]
    have h1 : u⁻¹ ^ 3 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one hui0 hui (by norm_num)
    have h2 : X ^ B₁ * κ * u⁻¹ ^ 3 ≤ 1 * u⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_right hXκ (pow_nonneg hui0 3)
    linarith
  have hG : ∀ t, A ≤ t → t ≤ Q →
      |(∫ s in (0 : ℝ)..t, montF Z s) - t * Real.log t| ≤ ε' * t * Real.log t := by
    intro t hAt htQ
    have h1 : X ^ B₁ * (Real.log X)⁻¹ ^ 3 ≤ t := by rw [← hudef]; exact hAlow.trans hAt
    have h2 : t ≤ X ^ B₂ * Real.log X ^ 3 := by rw [← hudef, ← hQdef]; exact htQ
    exact hX₁ X hXX₁ Z hZ t h1 h2
  have hmain := abel_fejer_bound hgL hκ0 hA1 hAB hBQ (by rw [hκA]; exact hu2)
    (by rw [hκB]; exact hN1) hε'0.le hε'1 hG
  -- the size conditions
  have hL₀ : 1 + Real.log (1 / (κ * A)) + Real.log (κ * B) ≤ η * Real.log (1 / κ) := by
    rw [hκA, hκB]
    have e : Real.log (1 / u⁻¹ ^ 2) = 2 * Real.log u := by
      rw [inv_pow, one_div, inv_inv, Real.log_pow]
      norm_num
    rw [e]
    have h1 : η * (B₁ * u) ≤ η * Real.log (1 / κ) := mul_le_mul_of_nonneg_left hℓlow hη0.le
    have h2 : Real.log u ≤ η * B₁ / 4 * u := hXll
    linarith
  have hlogu : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have hlogQ : Real.log Q ≤ 4 * u := by
    rw [hQdef, Real.log_mul hp2ne (pow_pos hu0 3).ne', Real.log_rpow hX0, Real.log_pow, ← hudef]
    have h2 : B₂ * u ≤ u := mul_le_of_le_one_left hu0.le hB₂
    push_cast
    linarith
  have hQ8 : 2 ≤ Q := by
    rw [hQdef]
    have h1 : 1 ≤ X ^ B₂ := Real.one_le_rpow hX1 (by linarith)
    have h2 : (2 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hM2 3
    have h3 : (1 : ℝ) * 2 ^ 3 ≤ X ^ B₂ * u ^ 3 := mul_le_mul h1 h2 (by norm_num) hp2.le
    norm_num at h3
    linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hL : Real.log (Q + 2) ≤ 1 + 4 * u := by
    have h1 : Real.log (Q + 2) ≤ Real.log (2 * Q) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hQ0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hL0 : 0 ≤ Real.log (Q + 2) := Real.log_nonneg (by linarith)
  have hsize : 2 * Real.log Q + 4 * C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2)
      ≤ η * κ * Real.log (1 / κ) * Q := by
    have h1 : Real.log (Q + 2) ^ 2 ≤ (1 + 4 * u) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have h2 : Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2 ≤ 37 * u ^ 2 := by
      nlinarith
    have h3 : 2 * Real.log Q + 4 * C₀ * (Real.log (Q + 2) ^ 2 + 2 * Real.log (Q + 2) + 2)
        ≤ (8 + 148 * C₀) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 4 * C₀)
      nlinarith
    have h4 : (8 + 148 * C₀) * u ^ 2 ≤ η * B₁ * u * u ^ 2 :=
      mul_le_mul_of_nonneg_right hCu (by positivity)
    have h5 : η * (B₁ * u) * u ^ 2 ≤ η * Real.log (1 / κ) * (κ * Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hℓlow hη0.le) hκQ (by positivity)
        (mul_nonneg hη0.le (by linarith))
    linarith
  have hε : ε' * (4 + 32 * Real.log (1 + κ * B)) ≤ η := by rw [hκB]; exact hε'η.le
  have herr := abel_err_le hκ0 hA1 hAB hBQ hε'0.le hη1 hℓ1 (by rw [hκA]; exact hu2η)
    (le_of_eq (by rw [hκB, hηN])) hL₀ hε hsize
  have hκℓ : 0 ≤ κ * Real.log (1 / κ) := mul_nonneg hκ0.le (by linarith)
  have hfin : 20 * η * κ * Real.log (1 / κ) ≤ ε * κ * Real.log (1 / κ) := by
    have := mul_le_mul_of_nonneg_right h20 hκℓ
    linarith
  linarith

/-! ## The compositions -/

/-- **`GMThm7DirectStatement` is a theorem** (Goldston's Theorem 7 part 1, under RH). -/
theorem gmThm7Direct_holds : GMThm7DirectStatement :=
  gmThm7Direct_of_abelian gmAbelian_holds

/-- `GMDirectStatement` from Montgomery's theorem up to `α = 1` alone. -/
theorem gmDirect_of_small (hM : MontgomerySmallAlphaStatement) : GMDirectStatement :=
  gmDirect_of_abelian gmAbelian_holds hM

/-- **The converse of the backbone on one stated input**: given `MontgomerySmallAlphaStatement`,
for `0 < η < 1`, under RH, `FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_small (hM : MontgomerySmallAlphaStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne_abelian gmAbelian_holds hM hη0 hη1 hRH hF

end MPCClean

#print axioms MPCClean.ab_abs_sub
#print axioms MPCClean.abel_disj
#print axioms MPCClean.abel_uIcc_ne
#print axioms MPCClean.abel_uIcc_sub
#print axioms MPCClean.logSq_intervalIntegrable
#print axioms MPCClean.abel_continuousOn_logAdd
#print axioms MPCClean.fejerKer_eq_mul
#print axioms MPCClean.hasDerivAt_fejerKer_t
#print axioms MPCClean.contDiffOn_fejerKer
#print axioms MPCClean.abel_key_ineq
#print axioms MPCClean.abs_abelKerDeriv_le
#print axioms MPCClean.abel_ibp
#print axioms MPCClean.abel_head
#print axioms MPCClean.abel_kernel_mass
#print axioms MPCClean.abel_main_term
#print axioms MPCClean.abel_H_eq
#print axioms MPCClean.abel_H_bound
#print axioms MPCClean.abel_middle_identity
#print axioms MPCClean.abel_middle_bound
#print axioms MPCClean.hasDerivAt_one_div_sq
#print axioms MPCClean.contDiffOn_one_div_sq
#print axioms MPCClean.abel_tail_crude
#print axioms MPCClean.abel_tail_interval
#print axioms MPCClean.abel_tail
#print axioms MPCClean.abel_fejer_bound
#print axioms MPCClean.abel_err_le
#print axioms MPCClean.abel_A1_alg
#print axioms MPCClean.eventually_lower_large
#print axioms MPCClean.abel_A1
#print axioms MPCClean.abel_eventually
#print axioms MPCClean.gmAbelian_holds
#print axioms MPCClean.gmThm7Direct_holds
#print axioms MPCClean.gmDirect_of_small
#print axioms MPCClean.avgPairHyp_of_fNearOne_small
