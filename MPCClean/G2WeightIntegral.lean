import Mathlib
import MPCClean.G2WeightRemoval
import MPCClean.TruncationBounds

/-!
# Angle 13 step 27 (run 38): G2c, the `u`-integral of weight removal

`G2WeightRemoval.lean` (run 37) proves weight removal window by window: under RH and the stated
(unproved) classical input `VonKochStatement`, with `Y = e^u`, `Y' = e^{2κ} Y`, `A = a(Y/X)`,
`|W_X(u) - A Δ_κ(Y)| ≤ 24 κ A C₀ √Y' log²(Y' + 2)` (`windowMass_sub_le_of_vonKoch`). This file
integrates that bound over `u ∈ ℝ` and proves `VonKochStatement → WeightRemovalStatement`
(`weightRemoval_of_vonKoch`): under RH, `u ↦ (W_X(u) - AΔ_κ(Y))²` is integrable and its integral
is at most `C₂ κ² X log⁴ X` for `X ≥ 2`, `0 < κ ≤ 1`.

Steps.

1. `u ↦ W_X(u)` is integrable, hence a.e. strongly measurable (`integrable_windowMass`). For the
   window mass `W(u) = ∫_{u < φ(a) ≤ u + 2κ} ρ dμ` of any `ρ ∈ L¹(μ)`, μ s-finite, `φ` measurable,
   `(a, u) ↦ ρ(a) 1{u < φ(a) ≤ u + 2κ}` is integrable on `μ × du` with total mass at most
   `2κ ‖ρ‖₁`, so its `u`-marginal is integrable (`integrable_fWin`); `W_X` is the window mass of
   the explicit formula's measure (`fWin_g2_eq`, run 35).
2. A majorant with a Cauchy profile. Put `t = u - log X`, `L = log X`. For `X ≥ 2`, `κ ≤ 1`:
   `A² Y' log⁴(Y' + 2) ≤ 8 X (L + 4)⁴ e^{-|t|}` (`weight_sq_majorant`): for `t ≤ 0`,
   `A² = e^t`, `Y' ≤ e² X e^t` and `log(Y' + 2) ≤ L + 3`; for `t ≥ 0`, `A² = e^{-3t}`,
   `Y' ≤ e² X e^t` and `log(Y' + 2) ≤ L + 3 + t`, with `(L + 3 + t)⁴ ≤ (L + 4)⁴ (1 + t/4)⁴ ≤
   (L + 4)⁴ e^t`. With `e^{-|t|} ≤ 4/(1 + t²)` (`wi_exp_neg_abs_le`; the best constant is `2/e`)
   this gives
   `(W_X(u) - AΔ_κ(Y))² ≤ 18432 C₀² κ² X (L + 4)⁴ / (1 + (u - L)²)` (`weightRemoval_sq_le`).
3. `∫_ℝ dt/(1 + (t - c)²) = π` (`integral_scaledCauchy`, run 31), and `(L + 4)⁴ ≤ 2401 L⁴` for
   `X ≥ 2` (this uses `log 2 > 2/3`), so `C₂ = 18432 · 2401 · π · C₀²` (`weightRemoval_of_vonKoch`).
   The constants are not optimized.

Scale (unverified, Python with `ψ` to `3·10⁷`, run 38's review): the true size of the integral is
about `κ³ X log(1/κ)`, so the bound gives up a factor of about `log⁴ X/(κ log(1/κ))`. Against
`∫ W_X² ≍ X κ log(1/κ)` it still costs only a relative `O(√(κ log⁴ X / log(1/κ)))`, which is `o(1)`
uniformly on G2's `κ`-range, though slowly when `A₂` is large.

Everything here is classical (Goldston's notes, arXiv math/0412313, §9, the step to eq. 9.9;
Goldston–Montgomery 1987), only formalized. The result is conditional on RH and the unproved
`VonKochStatement`. Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## Step 1: the window mass is integrable in `u` -/

section WindowL1

variable {α : Type*} [MeasurableSpace α]

/-- For `μ` s-finite, `ρ ∈ L¹(μ)` real, `φ` measurable and `κ ≥ 0`, `u ↦ W(u)` is integrable, where
`W(u) = ∫_{u < φ(a) ≤ u + 2κ} ρ dμ` (`fWin`): `(a, u) ↦ ρ(a) 1{u < φ(a) ≤ u + 2κ}` is dominated by
`|ρ(a)| 1{u < φ(a) ≤ u + 2κ}`, whose integral over `(a, u)` is `2κ ‖ρ‖₁`. -/
theorem integrable_fWin {μ : Measure α} [SFinite μ] {ρ φ : α → ℝ} (hρ : Integrable ρ μ)
    (hφ : Measurable φ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun u => fWin μ ρ φ κ u) := by
  have hw : Measurable (fun z : α × ℝ => winInd κ (φ z.1) z.2) :=
    measurable_winInd_comp (hφ.comp measurable_fst) measurable_snd κ
  have hn : AEStronglyMeasurable (fun z : α × ℝ => ‖ρ z.1‖) (μ.prod volume) :=
    aesm_comp_fst hρ.1.norm
  have hr : AEStronglyMeasurable (fun z : α × ℝ => ρ z.1) (μ.prod volume) :=
    aesm_comp_fst hρ.1
  have hBm : AEStronglyMeasurable (fun z : α × ℝ => ‖ρ z.1‖ * winInd κ (φ z.1) z.2)
      (μ.prod volume) := hn.mul hw.aestronglyMeasurable
  have hB : Integrable (fun z : α × ℝ => ‖ρ z.1‖ * winInd κ (φ z.1) z.2) (μ.prod volume) := by
    rw [integrable_prod_iff hBm]
    constructor
    · exact ae_of_all _ (fun a => (integrable_winInd κ (φ a)).const_mul ‖ρ a‖)
    · show Integrable (fun a : α => ∫ u, ‖‖ρ a‖ * winInd κ (φ a) u‖) μ
      have e : (fun a : α => ∫ u, ‖‖ρ a‖ * winInd κ (φ a) u‖) = fun a => ‖ρ a‖ * (2 * κ) := by
        funext a
        have e1 : ∀ u, ‖‖ρ a‖ * winInd κ (φ a) u‖ = ‖ρ a‖ * winInd κ (φ a) u := fun u =>
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (winInd_nonneg _ _ _))
        simp only [e1]
        rw [integral_const_mul, integral_winInd hκ]
      rw [e]
      exact hρ.norm.mul_const _
  have hG : Integrable (fun z : α × ℝ => ρ z.1 * winInd κ (φ z.1) z.2) (μ.prod volume) := by
    refine hB.mono' (hr.mul hw.aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    show ‖ρ z.1 * winInd κ (φ z.1) z.2‖ ≤ ‖ρ z.1‖ * winInd κ (φ z.1) z.2
    rw [norm_mul, Real.norm_of_nonneg (winInd_nonneg κ (φ z.1) z.2)]
  refine hG.integral_prod_right.congr (ae_of_all _ (fun u => ?_))
  show ∫ a, ρ a * winInd κ (φ a) u ∂μ = fWin μ ρ φ κ u
  rfl

end WindowL1

/-- **`u ↦ W_X(u)` is integrable** for `X > 0` and `κ ≥ 0` (unconditional). -/
theorem integrable_windowMass {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun u => windowMass X κ u) := by
  refine (integrable_fWin (μ := g2Measure) (integrable_g2Rho hX) measurable_g2Phi hκ).congr
    (ae_of_all _ (fun u => ?_))
  exact fWin_g2_eq hX κ u

/-- `u ↦ W_X(u) - a(e^u/X) Δ_κ(e^u)` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_windowSub {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    AEStronglyMeasurable
      (fun u => windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) volume := by
  have h1 := (integrable_windowMass hX hκ).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun u : ℝ => contWeight X (Real.exp u)) volume :=
    ((measurable_contWeight X).comp Real.measurable_exp).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun u : ℝ => windowDelta κ u) volume :=
    (measurable_windowDelta κ).aestronglyMeasurable
  exact h1.sub (h2.mul h3)

/-! ## Step 2: elementary inequalities -/

/-- `1 + t² ≤ 4 e^{|t|}`. -/
theorem wi_one_add_sq_le_four_exp_abs (t : ℝ) : 1 + t ^ 2 ≤ 4 * Real.exp |t| := by
  have h := Real.add_one_le_exp (|t| / 2)
  have h0 : 0 ≤ |t| / 2 + 1 := by positivity
  have hsq : (|t| / 2 + 1) ^ 2 ≤ Real.exp (|t| / 2) ^ 2 := pow_le_pow_left₀ h0 h 2
  have he : Real.exp (|t| / 2) ^ 2 = Real.exp |t| := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have ht : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [he] at hsq
  nlinarith [abs_nonneg t]

/-- `e^{-|t|} ≤ 4 · 1/(1² + t²)`. -/
theorem wi_exp_neg_abs_le (t : ℝ) : Real.exp (-|t|) ≤ 4 * (1 / (1 ^ 2 + t ^ 2)) := by
  have h := wi_one_add_sq_le_four_exp_abs t
  have hpos : (0 : ℝ) < 1 ^ 2 + t ^ 2 := by positivity
  have hE : 0 < Real.exp (-|t|) := Real.exp_pos _
  have he : Real.exp (-|t|) * Real.exp |t| = 1 := by
    rw [← Real.exp_add]
    simp
  have key : Real.exp (-|t|) * (1 ^ 2 + t ^ 2) ≤ 4 := by
    have h' : (1 : ℝ) ^ 2 + t ^ 2 ≤ 4 * Real.exp |t| := by
      rw [one_pow]
      exact h
    calc Real.exp (-|t|) * (1 ^ 2 + t ^ 2) ≤ Real.exp (-|t|) * (4 * Real.exp |t|) :=
          mul_le_mul_of_nonneg_left h' hE.le
      _ = 4 * (Real.exp (-|t|) * Real.exp |t|) := by ring
      _ = 4 := by rw [he, mul_one]
  have hinv : 0 ≤ 1 / ((1 : ℝ) ^ 2 + t ^ 2) := by positivity
  have hcancel : ((1 : ℝ) ^ 2 + t ^ 2) * (1 / (1 ^ 2 + t ^ 2)) = 1 := by
    rw [mul_one_div, div_self hpos.ne']
  calc Real.exp (-|t|) = Real.exp (-|t|) * (1 ^ 2 + t ^ 2) * (1 / (1 ^ 2 + t ^ 2)) := by
        rw [mul_assoc, hcancel, mul_one]
    _ ≤ 4 * (1 / (1 ^ 2 + t ^ 2)) := mul_le_mul_of_nonneg_right key hinv

/-- `log(e² X + 2) ≤ log X + 3` for `X ≥ 1`. -/
theorem wi_log_exp_two_mul_add_two_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (Real.exp 2 * X + 2) ≤ Real.log X + 3 := by
  have hX0 : 0 < X := by linarith
  have h1 := Real.exp_one_gt_d9
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [he2]
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
  have hA : 7 ≤ Real.exp 2 * X := by nlinarith [mul_nonneg (sub_nonneg.mpr h7) hX0.le]
  have hB : Real.exp 2 * X * 2.7182818283 ≤ Real.exp 2 * X * Real.exp 1 :=
    mul_le_mul_of_nonneg_left h1.le (by linarith)
  have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he : Real.exp 2 * X + 2 ≤ Real.exp 3 * X := by
    rw [he3]
    nlinarith [hA, hB]
  have hpos : 0 < Real.exp 2 * X + 2 := by
    have := mul_pos (Real.exp_pos 2) hX0
    linarith
  calc Real.log (Real.exp 2 * X + 2) ≤ Real.log (Real.exp 3 * X) := Real.log_le_log hpos he
    _ = Real.log X + 3 := by
        rw [Real.log_mul (Real.exp_pos 3).ne' hX0.ne', Real.log_exp]
        ring

/-- `e² ≤ 8`. -/
theorem wi_exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  nlinarith [mul_pos (Real.exp_pos 1) (sub_pos.mpr h)]

/-- **The majorant** (`t = u - log X`): for `X ≥ 2` and `κ ≤ 1` (no lower bound on `κ` is needed),
`a(Y/X)² Y' log⁴(Y' + 2) ≤ 8 X (log X + 4)⁴ e^{-|t|}` with `Y = e^u`, `Y' = e^{2κ} Y`. -/
theorem weight_sq_majorant {X κ u : ℝ} (hX : 2 ≤ X) (hκ1 : κ ≤ 1) :
    contWeight X (Real.exp u) ^ 2 * (Real.exp (2 * κ) * Real.exp u)
        * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 4
      ≤ 8 * X * (Real.log X + 4) ^ 4 * Real.exp (-|u - Real.log X|) := by
  obtain ⟨t, rfl⟩ : ∃ t, u = Real.log X + t := ⟨u - Real.log X, by ring⟩
  have hX0 : 0 < X := by linarith
  have hXne : X ≠ 0 := hX0.ne'
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have ht : Real.log X + t - Real.log X = t := by ring
  rw [ht]
  have hY : Real.exp (Real.log X + t) = X * Real.exp t := by
    rw [Real.exp_add, Real.exp_log hX0]
  rw [hY]
  have hEt := Real.exp_pos t
  have hXE0 : 0 ≤ X * Real.exp t := mul_nonneg hX0.le hEt.le
  have hk2 : Real.exp (2 * κ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have he8 := wi_exp_two_le_eight
  have hlog3 := wi_log_exp_two_mul_add_two_le (show (1 : ℝ) ≤ X by linarith)
  have hYp0 : 0 ≤ Real.exp (2 * κ) * (X * Real.exp t) := mul_nonneg (Real.exp_pos _).le hXE0
  have hYp : Real.exp (2 * κ) * (X * Real.exp t) ≤ 8 * X * Real.exp t := by
    calc Real.exp (2 * κ) * (X * Real.exp t) ≤ 8 * (X * Real.exp t) :=
          mul_le_mul_of_nonneg_right (hk2.trans he8) hXE0
      _ = 8 * X * Real.exp t := by ring
  have hQ0 : 0 ≤ Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) :=
    Real.log_nonneg (by linarith)
  have hpos2 : 0 < Real.exp 2 * X + 2 := by
    have := mul_pos (Real.exp_pos 2) hX0
    linarith
  have hL4 : 0 ≤ (Real.log X + 4) ^ 4 := by positivity
  have h8X : 0 ≤ 8 * X := by linarith
  have combine : ∀ F₁ F₂ : ℝ, 0 ≤ F₁ →
      contWeight X (X * Real.exp t) ^ 2 * (Real.exp (2 * κ) * (X * Real.exp t)) ≤ 8 * X * F₁ →
      Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4 ≤ (Real.log X + 4) ^ 4 * F₂ →
      F₁ * F₂ ≤ Real.exp (-|t|) →
      contWeight X (X * Real.exp t) ^ 2 * (Real.exp (2 * κ) * (X * Real.exp t))
          * Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4
        ≤ 8 * X * (Real.log X + 4) ^ 4 * Real.exp (-|t|) := by
    intro F₁ F₂ hF₁ hP hQ hF
    have hQ' : 0 ≤ Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4 := by positivity
    have h8 : 0 ≤ 8 * X * F₁ := mul_nonneg h8X hF₁
    calc _ ≤ (8 * X * F₁) * ((Real.log X + 4) ^ 4 * F₂) := mul_le_mul hP hQ hQ' h8
      _ = 8 * X * (Real.log X + 4) ^ 4 * (F₁ * F₂) := by ring
      _ ≤ 8 * X * (Real.log X + 4) ^ 4 * Real.exp (-|t|) :=
          mul_le_mul_of_nonneg_left hF (mul_nonneg h8X hL4)
  rcases le_total t 0 with htn | htp
  · -- `Y ≤ X`: `a(Y/X)² = e^t`
    have hE1 : Real.exp t ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr htn
    have hYX : X * Real.exp t ≤ X := mul_le_of_le_one_right hX0.le hE1
    have hdiv : X * Real.exp t / X = Real.exp t := by
      rw [div_eq_iff hXne]
      ring
    have hA : contWeight X (X * Real.exp t) ^ 2 = Real.exp t := by
      rw [contWeight_of_le hX0 (mul_pos hX0 hEt) hYX, Real.sq_sqrt (div_nonneg hXE0 hX0.le), hdiv]
    have hP : contWeight X (X * Real.exp t) ^ 2 * (Real.exp (2 * κ) * (X * Real.exp t))
        ≤ 8 * X * (Real.exp t * Real.exp t) := by
      rw [hA]
      calc Real.exp t * (Real.exp (2 * κ) * (X * Real.exp t))
          ≤ Real.exp t * (8 * X * Real.exp t) := mul_le_mul_of_nonneg_left hYp hEt.le
        _ = 8 * X * (Real.exp t * Real.exp t) := by ring
    have hQ : Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4
        ≤ (Real.log X + 4) ^ 4 * 1 := by
      rw [mul_one]
      have h1 : Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ≤ Real.log X + 4 := by
        have h2 : Real.exp (2 * κ) * (X * Real.exp t) + 2 ≤ Real.exp 2 * X + 2 := by
          have : Real.exp (2 * κ) * (X * Real.exp t) ≤ Real.exp 2 * X :=
            mul_le_mul hk2 hYX hXE0 (Real.exp_pos 2).le
          linarith
        have h3 := Real.log_le_log (by linarith) h2
        linarith
      exact pow_le_pow_left₀ hQ0 h1 4
    have hF : Real.exp t * Real.exp t * 1 ≤ Real.exp (-|t|) := by
      rw [abs_of_nonpos htn, neg_neg, mul_one]
      calc Real.exp t * Real.exp t ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left hE1 hEt.le
        _ = Real.exp t := mul_one _
    exact combine _ _ (mul_nonneg hEt.le hEt.le) hP hQ hF
  · -- `Y ≥ X`: `a(Y/X)² = e^{-3t}`
    have hE1 : 1 ≤ Real.exp t := Real.one_le_exp htp
    have hXY : X ≤ X * Real.exp t := le_mul_of_one_le_right hX0.le hE1
    have hdiv : X / (X * Real.exp t) = Real.exp (-t) := by
      rw [Real.exp_neg, div_mul_eq_div_div, div_self hXne, one_div]
    have hA : contWeight X (X * Real.exp t) ^ 2 = Real.exp (-(3 * t)) := by
      rw [contWeight_of_ge hX0 hXY, hdiv, ← Real.exp_mul, sq, ← Real.exp_add]
      congr 1
      ring
    have hP : contWeight X (X * Real.exp t) ^ 2 * (Real.exp (2 * κ) * (X * Real.exp t))
        ≤ 8 * X * (Real.exp (-(3 * t)) * Real.exp t) := by
      rw [hA]
      calc Real.exp (-(3 * t)) * (Real.exp (2 * κ) * (X * Real.exp t))
          ≤ Real.exp (-(3 * t)) * (8 * X * Real.exp t) :=
            mul_le_mul_of_nonneg_left hYp (Real.exp_pos _).le
        _ = 8 * X * (Real.exp (-(3 * t)) * Real.exp t) := by ring
    have hQ : Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4
        ≤ (Real.log X + 4) ^ 4 * Real.exp t := by
      have h1 : Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ≤ Real.log X + 3 + t := by
        have hle : Real.exp (2 * κ) * (X * Real.exp t) ≤ Real.exp 2 * X * Real.exp t := by
          calc Real.exp (2 * κ) * (X * Real.exp t) ≤ Real.exp 2 * (X * Real.exp t) :=
                mul_le_mul_of_nonneg_right hk2 hXE0
            _ = Real.exp 2 * X * Real.exp t := by ring
        have h2 : Real.exp (2 * κ) * (X * Real.exp t) + 2 ≤ (Real.exp 2 * X + 2) * Real.exp t := by
          nlinarith [hle, hE1]
        have h3 : Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2)
            ≤ Real.log ((Real.exp 2 * X + 2) * Real.exp t) := Real.log_le_log (by linarith) h2
        rw [Real.log_mul hpos2.ne' hEt.ne', Real.log_exp] at h3
        linarith
      have h4 : Real.log X + 3 + t ≤ (Real.log X + 4) * (1 + t / 4) := by
        nlinarith [mul_nonneg hL0 htp]
      have h5 : (1 + t / 4) ^ 4 ≤ Real.exp t := by
        have h6 : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
        have h7 : (1 + t / 4) ^ 4 ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ (by linarith) h6 4
        have h8 : Real.exp (t / 4) ^ 4 = Real.exp t := by
          calc Real.exp (t / 4) ^ 4 = Real.exp (t / 4 + t / 4 + t / 4 + t / 4) := by
                rw [Real.exp_add, Real.exp_add, Real.exp_add]
                ring
            _ = Real.exp t := by
                congr 1
                ring
        linarith
      calc Real.log (Real.exp (2 * κ) * (X * Real.exp t) + 2) ^ 4
          ≤ ((Real.log X + 4) * (1 + t / 4)) ^ 4 := pow_le_pow_left₀ hQ0 (h1.trans h4) 4
        _ = (Real.log X + 4) ^ 4 * (1 + t / 4) ^ 4 := by ring
        _ ≤ (Real.log X + 4) ^ 4 * Real.exp t := mul_le_mul_of_nonneg_left h5 hL4
    have hF : Real.exp (-(3 * t)) * Real.exp t * Real.exp t ≤ Real.exp (-|t|) := by
      rw [abs_of_nonneg htp, ← Real.exp_add, ← Real.exp_add]
      apply le_of_eq
      congr 1
      ring
    exact combine _ _ (mul_nonneg (Real.exp_pos _).le hEt.le) hP hQ hF

/-- **The pointwise bound for G2c's integrand**: if the window bound of
`windowMass_sub_le_of_vonKoch` holds with constant `C₀`, then for `X ≥ 2`, `κ ≤ 1` and all `u`:
`(W_X(u) - a(Y/X) Δ_κ(Y))² ≤ 18432 C₀² κ² X (log X + 4)⁴ / (1 + (u - log X)²)`. -/
theorem weightRemoval_sq_le {C₀ X κ : ℝ} (hX : 2 ≤ X) (hκ1 : κ ≤ 1)
    (hW : ∀ u : ℝ, |windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u|
      ≤ 24 * κ * contWeight X (Real.exp u) * (C₀ * Real.sqrt (Real.exp (2 * κ) * Real.exp u)
          * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 2)) (u : ℝ) :
    (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2
      ≤ 18432 * C₀ ^ 2 * κ ^ 2 * X * (Real.log X + 4) ^ 4
          * (1 / (1 ^ 2 + (u - Real.log X) ^ 2)) := by
  have hX0 : 0 < X := by linarith
  have hA0 : 0 ≤ contWeight X (Real.exp u) := contWeight_nonneg hX0.le (Real.exp_pos u).le
  have hYp0 : 0 ≤ Real.exp (2 * κ) * Real.exp u := (mul_pos (Real.exp_pos _) (Real.exp_pos u)).le
  have h := pow_le_pow_left₀ (abs_nonneg _) (hW u) 2
  rw [sq_abs] at h
  have hs : Real.sqrt (Real.exp (2 * κ) * Real.exp u) ^ 2 = Real.exp (2 * κ) * Real.exp u :=
    Real.sq_sqrt hYp0
  have hBsq : (24 * κ * contWeight X (Real.exp u) * (C₀ * Real.sqrt (Real.exp (2 * κ) * Real.exp u)
          * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 2)) ^ 2
      = 576 * κ ^ 2 * C₀ ^ 2 * (contWeight X (Real.exp u) ^ 2 * (Real.exp (2 * κ) * Real.exp u)
          * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 4) := by
    calc _ = 576 * κ ^ 2 * C₀ ^ 2 * (contWeight X (Real.exp u) ^ 2
            * Real.sqrt (Real.exp (2 * κ) * Real.exp u) ^ 2
            * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 4) := by ring
      _ = _ := by rw [hs]
  have hM := weight_sq_majorant (u := u) hX hκ1
  have hE := wi_exp_neg_abs_le (u - Real.log X)
  have hc : 0 ≤ 576 * κ ^ 2 * C₀ ^ 2 := by positivity
  have h8 : 0 ≤ 8 * X * (Real.log X + 4) ^ 4 :=
    mul_nonneg (by linarith) (by positivity)
  calc (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2
      ≤ _ := h
    _ = _ := hBsq
    _ ≤ 576 * κ ^ 2 * C₀ ^ 2 * (8 * X * (Real.log X + 4) ^ 4
          * Real.exp (-|u - Real.log X|)) := mul_le_mul_of_nonneg_left hM hc
    _ ≤ 576 * κ ^ 2 * C₀ ^ 2 * (8 * X * (Real.log X + 4) ^ 4
          * (4 * (1 / (1 ^ 2 + (u - Real.log X) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE h8) hc
    _ = 18432 * C₀ ^ 2 * κ ^ 2 * X * (Real.log X + 4) ^ 4
          * (1 / (1 ^ 2 + (u - Real.log X) ^ 2)) := by ring

/-! ## Step 3: G2c, the `u`-integral -/

/-- **G2c, weight removal (the `u`-integral), from von Koch's bound**: `VonKochStatement` implies
`WeightRemovalStatement`. Under RH, for `X ≥ 2` and `0 < κ ≤ 1`, `u ↦ (W_X(u) - a(Y/X) Δ_κ(Y))²` is
integrable and `∫_ℝ (W_X(u) - a(Y/X) Δ_κ(Y))² du ≤ C₂ κ² X log⁴ X` with
`C₂ = 18432 · 2401 · π · C₀²`, `C₀` the constant of `psiErr_bound_of_vonKoch`. -/
theorem weightRemoval_of_vonKoch (hVK : VonKochStatement) : WeightRemovalStatement := by
  intro hRH
  obtain ⟨C₀, -, hW⟩ := windowMass_sub_le_of_vonKoch hVK hRH
  refine ⟨18432 * C₀ ^ 2 * 2401 * π, fun X hX κ hκ0 hκ1 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hWX := fun u => hW X hX0 κ hκ0.le hκ1 u
  have hpt := weightRemoval_sq_le hX hκ1 hWX
  have hGint : Integrable (fun u : ℝ => 18432 * C₀ ^ 2 * κ ^ 2 * X * (Real.log X + 4) ^ 4
      * (1 / (1 ^ 2 + (u - Real.log X) ^ 2))) :=
    (integrable_scaledCauchy (le_refl (1 : ℝ)) (Real.log X)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun u => (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) volume :=
    (aestronglyMeasurable_windowSub hX0 hκ0.le).pow 2
  have hInt : Integrable
      (fun u => (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) := by
    refine hGint.mono' hmeas (ae_of_all _ (fun u => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt u
  refine ⟨hInt, ?_⟩
  have hL2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlog2 := Real.log_two_gt_d9
  have h7 : Real.log X + 4 ≤ 7 * Real.log X := by linarith
  have h74 : (Real.log X + 4) ^ 4 ≤ (7 * Real.log X) ^ 4 := pow_le_pow_left₀ (by linarith) h7 4
  have hnn : 0 ≤ 18432 * C₀ ^ 2 * κ ^ 2 * X * π :=
    mul_nonneg (mul_nonneg (by positivity) hX0.le) Real.pi_pos.le
  calc ∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2
      ≤ ∫ u, 18432 * C₀ ^ 2 * κ ^ 2 * X * (Real.log X + 4) ^ 4
          * (1 / (1 ^ 2 + (u - Real.log X) ^ 2)) := integral_mono hInt hGint hpt
    _ = 18432 * C₀ ^ 2 * κ ^ 2 * X * (Real.log X + 4) ^ 4 * (π / 1) := by
        rw [integral_const_mul, integral_scaledCauchy (le_refl (1 : ℝ))]
    _ = (18432 * C₀ ^ 2 * κ ^ 2 * X * π) * (Real.log X + 4) ^ 4 := by ring
    _ ≤ (18432 * C₀ ^ 2 * κ ^ 2 * X * π) * (7 * Real.log X) ^ 4 :=
        mul_le_mul_of_nonneg_left h74 hnn
    _ = 18432 * C₀ ^ 2 * 2401 * π * κ ^ 2 * X * Real.log X ^ 4 := by ring

end MPCClean

#print axioms MPCClean.integrable_fWin
#print axioms MPCClean.integrable_windowMass
#print axioms MPCClean.aestronglyMeasurable_windowSub
#print axioms MPCClean.wi_one_add_sq_le_four_exp_abs
#print axioms MPCClean.wi_exp_neg_abs_le
#print axioms MPCClean.wi_log_exp_two_mul_add_two_le
#print axioms MPCClean.wi_exp_two_le_eight
#print axioms MPCClean.weight_sq_majorant
#print axioms MPCClean.weightRemoval_sq_le
#print axioms MPCClean.weightRemoval_of_vonKoch
