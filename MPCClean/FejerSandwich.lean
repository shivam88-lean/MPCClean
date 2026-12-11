import Mathlib
import MPCClean.FejerKernel

/-!
# Angle 13 step 15 (run 25): the majorant L1; L2 and L4 stated (proved in run 26)

Run 24's route to G3 (`FejerTauberStatement`) sandwiches the indicator of `(0, 1]` between a
band-limited majorant and minorant built from `φ_{N,a}` (`convCut`). This file proves the
majorant inequality and states the minorant and the mixture identity. The labels L1–L7 are those
of run 24's lemma chain for G3 in the checkpoint doc, not the backbone labels in the README
(where L3 is the window identity and L6 the averaged prime-pair hypothesis).

* `convCut_majorant` (**L1**, proved): for `N > 0`, `δ > 0` and `0 < u ≤ 1`,
  `φ_{N,1+δ}(u) ≥ 1 - 2/(πNδ)`. Since `[u - 1 - δ, u + 1 + δ] ⊇ [-δ, δ]` and the kernel is
  nonnegative, `φ_{N,1+δ}(u) ≥ (πN)⁻¹ ∫_{-δ}^{δ} (sin Nv/v)² dv`; by evenness and K1
  (`fejerKernelIntegral_holds`) this is `1 - (2/(πN)) ∫_δ^∞ (sin Nv/v)² dv`, and the tail is at
  most `∫_δ^∞ v⁻² dv = 1/δ` (`integral_Ioi_fejerKer_le`). Consequence on paper (not a Lean
  theorem here): with `τ = 2/(πNδ) < 1`, `φ⁺ = φ_{N,1+δ}/(1 - τ) ≥ 1_{(0,1]}` on `(0, ∞)`, since
  `φ_{N,a} ≥ 0`.
* `MinorantStatement` (**L2**) and `ConvCutLeOneStatement` (`φ_{N,a} ≤ 1`), stated here and
  proved in run 26 (`minorant_holds`, `convCutLeOne_holds`, `FejerMixture.lean`).
* `MixtureStatement` (**L4**, stated here, proved in run 26 as `mixture_holds`,
  `FejerMixture.lean`): for `f` with `0 ≤ f(t) ≤ C₀ log²(t + 2)` and a
  measurable `w` bounded on `[0, Λ]`, `∫_{t>0} f(t) (β K(Λ, t/T) + ∫₀^Λ w(λ) K(λ, t/T) dλ) dt
  = β T² I_f(Λ/T) + T² ∫₀^Λ w(λ) I_f(λ/T) dλ`, from `K(λ, t/T) = T² K(λ/T, t)`
  (`fejerKer_div_scale`, proved) and Fubini.

Known mathematics. The Fejér-smoothed indicator is a simple, non-optimal band-limited majorant,
in the spirit of Beurling–Selberg (Graham–Vaaler, Trans. AMS 265 (1981)).
Nothing here bears on `AvgPairHyp η` (the core barrier).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

theorem fejerKer_neg (N v : ℝ) : fejerKer N (-v) = fejerKer N v := by
  unfold fejerKer
  rw [mul_neg, Real.sin_neg, neg_div_neg_eq]

/-- Scaling: `K(λ, t/T) = T² K(λ/T, t)` (for `T = 0` both sides are `0`). -/
theorem fejerKer_div_scale (T l t : ℝ) : fejerKer l (t / T) = T ^ 2 * fejerKer (l / T) t := by
  unfold fejerKer
  rw [show l * (t / T) = l / T * t by ring, div_div_eq_mul_div]
  ring

theorem intervalIntegrable_fejerKer (N a b : ℝ) : IntervalIntegrable (fejerKer N) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := N ^ 2) measure_Ioc_lt_top.ne
    (measurable_fejerKer N).aestronglyMeasurable ?_
  refine ae_of_all _ (fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejerKer_nonneg N v)]
  exact fejerKer_le_sq N v

theorem sand_hasDerivAt_neg_inv {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun x : ℝ => -x⁻¹) (1 / v ^ 2) v := by
  refine (hasDerivAt_inv hv).neg.congr_deriv ?_
  rw [neg_neg, one_div]

theorem sand_tendsto_neg_inv : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := h0.neg
  rwa [neg_zero] at h

theorem sand_integrableOn_inv_sq {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun v : ℝ => 1 / v ^ 2) (Ioi δ) :=
  integrableOn_Ioi_deriv_of_nonneg (sand_hasDerivAt_neg_inv hδ.ne').continuousAt.continuousWithinAt
    (fun v hv => sand_hasDerivAt_neg_inv (hδ.trans hv).ne') (fun v _ => by positivity)
    sand_tendsto_neg_inv

/-- `∫_{v>δ} v⁻² dv = 1/δ`. -/
theorem sand_integral_inv_sq {δ : ℝ} (hδ : 0 < δ) : ∫ v in Ioi δ, 1 / v ^ 2 = 1 / δ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (sand_hasDerivAt_neg_inv hδ.ne').continuousAt.continuousWithinAt
    (fun v hv => sand_hasDerivAt_neg_inv (hδ.trans hv).ne') (fun v _ => by positivity)
    sand_tendsto_neg_inv]
  show (0 : ℝ) - -δ⁻¹ = 1 / δ
  ring

/-- The tail: `∫_{v>δ} (sin Nv/v)² dv ≤ 1/δ`. -/
theorem integral_Ioi_fejerKer_le (N : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in Ioi δ, fejerKer N v ≤ 1 / δ := by
  rw [← sand_integral_inv_sq hδ]
  exact setIntegral_mono_on ((integrableOn_fejerKer N).mono_set (Ioi_subset_Ioi hδ.le))
    (sand_integrableOn_inv_sq hδ) measurableSet_Ioi (fun v _ => fejerKer_le_inv_sq N v)

/-- `∫_{(0, δ]} (sin Nv/v)² dv ≥ πN/2 - 1/δ` (K1 minus the tail). -/
theorem integral_Ioc_fejerKer_ge {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) :
    π / 2 * N - 1 / δ ≤ ∫ t in Ioc 0 δ, fejerKer N t := by
  have hK1 := fejerKernelIntegral_holds N hN
  have hsplit : ∫ t in Ioi (0 : ℝ), fejerKer N t
      = (∫ t in Ioc 0 δ, fejerKer N t) + ∫ t in Ioi δ, fejerKer N t := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le]
    exact setIntegral_union
      (Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2)))
      measurableSet_Ioi ((integrableOn_fejerKer N).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_fejerKer N).mono_set (Ioi_subset_Ioi hδ.le))
  have htail := integral_Ioi_fejerKer_le N hδ
  linarith

/-- `∫_{-δ}^{δ} (sin Nv/v)² dv = 2 ∫_{(0, δ]} (sin Nv/v)² dv`. -/
theorem integral_sym_fejerKer (N : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (-δ)..δ, fejerKer N v = 2 * ∫ t in Ioc 0 δ, fejerKer N t := by
  have hsym : ∫ v in (-δ)..0, fejerKer N v = ∫ v in (0 : ℝ)..δ, fejerKer N v := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := δ) (f := fun v => fejerKer N v)
    simp only [fejerKer_neg, neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_fejerKer N (-δ) 0)
    (intervalIntegrable_fejerKer N 0 δ), hsym, intervalIntegral.integral_of_le hδ.le]
  ring

/-- **L1, the majorant**: for `N > 0`, `δ > 0` and `0 < u ≤ 1`, `φ_{N,1+δ}(u) ≥ 1 - 2/(πNδ)`. -/
theorem convCut_majorant {N δ u : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - 2 / (π * N * δ) ≤ convCut N (1 + δ) u := by
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  have hmono : ∫ v in (-δ)..δ, fejerKer N v / (π * N) ≤ convCut N (1 + δ) u := by
    unfold convCut
    refine intervalIntegral.integral_mono_interval ?_ ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · linarith
    · exact ae_of_all _ (fun v => div_nonneg (fejerKer_nonneg N v) hπN.le)
    · exact (intervalIntegrable_fejerKer N _ _).div_const (π * N)
  rw [intervalIntegral.integral_div, integral_sym_fejerKer N hδ, div_eq_mul_inv] at hmono
  have hI := integral_Ioc_fejerKer_ge hN hδ
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  have hN0 : N ≠ 0 := hN.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have key : 1 - 2 / (π * N * δ) = 2 * (π / 2 * N - 1 / δ) * (π * N)⁻¹ := by
    first | (field_simp; done) | (field_simp; ring)
  have key2 : 2 * (π / 2 * N - 1 / δ) * (π * N)⁻¹
      ≤ 2 * (∫ t in Ioc 0 δ, fejerKer N t) * (π * N)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hπN.le)
  linarith [key, key2, hmono]

/-! ## Statements (all three proved in run 26, `FejerMixture.lean`) -/

/-- STATEMENT of `φ_{N,a} ≤ 1` (`N > 0`, `a ≥ 0`): `(πN)⁻¹ ∫_{u-a}^{u+a} (sin Nv/v)² dv ≤ 1`, since
the whole line gives `2 · πN/2 = πN` (K1 and evenness). Proved in run 26:
`convCutLeOne_holds` (`FejerMixture.lean`). -/
def ConvCutLeOneStatement : Prop :=
  ∀ N a u : ℝ, 0 < N → 0 ≤ a → convCut N a u ≤ 1

/-- STATEMENT of L2, the minorant's tail bound: for `N > 0`, `0 < δ < 1` and `u > 1`,
`φ_{N,1-δ}(u) ≤ c ∫₀² (sin λu/u)² dλ` with `c = 8/(3πNδ²)`. On paper: the window
`[u - 1 + δ, u + 1 - δ]` has length at most 2 and lies in `[δu, ∞)`, so
`φ_{N,1-δ}(u) ≤ 2/(πNδ²u²)`; and `∫₀² (sin λu/u)² dλ = u⁻²(1 - sin(4u)/(4u)) ≥ 3/(4u²)` for
`u ≥ 1`. With `ConvCutLeOneStatement` this gives `φ⁻ = φ_{N,1-δ} - c g ≤ 1_{(0,1]}` on `(0, ∞)`.
Proved in run 26: `minorant_holds` (`FejerMixture.lean`). -/
def MinorantStatement : Prop :=
  ∀ N δ : ℝ, 0 < N → 0 < δ → δ < 1 → ∀ u : ℝ, 1 < u →
    convCut N (1 - δ) u ≤ 8 / (3 * π * N * δ ^ 2) * ∫ l in (0 : ℝ)..2, fejerKer l u

/-- STATEMENT of L4, the mixture identity: for `f` meeting the growth condition, `Λ ≥ 0`,
`T > 0`, `β` real and `w` measurable with `|w| ≤ W` on `[0, Λ]`,
`∫_{t>0} f(t) (β K(Λ, t/T) + ∫₀^Λ w(λ) K(λ, t/T) dλ) dt
  = β T² I_f(Λ/T) + T² ∫₀^Λ w(λ) I_f(λ/T) dλ`.
On paper: `fejerKer_div_scale` and Fubini on `(0, ∞) × [0, Λ]` with majorant
`W · min(Λ², T²/t²) · C₀ log²(t + 2)`. Proved in run 26: `mixture_holds` (`FejerMixture.lean`). -/
def MixtureStatement : Prop :=
  ∀ C₀ : ℝ, ∀ f : ℝ → ℝ, LogSqBounded C₀ f → ∀ Λ T β W : ℝ, 0 ≤ Λ → 0 < T →
    ∀ w : ℝ → ℝ, Measurable w → (∀ l ∈ Icc 0 Λ, |w l| ≤ W) →
    ∫ t in Ioi (0 : ℝ), f t * (β * fejerKer Λ (t / T) + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))
      = β * T ^ 2 * fejerInt f (Λ / T) + T ^ 2 * ∫ l in (0 : ℝ)..Λ, w l * fejerInt f (l / T)

end MPCClean

#print axioms MPCClean.fejerKer_neg
#print axioms MPCClean.fejerKer_div_scale
#print axioms MPCClean.intervalIntegrable_fejerKer
#print axioms MPCClean.sand_hasDerivAt_neg_inv
#print axioms MPCClean.sand_tendsto_neg_inv
#print axioms MPCClean.sand_integrableOn_inv_sq
#print axioms MPCClean.sand_integral_inv_sq
#print axioms MPCClean.integral_Ioi_fejerKer_le
#print axioms MPCClean.integral_Ioc_fejerKer_ge
#print axioms MPCClean.integral_sym_fejerKer
#print axioms MPCClean.convCut_majorant
