import Mathlib

/-!
# Angle 13 step 14 (run 24): the Fejér–Tauberian step G3, first pieces

`GMConverseStatement` (`GMSplit.lean`) is the last unproved named input of the backbone
`fNearOne_of_avgPair_gmc`. Run 19 split it on paper into G1 (normalization), G2 (primes to a
Fejér integral, the only place RH enters) and G3, a Tauberian step about one nonnegative function
with no zeros and no RH (Goldston–Montgomery 1987, Lemma 4; Chan, arXiv math/0206292, Lemma 3.5,
with explicit errors). This file states G3 and proves its first pieces.

* `FejerTauberStatement` (G3, stated here; proved in run 28 as `fejerTauber_holds`,
  `FejerAssembly.lean`): for every `C₀ ≥ 0` and `ε' > 0` there are
  `ε > 0` and `T₀` such that for `T ≥ T₀` and every measurable `f` with
  `0 ≤ f(t) ≤ C₀ log²(t + 2)` on `[0, ∞)`: if the Fejér integral
  `I_f(κ) = ∫_{t>0} (sin κt / t)² f(t) dt` is `(π/2) κ log(1/κ)` within `ε κ log(1/κ)` for every
  `κ ∈ [(2T log T)⁻¹, 2T⁻¹ log² T]`, then `|∫₀ᵀ f - T log T| ≤ ε' T log T`.
* `fejer_integrableOn`: under the growth condition the integrand is integrable on `(0, ∞)` for
  every `κ`, so `fejerInt` is a genuine integral and not Lean's junk value `0`. The majorant is
  `κ² C₀ log² 3` on `(0, 1]` and `36 C₀ t^(-3/2)` on `(1, ∞)` (`log_add_two_sq_le`).
* Pointwise kernel facts: `0 ≤ (sin κt/t)² ≤ min(κ², t⁻²)` (`fejerKer_le_sq`,
  `fejerKer_le_inv_sq`) and Jordan's lower bound `(sin κt/t)² ≥ (2κ/π)²` for `0 ≤ κt ≤ π/2`
  (`fejerKer_lower`).
* `fejer_apriori`: `∫₀ᵁ f ≤ (π²/4) U² I_f(1/U)` for `U > 0`, the standard a priori bound, and
  `fejer_apriori_window`: when `1/U` satisfies the window hypothesis,
  `∫₀ᵁ f ≤ (π²/4)(π/2 + ε) U log U`.
* `fejer_ibp`, the key identity of the representation step (two integrations by parts in `λ`,
  exact, `u ≠ 0`):
  `∫₀ᴺ (N - λ) cos(2λs) cos(2λu) dλ = ½ cos(2Ns) (sin Nu/u)²
     + 2 ∫₀ᴺ (s sin(2λs) - s²(N - λ) cos(2λs)) (sin λu/u)² dλ`.
  Integrated over `s ∈ [-a, a]` it writes the smoothed indicator
  `φ_{N,a}(u) = (πN)⁻¹ ∫_{u-a}^{u+a} (sin Nv/v)² dv` as one Fejér kernel plus a bounded density of
  Fejér kernels `(sin λu/u)²`, `λ ∈ [0, N]` (`ConvReprStatement`, proved in run 25 as
  `convRepr_holds`, `FejerRepr.lean`).
* `logSqBounded_log`: `f(t) = log(t + 2)` meets the growth condition with `C₀ = 2`. Numerically
  (run 24, Python) its Fejér integral is `(π/2)κ log(1/κ) + c₁κ + o(κ)` with
  `c₁ = (π/2)(1 - γ - log 2)`, so the window hypothesis holds for all large `T` and G3 is not
  vacuous. This is numerical evidence only; it is not proved in Lean.

Stated here as `Prop`s and proved in run 25: `FejerKernelIntegralStatement`
(`∫_{t>0} (sin κt/t)² dt = πκ/2`; `fejerKernelIntegral_holds`, `FejerKernel.lean`),
`FejerCrudeBoundStatement` (the bound used for the part of `κ` below the window;
`fejerCrudeBound_holds`, `FejerCrude.lean`) and `ConvReprStatement` (`convRepr_holds`,
`FejerRepr.lean`). The route from them to G3 (run 24's lemma chain L1–L7, in the checkpoint doc)
also needs the majorant (L1, proved in run 25 as `convCut_majorant`, `FejerSandwich.lean`), the
minorant (L2, `MinorantStatement`), `φ_{N,a} ≤ 1` (`ConvCutLeOneStatement`) and the mixture
identity (L4, `MixtureStatement`), all three proved in run 26 (`FejerMixture.lean`), the main-term and error bounds (L5–L6, stated there as
`MixtureAsympStatement`), the mass of `φ_{N,a}` (`ConvCutMassStatement`) and the assembly (L7),
all three proved in run 28 (`mixtureAsymp_holds`, `convCutMass_holds`, `fejerTauber_holds`,
`FejerAssembly.lean`). So G3 is a theorem.

This is known mathematics: G3 is a leading-order form of Goldston–Montgomery's Lemma 4 (Chan's
Lemma 3.5 has a wider window and secondary terms). GM use a cutoff compactly supported in `t`,
so their Fejér mixture runs over all frequencies; run 24's route is the dual one, a band-limited
majorant and minorant of the indicator (the standard Fourier–Tauberian method of Beurling–Selberg
type; Graham–Vaaler, Trans. AMS 265 (1981)), so only `κ ≤ N/T` is used. Nothing here bears on
whether `AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set
open scoped Real

namespace MPCClean

/-! ## Definitions and statements -/

/-- The Fejér kernel `(sin κt / t)²`. In Lean `x / 0 = 0`, so its value at `t = 0` is `0`; only
`t > 0` matters below. -/
noncomputable def fejerKer (κ t : ℝ) : ℝ := (Real.sin (κ * t) / t) ^ 2

/-- The Fejér integral `I_f(κ) = ∫_{t > 0} (sin κt / t)² f(t) dt`. -/
noncomputable def fejerInt (f : ℝ → ℝ) (κ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), fejerKer κ t * f t

/-- The growth condition of G3: `f` is measurable and `0 ≤ f(t) ≤ C₀ log²(t + 2)` for `t ≥ 0`.
For `f_X(t) = 4|S_X(t)|²` it follows under RH from Chan's Lemma 3.7,
`∑_γ 1/(1 + (t - γ)²) ≪ log(t + 2)` (Davenport, p. 98). -/
def LogSqBounded (C₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ f t ∧ f t ≤ C₀ * Real.log (t + 2) ^ 2

/-- STATEMENT of G3, a uniform windowed leading-order variant of the Tauberian step of
Goldston–Montgomery 1987, Lemma 4 (Chan, arXiv math/0206292, Lemma 3.5, assumes a rate on a wider
window and has secondary terms). Proved in run 28: `fejerTauber_holds` (`FejerAssembly.lean`). `T₀` does not depend on
`f`, which G3's use inside `GMConverseStatement` needs (`f = f_X` varies with `X`). -/
def FejerTauberStatement : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ ε' : ℝ, 0 < ε' → ∃ ε : ℝ, 0 < ε ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ f : ℝ → ℝ, LogSqBounded C₀ f →
    (∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
      |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) →
    |(∫ t in (0 : ℝ)..T, f t) - T * Real.log T| ≤ ε' * T * Real.log T

/-- STATEMENT of the kernel integral `∫_{t>0} (sin κt / t)² dt = πκ/2` for `κ > 0` (classical;
equivalent to Dirichlet's integral). Proved in run 25: `fejerKernelIntegral_holds`
(`FejerKernel.lean`). -/
def FejerKernelIntegralStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∫ t in Ioi (0 : ℝ), fejerKer κ t = π / 2 * κ

/-- STATEMENT of the crude bound for `κ` below the window: with `L = log(1/κ + 2)`,
`I_f(κ) ≤ C₀ (κ L² + κ (L² + 2L + 2))`. Split at `t = 1/κ`: `(sin κt/t)² ≤ κ²` below, `≤ t⁻²` above,
`log(t + 2) ≤ L + log(κt)` for `t ≥ 1/κ`, and `∫_A^∞ (L + log(t/A))² t⁻² dt = (L² + 2L + 2)/A`.
Proved in run 25: `fejerCrudeBound_holds` (`FejerCrude.lean`). Checked numerically in run 24:
for `f = log²(t + 2)` the ratio of the two sides
rises from 0.39 at `κ = 1` to 0.71 at `κ = 10⁻⁶` and tends to `π/4` as `κ → 0`. Chan's proof of his
Lemma 3.5 uses the same bound in the form `I(κ) ≪ κ log²(2 + 1/κ)`. -/
def FejerCrudeBoundStatement : Prop :=
  ∀ C₀ : ℝ, ∀ f : ℝ → ℝ, LogSqBounded C₀ f → ∀ κ : ℝ, 0 < κ →
    fejerInt f κ ≤ C₀ * (κ * Real.log (1 / κ + 2) ^ 2
      + κ * (Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2))

/-- The smoothed indicator `φ_{N,a}(u) = (πN)⁻¹ ∫_{u-a}^{u+a} (sin Nv / v)² dv`, the indicator of
`[-a, a]` convolved with the Fejér approximate identity `(πN)⁻¹ (sin Nv / v)²`. -/
noncomputable def convCut (N a u : ℝ) : ℝ := ∫ v in (u - a)..(u + a), fejerKer N v / (π * N)

/-- The Fejér density of `φ_{N,a}`:
`w_{N,a}(λ) = (4/(πN)) ∫_{-a}^{a} (s sin(2λs) - (N - λ) s² cos(2λs)) ds`. -/
noncomputable def convDensity (N a l : ℝ) : ℝ :=
  4 / (π * N) * ∫ s in (-a)..a, (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))

/-- STATEMENT of the representation step: for `N > 0`, `a > 0` and `u ≠ 0`,
`φ_{N,a}(u) = sin(2Na)/(πN²) · (sin Nu/u)² + ∫₀ᴺ w_{N,a}(λ) (sin λu/u)² dλ`.
It follows from `fejer_ibp` integrated over `s ∈ [-a, a]`, the cosine form
`(sin Nv/v)² = 2∫₀ᴺ (N - λ) cos(2λv) dλ` and Fubini on a box. It is Goldston–Montgomery's Lemma 3
(Chan's Lemma 3.3, `K̂(t) = ∫₀^∞ K''(x) (sin πtx/πt)² dx`) on the Fourier side, extended to a
transform `φ̂` whose derivative jumps at `2N`; the jump gives the atom. Proved in run 25:
`convRepr_holds` (`FejerRepr.lean`); checked
numerically in run 24 (agreement to `10⁻¹⁶`, confirmed by the reviewer). -/
def ConvReprStatement : Prop :=
  ∀ N a u : ℝ, 0 < N → 0 < a → u ≠ 0 →
    convCut N a u = Real.sin (2 * (N * a)) / (π * N ^ 2) * fejerKer N u
      + ∫ l in (0 : ℝ)..N, convDensity N a l * fejerKer l u

/-! ## Pointwise kernel facts -/

theorem sin_sq_le_sq_self (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.sin y ^ 2 ≤ y ^ 2 := by
    intro y hy
    have h1 : Real.sin y ≤ y := Real.sin_le hy
    have h2 : -y ≤ Real.sin y := by
      rcases le_or_gt y π with h | h
      · have := Real.sin_nonneg_of_nonneg_of_le_pi hy h
        linarith
      · have := Real.neg_one_le_sin y
        have := Real.pi_gt_three
        linarith
    exact sq_le_sq' h2 h1
  rcases le_or_gt 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rwa [Real.sin_neg, neg_sq, neg_sq] at this

theorem fejerKer_nonneg (κ t : ℝ) : 0 ≤ fejerKer κ t := sq_nonneg _

/-- `(sin κt / t)² ≤ κ²`. -/
theorem fejerKer_le_sq (κ t : ℝ) : fejerKer κ t ≤ κ ^ 2 := by
  unfold fejerKer
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [div_zero]
    nlinarith [sq_nonneg κ]
  · rw [div_pow]
    have h1 : Real.sin (κ * t) ^ 2 ≤ (κ * t) ^ 2 := sin_sq_le_sq_self _
    have h2 : (0 : ℝ) < t ^ 2 := by positivity
    rw [div_le_iff₀ h2]
    calc Real.sin (κ * t) ^ 2 ≤ (κ * t) ^ 2 := h1
      _ = κ ^ 2 * t ^ 2 := by ring

/-- `(sin κt / t)² ≤ 1/t²`. -/
theorem fejerKer_le_inv_sq (κ t : ℝ) : fejerKer κ t ≤ 1 / t ^ 2 := by
  unfold fejerKer
  rw [div_pow]
  have h1 : Real.sin (κ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  gcongr

/-- Jordan's inequality for the kernel: `(sin κt / t)² ≥ (2κ/π)²` for `t > 0`, `κ ≥ 0` and
`κt ≤ π/2`. -/
theorem fejerKer_lower {κ t : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (h : κ * t ≤ π / 2) :
    (2 / π * κ) ^ 2 ≤ fejerKer κ t := by
  unfold fejerKer
  have hs : 2 / π * (κ * t) ≤ Real.sin (κ * t) := Real.mul_le_sin (by positivity) h
  have h1 : 2 / π * κ ≤ Real.sin (κ * t) / t := by
    rw [le_div_iff₀ ht]
    calc 2 / π * κ * t = 2 / π * (κ * t) := by ring
      _ ≤ Real.sin (κ * t) := hs
  have h0 : 0 ≤ 2 / π * κ := by positivity
  exact pow_le_pow_left₀ h0 h1 2

theorem measurable_fejerKer (κ : ℝ) : Measurable (fejerKer κ) := by
  have h1 : Measurable fun t : ℝ => Real.sin (κ * t) :=
    (by fun_prop : Continuous fun t : ℝ => Real.sin (κ * t)).measurable
  exact (h1.div measurable_id).pow_const 2

/-! ## The growth condition and integrability -/

theorem logSqBounded_C_nonneg {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) : 0 ≤ C₀ := by
  obtain ⟨_, hfb⟩ := hf
  obtain ⟨h0, h1⟩ := hfb 0 le_rfl
  have hl : 0 < Real.log (0 + 2) ^ 2 := by
    have : 0 < Real.log (0 + 2) := Real.log_pos (by norm_num)
    positivity
  by_contra hneg
  have : C₀ * Real.log (0 + 2) ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hl
  linarith

/-- `log²(t + 2) ≤ 36 t^(1/2)` for `t ≥ 1`. -/
theorem log_add_two_sq_le {t : ℝ} (ht : 1 ≤ t) : Real.log (t + 2) ^ 2 ≤ 36 * t ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hq : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hlt : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    have hpos : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow ht0] at h1
    linarith
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hle : Real.log (t + 2) ≤ Real.log 3 + Real.log t := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) ht0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hnn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hb : Real.log (t + 2) ≤ 6 * t ^ (1 / 4 : ℝ) := by linarith
  have hsq : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  calc Real.log (t + 2) ^ 2 ≤ (6 * t ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hb 2
    _ = 36 * t ^ (1 / 2 : ℝ) := by rw [mul_pow, hsq]; norm_num

/-- **The Fejér integral is a genuine integral**: under the growth condition,
`t ↦ (sin κt / t)² f(t)` is integrable on `(0, ∞)` for every `κ`. -/
theorem fejer_integrableOn {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (κ : ℝ) :
    IntegrableOn (fun t => fejerKer κ t * f t) (Ioi (0 : ℝ)) := by
  have hC := logSqBounded_C_nonneg hf
  obtain ⟨hfm, hfb⟩ := hf
  have hmeas : Measurable fun t => fejerKer κ t * f t := (measurable_fejerKer κ).mul hfm
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := κ ^ 2 * (C₀ * Real.log 3 ^ 2))
      measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => ?_))
    show ‖fejerKer κ t * f t‖ ≤ _
    obtain ⟨h0, h1⟩ := hfb t ht.1.le
    have hk := fejerKer_le_sq κ t
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [ht.1])
    have hl : Real.log (t + 2) ≤ Real.log 3 :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hl2 : Real.log (t + 2) ^ 2 ≤ Real.log 3 ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have hf3 : f t ≤ C₀ * Real.log 3 ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hl2 hC)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fejerKer_nonneg κ t) h0)]
    exact mul_le_mul hk hf3 h0 (sq_nonneg κ)
  · have hint : IntegrableOn (fun t : ℝ => 36 * C₀ * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) _
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := by linarith
    obtain ⟨h0, h1⟩ := hfb t ht0.le
    show ‖fejerKer κ t * f t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fejerKer_nonneg κ t) h0)]
    have hk := fejerKer_le_inv_sq κ t
    have hlog := log_add_two_sq_le ht1.le
    have hf' : f t ≤ C₀ * (36 * t ^ (1 / 2 : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left hlog hC)
    have hrp : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ 2 := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub ht0, Real.rpow_two]
    calc fejerKer κ t * f t ≤ 1 / t ^ 2 * (C₀ * (36 * t ^ (1 / 2 : ℝ))) :=
          mul_le_mul hk hf' h0 (by positivity)
      _ = 36 * C₀ * t ^ (-(3 / 2) : ℝ) := by rw [hrp]; ring

theorem fejerInt_nonneg {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (κ : ℝ) :
    0 ≤ fejerInt f κ := by
  obtain ⟨_, hfb⟩ := hf
  exact setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (fejerKer_nonneg κ t) (hfb t (le_of_lt ht)).1)

/-- `f(t) = log(t + 2)` meets the growth condition with `C₀ = 2` (so `LogSqBounded` is not
vacuous; its Fejér integral meets G3's window hypothesis for large `T`, checked numerically). -/
theorem logSqBounded_log : LogSqBounded 2 (fun t => Real.log (t + 2)) := by
  unfold LogSqBounded
  refine ⟨Real.measurable_log.comp (measurable_id.add_const 2), fun t ht => ⟨?_, ?_⟩⟩
  · exact Real.log_nonneg (by linarith)
  · have h2 : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
    have h3 := Real.log_two_gt_d9
    nlinarith [mul_self_nonneg (Real.log (t + 2) - 1 / 2)]

/-! ## The a priori bound -/

/-- **A priori bound**: `∫₀ᵁ f ≤ (π²/4) U² I_f(1/U)` for `U > 0`. On `(0, U]`, `κ = 1/U` gives
`κt ≤ 1 ≤ π/2`, so `(sin κt/t)² ≥ 4/(π²U²)` (Jordan). -/
theorem fejer_apriori {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) {U : ℝ} (hU : 0 < U) :
    ∫ t in (0 : ℝ)..U, f t ≤ π ^ 2 / 4 * U ^ 2 * fejerInt f U⁻¹ := by
  have hC := logSqBounded_C_nonneg hf
  have hI := fejer_integrableOn hf U⁻¹
  obtain ⟨hfm, hfb⟩ := hf
  have hfi : IntegrableOn f (Ioc 0 U) := by
    refine Measure.integrableOn_of_bounded (M := C₀ * Real.log (U + 2) ^ 2)
      measure_Ioc_lt_top.ne hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => ?_))
    obtain ⟨h0, h1⟩ := hfb t ht.1.le
    show ‖f t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [ht.1])
    have hl : Real.log (t + 2) ≤ Real.log (U + 2) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2) hC)
  rw [intervalIntegral.integral_of_le hU.le]
  have hc : 0 < π ^ 2 / 4 * U ^ 2 := by positivity
  have hpt : ∀ t ∈ Ioc (0 : ℝ) U, f t ≤ π ^ 2 / 4 * U ^ 2 * (fejerKer U⁻¹ t * f t) := by
    intro t ht
    have h0 := (hfb t ht.1.le).1
    have hκt : U⁻¹ * t ≤ π / 2 := by
      have h1 : U⁻¹ * t ≤ 1 := by
        rw [inv_mul_le_iff₀ hU]
        linarith [ht.2]
      linarith [Real.pi_gt_three]
    have hk := fejerKer_lower ht.1 (inv_nonneg.mpr hU.le) hκt
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hU0 : U ≠ 0 := hU.ne'
    have e : π ^ 2 / 4 * U ^ 2 * (2 / π * U⁻¹) ^ 2 = 1 := by
      field_simp
      norm_num
    have hk' : 1 ≤ π ^ 2 / 4 * U ^ 2 * fejerKer U⁻¹ t := by
      calc (1 : ℝ) = π ^ 2 / 4 * U ^ 2 * (2 / π * U⁻¹) ^ 2 := e.symm
        _ ≤ π ^ 2 / 4 * U ^ 2 * fejerKer U⁻¹ t := mul_le_mul_of_nonneg_left hk hc.le
    calc f t = 1 * f t := (one_mul _).symm
      _ ≤ (π ^ 2 / 4 * U ^ 2 * fejerKer U⁻¹ t) * f t := mul_le_mul_of_nonneg_right hk' h0
      _ = π ^ 2 / 4 * U ^ 2 * (fejerKer U⁻¹ t * f t) := by ring
  have hIoc : IntegrableOn (fun t => fejerKer U⁻¹ t * f t) (Ioc 0 U) :=
    hI.mono_set Ioc_subset_Ioi_self
  calc ∫ t in Ioc 0 U, f t ≤ ∫ t in Ioc 0 U, π ^ 2 / 4 * U ^ 2 * (fejerKer U⁻¹ t * f t) :=
        setIntegral_mono_on hfi (Integrable.const_mul hIoc _) measurableSet_Ioc hpt
    _ = π ^ 2 / 4 * U ^ 2 * ∫ t in Ioc 0 U, fejerKer U⁻¹ t * f t := integral_const_mul _ _
    _ ≤ π ^ 2 / 4 * U ^ 2 * fejerInt f U⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => fejerKer U⁻¹ t * f t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (fejerKer_nonneg _ _) (hfb t (le_of_lt ht)).1
        have hsub : Ioc (0 : ℝ) U ≤ᵐ[volume] Ioi (0 : ℝ) :=
          Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
        exact setIntegral_mono_set hI hnn hsub

/-- **A priori bound on the window**: if `κ = 1/U` meets G3's window hypothesis with error `ε`
and `U ≥ 1`, then `∫₀ᵁ f ≤ (π²/4)(π/2 + ε) U log U`. -/
theorem fejer_apriori_window {C₀ ε U : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) (hU1 : 1 ≤ U)
    (hwin : |fejerInt f U⁻¹ - π / 2 * U⁻¹ * Real.log (1 / U⁻¹)|
      ≤ ε * U⁻¹ * Real.log (1 / U⁻¹)) :
    ∫ t in (0 : ℝ)..U, f t ≤ π ^ 2 / 4 * (π / 2 + ε) * U * Real.log U := by
  have hU : 0 < U := by linarith
  have h1 := fejer_apriori hf hU
  have hlog : Real.log (1 / U⁻¹) = Real.log U := by rw [one_div, inv_inv]
  rw [hlog] at hwin
  have h2 : fejerInt f U⁻¹ ≤ (π / 2 + ε) * U⁻¹ * Real.log U := by
    have := (abs_le.mp hwin).2
    linarith
  have hUU : U ^ 2 * U⁻¹ = U := by rw [sq, mul_assoc, mul_inv_cancel₀ hU.ne', mul_one]
  calc ∫ t in (0 : ℝ)..U, f t ≤ π ^ 2 / 4 * U ^ 2 * fejerInt f U⁻¹ := h1
    _ ≤ π ^ 2 / 4 * U ^ 2 * ((π / 2 + ε) * U⁻¹ * Real.log U) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = π ^ 2 / 4 * (π / 2 + ε) * (U ^ 2 * U⁻¹) * Real.log U := by ring
    _ = π ^ 2 / 4 * (π / 2 + ε) * U * Real.log U := by rw [hUU]

/-! ## The representation step: two integrations by parts in `λ` -/

/-- `k(λ) = (N - λ) cos(2λs)`. -/
noncomputable def fejKfun (N s l : ℝ) : ℝ := (N - l) * Real.cos (2 * (l * s))

/-- `k'(λ) = -cos(2λs) - (N - λ) · 2s sin(2λs)`. -/
noncomputable def fejKder (N s l : ℝ) : ℝ :=
  -Real.cos (2 * (l * s)) - (N - l) * (2 * s * Real.sin (2 * (l * s)))

/-- `k''(λ) = 4s sin(2λs) - 4s²(N - λ) cos(2λs)`. -/
noncomputable def fejKder2 (N s l : ℝ) : ℝ :=
  4 * s * Real.sin (2 * (l * s)) - 4 * s ^ 2 * (N - l) * Real.cos (2 * (l * s))

theorem hasDerivAt_fejKfun (N s x : ℝ) :
    HasDerivAt (fun l => fejKfun N s l) (fejKder N s x) x := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * (y * s)) (2 * s) x :=
    (hasDerivAt_mul_const s).const_mul 2
  have hc := (Real.hasDerivAt_cos (2 * (x * s))).comp x h0
  have hl : HasDerivAt (fun y : ℝ => N - y) (-1) x := (hasDerivAt_id' x).const_sub N
  have hp := hl.mul hc
  show HasDerivAt (fun l => (N - l) * Real.cos (2 * (l * s))) _ x
  refine hp.congr_deriv ?_
  simp only [fejKder, Function.comp_apply]
  ring

theorem hasDerivAt_fejKder (N s x : ℝ) :
    HasDerivAt (fun l => fejKder N s l) (fejKder2 N s x) x := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * (y * s)) (2 * s) x :=
    (hasDerivAt_mul_const s).const_mul 2
  have hc := h0.cos
  have hs := h0.sin
  have hl : HasDerivAt (fun y : ℝ => N - y) (-1) x := (hasDerivAt_id' x).const_sub N
  have hp := hc.neg.sub (hl.mul (hs.const_mul (2 * s)))
  show HasDerivAt
    (fun l => -Real.cos (2 * (l * s)) - (N - l) * (2 * s * Real.sin (2 * (l * s)))) _ x
  refine hp.congr_deriv ?_
  simp only [fejKder2]
  ring

/-- `G(λ) = (sin λu / u)²` has derivative `sin(2λu)/u` (`u ≠ 0`). -/
theorem hasDerivAt_fejerKer_fst {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (fun l => fejerKer l u) (Real.sin (2 * (x * u)) / u) x := by
  have h0 : HasDerivAt (fun y : ℝ => y * u) u x := hasDerivAt_mul_const u
  have h1 : HasDerivAt (fun y : ℝ => Real.sin (y * u)) (Real.cos (x * u) * u) x := h0.sin
  have h2 := h1.div_const u
  have h3 := h2.mul h2
  have e : (fun l => fejerKer l u) = fun y => Real.sin (y * u) / u * (Real.sin (y * u) / u) := by
    funext y
    unfold fejerKer
    ring
  rw [e]
  refine h3.congr_deriv ?_
  rw [Real.sin_two_mul]
  field_simp
  ring

/-- `G'(λ) = sin(2λu)/u` has derivative `2 cos(2λu)` (`u ≠ 0`). -/
theorem hasDerivAt_sin_two_div {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (fun l => Real.sin (2 * (l * u)) / u) (2 * Real.cos (2 * (x * u))) x := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * (y * u)) (2 * u) x :=
    (hasDerivAt_mul_const u).const_mul 2
  have h1 := ((Real.hasDerivAt_sin (2 * (x * u))).comp x h0).div_const u
  refine h1.congr_deriv ?_
  field_simp

/-- **The integration-by-parts identity** behind `ConvReprStatement`: for `u ≠ 0`,
`∫₀ᴺ (N - λ) cos(2λs) cos(2λu) dλ
  = ½ cos(2Ns) (sin Nu/u)² + 2 ∫₀ᴺ (s sin(2λs) - s²(N - λ) cos(2λs)) (sin λu/u)² dλ`.
Two integrations by parts against `G(λ) = (sin λu/u)²`, with `G'' = 2 cos(2λu)`,
`k(N) = 0`, `G(0) = G'(0) = 0` and `k'(N) = -cos(2Ns)`. -/
theorem fejer_ibp {u : ℝ} (hu : u ≠ 0) (N s : ℝ) :
    ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u)) =
      Real.cos (2 * (N * s)) / 2 * fejerKer N u
        + 2 * ∫ l in (0 : ℝ)..N,
            (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u := by
  have hk : ∀ x ∈ uIcc (0 : ℝ) N, HasDerivAt (fun l => fejKfun N s l) (fejKder N s x) x :=
    fun x _ => hasDerivAt_fejKfun N s x
  have hk' : ∀ x ∈ uIcc (0 : ℝ) N, HasDerivAt (fun l => fejKder N s l) (fejKder2 N s x) x :=
    fun x _ => hasDerivAt_fejKder N s x
  have hG : ∀ x ∈ uIcc (0 : ℝ) N,
      HasDerivAt (fun l => fejerKer l u) (Real.sin (2 * (x * u)) / u) x :=
    fun x _ => hasDerivAt_fejerKer_fst hu x
  have hG1 : ∀ x ∈ uIcc (0 : ℝ) N,
      HasDerivAt (fun l => Real.sin (2 * (l * u)) / u) (2 * Real.cos (2 * (x * u))) x :=
    fun x _ => hasDerivAt_sin_two_div hu x
  have i1 : IntervalIntegrable (fun x => fejKder N s x) volume 0 N := by
    apply Continuous.intervalIntegrable
    unfold fejKder
    fun_prop
  have i2 : IntervalIntegrable (fun x => 2 * Real.cos (2 * (x * u))) volume 0 N := by
    apply Continuous.intervalIntegrable
    fun_prop
  have i3 : IntervalIntegrable (fun x => fejKder2 N s x) volume 0 N := by
    apply Continuous.intervalIntegrable
    unfold fejKder2
    fun_prop
  have i4 : IntervalIntegrable (fun x => Real.sin (2 * (x * u)) / u) volume 0 N := by
    apply Continuous.intervalIntegrable
    fun_prop
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hk hG1 i1 i2
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hk' hG i3 i4
  have v1 : fejKfun N s N = 0 := by simp [fejKfun]
  have v3 : fejerKer 0 u = 0 := by simp [fejerKer]
  have v4 : fejKder N s N = -Real.cos (2 * (N * s)) := by simp [fejKder]
  simp only [v1, v3, v4, zero_mul, mul_zero, Real.sin_zero, zero_div, sub_zero, zero_sub]
    at e1 e2
  have L : ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))
      = 1 / 2 * ∫ l in (0 : ℝ)..N, fejKfun N s l * (2 * Real.cos (2 * (l * u))) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext l
    unfold fejKfun
    ring
  have R : ∫ l in (0 : ℝ)..N,
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u
      = 1 / 4 * ∫ l in (0 : ℝ)..N, fejKder2 N s l * fejerKer l u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext l
    unfold fejKder2
    ring
  rw [L, R]
  linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2

end MPCClean

#print axioms MPCClean.sin_sq_le_sq_self
#print axioms MPCClean.fejerKer_nonneg
#print axioms MPCClean.fejerKer_le_sq
#print axioms MPCClean.fejerKer_le_inv_sq
#print axioms MPCClean.fejerKer_lower
#print axioms MPCClean.measurable_fejerKer
#print axioms MPCClean.logSqBounded_C_nonneg
#print axioms MPCClean.log_add_two_sq_le
#print axioms MPCClean.fejer_integrableOn
#print axioms MPCClean.fejerInt_nonneg
#print axioms MPCClean.logSqBounded_log
#print axioms MPCClean.fejer_apriori
#print axioms MPCClean.fejer_apriori_window
#print axioms MPCClean.hasDerivAt_fejKfun
#print axioms MPCClean.hasDerivAt_fejKder
#print axioms MPCClean.hasDerivAt_fejerKer_fst
#print axioms MPCClean.hasDerivAt_sin_two_div
#print axioms MPCClean.fejer_ibp
