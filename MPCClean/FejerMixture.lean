import Mathlib
import MPCClean.FejerSandwich
import MPCClean.FejerRepr

/-!
# Angle 13 step 16 (run 26): `φ ≤ 1`, the minorant L2 and the mixture identity L4

Run 24's route to G3 (`FejerTauberStatement`) sandwiches the indicator of `(0, 1]` between
band-limited Fejér mixtures. Run 25 proved K1, the representation L3, the crude bound and the
majorant L1, and stated three more steps as `Prop`s in `FejerSandwich.lean`. This file proves all
three, so every run-24 input to G3 up to L4 is now a theorem.

* `convCutLeOne_holds` (`ConvCutLeOneStatement`): `φ_{N,a}(u) ≤ 1`. With
  `H(x) = ∫₀ˣ (sin Nv/v)² dv`, `-πN/2 ≤ H(x) ≤ πN/2` for every real `x` (K1 and evenness), and
  `πN φ_{N,a}(u) = H(u + a) - H(u - a)`.
* `minorant_holds` (`MinorantStatement`, **L2**): for `u > 1`,
  `φ_{N,1-δ}(u) ≤ (8/(3πNδ²)) ∫₀² (sin λu/u)² dλ`. The window `[u - 1 + δ, u + 1 - δ]` lies in
  `[δu, ∞)` and has length at most 2, so `φ_{N,1-δ}(u) ≤ 2/(πNδ²u²)` (`convCut_tail_le`); and
  `∫₀² (sin λu/u)² dλ = u⁻²(1 - sin(4u)/(4u)) ≥ 3/(4u²)` for `u ≥ 1` (`integral_minorant_g`,
  `minorant_g_ge`).
* `mixture_holds` (`MixtureStatement`, **L4**): for `f` with `0 ≤ f(t) ≤ C₀ log²(t + 2)`, `Λ ≥ 0`,
  `T > 0` and a measurable `w` bounded on `[0, Λ]`,
  `∫_{t>0} f(t) (β K(Λ, t/T) + ∫₀^Λ w(λ) K(λ, t/T) dλ) dt
    = β T² I_f(Λ/T) + T² ∫₀^Λ w(λ) I_f(λ/T) dλ`.
  Fubini on `(0, ∞) × (0, Λ]` with the product majorant `min(Λ², T²/t²) f(t) · W`
  (`mixture_prod_integrable`, using `integrableOn_kernel_mul`), and `K(λ, t/T) = T² K(λ/T, t)`.
* `convCut_mixture`: L4 applied to `φ_{N,a}` through L3 (`convRepr_holds`), with the density
  bound `|w_{N,a}(λ)| ≤ (4/(πN))(a + a²N)(2a)` on `[0, N]` (`abs_convDensity_le`) and its
  measurability (`measurable_convDensity`).
* `mixture_integrable`, `convCut_integrable`: `t ↦ f(t) φ(t/T)` is integrable on `(0, ∞)` for a
  Fejér mixture `φ` and for `φ_{N,a}`, so the sandwich integrals are genuine integrals;
  `convCut_integral_eq` is L3 inside the integral.
* `mixture_one`: L4 with `f ≡ 1` and K1 give the total mass of a Fejér mixture,
  `∫_{t>0} (β K(Λ, t/T) + ∫₀^Λ w K(λ, t/T)) dt = T (π/2)(βΛ + ∫₀^Λ w(λ) λ dλ)`, and
  `convCut_coef_of_mass` turns `ConvCutMassStatement` into `(π/2)(βN + ∫₀ᴺ w_{N,a} λ) = a`.

Stated here: `MixtureAsympStatement` (run 24's L5–L6, the main term of a Fejér mixture from the
window hypothesis) and `ConvCutMassStatement` (`∫₀^∞ φ_{N,a} = a`). Both are proved in run 28
(`mixtureAsymp_holds`, `convCutMass_holds`, `FejerAssembly.lean`), which also does the assembly
L7 and proves G3 (`fejerTauber_holds`).

Known mathematics (Goldston–Montgomery 1987, Lemmas 3–4; Chan, arXiv math/0206292,
Lemmas 3.3–3.5; the band-limited sandwich is in the spirit of Beurling–Selberg). Nothing here
bears on `AvgPairHyp η` (the core barrier).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## `φ_{N,a} ≤ 1` -/

/-- `∫₀ˣ (sin Nv/v)² dv ≤ πN/2` for every real `x` (`N > 0`). -/
theorem fejer_integral_zero_le {N : ℝ} (hN : 0 < N) (x : ℝ) :
    ∫ v in (0 : ℝ)..x, fejerKer N v ≤ π / 2 * N := by
  rcases le_or_gt 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, ← fejerKernelIntegral_holds N hN]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun v => fejerKer N v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      exact fejerKer_nonneg N v
    have hsub : Ioc (0 : ℝ) x ≤ᵐ[volume] Ioi (0 : ℝ) :=
      Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
    exact setIntegral_mono_set (integrableOn_fejerKer N) hnn hsub
  · have h0 : 0 ≤ ∫ v in x..0, fejerKer N v :=
      intervalIntegral.integral_nonneg hx.le (fun v _ => fejerKer_nonneg N v)
    have hπN : 0 ≤ π / 2 * N := mul_nonneg (by positivity) hN.le
    rw [intervalIntegral.integral_symm]
    linarith

/-- `∫₀ˣ (sin Nv/v)² dv ≥ -πN/2` for every real `x` (`N > 0`), by evenness. -/
theorem fejer_integral_zero_ge {N : ℝ} (hN : 0 < N) (x : ℝ) :
    -(π / 2 * N) ≤ ∫ v in (0 : ℝ)..x, fejerKer N v := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (f := fun v => fejerKer N v)
  simp only [fejerKer_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]
  have := fejer_integral_zero_le hN (-x)
  linarith

/-- **`φ_{N,a} ≤ 1`** (`ConvCutLeOneStatement`). -/
theorem convCutLeOne_holds : ConvCutLeOneStatement := by
  intro N a u hN _
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  have hsplit : ∫ v in (u - a)..(u + a), fejerKer N v
      = (∫ v in (0 : ℝ)..(u + a), fejerKer N v) - ∫ v in (0 : ℝ)..(u - a), fejerKer N v :=
    (intervalIntegral.integral_interval_sub_left (intervalIntegrable_fejerKer N 0 (u + a))
      (intervalIntegrable_fejerKer N 0 (u - a))).symm
  have h1 := fejer_integral_zero_le hN (u + a)
  have h2 := fejer_integral_zero_ge hN (u - a)
  unfold convCut
  rw [intervalIntegral.integral_div, hsplit, div_le_iff₀ hπN, one_mul]
  linarith

/-- `φ_{N,a} ≥ 0` for `N > 0` and `a ≥ 0`. -/
theorem convCut_nonneg {N a : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (u : ℝ) : 0 ≤ convCut N a u := by
  unfold convCut
  exact intervalIntegral.integral_nonneg (by linarith)
    (fun v _ => div_nonneg (fejerKer_nonneg N v) (mul_pos Real.pi_pos hN).le)

/-! ## The minorant L2 -/

/-- For `N > 0`, `0 < δ < 1` and `u > 1`: `φ_{N,1-δ}(u) ≤ 2/(πNδ²u²)`. The window
`[u - 1 + δ, u + 1 - δ]` lies in `[δu, ∞)` (since `(1 - δ)(u - 1) ≥ 0`) and has length
`2(1 - δ) ≤ 2`, and `(sin Nv/v)² ≤ v⁻²`. -/
theorem convCut_tail_le {N δ u : ℝ} (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : 1 < u) :
    convCut N (1 - δ) u ≤ 2 / (π * N * δ ^ 2 * u ^ 2) := by
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  have hu0 : 0 < u := by linarith
  have hδu : 0 < δ * u := mul_pos hδ0 hu0
  have hab : u - (1 - δ) ≤ u + (1 - δ) := by linarith
  have hc : 0 ≤ 1 / (δ * u) ^ 2 / (π * N) := div_nonneg (by positivity) hπN.le
  have hpt : ∀ v ∈ Icc (u - (1 - δ)) (u + (1 - δ)),
      fejerKer N v / (π * N) ≤ 1 / (δ * u) ^ 2 / (π * N) := by
    intro v hv
    have hprod : 0 ≤ (1 - δ) * (u - 1) := mul_nonneg (by linarith) (by linarith)
    have hv1 : δ * u ≤ v := by nlinarith [hv.1]
    have hk : fejerKer N v ≤ 1 / (δ * u) ^ 2 :=
      (fejerKer_le_inv_sq N v).trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδu.le hv1 2))
    have h := mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hπN.le)
    simpa only [div_eq_mul_inv] using h
  have hmono : ∫ v in (u - (1 - δ))..(u + (1 - δ)), fejerKer N v / (π * N)
      ≤ ∫ _ in (u - (1 - δ))..(u + (1 - δ)), 1 / (δ * u) ^ 2 / (π * N) :=
    intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_fejerKer N _ _).div_const (π * N)) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen0 : u + (1 - δ) - (u - (1 - δ)) ≤ 2 := by linarith
  have hlen := mul_le_mul_of_nonneg_right hlen0 hc
  have e : 2 / (π * N * δ ^ 2 * u ^ 2) = 2 * (1 / (δ * u) ^ 2 / (π * N)) := by ring
  unfold convCut
  rw [e]
  linarith

/-- Primitive of `λ ↦ (sin λu/u)²`: `(λ/2 - sin(2λu)/(4u))/u²` (for `u ≠ 0`). -/
noncomputable def minPrim (u l : ℝ) : ℝ := (l / 2 - Real.sin (2 * (l * u)) / (4 * u)) / u ^ 2

theorem hasDerivAt_minPrim {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (minPrim u) (fejerKer x u) x := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * (y * u)) (2 * u) x :=
    (hasDerivAt_mul_const u).const_mul 2
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  have h2 := (h1.sub (h0.sin.div_const (4 * u))).div_const (u ^ 2)
  refine h2.congr_deriv ?_
  unfold fejerKer
  rw [div_pow, fejer_sin_sq_eq (x * u)]
  field_simp
  ring

/-- `g(u) = ∫₀² (sin λu/u)² dλ = u⁻²(1 - sin(4u)/(4u))` for `u ≠ 0`. -/
theorem integral_minorant_g {u : ℝ} (hu : u ≠ 0) :
    ∫ l in (0 : ℝ)..2, fejerKer l u = (1 - Real.sin (4 * u) / (4 * u)) / u ^ 2 := by
  have hcont : Continuous fun l : ℝ => fejerKer l u := by
    unfold fejerKer
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_minPrim hu x)
    (hcont.intervalIntegrable 0 2)]
  unfold minPrim
  rw [show (2 : ℝ) * (2 * u) = 4 * u by ring]
  simp only [zero_mul, mul_zero, Real.sin_zero, zero_div, sub_zero]
  ring

/-- `g(u) ≥ 3/(4u²)` for `u ≥ 1`. -/
theorem minorant_g_ge {u : ℝ} (hu : 1 ≤ u) :
    3 / (4 * u ^ 2) ≤ ∫ l in (0 : ℝ)..2, fejerKer l u := by
  have hu0 : 0 < u := by linarith
  rw [integral_minorant_g hu0.ne']
  have hs : Real.sin (4 * u) / (4 * u) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.sin_le_one (4 * u)
    linarith
  have h34 : 3 / 4 ≤ 1 - Real.sin (4 * u) / (4 * u) := by linarith
  have hinv : 0 ≤ (u ^ 2)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_right h34 hinv
  calc 3 / (4 * u ^ 2) = 3 / 4 * (u ^ 2)⁻¹ := by ring
    _ ≤ (1 - Real.sin (4 * u) / (4 * u)) * (u ^ 2)⁻¹ := h
    _ = (1 - Real.sin (4 * u) / (4 * u)) / u ^ 2 := by ring

/-- **L2, the minorant** (`MinorantStatement`). -/
theorem minorant_holds : MinorantStatement := by
  intro N δ hN hδ0 hδ1 u hu
  have h1 := convCut_tail_le hN hδ0 hδ1 hu
  have h2 := minorant_g_ge hu.le
  have hden : 0 < 3 * π * N * δ ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hN) (pow_pos hδ0 2)
  have hc : 0 ≤ 8 / (3 * π * N * δ ^ 2) := (div_pos (by norm_num) hden).le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have e : 8 / (3 * π * N * δ ^ 2) * (3 / (4 * u ^ 2)) = 2 / (π * N * δ ^ 2 * u ^ 2) := by ring
  linarith

/-! ## Integrability against a kernel bounded by `min(A, B/t²)` -/

/-- If `k` is measurable with `0 ≤ k(t) ≤ A` and `k(t) ≤ B/t²` for `t > 0`, then `t ↦ k(t) f(t)`
is integrable on `(0, ∞)` under the growth condition. The majorant is `A C₀ log² 3` on `(0, 1]`
and `36 B C₀ t^(-3/2)` on `(1, ∞)` (as in `fejer_integrableOn`). -/
theorem integrableOn_kernel_mul {C₀ A B : ℝ} {f k : ℝ → ℝ} (hf : LogSqBounded C₀ f)
    (hk : Measurable k) (hk0 : ∀ t, 0 < t → 0 ≤ k t) (hkA : ∀ t, 0 < t → k t ≤ A)
    (hkB : ∀ t, 0 < t → k t ≤ B / t ^ 2) :
    IntegrableOn (fun t => k t * f t) (Ioi (0 : ℝ)) := by
  have hC := logSqBounded_C_nonneg hf
  obtain ⟨hfm, hfb⟩ := hf
  have hmeas : Measurable fun t => k t * f t := hk.mul hfm
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := A * (C₀ * Real.log 3 ^ 2))
      measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun t ht => ?_))
    show ‖k t * f t‖ ≤ _
    obtain ⟨h0, h1⟩ := hfb t ht.1.le
    have hk0' := hk0 t ht.1
    have hkA' := hkA t ht.1
    have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith [ht.1])
    have hl : Real.log (t + 2) ≤ Real.log 3 :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hl2 : Real.log (t + 2) ^ 2 ≤ Real.log 3 ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have hf3 : f t ≤ C₀ * Real.log 3 ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hl2 hC)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0' h0)]
    exact mul_le_mul hkA' hf3 h0 (hk0'.trans hkA')
  · have hint : IntegrableOn (fun t : ℝ => 36 * B * C₀ * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) _
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := by linarith
    obtain ⟨h0, h1⟩ := hfb t ht0.le
    show ‖k t * f t‖ ≤ _
    have hk0' := hk0 t ht0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0' h0)]
    have hk := hkB t ht0
    have hlog := log_add_two_sq_le ht1.le
    have hf' : f t ≤ C₀ * (36 * t ^ (1 / 2 : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left hlog hC)
    have hrp : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ 2 := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub ht0, Real.rpow_two]
    calc k t * f t ≤ B / t ^ 2 * (C₀ * (36 * t ^ (1 / 2 : ℝ))) :=
          mul_le_mul hk hf' h0 (hk0'.trans hk)
      _ = 36 * B * C₀ * t ^ (-(3 / 2) : ℝ) := by rw [hrp]; ring

/-- `K(λ, t/T) ≤ min(Λ², T²/t²)` for `0 ≤ λ ≤ Λ`. -/
theorem fejerKer_div_le_min {l T t Λ : ℝ} (hl0 : 0 ≤ l) (hlΛ : l ≤ Λ) :
    fejerKer l (t / T) ≤ min (Λ ^ 2) (T ^ 2 / t ^ 2) := by
  refine le_min ((fejerKer_le_sq l (t / T)).trans (pow_le_pow_left₀ hl0 hlΛ 2)) ?_
  have h := fejerKer_le_inv_sq l (t / T)
  rwa [div_pow, one_div_div] at h

/-! ## The mixture identity L4 -/

/-- The joint integrand `(t, λ) ↦ f(t) w(λ) K(λ, t/T)` of L4 is integrable on
`(0, ∞) × (0, Λ]`, with majorant `min(Λ², T²/t²) f(t) · W`. -/
theorem mixture_prod_integrable {C₀ Λ T W : ℝ} {f w : ℝ → ℝ} (hf : LogSqBounded C₀ f)
    (hΛ : 0 ≤ Λ) (hw : Measurable w) (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W) :
    Integrable (Function.uncurry fun t l : ℝ => f t * (w l * fejerKer l (t / T)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Λ))) := by
  have hfm := hf.1
  have hfb := hf.2
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0 ⟨le_rfl, hΛ⟩)
  have hK : Measurable fun p : ℝ × ℝ => fejerKer p.2 (p.1 / T) := by
    have h1 : Measurable fun p : ℝ × ℝ => Real.sin (p.2 * (p.1 / T)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin (p.2 * (p.1 / T))).measurable
    have h2 : Measurable fun p : ℝ × ℝ => p.1 / T := measurable_fst.div_const T
    exact (h1.div h2).pow_const 2
  have hFm : Measurable (Function.uncurry fun t l : ℝ => f t * (w l * fejerKer l (t / T))) :=
    (hfm.comp measurable_fst).mul ((hw.comp measurable_snd).mul hK)
  have hkm : Measurable fun t : ℝ => min (Λ ^ 2) (T ^ 2 / t ^ 2) := by fun_prop
  have hkfi : IntegrableOn (fun t => min (Λ ^ 2) (T ^ 2 / t ^ 2) * f t) (Ioi (0 : ℝ)) :=
    integrableOn_kernel_mul hf hkm
      (fun t _ => le_min (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun t _ => min_le_left _ _) (fun t _ => min_le_right _ _)
  have hWi : IntegrableOn (fun _ : ℝ => W) (Ioc 0 Λ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ).mp intervalIntegrable_const
  have hG : Integrable (fun p : ℝ × ℝ => min (Λ ^ 2) (T ^ 2 / p.1 ^ 2) * f p.1 * W)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Λ))) :=
    Integrable.mul_prod hkfi hWi
  refine hG.mono' hFm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)).mpr
    (ae_of_all _ (fun p hp => ?_))
  have ht : 0 < p.1 := hp.1
  have hl0 : 0 ≤ p.2 := hp.2.1.le
  have hlΛ : p.2 ≤ Λ := hp.2.2
  have h0 : 0 ≤ f p.1 := (hfb p.1 ht.le).1
  have hwl : |w p.2| ≤ W := hwb p.2 ⟨hl0, hlΛ⟩
  have hKm : fejerKer p.2 (p.1 / T) ≤ min (Λ ^ 2) (T ^ 2 / p.1 ^ 2) :=
    fejerKer_div_le_min hl0 hlΛ
  have hK0 : 0 ≤ fejerKer p.2 (p.1 / T) := fejerKer_nonneg _ _
  have h1 : |w p.2| * fejerKer p.2 (p.1 / T) ≤ W * min (Λ ^ 2) (T ^ 2 / p.1 ^ 2) :=
    mul_le_mul hwl hKm hK0 hW
  show ‖f p.1 * (w p.2 * fejerKer p.2 (p.1 / T))‖ ≤ min (Λ ^ 2) (T ^ 2 / p.1 ^ 2) * f p.1 * W
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hK0]
  calc f p.1 * (|w p.2| * fejerKer p.2 (p.1 / T))
      ≤ f p.1 * (W * min (Λ ^ 2) (T ^ 2 / p.1 ^ 2)) := mul_le_mul_of_nonneg_left h1 h0
    _ = min (Λ ^ 2) (T ^ 2 / p.1 ^ 2) * f p.1 * W := by ring

/-- The atom term `t ↦ f(t) β K(Λ, t/T)` is integrable on `(0, ∞)`. -/
theorem mixture_atom_integrable {C₀ Λ T β : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) :
    Integrable (fun t => f t * (β * fejerKer Λ (t / T))) (volume.restrict (Ioi (0 : ℝ))) := by
  have e : (fun t => f t * (β * fejerKer Λ (t / T)))
      = fun t => β * T ^ 2 * (fejerKer (Λ / T) t * f t) := by
    funext t
    rw [fejerKer_div_scale T Λ t]
    ring
  rw [e]
  exact Integrable.const_mul (fejer_integrableOn hf (Λ / T)) _

/-- **L4, the mixture identity** (`MixtureStatement`). -/
theorem mixture_holds : MixtureStatement := by
  intro C₀ f hf Λ T β W hΛ _hT w hw hwb
  have hFi := mixture_prod_integrable (T := T) hf hΛ hw hwb
  have hAi := mixture_atom_integrable (Λ := Λ) (T := T) (β := β) hf
  have hBi : Integrable (fun t => ∫ l in Ioc 0 Λ, f t * (w l * fejerKer l (t / T)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hFi.integral_prod_left
  have hA : ∫ t in Ioi (0 : ℝ), f t * (β * fejerKer Λ (t / T))
      = β * T ^ 2 * fejerInt f (Λ / T) := by
    have e : (fun t => f t * (β * fejerKer Λ (t / T)))
        = fun t => β * T ^ 2 * (fejerKer (Λ / T) t * f t) := by
      funext t
      rw [fejerKer_div_scale T Λ t]
      ring
    unfold fejerInt
    rw [e, integral_const_mul]
  have hinner : ∀ l : ℝ, ∫ t in Ioi (0 : ℝ), f t * (w l * fejerKer l (t / T))
      = T ^ 2 * (w l * fejerInt f (l / T)) := by
    intro l
    have e : (fun t => f t * (w l * fejerKer l (t / T)))
        = fun t => T ^ 2 * w l * (fejerKer (l / T) t * f t) := by
      funext t
      rw [fejerKer_div_scale T l t]
      ring
    unfold fejerInt
    rw [e, integral_const_mul]
    ring
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ l in Ioc 0 Λ, f t * (w l * fejerKer l (t / T))
      = ∫ l in Ioc 0 Λ, ∫ t in Ioi (0 : ℝ), f t * (w l * fejerKer l (t / T)) :=
    integral_integral_swap hFi
  have hR : ∫ l in Ioc 0 Λ, ∫ t in Ioi (0 : ℝ), f t * (w l * fejerKer l (t / T))
      = T ^ 2 * ∫ l in Ioc 0 Λ, w l * fejerInt f (l / T) := by
    rw [← integral_const_mul]
    congr 1
    funext l
    exact hinner l
  have hL : ∫ t in Ioi (0 : ℝ), f t * (β * fejerKer Λ (t / T)
        + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))
      = ∫ t in Ioi (0 : ℝ), (f t * (β * fejerKer Λ (t / T))
        + ∫ l in Ioc 0 Λ, f t * (w l * fejerKer l (t / T))) := by
    congr 1
    funext t
    rw [intervalIntegral.integral_of_le hΛ, mul_add, integral_const_mul]
  rw [hL, integral_add hAi hBi, hA, hswap, hR, intervalIntegral.integral_of_le hΛ]

/-! ## L4 applied to `φ_{N,a}` -/

/-- `|s sin(2λs) - s²(N - λ) cos(2λs)| ≤ a + a²N` on `[0, N] × [-a, a]`. -/
theorem abs_reprD_le {N a l s : ℝ} (hl : l ∈ Icc 0 N) (hs : s ∈ Icc (-a) a) :
    |s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))| ≤ a + a ^ 2 * N := by
  have hN : 0 ≤ N := le_trans hl.1 hl.2
  have ha : 0 ≤ a := by linarith [hs.1, hs.2]
  have hsa : |s| ≤ a := abs_le.mpr ⟨hs.1, hs.2⟩
  have hs2 : s ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hsa 2
  have hNl : |N - l| ≤ N := abs_le.mpr ⟨by linarith [hl.1, hl.2], by linarith [hl.1, hl.2]⟩
  have e1 : |s * Real.sin (2 * (l * s))| ≤ a := by
    rw [abs_mul]
    have := mul_le_mul hsa (Real.abs_sin_le_one (2 * (l * s))) (abs_nonneg _) ha
    linarith
  have e2 : |s ^ 2 * (N - l) * Real.cos (2 * (l * s))| ≤ a ^ 2 * N := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have h3 := mul_le_mul hs2 hNl (abs_nonneg _) (sq_nonneg a)
    have h4 := mul_le_mul h3 (Real.abs_cos_le_one (2 * (l * s))) (abs_nonneg _)
      (mul_nonneg (sq_nonneg a) hN)
    linarith
  have f1 := abs_le.mp e1
  have f2 := abs_le.mp e2
  exact abs_le.mpr ⟨by linarith [f1.1, f2.2], by linarith [f1.2, f2.1]⟩

/-- The density `w_{N,a}` is measurable (`a ≥ 0`): a parametric integral of a continuous
function (`StronglyMeasurable.integral_prod_right`). -/
theorem measurable_convDensity (N : ℝ) {a : ℝ} (ha : 0 ≤ a) : Measurable (convDensity N a) := by
  have hm : Measurable (Function.uncurry fun l s : ℝ =>
      s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) := by
    have h : Continuous fun p : ℝ × ℝ =>
        p.2 * Real.sin (2 * (p.1 * p.2)) - p.2 ^ 2 * (N - p.1) * Real.cos (2 * (p.1 * p.2)) := by
      fun_prop
    exact h.measurable
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc (-a) a)) hm.stronglyMeasurable
  have e : (fun l => ∫ s in (-a)..a,
        (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))))
      = fun l => ∫ s, (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
          ∂(volume.restrict (Ioc (-a) a)) := by
    funext l
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hmeas : Measurable fun l => ∫ s in (-a)..a,
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) := by
    rw [e]
    exact h.measurable
  show Measurable fun l => 4 / (π * N) * ∫ s in (-a)..a,
    (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
  exact hmeas.const_mul _

/-- `|w_{N,a}(λ)| ≤ (4/(πN))(a + a²N)(2a)` for `λ ∈ [0, N]` (`N > 0`, `a ≥ 0`). -/
theorem abs_convDensity_le {N a l : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hl : l ∈ Icc 0 N) :
    |convDensity N a l| ≤ 4 / (π * N) * ((a + a ^ 2 * N) * (2 * a)) := by
  have hπN : 0 < π * N := mul_pos Real.pi_pos hN
  have hc : 0 < 4 / (π * N) := div_pos (by norm_num) hπN
  have haa : -a ≤ a := by linarith
  have k : ‖∫ s in (-a)..a,
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))‖
      ≤ (a + a ^ 2 * N) * |a - -a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le haa] at hs
    rw [Real.norm_eq_abs]
    exact abs_reprD_le hl ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, show a - -a = 2 * a by ring,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a)] at k
  unfold convDensity
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left k hc.le

/-- **`f φ(t/T)` is integrable** on `(0, ∞)` for a Fejér mixture `φ` (atom `β` at `Λ`, density
`w` bounded on `[0, Λ]`), so the integrals in L4 and in the sandwich are genuine integrals. -/
theorem mixture_integrable {C₀ Λ T β W : ℝ} {f w : ℝ → ℝ} (hf : LogSqBounded C₀ f)
    (hΛ : 0 ≤ Λ) (hw : Measurable w) (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W) :
    Integrable (fun t => f t * (β * fejerKer Λ (t / T)
        + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))) (volume.restrict (Ioi (0 : ℝ))) := by
  have hFi := mixture_prod_integrable (T := T) hf hΛ hw hwb
  have hAi := mixture_atom_integrable (Λ := Λ) (T := T) (β := β) hf
  have hBi : Integrable (fun t => ∫ l in Ioc 0 Λ, f t * (w l * fejerKer l (t / T)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hFi.integral_prod_left
  refine (hAi.add hBi).congr (ae_of_all _ (fun t => ?_))
  show f t * (β * fejerKer Λ (t / T)) + ∫ l in Ioc 0 Λ, f t * (w l * fejerKer l (t / T))
    = f t * (β * fejerKer Λ (t / T) + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))
  rw [intervalIntegral.integral_of_le hΛ, mul_add, integral_const_mul]

/-- L3 inside the integral: for `N, a, T > 0`,
`∫_{t>0} f(t) φ_{N,a}(t/T) dt = ∫_{t>0} f(t) (β K(N, t/T) + ∫₀ᴺ w_{N,a}(λ) K(λ, t/T) dλ) dt`
(`convRepr_holds` at every `t > 0`). -/
theorem convCut_integral_eq {f : ℝ → ℝ} {N a T : ℝ} (hN : 0 < N) (ha : 0 < a) (hT : 0 < T) :
    ∫ t in Ioi (0 : ℝ), f t * convCut N a (t / T)
      = ∫ t in Ioi (0 : ℝ), f t * (Real.sin (2 * (N * a)) / (π * N ^ 2) * fejerKer N (t / T)
          + ∫ l in (0 : ℝ)..N, convDensity N a l * fejerKer l (t / T)) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htT : t / T ≠ 0 := (div_pos ht hT).ne'
  rw [convRepr_holds N a (t / T) hN ha htT]

/-- `t ↦ f(t) φ_{N,a}(t/T)` is integrable on `(0, ∞)` (`N, a, T > 0`). -/
theorem convCut_integrable {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) {N a T : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hT : 0 < T) :
    Integrable (fun t => f t * convCut N a (t / T)) (volume.restrict (Ioi (0 : ℝ))) := by
  refine (mixture_integrable (T := T) (β := Real.sin (2 * (N * a)) / (π * N ^ 2)) hf hN.le
    (measurable_convDensity N ha.le) (fun l hl => abs_convDensity_le hN ha.le hl)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htT : t / T ≠ 0 := (div_pos ht hT).ne'
  rw [convRepr_holds N a (t / T) hN ha htT]

/-- **L4 for `φ_{N,a}`**: for `N, a, T > 0` and `f` meeting the growth condition,
`∫_{t>0} f(t) φ_{N,a}(t/T) dt = sin(2Na)/(πN²) · T² I_f(N/T) + T² ∫₀ᴺ w_{N,a}(λ) I_f(λ/T) dλ`. -/
theorem convCut_mixture {C₀ : ℝ} {f : ℝ → ℝ} (hf : LogSqBounded C₀ f) {N a T : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hT : 0 < T) :
    ∫ t in Ioi (0 : ℝ), f t * convCut N a (t / T)
      = Real.sin (2 * (N * a)) / (π * N ^ 2) * T ^ 2 * fejerInt f (N / T)
        + T ^ 2 * ∫ l in (0 : ℝ)..N, convDensity N a l * fejerInt f (l / T) := by
  rw [convCut_integral_eq hN ha hT]
  exact mixture_holds C₀ f hf N T _ (4 / (π * N) * ((a + a ^ 2 * N) * (2 * a))) hN.le hT
    (convDensity N a) (measurable_convDensity N ha.le) (fun l hl => abs_convDensity_le hN ha.le hl)

/-! ## The total mass of a Fejér mixture -/

/-- `I_1(κ) = πκ/2` for `κ > 0` (K1). -/
theorem fejerInt_one {κ : ℝ} (hκ : 0 < κ) : fejerInt (fun _ => (1 : ℝ)) κ = π / 2 * κ := by
  unfold fejerInt
  simp only [mul_one]
  exact fejerKernelIntegral_holds κ hκ

/-- **The mass of a Fejér mixture**: L4 with `f ≡ 1` and K1 give
`∫_{t>0} (β K(Λ, t/T) + ∫₀^Λ w(λ) K(λ, t/T) dλ) dt = T (π/2)(βΛ + ∫₀^Λ w(λ) λ dλ)`. -/
theorem mixture_one {Λ T β W : ℝ} (hΛ : 0 < Λ) (hT : 0 < T) {w : ℝ → ℝ} (hw : Measurable w)
    (hwb : ∀ l ∈ Icc 0 Λ, |w l| ≤ W) :
    ∫ t in Ioi (0 : ℝ), (β * fejerKer Λ (t / T) + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T))
      = T * (π / 2 * (β * Λ + ∫ l in (0 : ℝ)..Λ, w l * l)) := by
  have h := mixture_holds 3 (fun _ => 1) logSqBounded_one Λ T β W hΛ.le hT w hw hwb
  simp only [one_mul] at h
  rw [h, fejerInt_one (div_pos hΛ hT)]
  have hJ : ∫ l in (0 : ℝ)..Λ, w l * fejerInt (fun _ => (1 : ℝ)) (l / T)
      = ∫ l in (0 : ℝ)..Λ, π / 2 / T * (w l * l) := by
    rw [intervalIntegral.integral_of_le hΛ.le, intervalIntegral.integral_of_le hΛ.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    rw [fejerInt_one (div_pos hl.1 hT)]
    ring
  rw [hJ, intervalIntegral.integral_const_mul]
  have hT0 : T ≠ 0 := hT.ne'
  field_simp

/-! ## Stated here, proved in run 28 (`FejerAssembly.lean`) -/

/-- STATEMENT of run 24's L5–L6, the main term of a Fejér mixture. For `C₀ ≥ 0`, `Λ > 0`, `β`
and a measurable `w` with `|w| ≤ W` on `[0, Λ]`, and every `ε₁ > 0`, there are `ε > 0` and `T₀`
such that for `T ≥ T₀` and every `f` meeting the growth condition and G3's window hypothesis with
error `ε`,
`|∫_{t>0} f(t) φ(t/T) dt - (π/2)(βΛ + ∫₀^Λ w(λ) λ dλ) T log T| ≤ ε₁ T log T`,
`φ = β K(Λ, ·) + ∫₀^Λ w(λ) K(λ, ·) dλ`. As quantified, `ε` and `T₀` may depend on `w` as well
as on `C₀, Λ, β, W, ε₁`; the sketch below uses `w` only through `W`, and never depends on `f`.
On paper: L4 (`mixture_holds`). For `T` so large that `Λ ≤ 2 log² T`, every `λ ∈ [1/(2 log T), Λ]`
puts `κ = λ/T` in the window, so `T² I_f(λ/T) = (π/2)Tλ(log T - log λ)` up to `εTλ log(T/λ)`;
the atom is the case `λ = Λ`. Dropping `[0, 1/(2 log T)]` and the `-log λ` term from the main
term costs `O(T)`. Below the window the crude bound (`fejerCrudeBound_holds`) gives
`T² I_f(λ/T) ≤ C₀Tλ(2L² + 2L + 2)` with `L = log(T/λ + 2)`; with `λ log²(1/λ) ≤ 4` and
`λ ≤ 1/(2 log T)` (which controls the `λ log² T` part), its integral is `O(T)`. Proved in run 28:
`mixtureAsymp_holds` (`FejerAssembly.lean`), from the explicit `mixture_asymp_bound`. -/
def MixtureAsympStatement : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ Λ β W : ℝ, 0 < Λ → ∀ w : ℝ → ℝ, Measurable w →
    (∀ l ∈ Icc 0 Λ, |w l| ≤ W) → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ε : ℝ, 0 < ε ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ f : ℝ → ℝ, LogSqBounded C₀ f →
    (∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
      |fejerInt f κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)) →
    |(∫ t in Ioi (0 : ℝ), f t * (β * fejerKer Λ (t / T)
        + ∫ l in (0 : ℝ)..Λ, w l * fejerKer l (t / T)))
      - π / 2 * (β * Λ + ∫ l in (0 : ℝ)..Λ, w l * l) * (T * Real.log T)|
      ≤ ε₁ * (T * Real.log T)

/-- STATEMENT of the mass of `φ_{N,a}`: `∫_{u>0} φ_{N,a}(u) du = a` for `N, a > 0`. On paper,
with `k_N = (πN)⁻¹ (sin Nv/v)²` (so `∫_ℝ k_N = 1` by K1): `∫₀^∞ φ_{N,a} = ∫_{-a}^{a} G(s) ds` with
`G(s) = ∫_s^∞ k_N` (Fubini), and `G(s) + G(-s) = 1`. The integral is genuine, since
`φ_{N,a}(u) = O(u⁻²)`. With `mixture_one` and `convRepr_holds` it identifies the main-term
coefficient of `φ_{N,a}` as `a` (`convCut_coef_of_mass`). Proved in run 28 by another route:
`convCutMass_holds` (`FejerAssembly.lean`), through an explicit antiderivative of `φ_{N,a}`. -/
def ConvCutMassStatement : Prop :=
  ∀ N a : ℝ, 0 < N → 0 < a → ∫ u in Ioi (0 : ℝ), convCut N a u = a

/-- **The main-term coefficient of `φ_{N,a}` is `a`, given its mass**: if
`ConvCutMassStatement` holds, then `(π/2)(βN + ∫₀ᴺ w_{N,a}(λ) λ dλ) = a` with
`β = sin(2Na)/(πN²)`. From `mixture_one` at `T = 1` and `convRepr_holds`. -/
theorem convCut_coef_of_mass (hM : ConvCutMassStatement) {N a : ℝ} (hN : 0 < N) (ha : 0 < a) :
    π / 2 * (Real.sin (2 * (N * a)) / (π * N ^ 2) * N
      + ∫ l in (0 : ℝ)..N, convDensity N a l * l) = a := by
  have h1 := mixture_one (T := 1) (β := Real.sin (2 * (N * a)) / (π * N ^ 2)) hN one_pos
    (measurable_convDensity N ha.le) (fun l hl => abs_convDensity_le hN ha.le hl)
  simp only [div_one, one_mul] at h1
  rw [← h1]
  refine Eq.trans ?_ (hM N a hN ha)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (convRepr_holds N a t hN ha (show (0 : ℝ) < t from ht).ne').symm

end MPCClean

#print axioms MPCClean.fejer_integral_zero_le
#print axioms MPCClean.fejer_integral_zero_ge
#print axioms MPCClean.convCutLeOne_holds
#print axioms MPCClean.convCut_nonneg
#print axioms MPCClean.convCut_tail_le
#print axioms MPCClean.hasDerivAt_minPrim
#print axioms MPCClean.integral_minorant_g
#print axioms MPCClean.minorant_g_ge
#print axioms MPCClean.minorant_holds
#print axioms MPCClean.integrableOn_kernel_mul
#print axioms MPCClean.fejerKer_div_le_min
#print axioms MPCClean.mixture_prod_integrable
#print axioms MPCClean.mixture_atom_integrable
#print axioms MPCClean.mixture_holds
#print axioms MPCClean.abs_reprD_le
#print axioms MPCClean.measurable_convDensity
#print axioms MPCClean.abs_convDensity_le
#print axioms MPCClean.mixture_integrable
#print axioms MPCClean.convCut_integral_eq
#print axioms MPCClean.convCut_integrable
#print axioms MPCClean.convCut_mixture
#print axioms MPCClean.fejerInt_one
#print axioms MPCClean.mixture_one
#print axioms MPCClean.convCut_coef_of_mass
