import Mathlib
import MPCClean.FejerPlancherel
import MPCClean.MontgomeryInputs
import MPCClean.MeanValue

/-!
# Angle 13 step 24 (run 35): G2b, the Plancherel step of G2 for the explicit formula's prime side

G2 (`PrimesToFejerStatement`, `GMConverseSplit.lean`) is the one named input left in the backbone
`fNearOne_of_avgPair_g2` (`ZetaGrowth.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Run 34 proved the Fejér–Plancherel identity for a real density against an s-finite measure
(`fejerPlancherel_measure`, `FejerPlancherel.lean`). This file applies it to the prime-minus-main-term
side of Montgomery's explicit formula (Goldston's notes, arXiv math/0412313, eq. 3.11), the measure
with prime atoms `Λ(n) a_n(X)` at `log n` minus the continuous main term `a(v/X) dv` on `v > 0`, where
`a(v) = min(v^{1/2}, v^{-3/2})` and `a_n(X) = a(n/X)` (`montWeight`). With

* `D_X(t) = ∑_n Λ(n) a_n(X) n^{-it}` (`primeDirichlet`),
* `M_X(t) = 2X^{1-it}/((1/2 + it)(3/2 - it))` (`mainTerm`), two of the three terms of
  `ExplicitFormulaLemmaStatement` besides the zero sum (the third, `X^{-1/2} log(|t| + 2)`, belongs
  to G2a's error term), and
* `W_X(u) = ∑_{e^u < n ≤ e^{2κ} e^u} Λ(n) a_n(X) - ∫_{e^u}^{e^{2κ} e^u} a(v/X) dv` (`windowMass`),

the main theorem is

* `g2b_holds`: for `X > 0` and `κ ≥ 0`,
  `∫_{t>0} (sin κt/t)² |D_X(t) - M_X(t)|² dt = (π/4) ∫_ℝ W_X(u)² du`.

The steps: the measure `μ` on `ℕ ⊕ ℝ` (counting measure on the atoms, Lebesgue measure on
`(0, ∞)`) and the density `ρ` are in `L¹` (`integrable_g2Rho`: `∑ Λ(n) a_n(X) < ∞` from
`Λ(n) ≤ log n ≤ 4 n^{1/4}` and `a_n(X) ≤ X^{3/2} n^{-3/2}`; `∫_0^∞ a(v/X) dv < ∞`); the Mellin
transform of the weight is the main term, `∫_0^∞ a(v/X) v^{-it} dv = M_X(t)` (`mellin_contWeight`,
splitting at `v = X`); so `|D_X(t) - M_X(t)|² = C(t)² + S(t)²` for the cosine and sine transforms of
`ρ dμ` (`normSq_primeDirichlet_sub_mainTerm`), and the window mass of `ρ dμ` is `W_X(u)`
(`fWin_g2_eq`).

For the next steps (G2a, G2c) the file also exports the regularity of the `t`-side:
`t ↦ D_X(t) - M_X(t)` is continuous (`continuous_primeDirichlet_sub_mainTerm`) and the Fejér
integrand `(sin κt/t)² |D_X(t) - M_X(t)|²` is integrable on `t > 0` (`integrableOn_fejer_normSq`).
The integrability of `u ↦ W_X(u)²` is proved in `G2Explicit.lean` (`integrable_windowMass_sq`,
run 36).

This is step G2b of run 34's chain for G2: Plancherel for the Mellin transform, the standard device of
Goldston–Montgomery 1987 (Goldston's notes §9; Chan, arXiv math/0206292, §4). It is unconditional,
classical mathematics, only formalized. G2a is proved from `ExplicitFormulaLemmaStatement` in
`G2Explicit.lean` (run 36); G2c holds window by window (`windowMass_sub_le`,
`G2WeightRemoval.lean`, run 37) and its `u`-integral holds conditional on RH and `VonKochStatement`
(`weightRemoval_of_vonKoch`, `G2WeightIntegral.lean`, run 38) and G2d holds unconditionally
(`g2d_uncond`, `g2d_relVar`, `G2Tonelli.lean`, run 39) and G2e holds conditional on RH,
`SaffariVaughanBoundStatement` and `RelVarAsymp A₂` (`g2e_holds`, `G2Asymp.lean`, run 40), and the
assembly of G2a–G2e is a theorem since run 41 (`primesToFejer_of_inputs`, `G2Assembly.lean`), but the RH inputs the chain uses (`ExplicitFormulaLemmaStatement`, `VonKochStatement`,
`SaffariVaughanBoundStatement`) are stated as `Prop`s but not proved. Nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The weight `a(v/X)` -/

/-- Montgomery's weight in a real variable, `a(v/X) = min((v/X)^{1/2}, (X/v)^{3/2})`.
`montWeight X n = contWeight X n` (`montWeight_eq_contWeight`). -/
noncomputable def contWeight (X v : ℝ) : ℝ :=
  min (Real.sqrt (v / X)) ((X / v) ^ ((3 : ℝ) / 2))

theorem montWeight_eq_contWeight (X : ℝ) (n : ℕ) : montWeight X n = contWeight X n := rfl

theorem contWeight_nonneg {X : ℝ} (hX : 0 ≤ X) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ contWeight X v :=
  le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_nonneg hX hv) _)

theorem montWeight_nonneg {X : ℝ} (hX : 0 ≤ X) (n : ℕ) : 0 ≤ montWeight X n :=
  contWeight_nonneg hX (Nat.cast_nonneg n)

/-- For `0 < v ≤ X`, `a(v/X) = (v/X)^{1/2}`. -/
theorem contWeight_of_le {X v : ℝ} (hX : 0 < X) (hv : 0 < v) (hvX : v ≤ X) :
    contWeight X v = Real.sqrt (v / X) := by
  unfold contWeight
  refine min_eq_left ?_
  have h1 : Real.sqrt (v / X) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one hX).mpr hvX)).trans_eq Real.sqrt_one
  have h2 : (1 : ℝ) ≤ (X / v) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow ((one_le_div hv).mpr hvX) (by norm_num)
  exact h1.trans h2

/-- For `v ≥ X > 0`, `a(v/X) = (X/v)^{3/2}`. -/
theorem contWeight_of_ge {X v : ℝ} (hX : 0 < X) (hvX : X ≤ v) :
    contWeight X v = (X / v) ^ ((3 : ℝ) / 2) := by
  have hv : 0 < v := lt_of_lt_of_le hX hvX
  unfold contWeight
  refine min_eq_right ?_
  have h1 : (X / v) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hX.le hv.le) ((div_le_one hv).mpr hvX) (by norm_num)
  have h2 : (1 : ℝ) ≤ Real.sqrt (v / X) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt ((one_le_div hX).mpr hvX))
  exact h1.trans h2

theorem measurable_contWeight (X : ℝ) : Measurable (contWeight X) := by
  unfold contWeight
  fun_prop

/-- `∫_0^∞ a(v/X) dv < ∞`: `a(v/X) ≤ 1` on `(0, X]` and `a(v/X) = X^{3/2} v^{-3/2}` beyond. -/
theorem integrableOn_contWeight {X : ℝ} (hX : 0 < X) : IntegrableOn (contWeight X) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hX.le]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
      (measurable_contWeight X).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun v hv => ?_))
    show ‖contWeight X v‖ ≤ 1
    rw [contWeight_of_le hX hv.1 hv.2, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ((div_le_one hX).mpr hv.2)).trans_eq Real.sqrt_one
  · have hint : IntegrableOn (fun v : ℝ => X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2))) (Ioi X) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) hX) _
    refine Integrable.mono' hint (measurable_contWeight X).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun v hv => ?_))
    have hvX : X ≤ v := le_of_lt hv
    have hv0 : 0 < v := lt_of_lt_of_le hX hvX
    show ‖contWeight X v‖ ≤ X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2))
    refine le_of_eq ?_
    rw [contWeight_of_ge hX hvX, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg hX.le hv0.le) _),
      Real.div_rpow hX.le hv0.le, Real.rpow_neg hv0.le,
      div_eq_mul_inv (X ^ ((3 : ℝ) / 2)) (v ^ ((3 : ℝ) / 2))]

/-! ## The prime atoms are summable -/

/-- `Λ(n) a_n(X) ≤ 4 X^{3/2} n^{-5/4}`, from `Λ(n) ≤ log n ≤ 4 n^{1/4}`. -/
theorem vonMangoldt_mul_montWeight_le {X : ℝ} (hX : 0 < X) (n : ℕ) :
    ‖(Λ n : ℝ) * montWeight X n‖ ≤ 4 * X ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-((5 : ℝ) / 4)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : (Λ 0 : ℝ) = 0 := by simp
    rw [h0, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hX.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hΛ0 : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hw0 : 0 ≤ montWeight X n := montWeight_nonneg hX.le n
    have hw : montWeight X n ≤ X ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-((3 : ℝ) / 2)) := by
      rw [montWeight_eq_contWeight]
      unfold contWeight
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [Real.div_rpow hX.le hn'.le, Real.rpow_neg hn'.le,
        div_eq_mul_inv (X ^ ((3 : ℝ) / 2)) ((n : ℝ) ^ ((3 : ℝ) / 2))]
    have hlog : Real.log n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hn'.le (by norm_num : (0 : ℝ) < 1 / 4)
      have e : (n : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
      linarith
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-((3 : ℝ) / 2))
        = (n : ℝ) ^ (-((5 : ℝ) / 4)) := by
      rw [← Real.rpow_add hn']
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ0 hw0)]
    calc (Λ n : ℝ) * montWeight X n
        ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (X ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-((3 : ℝ) / 2))) :=
          mul_le_mul (hΛ.trans hlog) hw hw0 (by positivity)
      _ = 4 * X ^ ((3 : ℝ) / 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-((3 : ℝ) / 2))) := by
          ring
      _ = 4 * X ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-((5 : ℝ) / 4)) := by rw [hpow]

/-- `∑_n Λ(n) a_n(X) < ∞` for `X > 0`. -/
theorem summable_vonMangoldt_mul_montWeight {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ‖(Λ n : ℝ) * montWeight X n‖) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-((5 : ℝ) / 4))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (vonMangoldt_mul_montWeight_le hX)
    (hs.mul_left (4 * X ^ ((3 : ℝ) / 2)))

/-! ## The explicit formula's measure on `ℕ ⊕ ℝ` -/

/-- The measure: counting measure on the atoms `ℕ` and Lebesgue measure on `(0, ∞)`. -/
noncomputable def g2Measure : Measure (ℕ ⊕ ℝ) :=
  (Measure.count : Measure ℕ).map Sum.inl + ((volume : Measure ℝ).restrict (Ioi 0)).map Sum.inr

/-- The density: `Λ(n) a_n(X)` at the atom `n`, `-a(v/X)` at `v > 0`. -/
noncomputable def g2Rho (X : ℝ) : ℕ ⊕ ℝ → ℝ :=
  Sum.elim (fun n => (Λ n : ℝ) * montWeight X n) (fun v => -contWeight X v)

/-- The frequency: `log n` at the atom `n`, `log v` at `v > 0`. -/
noncomputable def g2Phi : ℕ ⊕ ℝ → ℝ :=
  Sum.elim (fun n => Real.log n) (fun v => Real.log v)

instance g2Measure_sFinite : SFinite g2Measure := by
  unfold g2Measure
  infer_instance

theorem measurable_g2Phi : Measurable g2Phi := by
  unfold g2Phi
  exact Measurable.sumElim measurable_from_nat Real.measurable_log

theorem measurableEmbedding_g2inl : MeasurableEmbedding (Sum.inl : ℕ → ℕ ⊕ ℝ) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => MeasurableSet.inl_image hs⟩

theorem measurableEmbedding_g2inr : MeasurableEmbedding (Sum.inr : ℝ → ℕ ⊕ ℝ) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => MeasurableSet.inr_image hs⟩

/-- `ρ ∈ L¹(μ)`. -/
theorem integrable_g2Rho {X : ℝ} (hX : 0 < X) : Integrable (g2Rho X) g2Measure := by
  unfold g2Measure
  refine Integrable.add_measure ?_ ?_
  · rw [measurableEmbedding_g2inl.integrable_map_iff]
    show Integrable (fun n : ℕ => (Λ n : ℝ) * montWeight X n) Measure.count
    exact integrable_count_iff.mpr (summable_vonMangoldt_mul_montWeight hX)
  · rw [measurableEmbedding_g2inr.integrable_map_iff]
    show Integrable (fun v : ℝ => -contWeight X v) ((volume : Measure ℝ).restrict (Ioi 0))
    exact (integrableOn_contWeight hX).neg

/-- Integrals against `ρ dμ` split into the prime sum and the continuous part. -/
theorem integral_g2 {X : ℝ} (hX : 0 < X) {g : ℕ ⊕ ℝ → ℝ} (hg : Measurable g)
    (hgb : ∀ a, |g a| ≤ 1) :
    ∫ a, g2Rho X a * g a ∂g2Measure
      = ∑' n : ℕ, (Λ n : ℝ) * montWeight X n * g (Sum.inl n)
        - ∫ v in Ioi (0 : ℝ), contWeight X v * g (Sum.inr v) := by
  have hI : Integrable (fun a => g2Rho X a * g a)
      ((Measure.count : Measure ℕ).map Sum.inl
        + ((volume : Measure ℝ).restrict (Ioi 0)).map Sum.inr) :=
    integrable_mul_bdd (integrable_g2Rho hX) hg.aestronglyMeasurable hgb
  have hI1 : Integrable (fun a => g2Rho X a * g a) ((Measure.count : Measure ℕ).map Sum.inl) :=
    hI.left_of_add_measure
  have hI2 : Integrable (fun a => g2Rho X a * g a)
      (((volume : Measure ℝ).restrict (Ioi 0)).map Sum.inr) :=
    hI.right_of_add_measure
  have h1 : Integrable (fun n : ℕ => g2Rho X (Sum.inl n) * g (Sum.inl n)) Measure.count := by
    have h := hI1
    rw [measurableEmbedding_g2inl.integrable_map_iff] at h
    exact h
  have hA : ∫ n, g2Rho X (Sum.inl n) * g (Sum.inl n) ∂(Measure.count : Measure ℕ)
      = ∑' n : ℕ, (Λ n : ℝ) * montWeight X n * g (Sum.inl n) := by
    have hs : HasSum (fun n : ℕ => g2Rho X (Sum.inl n) * g (Sum.inl n))
        (∫ n, g2Rho X (Sum.inl n) * g (Sum.inl n) ∂(Measure.count : Measure ℕ)) := by
      have h := hasSum_integral_measure (μ := fun n : ℕ => (Measure.dirac n : Measure ℕ)) h1
      simp only [integral_dirac] at h
      exact h
    rw [← hs.tsum_eq]
    exact tsum_congr (fun n => rfl)
  have hB : ∫ v, g2Rho X (Sum.inr v) * g (Sum.inr v) ∂((volume : Measure ℝ).restrict (Ioi 0))
      = -∫ v in Ioi (0 : ℝ), contWeight X v * g (Sum.inr v) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ (fun v => ?_))
    show -contWeight X v * g (Sum.inr v) = -(contWeight X v * g (Sum.inr v))
    ring
  show ∫ a, g2Rho X a * g a ∂((Measure.count : Measure ℕ).map Sum.inl
      + ((volume : Measure ℝ).restrict (Ioi 0)).map Sum.inr) = _
  rw [integral_add_measure hI1 hI2, measurableEmbedding_g2inl.integral_map,
    measurableEmbedding_g2inr.integral_map, hA, hB, sub_eq_add_neg]

/-! ## The three transforms of `ρ dμ` -/

theorem fCos_g2 {X : ℝ} (hX : 0 < X) (t : ℝ) :
    fCos g2Measure (g2Rho X) g2Phi t
      = ∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t)
        - ∫ v in Ioi (0 : ℝ), contWeight X v * Real.cos (Real.log v * t) :=
  integral_g2 hX (g := fun a => Real.cos (g2Phi a * t))
    (Real.measurable_cos.comp (measurable_g2Phi.mul_const t)) (fun _ => Real.abs_cos_le_one _)

theorem fSin_g2 {X : ℝ} (hX : 0 < X) (t : ℝ) :
    fSin g2Measure (g2Rho X) g2Phi t
      = ∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t)
        - ∫ v in Ioi (0 : ℝ), contWeight X v * Real.sin (Real.log v * t) :=
  integral_g2 hX (g := fun a => Real.sin (g2Phi a * t))
    (Real.measurable_sin.comp (measurable_g2Phi.mul_const t)) (fun _ => Real.abs_sin_le_one _)

theorem fWin_g2 {X : ℝ} (hX : 0 < X) (κ u : ℝ) :
    fWin g2Measure (g2Rho X) g2Phi κ u
      = ∑' n : ℕ, (Λ n : ℝ) * montWeight X n * winInd κ (Real.log n) u
        - ∫ v in Ioi (0 : ℝ), contWeight X v * winInd κ (Real.log v) u :=
  integral_g2 hX (g := fun a => winInd κ (g2Phi a) u)
    (measurable_winInd_comp measurable_g2Phi measurable_const κ)
    (fun a => abs_le.mpr ⟨by linarith [winInd_nonneg κ (g2Phi a) u], winInd_le_one κ (g2Phi a) u⟩)

/-! ## The bridge to `D_X - M_X` -/

/-- `D_X(t) = ∑_n Λ(n) a_n(X) n^{-it}`, the prime sum of `ExplicitFormulaLemmaStatement`. -/
noncomputable def primeDirichlet (X t : ℝ) : ℂ :=
  ∑' n : ℕ, (((Λ n : ℝ) * montWeight X n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I))

/-- `M_X(t) = 2X^{1-it}/((1/2 + it)(3/2 - it))`, the main term of
`ExplicitFormulaLemmaStatement`. -/
noncomputable def mainTerm (X t : ℝ) : ℂ :=
  2 * (X : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I)
    / (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) - (t : ℂ) * Complex.I))

/-- `v^{-it} = e^{-it log v}` for `v > 0`. -/
theorem ofReal_cpow_neg_mul_I {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (v : ℂ) ^ (-((t : ℂ) * Complex.I))
      = Complex.exp (((-(Real.log v * t) : ℝ) : ℂ) * Complex.I) := by
  have hne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hv.le]
  congr 1
  push_cast
  ring

/-- `D_X(t) = C_D(t) - i S_D(t)` with the real cosine and sine sums. -/
theorem primeDirichlet_eq {X : ℝ} (hX : 0 < X) (t : ℝ) :
    primeDirichlet X t
      = ((∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t) : ℝ) : ℂ)
        - ((∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t) : ℝ) : ℂ)
          * Complex.I := by
  have hS := summable_vonMangoldt_mul_montWeight hX
  have hcN : Summable (fun n : ℕ => ‖(Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [norm_mul ((Λ n : ℝ) * montWeight X n) (Real.cos (Real.log n * t)),
        Real.norm_eq_abs (Real.cos (Real.log n * t))]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) hS
  have hsN : Summable (fun n : ℕ => ‖(Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      rw [norm_mul ((Λ n : ℝ) * montWeight X n) (Real.sin (Real.log n * t)),
        Real.norm_eq_abs (Real.sin (Real.log n * t))]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)) hS
  have hc := hcN.of_norm
  have hs := hsN.of_norm
  have hterm : ∀ n : ℕ, (((Λ n : ℝ) * montWeight X n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I))
      = (((Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t) : ℝ) : ℂ)
        - (((Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t) : ℝ) : ℂ) * Complex.I := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [natCast_cpow_neg_mul_I hn, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
  have hcC : HasSum (fun n : ℕ => (((Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t) : ℝ) : ℂ))
      ((∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.cos (Real.log n * t) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hc.hasSum
  have hsC : HasSum (fun n : ℕ => (((Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t) : ℝ) : ℂ))
      ((∑' n : ℕ, (Λ n : ℝ) * montWeight X n * Real.sin (Real.log n * t) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hs.hasSum
  unfold primeDirichlet
  rw [tsum_congr hterm]
  exact (hcC.sub (hsC.mul_right Complex.I)).tsum_eq

/-- For a real `a ≠ 0`, `a + bi ≠ 0`. -/
theorem ofReal_add_mul_I_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero, add_zero] at h'
  exact ha h'

/-- `√v = v^{1/2}` as complex numbers, for `v ≥ 0`. -/
theorem ofReal_sqrt_eq_cpow {v : ℝ} (hv : 0 ≤ v) :
    ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hv]
  norm_num

/-- The closing algebra of the Mellin computation:
`A⁻¹(A P/b) + C(-E/(-a)) = 2P/(ab)` when `CE = P` and `a + b = 2`. -/
theorem mellin_algebra {A C E P a b : ℂ} (hA : A ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b = 2) (hCE : C * E = P) :
    A⁻¹ * (A * P / b) + C * (-E / -a) = 2 * P / (a * b) := by
  have h1 : A⁻¹ * (A * P / b) = P / b := by
    rw [mul_div_assoc, inv_mul_cancel_left₀ hA]
  have h2 : C * (-E / -a) = P / a := by
    rw [neg_div_neg_eq, ← mul_div_assoc, hCE]
  rw [h1, h2, div_add_div _ _ hb ha, show P * a + b * P = (a + b) * P by ring, hab,
    mul_comm b a]

/-- **The Mellin transform of the weight is the main term**: for `X > 0`,
`∫_0^∞ a(v/X) v^{-it} dv = 2X^{1-it}/((1/2 + it)(3/2 - it))`. The piece `v ≤ X` gives
`X^{1-it}/(3/2 - it)` and the piece `v > X` gives `X^{1-it}/(1/2 + it)`. -/
theorem mellin_contWeight {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ∫ v in Ioi (0 : ℝ), (contWeight X v : ℂ) * (v : ℂ) ^ (-((t : ℂ) * Complex.I))
      = mainTerm X t := by
  set s : ℂ := -((t : ℂ) * Complex.I) with hs
  have hsre : s.re = 0 := by simp [hs]
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hsqXne : ((Real.sqrt X : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hX).ne'
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have ha1 : -1 < ((1 / 2 : ℂ) + s).re := by
    rw [hhalf, Complex.add_re, Complex.ofReal_re, hsre]
    norm_num
  have ha2 : ((-(3 / 2) : ℂ) + s).re < -1 := by
    rw [h32, Complex.add_re, Complex.neg_re, Complex.ofReal_re, hsre]
    norm_num
  have hd1 : (1 / 2 : ℂ) + s + 1 = (3 / 2 : ℂ) - (t : ℂ) * Complex.I := by
    rw [hs]
    ring
  have hd2 : (-(3 / 2) : ℂ) + s + 1 = -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [hs]
    ring
  have hane : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    rw [hhalf]
    exact ofReal_add_mul_I_ne_zero (by norm_num) t
  have hbne : (3 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    rw [show (3 / 2 : ℂ) - (t : ℂ) * Complex.I = ((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact ofReal_add_mul_I_ne_zero (by norm_num) (-t)
  have hd1ne : (1 / 2 : ℂ) + s + 1 ≠ 0 := by
    rw [hd1]
    exact hbne
  -- the integrand on each piece
  have e1 : EqOn (fun v : ℝ => (contWeight X v : ℂ) * (v : ℂ) ^ s)
      (fun v : ℝ => (((Real.sqrt X : ℝ) : ℂ))⁻¹ * (v : ℂ) ^ ((1 / 2 : ℂ) + s)) (Ioc 0 X) := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hvne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
    have hsd : Real.sqrt (v / X) = Real.sqrt v / Real.sqrt X := Real.sqrt_div hv0.le X
    show (contWeight X v : ℂ) * (v : ℂ) ^ s
      = (((Real.sqrt X : ℝ) : ℂ))⁻¹ * (v : ℂ) ^ ((1 / 2 : ℂ) + s)
    rw [contWeight_of_le hX hv0 hv.2, hsd, Complex.ofReal_div,
      ofReal_sqrt_eq_cpow hv0.le, Complex.cpow_add _ _ hvne]
    ring
  have e2 : EqOn (fun v : ℝ => (contWeight X v : ℂ) * (v : ℂ) ^ s)
      (fun v : ℝ => ((X ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (v : ℂ) ^ ((-(3 / 2) : ℂ) + s)) (Ioi X) := by
    intro v hv
    have hv0 : 0 < v := lt_trans hX hv
    have hvne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
    have hpow : (((v ^ ((3 : ℝ) / 2))⁻¹ : ℝ) : ℂ) = (v : ℂ) ^ (-(3 / 2) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_cpow hv0.le, Complex.cpow_neg]
      norm_num
    show (contWeight X v : ℂ) * (v : ℂ) ^ s
      = ((X ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (v : ℂ) ^ ((-(3 / 2) : ℂ) + s)
    rw [contWeight_of_ge hX (le_of_lt hv), Real.div_rpow hX.le hv0.le,
      div_eq_mul_inv (X ^ ((3 : ℝ) / 2)) (v ^ ((3 : ℝ) / 2)), Complex.ofReal_mul, hpow,
      Complex.cpow_add _ _ hvne]
    ring
  -- integrability on each piece
  have hIoc : IntegrableOn (fun v : ℝ => (contWeight X v : ℂ) * (v : ℂ) ^ s) (Ioc 0 X) := by
    refine IntegrableOn.congr_fun ?_ e1.symm measurableSet_Ioc
    refine Integrable.const_mul ?_ _
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      (intervalIntegral.intervalIntegrable_cpow' ha1)
  have hIoi : IntegrableOn (fun v : ℝ => (contWeight X v : ℂ) * (v : ℂ) ^ s) (Ioi X) := by
    refine IntegrableOn.congr_fun ?_ e2.symm measurableSet_Ioi
    exact Integrable.const_mul (integrableOn_Ioi_cpow_of_lt ha2 hX) _
  -- the two integrals
  have J1 : ∫ v in Ioc 0 X, (contWeight X v : ℂ) * (v : ℂ) ^ s
      = (((Real.sqrt X : ℝ) : ℂ))⁻¹ * ((X : ℂ) ^ ((1 / 2 : ℂ) + s + 1) / ((1 / 2 : ℂ) + s + 1)) := by
    have hc : ∫ v in Ioc 0 X, (contWeight X v : ℂ) * (v : ℂ) ^ s
        = ∫ v in Ioc 0 X, (((Real.sqrt X : ℝ) : ℂ))⁻¹ * (v : ℂ) ^ ((1 / 2 : ℂ) + s) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact e1 hv
    rw [hc, integral_const_mul, ← intervalIntegral.integral_of_le hX.le, integral_cpow (Or.inl ha1),
      Complex.ofReal_zero, Complex.zero_cpow hd1ne, sub_zero]
  have J2 : ∫ v in Ioi X, (contWeight X v : ℂ) * (v : ℂ) ^ s
      = ((X ^ ((3 : ℝ) / 2) : ℝ) : ℂ)
        * (-(X : ℂ) ^ ((-(3 / 2) : ℂ) + s + 1) / ((-(3 / 2) : ℂ) + s + 1)) := by
    have hc : ∫ v in Ioi X, (contWeight X v : ℂ) * (v : ℂ) ^ s
        = ∫ v in Ioi X, ((X ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (v : ℂ) ^ ((-(3 / 2) : ℂ) + s) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact e2 hv
    rw [hc, integral_const_mul, integral_Ioi_cpow_of_lt ha2 hX]
  -- the powers of `X`
  have hB : (X : ℂ) ^ ((1 / 2 : ℂ) + s + 1)
      = ((Real.sqrt X : ℝ) : ℂ) * (X : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I) := by
    have e : (1 / 2 : ℂ) + s + 1 = (1 / 2 : ℂ) + ((1 : ℂ) - (t : ℂ) * Complex.I) := by
      rw [hs]
      ring
    rw [e, Complex.cpow_add _ _ hXne, ofReal_sqrt_eq_cpow hX.le]
  have hE : ((X ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (X : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      = (X : ℂ) ^ ((1 : ℂ) - (t : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cpow hX.le, ← Complex.cpow_add _ _ hXne]
    congr 1
    push_cast
    ring
  have hdisj : Disjoint (Ioc (0 : ℝ) X) (Ioi X) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2))
  rw [← Ioc_union_Ioi_eq_Ioi hX.le, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi,
    J1, J2, hB, hd1, hd2]
  unfold mainTerm
  exact mellin_algebra hsqXne hane hbne (by ring) hE

/-- `M_X(t) = C_M(t) - i S_M(t)` with the cosine and sine transforms of `a(v/X)` on `v > 0`. -/
theorem mainTerm_eq {X : ℝ} (hX : 0 < X) (t : ℝ) :
    mainTerm X t
      = ((∫ v in Ioi (0 : ℝ), contWeight X v * Real.cos (Real.log v * t) : ℝ) : ℂ)
        - ((∫ v in Ioi (0 : ℝ), contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ)
          * Complex.I := by
  have hc : Integrable (fun v => contWeight X v * Real.cos (Real.log v * t))
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    integrable_mul_bdd (integrableOn_contWeight hX)
      (Real.measurable_cos.comp (Real.measurable_log.mul_const t)).aestronglyMeasurable
      (fun _ => Real.abs_cos_le_one _)
  have hs : Integrable (fun v => contWeight X v * Real.sin (Real.log v * t))
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    integrable_mul_bdd (integrableOn_contWeight hX)
      (Real.measurable_sin.comp (Real.measurable_log.mul_const t)).aestronglyMeasurable
      (fun _ => Real.abs_sin_le_one _)
  have hcC : Integrable (fun v : ℝ => ((contWeight X v * Real.cos (Real.log v * t) : ℝ) : ℂ))
      ((volume : Measure ℝ).restrict (Ioi 0)) := hc.ofReal
  have hsC : Integrable (fun v : ℝ => ((contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ)
      * Complex.I) ((volume : Measure ℝ).restrict (Ioi 0)) := hs.ofReal.mul_const Complex.I
  have hcos : ((∫ v in Ioi (0 : ℝ), contWeight X v * Real.cos (Real.log v * t) : ℝ) : ℂ)
      = ∫ v in Ioi (0 : ℝ), ((contWeight X v * Real.cos (Real.log v * t) : ℝ) : ℂ) :=
    integral_ofReal.symm
  have hsin : ((∫ v in Ioi (0 : ℝ), contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ)
        * Complex.I
      = ∫ v in Ioi (0 : ℝ), ((contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ) * Complex.I := by
    have h : ((∫ v in Ioi (0 : ℝ), contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ)
        = ∫ v in Ioi (0 : ℝ), ((contWeight X v * Real.sin (Real.log v * t) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [h]
    exact (integral_mul_const Complex.I _).symm
  rw [hcos, hsin, ← integral_sub hcC hsC, ← mellin_contWeight hX t]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [ofReal_cpow_neg_mul_I hv t, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `|(A - iB) - (C - iE)|² = (A - C)² + (B - E)²` for real `A, B, C, E`. -/
theorem normSq_sub_four (A B C E : ℝ) :
    Complex.normSq (((A : ℂ) - (B : ℂ) * Complex.I) - ((C : ℂ) - (E : ℂ) * Complex.I))
      = (A - C) ^ 2 + (B - E) ^ 2 := by
  have h : ((A : ℂ) - (B : ℂ) * Complex.I) - ((C : ℂ) - (E : ℂ) * Complex.I)
      = ((A - C : ℝ) : ℂ) + ((E - B : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.normSq_add_mul_I]
  ring

/-- **The bridge**: `|D_X(t) - M_X(t)|² = C(t)² + S(t)²` for the cosine and sine transforms of
`ρ dμ`. -/
theorem normSq_primeDirichlet_sub_mainTerm {X : ℝ} (hX : 0 < X) (t : ℝ) :
    Complex.normSq (primeDirichlet X t - mainTerm X t)
      = fCos g2Measure (g2Rho X) g2Phi t ^ 2 + fSin g2Measure (g2Rho X) g2Phi t ^ 2 := by
  rw [primeDirichlet_eq hX t, mainTerm_eq hX t, fCos_g2 hX t, fSin_g2 hX t]
  exact normSq_sub_four _ _ _ _

/-! ## The window side -/

/-- The prime window sum `∑_{e^u < n ≤ e^{2κ} e^u} Λ(n) a_n(X)`. -/
noncomputable def primeWindow (X κ u : ℝ) : ℝ :=
  ∑' n : ℕ, (Λ n : ℝ) * montWeight X n *
    (if Real.exp u < n ∧ (n : ℝ) ≤ Real.exp (2 * κ) * Real.exp u then 1 else 0)

/-- `W_X(u)`: the prime window sum minus `∫_{e^u}^{e^{2κ} e^u} a(v/X) dv`. -/
noncomputable def windowMass (X κ u : ℝ) : ℝ :=
  primeWindow X κ u - ∫ v in Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u), contWeight X v

/-- For `v > 0` the window `u < log v ≤ u + 2κ` is `e^u < v ≤ e^{2κ} e^u`. -/
theorem winInd_log_real (κ u : ℝ) {v : ℝ} (hv : 0 < v) :
    winInd κ (Real.log v) u
      = (Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u)).indicator (fun _ => (1 : ℝ)) v := by
  have h1 : u < Real.log v ↔ Real.exp u < v := Real.lt_log_iff_exp_lt hv
  have h2 : Real.log v ≤ u + 2 * κ ↔ v ≤ Real.exp (2 * κ) * Real.exp u := by
    rw [Real.log_le_iff_le_exp hv, Real.exp_add, mul_comm (Real.exp u)]
  rw [Set.indicator_apply]
  unfold winInd
  by_cases h : u < Real.log v ∧ Real.log v ≤ u + 2 * κ
  · rw [if_pos h, if_pos (show v ∈ Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u) from
      ⟨h1.mp h.1, h2.mp h.2⟩)]
  · rw [if_neg h, if_neg (fun h' => h ⟨h1.mpr h'.1, h2.mpr h'.2⟩)]

/-- **The window mass of `ρ dμ` is `W_X(u)`.** -/
theorem fWin_g2_eq {X : ℝ} (hX : 0 < X) (κ u : ℝ) :
    fWin g2Measure (g2Rho X) g2Phi κ u = windowMass X κ u := by
  rw [fWin_g2 hX κ u]
  unfold windowMass primeWindow
  congr 1
  · refine tsum_congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [winInd_log_eq κ u hn]
  · have hS : Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u) ⊆ Ioi 0 :=
      fun v hv => lt_trans (Real.exp_pos u) hv.1
    calc ∫ v in Ioi (0 : ℝ), contWeight X v * winInd κ (Real.log v) u
        = ∫ v in Ioi (0 : ℝ),
            (Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u)).indicator (contWeight X) v := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [winInd_log_real κ u hv, Set.indicator_apply, Set.indicator_apply]
          split_ifs <;> simp
      _ = ∫ v in Ioi (0 : ℝ) ∩ Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u), contWeight X v :=
          setIntegral_indicator measurableSet_Ioc
      _ = ∫ v in Ioc (Real.exp u) (Real.exp (2 * κ) * Real.exp u), contWeight X v := by
          rw [Set.inter_eq_right.mpr hS]

/-! ## G2b -/

/-- **G2b, Plancherel for the explicit formula's prime-minus-main-term sum.** For `X > 0` and
`κ ≥ 0`, with `D_X(t) = ∑_n Λ(n) a_n(X) n^{-it}` and `M_X(t) = 2X^{1-it}/((1/2 + it)(3/2 - it))`:
`∫_{t>0} (sin κt/t)² |D_X(t) - M_X(t)|² dt = (π/4) ∫_ℝ W_X(u)² du`, where
`W_X(u) = ∑_{e^u < n ≤ e^{2κ} e^u} Λ(n) a_n(X) - ∫_{e^u}^{e^{2κ} e^u} a(v/X) dv`. -/
theorem g2b_holds {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) :
    fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ
      = π / 4 * ∫ u, windowMass X κ u ^ 2 := by
  have h1 : ∀ t : ℝ, fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
      = fejerKer κ t * (fCos g2Measure (g2Rho X) g2Phi t ^ 2
          + fSin g2Measure (g2Rho X) g2Phi t ^ 2) := fun t => by
    rw [normSq_primeDirichlet_sub_mainTerm hX t]
  have h2 : ∀ u : ℝ, windowMass X κ u ^ 2 = fWin g2Measure (g2Rho X) g2Phi κ u ^ 2 := fun u => by
    rw [fWin_g2_eq hX κ u]
  unfold fejerInt
  simp only [h1, h2]
  exact fejerPlancherel_measure (integrable_g2Rho hX) measurable_g2Phi hκ

/-! ## Regularity of the `t`-side (for G2a and G2c) -/

section Regularity

variable {α : Type*} [MeasurableSpace α]

/-- `t ↦ ∫ ρ(a) cos(φ(a) t) dμ(a)` is continuous, by dominated convergence (bound `|ρ|`). -/
theorem continuous_fCos {μ : Measure α} {ρ φ : α → ℝ} (hρ : Integrable ρ μ) (hφ : Measurable φ) :
    Continuous (fCos μ ρ φ) := by
  show Continuous (fun t => ∫ a, ρ a * Real.cos (φ a * t) ∂μ)
  refine continuous_of_dominated (bound := fun a => ‖ρ a‖) (fun t => ?_)
    (fun t => ae_of_all _ (fun a => ?_)) hρ.norm (ae_of_all _ (fun a => ?_))
  · exact hρ.1.mul (Real.measurable_cos.comp (hφ.mul_const t)).aestronglyMeasurable
  · show ‖ρ a * Real.cos (φ a * t)‖ ≤ ‖ρ a‖
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · show Continuous (fun t : ℝ => ρ a * Real.cos (φ a * t))
    fun_prop

/-- `t ↦ ∫ ρ(a) sin(φ(a) t) dμ(a)` is continuous, by dominated convergence (bound `|ρ|`). -/
theorem continuous_fSin {μ : Measure α} {ρ φ : α → ℝ} (hρ : Integrable ρ μ) (hφ : Measurable φ) :
    Continuous (fSin μ ρ φ) := by
  show Continuous (fun t => ∫ a, ρ a * Real.sin (φ a * t) ∂μ)
  refine continuous_of_dominated (bound := fun a => ‖ρ a‖) (fun t => ?_)
    (fun t => ae_of_all _ (fun a => ?_)) hρ.norm (ae_of_all _ (fun a => ?_))
  · exact hρ.1.mul (Real.measurable_sin.comp (hφ.mul_const t)).aestronglyMeasurable
  · show ‖ρ a * Real.sin (φ a * t)‖ ≤ ‖ρ a‖
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  · show Continuous (fun t : ℝ => ρ a * Real.sin (φ a * t))
    fun_prop

theorem abs_fCos_le {μ : Measure α} {ρ : α → ℝ} (φ : α → ℝ) (hρ : Integrable ρ μ) (t : ℝ) :
    |fCos μ ρ φ t| ≤ ∫ a, ‖ρ a‖ ∂μ := by
  have h : ‖∫ a, ρ a * Real.cos (φ a * t) ∂μ‖ ≤ ∫ a, ‖ρ a‖ ∂μ :=
    norm_integral_le_of_norm_le hρ.norm (ae_of_all _ (fun a => by
      show ‖ρ a * Real.cos (φ a * t)‖ ≤ ‖ρ a‖
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)))
  rw [Real.norm_eq_abs] at h
  exact h

theorem abs_fSin_le {μ : Measure α} {ρ : α → ℝ} (φ : α → ℝ) (hρ : Integrable ρ μ) (t : ℝ) :
    |fSin μ ρ φ t| ≤ ∫ a, ‖ρ a‖ ∂μ := by
  have h : ‖∫ a, ρ a * Real.sin (φ a * t) ∂μ‖ ≤ ∫ a, ‖ρ a‖ ∂μ :=
    norm_integral_le_of_norm_le hρ.norm (ae_of_all _ (fun a => by
      show ‖ρ a * Real.sin (φ a * t)‖ ≤ ‖ρ a‖
      rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)))
  rw [Real.norm_eq_abs] at h
  exact h

/-- The Fejér integrand `(sin κt/t)² (C(t)² + S(t)²)` is integrable on `t > 0`: it is measurable
and at most `(sin κt/t)² · 2‖ρ‖₁²`. -/
theorem integrableOn_fejer_fCos_fSin {μ : Measure α} {ρ φ : α → ℝ} (hρ : Integrable ρ μ)
    (hφ : Measurable φ) (κ : ℝ) :
    IntegrableOn (fun t => fejerKer κ t * (fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2)) (Ioi 0) := by
  have hc := continuous_fCos hρ hφ
  have hs := continuous_fSin hρ hφ
  refine Integrable.mono' ((integrableOn_fejerKer κ).mul_const (2 * (∫ a, ‖ρ a‖ ∂μ) ^ 2))
    ((measurable_fejerKer κ).mul ((hc.pow 2).add (hs.pow 2)).measurable).aestronglyMeasurable
    (ae_of_all _ (fun t => ?_))
  show ‖fejerKer κ t * (fCos μ ρ φ t ^ 2 + fSin μ ρ φ t ^ 2)‖
    ≤ fejerKer κ t * (2 * (∫ a, ‖ρ a‖ ∂μ) ^ 2)
  have h1 := abs_le.mp (abs_fCos_le φ hρ t)
  have h2 := abs_le.mp (abs_fSin_le φ hρ t)
  have hc2 : fCos μ ρ φ t ^ 2 ≤ (∫ a, ‖ρ a‖ ∂μ) ^ 2 := sq_le_sq' h1.1 h1.2
  have hs2 : fSin μ ρ φ t ^ 2 ≤ (∫ a, ‖ρ a‖ ∂μ) ^ 2 := sq_le_sq' h2.1 h2.2
  have hK := fejerKer_nonneg κ t
  rw [norm_mul, Real.norm_of_nonneg hK,
    Real.norm_of_nonneg (add_nonneg (sq_nonneg (fCos μ ρ φ t)) (sq_nonneg (fSin μ ρ φ t)))]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

end Regularity

/-- `D_X(t) - M_X(t) = C(t) - i S(t)` for the cosine and sine transforms of `ρ dμ`. -/
theorem primeDirichlet_sub_mainTerm_eq {X : ℝ} (hX : 0 < X) (t : ℝ) :
    primeDirichlet X t - mainTerm X t
      = ((fCos g2Measure (g2Rho X) g2Phi t : ℝ) : ℂ)
        - ((fSin g2Measure (g2Rho X) g2Phi t : ℝ) : ℂ) * Complex.I := by
  rw [primeDirichlet_eq hX t, mainTerm_eq hX t, fCos_g2 hX t, fSin_g2 hX t]
  push_cast
  ring

/-- `t ↦ D_X(t) - M_X(t)` is continuous. -/
theorem continuous_primeDirichlet_sub_mainTerm {X : ℝ} (hX : 0 < X) :
    Continuous (fun t => primeDirichlet X t - mainTerm X t) := by
  have hc := continuous_fCos (integrable_g2Rho hX) measurable_g2Phi
  have hs := continuous_fSin (integrable_g2Rho hX) measurable_g2Phi
  have e : (fun t => primeDirichlet X t - mainTerm X t)
      = fun t => ((fCos g2Measure (g2Rho X) g2Phi t : ℝ) : ℂ)
        - ((fSin g2Measure (g2Rho X) g2Phi t : ℝ) : ℂ) * Complex.I :=
    funext (primeDirichlet_sub_mainTerm_eq hX)
  rw [e]
  exact (Complex.continuous_ofReal.comp hc).sub
    ((Complex.continuous_ofReal.comp hs).mul continuous_const)

/-- The Fejér integrand of G2b, `(sin κt/t)² |D_X(t) - M_X(t)|²`, is integrable on `t > 0`. -/
theorem integrableOn_fejer_normSq {X : ℝ} (hX : 0 < X) (κ : ℝ) :
    IntegrableOn (fun t => fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
      (Ioi 0) := by
  have e : (fun t => fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
      = fun t => fejerKer κ t * (fCos g2Measure (g2Rho X) g2Phi t ^ 2
          + fSin g2Measure (g2Rho X) g2Phi t ^ 2) :=
    funext (fun t => by rw [normSq_primeDirichlet_sub_mainTerm hX t])
  rw [e]
  exact integrableOn_fejer_fCos_fSin (integrable_g2Rho hX) measurable_g2Phi κ

end MPCClean

#print axioms MPCClean.montWeight_eq_contWeight
#print axioms MPCClean.contWeight_nonneg
#print axioms MPCClean.montWeight_nonneg
#print axioms MPCClean.contWeight_of_le
#print axioms MPCClean.contWeight_of_ge
#print axioms MPCClean.measurable_contWeight
#print axioms MPCClean.integrableOn_contWeight
#print axioms MPCClean.vonMangoldt_mul_montWeight_le
#print axioms MPCClean.summable_vonMangoldt_mul_montWeight
#print axioms MPCClean.g2Measure_sFinite
#print axioms MPCClean.measurable_g2Phi
#print axioms MPCClean.measurableEmbedding_g2inl
#print axioms MPCClean.measurableEmbedding_g2inr
#print axioms MPCClean.integrable_g2Rho
#print axioms MPCClean.integral_g2
#print axioms MPCClean.fCos_g2
#print axioms MPCClean.fSin_g2
#print axioms MPCClean.fWin_g2
#print axioms MPCClean.ofReal_cpow_neg_mul_I
#print axioms MPCClean.primeDirichlet_eq
#print axioms MPCClean.ofReal_add_mul_I_ne_zero
#print axioms MPCClean.ofReal_sqrt_eq_cpow
#print axioms MPCClean.mellin_algebra
#print axioms MPCClean.mellin_contWeight
#print axioms MPCClean.mainTerm_eq
#print axioms MPCClean.normSq_sub_four
#print axioms MPCClean.normSq_primeDirichlet_sub_mainTerm
#print axioms MPCClean.winInd_log_real
#print axioms MPCClean.fWin_g2_eq
#print axioms MPCClean.g2b_holds
#print axioms MPCClean.continuous_fCos
#print axioms MPCClean.continuous_fSin
#print axioms MPCClean.abs_fCos_le
#print axioms MPCClean.abs_fSin_le
#print axioms MPCClean.integrableOn_fejer_fCos_fSin
#print axioms MPCClean.primeDirichlet_sub_mainTerm_eq
#print axioms MPCClean.continuous_primeDirichlet_sub_mainTerm
#print axioms MPCClean.integrableOn_fejer_normSq
