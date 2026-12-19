import MPCClean.FejerAssembly
import MPCClean.MontgomeryInputs
import MPCClean.SVAvgMain

/-!
# Angle 13 step 18 (run 29): `GMConverseStatement` from G1, G2 and G3

`GMConverseStatement` (`GMSplit.lean`) is the one unproved named input of the backbone
`fNearOne_of_avgPair_gmc` (`SVAvgMain.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Run 19 split it on paper into three steps (Goldston–Montgomery 1987; Chan, arXiv math/0206292,
§4). Under RH let `Z(X, t) = ∑_γ X^{iγ}/(1 + (t - γ)²)` be the full zero sum (over the ordinates
of all nontrivial zeros) and
`f_X(t) = 4|Z(X, t)|²` (`montF`). Then:

* G1, normalization: `∫₀ᵀ f_X = 2π F(X, T) + O(log³ T)`, uniformly in `X ≥ 1`. This is run 12's
  `TruncationStatement` (`MontgomeryInputs.lean`), which says
  `F(X, T) = (2/π) ∫₀ᵀ |Z(X, t)|² dt + O(log³ T)`, used here unchanged.
* G2, primes to a Fejér integral (`PrimesToFejerStatement`, stated here): under RH,
  `RelVarAsymp A₂` gives `I_{f_X}(κ) = ∫_{t>0} (sin κt/t)² f_X(t) dt = (π/2) κ log(1/κ)(1 + o(1))`
  uniformly for `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`.
* G3, the Tauberian step: `FejerTauberStatement`, a theorem since run 28 (`fejerTauber_holds`,
  `FejerAssembly.lean`).

G3 needs `f_X` measurable with `0 ≤ f_X(t) ≤ C₀ log²(t + 2)` and `C₀` independent of `X`
(`LogSqBounded`). Measurability is proved here (`measurable_montF`: `Z(X, ·)` is a pointwise limit
of measurable truncations). The bound is the stated input `ZeroSumBoundStatement`
(`|Z(X, t)|² ≤ C₀ log²(t + 2)`; it follows from `∑_γ 1/(1 + (t - γ)²) ≪ log(t + 2)`, Chan's
Lemma 3.7, Davenport p. 98). The existence of the limit `Z(X, t)` is the stated input
`ZeroSumConvergesStatement` (classical: `∑_ρ |ρ|⁻²` converges). Both follow from one input,
Chan's Lemma 3.7 on the truncations (`ChanLemma37Statement`, `zeroSumConverges_of_chan` and
`zeroSumBound_of_chan` in `ZeroSumChan.lean`).

Proved here:

* `measurable_zeroCauchySum`, `measurable_of_isZeroSum`, `measurable_montF`,
  `montF_logSqBounded`: `f_X` satisfies G3's growth condition given the bound.
* `window_nest`: for `T ≥ 3`, `1 ≤ α ≤ A₂` and `X = T^α`, G3's window at `T`,
  `[(2T log T)⁻¹, 2T⁻¹ log² T]`, lies inside G2's range at `X`.
* `exists_logSq_le`, `gmConverse_final_bound`: the bookkeeping, `|2πF(X, T)/(T log T) - 1| ≤ ε`
  from G1, G3 and `log² T = o(T)`.
* `gmConverse_of_split`: `TruncationStatement`, `ZeroSumConvergesStatement`,
  `ZeroSumBoundStatement` and `PrimesToFejerStatement` give `GMConverseStatement`. The threshold
  `T₀` does not depend on `α ∈ [1, A₂]`.
* `fNearOne_of_avgPair_g12`: the backbone with those four named inputs, RH (inside `FNearOne`)
  and `AvgPairHyp η`.

The composition follows Chan's proof of the converse of his Theorem 4.1 (arXiv math/0206292,
§4), which needs `A₁ > 1` and a rate; the qualitative `A₁ = 1` statement is Goldston–Montgomery
1987 (Goldston's notes, arXiv math/0412313, Theorem 7, converse direction). G1, the two zero-sum
facts and G3 are classical; G2 is known in substance, but not stated in this exact form anywhere,
and it carries the analytic core of the converse (explicit formula, Plancherel, the RH variance
bound). RH enters only through G2 (it is a hypothesis of the other three inputs, where it is not
needed). Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Topology MeasureTheory
open scoped Real

namespace MPCClean

/-! ## Montgomery's `f_X` -/

/-- `Z` is the full zero sum at `x` for the zero data `Γ`: for every `t`, the symmetric truncations
`zeroCauchySum (Γ T) x t = ∑_{0<γ≤T} (x^{iγ}/(1 + (t - γ)²) + x^{-iγ}/(1 + (t + γ)²))` tend to
`Z t` as `T → ∞`. This is the convention of `ExplicitFormulaLemmaStatement` and
`TruncationStatement`. -/
def IsZeroSum (Γ : ℝ → Multiset ℝ) (x : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, Tendsto (fun T : ℝ => zeroCauchySum (Γ T) x t) atTop (𝓝 (Z t))

/-- Montgomery's `f_X(t) = 4|Z(X, t)|²` (run 19's notation), for `Z = Z(X, ·)` the full zero sum. -/
noncomputable def montF (Z : ℝ → ℂ) (t : ℝ) : ℝ := 4 * Complex.normSq (Z t)

/-! ## The named inputs -/

/-- STATEMENT of a classical fact: the full zero sum exists. Under RH, for zero data `Γ` and
`x ≥ 1`, the symmetric truncations `zeroCauchySum (Γ T) x t` converge as `T → ∞` for every `t`.
They converge absolutely, since `|x^{iγ}| = 1` and `∑_γ 1/(1 + (t ∓ γ)²) < ∞` (`∑_ρ |ρ|⁻²`
converges; Davenport, ch. 12). Not proved in this file; `zeroSumConverges_of_chan` (`ZeroSumChan.lean`)
derives it from `ChanLemma37Statement`, which follows from `LocalZeroCountStatement`
(`ZeroCounting.lean`) and so from `ZetaStripGrowthStatement` (`LocalCount.lean`), proved in run 33;
the corollary is `zeroSumConverges_holds` (`ZetaGrowth.lean`). -/
def ZeroSumConvergesStatement : Prop :=
  RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∀ x : ℝ, 1 ≤ x → ∃ Z : ℝ → ℂ, IsZeroSum Γ x Z

/-- STATEMENT of a classical bound (Chan, arXiv math/0206292, Lemma 3.7:
`∑_γ 1/(1 + (t - γ)²) ≪ log(t + 2)` for `t ≥ 0`; Davenport, p. 98): there is `C₀ ≥ 0` such that
`|Z(x, t)|² ≤ C₀ log²(t + 2)` for all `x ≥ 1` and `t ≥ 0`. `C₀` does not depend on `x`, since
`|x^{iγ}| = 1`. RH is a hypothesis here only to match the other inputs. Not proved here. -/
def ZeroSumBoundStatement : Prop :=
  RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 1 ≤ x → ∀ Z : ℝ → ℂ, IsZeroSum Γ x Z →
      ∀ t : ℝ, 0 ≤ t → Complex.normSq (Z t) ≤ C₀ * Real.log (t + 2) ^ 2

/-- STATEMENT of G2, primes to a Fejér integral (known in substance: Goldston–Montgomery 1987;
Chan, arXiv math/0206292, §4 and eq. (41); run 19's split). Under RH, `RelVarAsymp A₂` gives, for
every `ε > 0` and all large `X`,
`|∫_{t>0} (sin κt/t)² f_X(t) dt - (π/2) κ log(1/κ)| ≤ ε κ log(1/κ)` for
`(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`, with `f_X = 4|Z(X, ·)|²`. Here `1 + δ = e^{2κ}` and
`|a(it)|² = 4(sin κt/t)²` for `a(s) = ((1 + δ)^s - 1)/s` (Chan's (41)). The route: Plancherel
turns the Fejér integral into the relative prime variance `I(Y, δ)` weighted by `min(Y/X, X/Y)²`,
which in fact uses only `Y ≥ X` (Goldston's notes, eq. 9.9); near `Y = X` this needs the exact
explicit formula in `L²(e^{-2|y|} dy)` (or Goldston's Proposition 1), since Chan's truncated form
does not reach `A₁ = 1`, and for `Y ≥ X (log X/5)^{A₂}` (the cut used in `G2Asymp.lean`), where `RelVarAsymp A₂` stops applying at
the top of the `κ`-range, it needs the RH upper bound `I(Y, δ) ≪ δY² log²(2/δ)` for `0 < δ ≤ 1`
(Saffari–Vaughan 1977; Chan's eq. (2); `SaffariVaughanBoundStatement`). This exact form (qualitative error, `A₁ = 1`, this `κ`-range)
is not stated in the literature; run 29's review checked the constants and the range. The upper
end of the range is about `A₂²` times what G3 needs, which is harmless. Not proved here; Mathlib
has no explicit formula. Since run 34 the Plancherel identity is a theorem in general form
(`fejerPlancherel_measure`, `fejerPlancherel_dirichlet`, `FejerPlancherel.lean`), and since run 35
its application to the explicit formula's measure (prime atoms minus the continuous main term) is too
(`g2b_holds`, `G2Plancherel.lean`): the Fejér integral of `|D_X - M_X|²` is `(π/4) ∫ W_X²`. Since
run 36 the explicit formula's error (run 34's G2a) is a theorem conditional on RH and
`ExplicitFormulaLemmaStatement` (`g2a_of_explicitFormula`, `g2a_window_of_explicitFormula`,
`G2Explicit.lean`). Since run 37 weight removal (G2c) holds window by window
(`windowMass_sub_le`, unconditional; `windowMass_sub_le_of_vonKoch`, under RH and `VonKochStatement`;
`G2WeightRemoval.lean`), and since run 38 its `u`-integral holds too, conditional on RH and
`VonKochStatement` (`weightRemoval_of_vonKoch`, `G2WeightIntegral.lean`). Partial summation (G2d) holds
unconditionally since run 39 (`g2d_uncond`, `g2d_relVar`, `G2Tonelli.lean`; its Tonelli input
`TonelliWeightStatement` is `tonelliWeight_holds`), and the asymptotics (G2e) hold since run 40,
conditional on RH, `SaffariVaughanBoundStatement` and `RelVarAsymp A₂` (`g2e_holds`,
`weightedVarAsymp_holds`, `G2Asymp.lean`). Since run 41 the assembly of G2a–G2e is a theorem:
`primesToFejer_of_inputs` (`G2Assembly.lean`) proves this statement from
`ExplicitFormulaLemmaStatement`, `VonKochStatement` and `SaffariVaughanBoundStatement`, which are
stated, not proved.
That file also states the two other classical RH inputs of run 34's chain for G2,
`VonKochStatement` and `SaffariVaughanBoundStatement`. -/
def PrimesToFejerStatement : Prop :=
  RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∀ A₂ : ℝ, 1 ≤ A₂ → RelVarAsymp A₂ →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z →
      ∀ κ : ℝ, (2 * X * Real.log X)⁻¹ ≤ κ → κ ≤ 2 * X ^ (-(1 / A₂)) * Real.log X ^ 2 →
        |fejerInt (montF Z) κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε * κ * Real.log (1 / κ)

/-! ## Measurability of `f_X` -/

/-- Each term of the symmetric truncation is measurable in `t`. -/
theorem measurable_cauchyTerm (x a : ℝ) :
    Measurable (fun t : ℝ => xPowI x a / (((1 + (t - a) ^ 2 : ℝ)) : ℂ)
      + xPowI x (-a) / (((1 + (t + a) ^ 2 : ℝ)) : ℂ)) := by
  have c1 : Continuous (fun t : ℝ => (((1 + (t - a) ^ 2 : ℝ)) : ℂ)) := by fun_prop
  have c2 : Continuous (fun t : ℝ => (((1 + (t + a) ^ 2 : ℝ)) : ℂ)) := by fun_prop
  have n1 : ∀ t : ℝ, (((1 + (t - a) ^ 2 : ℝ)) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.mpr (by positivity)
  have n2 : ∀ t : ℝ, (((1 + (t + a) ^ 2 : ℝ)) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.mpr (by positivity)
  have k1 : Continuous (fun _ : ℝ => xPowI x a) := continuous_const
  have k2 : Continuous (fun _ : ℝ => xPowI x (-a)) := continuous_const
  exact ((k1.div c1 n1).add (k2.div c2 n2)).measurable

/-- The symmetric truncations are measurable in `t`. -/
theorem measurable_zeroCauchySum (s : Multiset ℝ) (x : ℝ) :
    Measurable (fun t : ℝ => zeroCauchySum s x t) := by
  unfold zeroCauchySum
  refine Multiset.induction_on s ?_ ?_
  · simp only [Multiset.map_zero, Multiset.sum_zero]
    exact measurable_const
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (measurable_cauchyTerm x a).add ih

/-- The full zero sum is measurable in `t`: it is the pointwise limit of the truncations at
`T = n`. -/
theorem measurable_of_isZeroSum {Γ : ℝ → Multiset ℝ} {x : ℝ} {Z : ℝ → ℂ}
    (hZ : IsZeroSum Γ x Z) : Measurable Z := by
  have hlim : Tendsto (fun (n : ℕ) (t : ℝ) => zeroCauchySum (Γ (n : ℝ)) x t) atTop (𝓝 Z) := by
    rw [tendsto_pi_nhds]
    intro t
    exact (hZ t).comp tendsto_natCast_atTop_atTop
  exact measurable_of_tendsto_metrizable (fun n => measurable_zeroCauchySum (Γ (n : ℝ)) x) hlim

/-- `f_X = 4|Z(X, ·)|²` is measurable. -/
theorem measurable_montF {Γ : ℝ → Multiset ℝ} {x : ℝ} {Z : ℝ → ℂ} (hZ : IsZeroSum Γ x Z) :
    Measurable (montF Z) := by
  have hZm := measurable_of_isZeroSum hZ
  unfold montF
  exact measurable_const.mul (Complex.continuous_normSq.measurable.comp hZm)

/-- **G3's growth condition for `f_X`**: given `|Z(x, t)|² ≤ C₀ log²(t + 2)` on `t ≥ 0`,
`f_X = 4|Z|²` satisfies `LogSqBounded (4 C₀)`. -/
theorem montF_logSqBounded {Γ : ℝ → Multiset ℝ} {x C₀ : ℝ} {Z : ℝ → ℂ} (hZ : IsZeroSum Γ x Z)
    (hB : ∀ t : ℝ, 0 ≤ t → Complex.normSq (Z t) ≤ C₀ * Real.log (t + 2) ^ 2) :
    LogSqBounded (4 * C₀) (montF Z) := by
  refine ⟨measurable_montF hZ, fun t ht => ⟨?_, ?_⟩⟩
  · unfold montF
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  · unfold montF
    have h := hB t ht
    linarith

/-! ## The windows nest -/

/-- **G3's window at `T` lies inside G2's range at `X = T^α`**: for `T ≥ 3` and `1 ≤ α ≤ A₂`,
`(2X log X)⁻¹ ≤ (2T log T)⁻¹` and `2T⁻¹ log² T ≤ 2X^{-1/A₂} log² X`. -/
theorem window_nest {T α A₂ : ℝ} (hT : 3 ≤ T) (hα1 : 1 ≤ α) (hα2 : α ≤ A₂) :
    (2 * T ^ α * Real.log (T ^ α))⁻¹ ≤ (2 * T * Real.log T)⁻¹ ∧
      2 * T⁻¹ * Real.log T ^ 2 ≤ 2 * (T ^ α) ^ (-(1 / A₂)) * Real.log (T ^ α) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hA0 : 0 < A₂ := by linarith
  have hlogX : Real.log (T ^ α) = α * Real.log T := Real.log_rpow hT0 α
  have hTX : T ≤ T ^ α := by
    have h := Real.rpow_le_rpow_of_exponent_le hT1 hα1
    rwa [Real.rpow_one] at h
  have hX0 : 0 < T ^ α := Real.rpow_pos_of_pos hT0 α
  have hLL : Real.log T ≤ α * Real.log T := le_mul_of_one_le_left hlogT.le hα1
  constructor
  · have hTL0 : 0 < T * Real.log T := mul_pos hT0 hlogT
    have hA : 0 < 2 * T * Real.log T := by linarith
    have hTL : T * Real.log T ≤ T ^ α * (α * Real.log T) :=
      mul_le_mul hTX hLL hlogT.le hX0.le
    have hB : 2 * T * Real.log T ≤ 2 * T ^ α * Real.log (T ^ α) := by
      rw [hlogX]
      linarith
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hA hB
  · have hpow : (T ^ α) ^ (-(1 / A₂)) = T ^ (α * -(1 / A₂)) := by
      rw [← Real.rpow_mul hT0.le]
    have h1 : α * (1 / A₂) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ hA0]
      linarith
    have hexp : (-1 : ℝ) ≤ α * -(1 / A₂) := by
      have e : α * -(1 / A₂) = -(α * (1 / A₂)) := by ring
      rw [e]
      linarith
    have hTinv : T ^ (-1 : ℝ) = T⁻¹ := by rw [Real.rpow_neg hT0.le, Real.rpow_one]
    have hinv : T⁻¹ ≤ (T ^ α) ^ (-(1 / A₂)) := by
      rw [hpow, ← hTinv]
      exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
    have hsq : Real.log T ^ 2 ≤ Real.log (T ^ α) ^ 2 := by
      rw [hlogX]
      exact pow_le_pow_left₀ hlogT.le hLL 2
    have hP : 0 < (T ^ α) ^ (-(1 / A₂)) := Real.rpow_pos_of_pos hX0 _
    have h2 : 2 * T⁻¹ ≤ 2 * (T ^ α) ^ (-(1 / A₂)) := by linarith
    exact mul_le_mul h2 hsq (sq_nonneg _) (by linarith)

/-! ## The bookkeeping -/

/-- `K log² T ≤ η T` for all large `T`. -/
theorem exists_logSq_le (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ T₄ : ℝ, ∀ T : ℝ, T₄ ≤ T → K * Real.log T ^ 2 ≤ η * T := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hK1 : 0 < K + 1 := by linarith
  have hK1' : K + 1 ≠ 0 := hK1.ne'
  have hpos : 0 < η / (K + 1) := div_pos hη hK1
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨max T₄ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith [le_max_right T₄ 1]
  have h1 := hT₄ T (le_trans (le_max_left _ _) hT)
  simp only [one_mul, add_zero] at h1
  rw [div_lt_iff₀ hT0] at h1
  have e1 : (K + 1) * Real.log T ^ 2 = K * Real.log T ^ 2 + Real.log T ^ 2 := by ring
  have e2 : (K + 1) * (η / (K + 1) * T) = η * T := by field_simp
  have h2 : (K + 1) * Real.log T ^ 2 ≤ (K + 1) * (η / (K + 1) * T) :=
    mul_le_mul_of_nonneg_left h1.le hK1.le
  have hL : 0 ≤ Real.log T ^ 2 := sq_nonneg _
  linarith

/-- **The final estimate**, pure algebra: with `P = F(X, T)`, `J = ∫₀ᵀ |Z|²` and `L = log T`,
G1 (`|P - (2/π) J| ≤ C L³`), G3 (`|4J - TL| ≤ (ε/2) TL`) and `2π|C| L² ≤ (ε/2) T` give
`|(T/2π · L)⁻¹ P - 1| ≤ ε`. -/
theorem gmConverse_final_bound {P J T L C ε : ℝ} (hT : 0 < T) (hL : 0 < L)
    (hG1 : |P - 2 / π * J| ≤ C * L ^ 3) (hG3 : |4 * J - T * L| ≤ ε / 2 * T * L)
    (h4 : 2 * π * |C| * L ^ 2 ≤ ε / 2 * T) :
    |(T / (2 * π) * L)⁻¹ * P - 1| ≤ ε := by
  have hD : 0 < T * L := mul_pos hT hL
  have hπ : 0 < π := Real.pi_pos
  have e1 : (T / (2 * π) * L)⁻¹ * P - 1 = (2 * π * P - T * L) / (T * L) := by
    rw [sub_div, div_self hD.ne', div_mul_eq_mul_div, inv_div, div_mul_eq_mul_div]
  rw [e1, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have e3 : 2 * π * (2 / π * J) = 4 * J * (π / π) := by ring
  rw [div_self hπ.ne', mul_one] at e3
  have e2 : 2 * π * P - T * L = 2 * π * (P - 2 / π * J) + (4 * J - T * L) := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have f1 : 2 * π * |P - 2 / π * J| ≤ 2 * π * (C * L ^ 3) :=
    mul_le_mul_of_nonneg_left hG1 h2π.le
  have f2 : 2 * π * (C * L ^ 3) ≤ 2 * π * (|C| * L ^ 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hL3) h2π.le
  have f3 : 2 * π * |C| * L ^ 2 * L ≤ ε / 2 * T * L := mul_le_mul_of_nonneg_right h4 hL.le
  have f4 : |2 * π * P - T * L| ≤ 2 * π * |P - 2 / π * J| + |4 * J - T * L| := by
    rw [e2]
    calc |2 * π * (P - 2 / π * J) + (4 * J - T * L)|
        ≤ |2 * π * (P - 2 / π * J)| + |4 * J - T * L| := abs_add_le _ _
      _ = 2 * π * |P - 2 / π * J| + |4 * J - T * L| := by
          rw [abs_mul, abs_of_pos h2π]
  have e4 : 2 * π * |C| * L ^ 2 * L = 2 * π * (|C| * L ^ 3) := by ring
  linarith

/-! ## The composition -/

/-- **`GMConverseStatement` from G1, G2 and G3.** G1 is `TruncationStatement`, G2 is
`PrimesToFejerStatement`, G3 is `fejerTauber_holds`; `ZeroSumConvergesStatement` supplies the full
zero sum and `ZeroSumBoundStatement` G3's growth condition. For `α ∈ [1, A₂]` and `X = T^α`,
G3's window at `T` lies inside G2's range at `X` (`window_nest`), so G3 gives
`∫₀ᵀ f_X = T log T (1 + O(ε))`, and G1 turns that into `F(α, T) = 1 + O(ε)`. -/
theorem gmConverse_of_split (hTr : TruncationStatement) (hConv : ZeroSumConvergesStatement)
    (hBd : ZeroSumBoundStatement) (hG2 : PrimesToFejerStatement) : GMConverseStatement := by
  intro A₂ hA₂ hRel hRH Γ hΓ ε hε
  obtain ⟨C, hC⟩ := hTr hRH Γ hΓ
  obtain ⟨C₀, hC₀, hB⟩ := hBd hRH Γ hΓ
  obtain ⟨ε₃, hε₃, T₃, hT₃⟩ :=
    fejerTauber_holds (4 * C₀) (by linarith) (ε / 2) (by linarith)
  obtain ⟨X₂, hX₂⟩ := hG2 hRH Γ hΓ A₂ hA₂ hRel ε₃ hε₃
  obtain ⟨T₄, hT₄⟩ := exists_logSq_le (2 * π * |C|) (ε / 2) (by positivity) (by linarith)
  refine ⟨max (max 3 X₂) (max T₃ T₄), ?_⟩
  intro T hT α hα
  obtain ⟨hα1, hα2⟩ := hα
  have hT3 : 3 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTX₂ : X₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTT₃ : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTT₄ : T₄ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = T ^ α := ⟨_, rfl⟩
  have hTX : T ≤ X := by
    rw [hXdef]
    have h := Real.rpow_le_rpow_of_exponent_le hT1 hα1
    rwa [Real.rpow_one] at h
  have hX1 : 1 ≤ X := le_trans hT1 hTX
  have hlogX : Real.log X = α * Real.log T := by
    rw [hXdef]
    exact Real.log_rpow hT0 α
  obtain ⟨Z, hZ⟩ := hConv hRH Γ hΓ X hX1
  have hLS : LogSqBounded (4 * C₀) (montF Z) := montF_logSqBounded hZ (hB X hX1 Z hZ)
  obtain ⟨hw1, hw2⟩ := window_nest hT3 hα1 hα2
  rw [← hXdef] at hw1 hw2
  have hwin : ∀ κ : ℝ, (2 * T * Real.log T)⁻¹ ≤ κ → κ ≤ 2 * T⁻¹ * Real.log T ^ 2 →
      |fejerInt (montF Z) κ - π / 2 * κ * Real.log (1 / κ)| ≤ ε₃ * κ * Real.log (1 / κ) :=
    fun κ hκ1 hκ2 => hX₂ X (le_trans hTX₂ hTX) Z hZ κ (le_trans hw1 hκ1) (le_trans hκ2 hw2)
  have hG3 := hT₃ T hTT₃ (montF Z) hLS hwin
  have hG1 := hC T (by linarith) X hX1 Z hZ
  have hI : (∫ t in (0 : ℝ)..T, montF Z t) = 4 * ∫ t in (0 : ℝ)..T, Complex.normSq (Z t) := by
    show (∫ t in (0 : ℝ)..T, 4 * Complex.normSq (Z t)) = _
    exact intervalIntegral.integral_const_mul 4 _
  rw [hI] at hG3
  rw [montgomeryF_eq_pairSumW, ← hlogX]
  exact gmConverse_final_bound hT0 hlogT hG1 hG3 (hT₄ T hTT₄)

/-- **The backbone with G1 and G2 as named inputs**: under RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η` and the four named inputs `TruncationStatement` (G1),
`ZeroSumConvergesStatement`, `ZeroSumBoundStatement` and `PrimesToFejerStatement` (G2) give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_g12 (hTr : TruncationStatement) (hConv : ZeroSumConvergesStatement)
    (hBd : ZeroSumBoundStatement) (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_gmc (gmConverse_of_split hTr hConv hBd hG2) hη0 hη1 hP

end MPCClean

#print axioms MPCClean.measurable_cauchyTerm
#print axioms MPCClean.measurable_zeroCauchySum
#print axioms MPCClean.measurable_of_isZeroSum
#print axioms MPCClean.measurable_montF
#print axioms MPCClean.montF_logSqBounded
#print axioms MPCClean.window_nest
#print axioms MPCClean.exists_logSq_le
#print axioms MPCClean.gmConverse_final_bound
#print axioms MPCClean.gmConverse_of_split
#print axioms MPCClean.fNearOne_of_avgPair_g12
