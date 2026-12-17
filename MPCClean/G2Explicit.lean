import Mathlib
import MPCClean.G2Plancherel
import MPCClean.GMConverseSplit
import MPCClean.FejerCrude

/-!
# Angle 13 step 25 (run 36): G2a, from the zero sum to the prime side inside the Fejér integral

G2 (`PrimesToFejerStatement`, `GMConverseSplit.lean`) is the one named input left in the backbone
`fNearOne_of_avgPair_g2` (`ZetaGrowth.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Run 34 split G2 on paper into steps G2a–G2e; run 35 proved G2b (`g2b_holds`, `G2Plancherel.lean`).
This file proves G2a from the stated classical input `ExplicitFormulaLemmaStatement`
(`MontgomeryInputs.lean`; Montgomery 1973, Goldston's notes, arXiv math/0412313, Prop. 1, eq. 3.11),
which is a hypothesis here and is not proved anywhere in this repository.

Notation. `Z(X, t)` is the full zero sum (`IsZeroSum Γ X Z`), `f_X = 4|Z(X, ·)|²` (`montF`),
`A_X(t) = 2X^{1/2-it} Z(X, t)` (`zeroSide`), `B_X(t) = D_X(t) - M_X(t)` (`primeDirichlet`, `mainTerm`),
`I_g(κ) = ∫_{t>0} (sin κt/t)² g(t) dt` (`fejerInt`) and, with `L = log(1/κ + 2)`,
`crudeMaj κ = κL² + κ(L² + 2L + 2)`, the right side of `FejerCrudeBoundStatement` without `C₀`.

The argument:

1. `|X^{1/2-it}| = X^{1/2}` for `X > 0` (`norm_cpow_half_sub`), so `|A_X(t)|² = X f_X(t)`
   (`normSq_zeroSide`).
2. Under RH, `ExplicitFormulaLemmaStatement` gives `C` with
   `|A_X(t) + B_X(t) - X^{-1/2} log(|t| + 2)| ≤ C(X^{-1/2} + X^{-2}/(|t| + 2))` for `X ≥ 1`; its zero
   sum is `Z(X, t)` by uniqueness of limits. So `|A_X(t) + B_X(t)| ≤ X^{-1/2}(log(|t| + 2) + 2|C|)`
   (`norm_add_le_of_explicit`).
3. Pointwise, `|a|² ≤ (1 + l)|b|² + (1 + 1/l)|a + b|²` for every `l > 0` (`normSq_le_weighted`).
   Integrating against the Fejér kernel, with `(log(t + 2) + 2|C|)² ≤ C₁ log²(t + 2)`,
   `C₁ = 2 + 2(2|C|)²/log²2` (`logSqBounded_logPlusSq`) and run 25's crude bound
   (`fejerCrudeBound_holds`), gives `g2a_weighted`: for every `l > 0`,
   `X I_{f_X}(κ) ≤ (1 + l) I_{|B_X|²}(κ) + (1 + 1/l) C₁ crudeMaj(κ)/X` and the same with the two
   Fejér integrals swapped.
4. Optimizing over `l` (`sqrt_le_of_forall_weighted`, Minkowski's inequality in this form) gives
   `g2a_holds`: `|√(X I_{f_X}(κ)) - √(I_{|B_X|²}(κ))| ≤ √(C₁ crudeMaj(κ)/X)` for `X ≥ 1`, `κ > 0`.
   Squared (`g2a_sq_holds`): `|X I_{f_X}(κ) - I_{|B_X|²}(κ)| ≤ E + 2√(I_{|B_X|²}(κ) E)`,
   `E = C₁ crudeMaj(κ)/X`.
5. With `g2b_holds`, `I_{|B_X|²}(κ) = (π/4) ∫ W_X²` (`g2a_window_holds`):
   `|X I_{f_X}(κ) - (π/4) ∫ W_X²| ≤ E + 2√((π/4) ∫ W_X² · E)`.

Scale. On G2's range `I_{f_X}(κ) ≍ κ log(1/κ)`, so `X I_{f_X}(κ) ≍ Xκ log(1/κ)` while
`E ≍ κ log²(1/κ)/X`: the error is smaller by a factor about `log(1/κ)/X²`, as G2 needs.

`C₁` depends only on the explicit formula's constant `C`. Everything here is classical (Goldston's
notes §9; Chan, arXiv math/0206292, §4), only formalized; the content rests on
`ExplicitFormulaLemmaStatement`, which is unproved here. G2c–G2e (weight removal, partial summation,
the asymptotics) are not in Lean, so G2 is not yet derived. Nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Elementary inequalities -/

/-- `(u + v)² ≤ (1 + l) v² + (1 + 1/l) u²` for `l > 0`, from `(lv - u)²/l ≥ 0`. -/
theorem sq_add_le_weighted (u v : ℝ) {l : ℝ} (hl : 0 < l) :
    (u + v) ^ 2 ≤ (1 + l) * v ^ 2 + (1 + 1 / l) * u ^ 2 := by
  have hl0 : l ≠ 0 := hl.ne'
  have key : 0 ≤ (l * v - u) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  have expand : (l * v - u) ^ 2 / l = l * v ^ 2 - 2 * (u * v) + u ^ 2 / l := by
    first | (field_simp; done) | (field_simp; ring)
  have h2 : (1 + 1 / l) * u ^ 2 = u ^ 2 + u ^ 2 / l := by ring
  rw [h2]
  nlinarith [key, expand]

/-- `|a|² ≤ (1 + l)|b|² + (1 + 1/l)|a + b|²` for complex `a, b` and `l > 0`. -/
theorem normSq_le_weighted (a b : ℂ) {l : ℝ} (hl : 0 < l) :
    Complex.normSq a ≤ (1 + l) * Complex.normSq b + (1 + 1 / l) * Complex.normSq (a + b) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a + b) - b‖ := by congr 1; ring
      _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _
  have h2 : ‖a‖ ^ 2 ≤ (‖a + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (sq_add_le_weighted _ _ hl)

/-- If `P ≤ (1 + l) q² + (1 + 1/l) s²` for every `l > 0`, with `q, s ≥ 0`, then `P ≤ (q + s)²`.
Take `l = (s + ε)/(q + ε)` and let `ε → 0`. -/
theorem le_sq_add_of_forall_weighted {P q s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h : ∀ l : ℝ, 0 < l → P ≤ (1 + l) * q ^ 2 + (1 + 1 / l) * s ^ 2) :
    P ≤ (q + s) ^ 2 := by
  suffices hmain : ∀ δ : ℝ, 0 < δ → P ≤ (q + s) ^ 2 + δ by
    by_contra hcon
    push_neg at hcon
    have := hmain ((P - (q + s) ^ 2) / 2) (by linarith)
    linarith
  intro δ hδ
  obtain ⟨ε, hε0, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (q + s) ≤ δ := by
    refine ⟨δ / (q + s + 1), div_pos hδ (by linarith), ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hqe : 0 < q + ε := by linarith
  have hse : 0 < s + ε := by linarith
  have hl : 0 < (s + ε) / (q + ε) := div_pos hse hqe
  have h1 := h _ hl
  have k1 : (s + ε) / (q + ε) * q ^ 2 ≤ (s + ε) * q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hqe]
    nlinarith [mul_nonneg hse.le (mul_nonneg hq hε0.le)]
  have k2 : 1 / ((s + ε) / (q + ε)) * s ^ 2 ≤ (q + ε) * s := by
    rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ hse]
    nlinarith [mul_nonneg hqe.le (mul_nonneg hs hε0.le)]
  nlinarith [h1, k1, k2, hεδ]

/-- Minkowski's inequality in the form used here: if `P ≤ (1 + l) Q + (1 + 1/l) S` for every
`l > 0`, with `Q, S ≥ 0`, then `√P ≤ √Q + √S`. -/
theorem sqrt_le_of_forall_weighted {P Q S : ℝ} (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h : ∀ l : ℝ, 0 < l → P ≤ (1 + l) * Q + (1 + 1 / l) * S) :
    Real.sqrt P ≤ Real.sqrt Q + Real.sqrt S := by
  have hq0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have h' : ∀ l : ℝ, 0 < l →
      P ≤ (1 + l) * Real.sqrt Q ^ 2 + (1 + 1 / l) * Real.sqrt S ^ 2 := by
    intro l hl
    rw [Real.sq_sqrt hQ, Real.sq_sqrt hS]
    exact h l hl
  have hP := le_sq_add_of_forall_weighted hq0 hs0 h'
  calc Real.sqrt P ≤ Real.sqrt ((Real.sqrt Q + Real.sqrt S) ^ 2) := Real.sqrt_le_sqrt hP
    _ = Real.sqrt Q + Real.sqrt S := Real.sqrt_sq (add_nonneg hq0 hs0)

/-- The two-sided version: `|√P - √Q| ≤ √S`. -/
theorem abs_sqrt_sub_le_of_forall_weighted {P Q S : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h1 : ∀ l : ℝ, 0 < l → P ≤ (1 + l) * Q + (1 + 1 / l) * S)
    (h2 : ∀ l : ℝ, 0 < l → Q ≤ (1 + l) * P + (1 + 1 / l) * S) :
    |Real.sqrt P - Real.sqrt Q| ≤ Real.sqrt S := by
  have a1 := sqrt_le_of_forall_weighted hQ hS h1
  have a2 := sqrt_le_of_forall_weighted hP hS h2
  rw [abs_le]
  constructor <;> linarith

/-- Squaring: if `|√P - √Q| ≤ √S` then `|P - Q| ≤ S + 2√(QS)`. -/
theorem abs_sub_le_of_abs_sqrt_sub_le {P Q S : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h : |Real.sqrt P - Real.sqrt Q| ≤ Real.sqrt S) :
    |P - Q| ≤ S + 2 * Real.sqrt (Q * S) := by
  have ha := Real.sq_sqrt hP
  have hb := Real.sq_sqrt hQ
  have hc := Real.sq_sqrt hS
  have hm : Real.sqrt (Q * S) = Real.sqrt Q * Real.sqrt S := Real.sqrt_mul hQ S
  have sP := Real.sqrt_nonneg P
  have sQ := Real.sqrt_nonneg Q
  have sS := Real.sqrt_nonneg S
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have p1 := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg sP sQ)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt P - Real.sqrt Q + Real.sqrt S)
    (add_nonneg sP sQ)
  have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt Q + Real.sqrt S - Real.sqrt P) sS
  rw [hm, abs_le]
  constructor <;> nlinarith [p1, p2, p3, ha, hb, hc]

/-! ## The zero-sum side -/

/-- `A_X(t) = 2 X^{1/2 - it} Z(t)`, the zero-sum term of `ExplicitFormulaLemmaStatement`. -/
noncomputable def zeroSide (X : ℝ) (Z : ℝ → ℂ) (t : ℝ) : ℂ :=
  2 * (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * Z t

/-- `|X^{1/2 - it}| = √X` for `X > 0`. -/
theorem norm_cpow_half_sub {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ‖(X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ = Real.sqrt X := by
  have hs : (1 / 2 : ℂ) - (t : ℂ) * Complex.I
      = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    first | (push_cast; ring; done) | (push_cast; done) | (simp; done)
  rw [hs, Complex.norm_cpow_eq_rpow_re_of_pos hX, Real.sqrt_eq_rpow]
  congr 1
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- `|A_X(t)|² = X f_X(t)` with `f_X = 4|Z|²` (`montF`). -/
theorem normSq_zeroSide {X : ℝ} (hX : 0 < X) (Z : ℝ → ℂ) (t : ℝ) :
    Complex.normSq (zeroSide X Z t) = X * montF Z t := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by
    first | (norm_num; done) | (simp; done) | exact Complex.norm_two
  unfold zeroSide montF
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, norm_mul,
    norm_cpow_half_sub hX t, h2, mul_pow, mul_pow, Real.sq_sqrt hX.le]
  ring

/-- `t ↦ A_X(t)` is measurable for `X > 0`. -/
theorem measurable_zeroSide {Γ : ℝ → Multiset ℝ} {X : ℝ} (hX : 0 < X) {Z : ℝ → ℂ}
    (hZ : IsZeroSum Γ X Z) : Measurable (zeroSide X Z) := by
  have hc : Continuous (fun t : ℝ => (1 / 2 : ℂ) - (t : ℂ) * Complex.I) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hp : Measurable (fun t : ℝ => (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
    first
    | exact (hc.const_cpow (Or.inl hX0)).measurable
    | exact measurable_const.pow hc.measurable
  have hm : Measurable (fun t : ℝ => 2 * (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * Z t) :=
    (measurable_const.mul hp).mul (measurable_of_isZeroSum hZ)
  exact hm

/-! ## The explicit formula's remainder -/

/-- From the explicit-formula bound to a bound on `|A + B|`: if `‖w - L‖ ≤ C(X^{-1/2} + X^{-2}/s)`
with `L = X^{-1/2} ℓ`, `ℓ ≥ 0`, `s ≥ 1` and `X ≥ 1`, then `‖w‖ ≤ X^{-1/2}(ℓ + 2|C|)`. -/
theorem norm_add_le_of_explicit {w L : ℂ} {C X ℓ s : ℝ} (hX : 1 ≤ X) (hℓ : 0 ≤ ℓ) (hs : 1 ≤ s)
    (hL : L = (((X ^ (-(1 / 2 : ℝ)) * ℓ : ℝ)) : ℂ))
    (h : ‖w - L‖ ≤ C * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / s)) :
    ‖w‖ ≤ X ^ (-(1 / 2 : ℝ)) * (ℓ + 2 * |C|) := by
  have hX0 : 0 < X := by linarith
  have hp : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hX0.le _
  have hq : 0 ≤ X ^ (-(2 : ℝ)) := Real.rpow_nonneg hX0.le _
  have hqp : X ^ (-(2 : ℝ)) ≤ X ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hdiv : X ^ (-(2 : ℝ)) / s ≤ X ^ (-(1 / 2 : ℝ)) := (div_le_self hq hs).trans hqp
  have hdiv0 : 0 ≤ X ^ (-(2 : ℝ)) / s := div_nonneg hq (by linarith)
  have hC : C * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / s)
      ≤ |C| * (2 * X ^ (-(1 / 2 : ℝ))) := by
    calc C * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / s)
        ≤ |C| * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / s) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (2 * X ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have hLn : ‖L‖ = X ^ (-(1 / 2 : ℝ)) * ℓ := by
    rw [hL, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hℓ)]
  have htri : ‖w‖ ≤ ‖w - L‖ + ‖L‖ := by
    calc ‖w‖ = ‖(w - L) + L‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - L‖ + ‖L‖ := norm_add_le _ _
  linarith [htri, h, hC, hLn]

/-! ## The majorant `(log(t + 2) + c)²` -/

/-- `(log(t + 2) + c)²`. -/
noncomputable def logPlusSq (c t : ℝ) : ℝ := (Real.log (t + 2) + c) ^ 2

/-- `(log(t + 2) + c)² ≤ (2 + 2c²/log²2) log²(t + 2)` on `t ≥ 0`, so `logPlusSq c` meets G3's
growth condition. -/
theorem logSqBounded_logPlusSq (c : ℝ) :
    LogSqBounded (2 + 2 * c ^ 2 / Real.log 2 ^ 2) (logPlusSq c) := by
  refine ⟨((Real.measurable_log.comp (measurable_id.add_const 2)).add_const c).pow_const 2,
    fun t ht => ⟨sq_nonneg _, ?_⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hsq : Real.log 2 ^ 2 ≤ Real.log (t + 2) ^ 2 := pow_le_pow_left₀ hlog2.le hl2 2
  have hc : c ^ 2 ≤ c ^ 2 * Real.log (t + 2) ^ 2 / Real.log 2 ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlog2 2)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
  have e : (2 + 2 * c ^ 2 / Real.log 2 ^ 2) * Real.log (t + 2) ^ 2
      = 2 * Real.log (t + 2) ^ 2 + 2 * (c ^ 2 * Real.log (t + 2) ^ 2 / Real.log 2 ^ 2) := by
    ring
  show (Real.log (t + 2) + c) ^ 2 ≤ (2 + 2 * c ^ 2 / Real.log 2 ^ 2) * Real.log (t + 2) ^ 2
  rw [e]
  nlinarith [sq_nonneg (Real.log (t + 2) - c)]

/-- `κL² + κ(L² + 2L + 2)` with `L = log(1/κ + 2)`: the right side of `FejerCrudeBoundStatement`
without `C₀`. -/
noncomputable def crudeMaj (κ : ℝ) : ℝ :=
  κ * Real.log (1 / κ + 2) ^ 2 + κ * (Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2)

theorem crudeMaj_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ crudeMaj κ := by
  unfold crudeMaj
  have h1 : 0 ≤ Real.log (1 / κ + 2) ^ 2 + 2 * Real.log (1 / κ + 2) + 2 := by
    nlinarith [sq_nonneg (Real.log (1 / κ + 2) + 1)]
  exact add_nonneg (mul_nonneg hκ.le (sq_nonneg _)) (mul_nonneg hκ.le h1)

theorem fejerInt_normSq_nonneg (g : ℝ → ℂ) (κ : ℝ) :
    0 ≤ fejerInt (fun t => Complex.normSq (g t)) κ :=
  setIntegral_nonneg measurableSet_Ioi
    (fun t _ => mul_nonneg (fejerKer_nonneg κ t) (Complex.normSq_nonneg _))

theorem fejerInt_montF_nonneg (Z : ℝ → ℂ) (κ : ℝ) : 0 ≤ fejerInt (montF Z) κ :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => by
    show 0 ≤ fejerKer κ t * (4 * Complex.normSq (Z t))
    exact mul_nonneg (fejerKer_nonneg κ t) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)))

/-! ## G2a -/

/-- **G2a, weighted form.** Under RH and `ExplicitFormulaLemmaStatement`, there is `C₁ ≥ 0` (depending
only on the explicit formula's constant) such that for `X ≥ 1`, the full zero sum `Z = Z(X, ·)`,
`κ > 0` and every `l > 0`, with `B_X = D_X - M_X` and `E = C₁ crudeMaj(κ)/X`:
`X I_{f_X}(κ) ≤ (1 + l) I_{|B_X|²}(κ) + (1 + 1/l) E` and
`I_{|B_X|²}(κ) ≤ (1 + l) X I_{f_X}(κ) + (1 + 1/l) E`. -/
theorem g2a_weighted (hEF : ExplicitFormulaLemmaStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℝ, 1 ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z → ∀ κ : ℝ, 0 < κ →
      ∀ l : ℝ, 0 < l →
        X * fejerInt (montF Z) κ
            ≤ (1 + l) * fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ
              + (1 + 1 / l) * (C₁ * crudeMaj κ / X) ∧
        fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ
            ≤ (1 + l) * (X * fejerInt (montF Z) κ) + (1 + 1 / l) * (C₁ * crudeMaj κ / X) := by
  obtain ⟨C, hC⟩ := hEF hRH Γ hΓ
  refine ⟨2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2, by positivity, ?_⟩
  intro X hX Z hZ κ hκ l hl
  have hX0 : 0 < X := by linarith
  -- the pointwise bound on `R = A + B`
  have hR : ∀ t : ℝ, Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))
      ≤ X⁻¹ * (Real.log (|t| + 2) + 2 * |C|) ^ 2 := by
    intro t
    obtain ⟨Zt, hlim, hbd⟩ := hC X hX t
    have hZt : Zt = Z t := tendsto_nhds_unique hlim (hZ t)
    rw [hZt] at hbd
    have hbd' : ‖2 * (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * Z t + primeDirichlet X t
        - mainTerm X t - (((X ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ)‖
        ≤ C * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / (|t| + 2)) := hbd
    have e : zeroSide X Z t + (primeDirichlet X t - mainTerm X t)
          - (((X ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ)
        = 2 * (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * Z t + primeDirichlet X t
          - mainTerm X t - (((X ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ) := by
      unfold zeroSide
      ring
    have hℓ : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hs : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    have h'' : ‖zeroSide X Z t + (primeDirichlet X t - mainTerm X t)
          - (((X ^ (-(1 / 2 : ℝ)) * Real.log (|t| + 2) : ℝ)) : ℂ)‖
        ≤ C * (X ^ (-(1 / 2 : ℝ)) + X ^ (-(2 : ℝ)) / (|t| + 2)) := by
      rw [e]
      exact hbd'
    have hw := norm_add_le_of_explicit hX hℓ hs rfl h''
    have hsq : (X ^ (-(1 / 2 : ℝ))) ^ 2 = X⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [Complex.normSq_eq_norm_sq]
    calc ‖zeroSide X Z t + (primeDirichlet X t - mainTerm X t)‖ ^ 2
        ≤ (X ^ (-(1 / 2 : ℝ)) * (Real.log (|t| + 2) + 2 * |C|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ = X⁻¹ * (Real.log (|t| + 2) + 2 * |C|) ^ 2 := by rw [mul_pow, hsq]
  -- measurability
  have hAm : Measurable (zeroSide X Z) := measurable_zeroSide hX0 hZ
  have hBm : Measurable (fun t => primeDirichlet X t - mainTerm X t) :=
    (continuous_primeDirichlet_sub_mainTerm hX0).measurable
  have hRm : Measurable (fun t => zeroSide X Z t + (primeDirichlet X t - mainTerm X t)) :=
    hAm.add hBm
  -- integrability
  have hBint := integrableOn_fejer_normSq hX0 κ
  have hg := logSqBounded_logPlusSq (2 * |C|)
  have hKg := fejer_integrableOn hg κ
  have hRbd : ∀ t ∈ Ioi (0 : ℝ),
      fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))
        ≤ fejerKer κ t * logPlusSq (2 * |C|) t * X⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 := hR t
    rw [abs_of_nonneg ht0.le] at h1
    calc fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))
        ≤ fejerKer κ t * (X⁻¹ * (Real.log (t + 2) + 2 * |C|) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (fejerKer_nonneg κ t)
      _ = fejerKer κ t * logPlusSq (2 * |C|) t * X⁻¹ := by
          unfold logPlusSq
          ring
  have hRint : IntegrableOn (fun t => fejerKer κ t
      * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))) (Ioi 0) := by
    refine Integrable.mono' (Integrable.mul_const hKg X⁻¹)
      ((measurable_fejerKer κ).mul
        (Complex.continuous_normSq.measurable.comp hRm)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    show ‖fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))‖
      ≤ fejerKer κ t * logPlusSq (2 * |C|) t * X⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg (fejerKer_nonneg κ t) (Complex.normSq_nonneg _))]
    exact hRbd t ht
  have hAint : IntegrableOn (fun t => fejerKer κ t * Complex.normSq (zeroSide X Z t)) (Ioi 0) := by
    refine Integrable.mono' ((Integrable.const_mul hBint 2).add (Integrable.const_mul hRint 2))
      ((measurable_fejerKer κ).mul
        (Complex.continuous_normSq.measurable.comp hAm)).aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))
    have h1 := normSq_le_weighted (zeroSide X Z t) (primeDirichlet X t - mainTerm X t) one_pos
    have hK := fejerKer_nonneg κ t
    show ‖fejerKer κ t * Complex.normSq (zeroSide X Z t)‖
      ≤ 2 * (fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
        + 2 * (fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)))
    rw [Real.norm_of_nonneg (mul_nonneg hK (Complex.normSq_nonneg _))]
    nlinarith [mul_le_mul_of_nonneg_left h1 hK]
  -- the three integrals
  have hPeq : X * fejerInt (montF Z) κ
      = ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t) := by
    unfold fejerInt
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    show X * (fejerKer κ t * montF Z t) = fejerKer κ t * Complex.normSq (zeroSide X Z t)
    rw [normSq_zeroSide hX0 Z t]
    ring
  have hQeq : fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ
      = ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t) :=
    rfl
  have hS : ∫ t in Ioi (0 : ℝ),
        fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))
      ≤ (2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2) * crudeMaj κ / X := by
    have hcrude := fejerCrudeBound_holds _ _ hg κ hκ
    have hmono := setIntegral_mono_on hRint (Integrable.mul_const hKg X⁻¹) measurableSet_Ioi hRbd
    have heq : ∫ t in Ioi (0 : ℝ), fejerKer κ t * logPlusSq (2 * |C|) t * X⁻¹
        = fejerInt (logPlusSq (2 * |C|)) κ * X⁻¹ := integral_mul_const _ _
    calc ∫ t in Ioi (0 : ℝ),
          fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))
        ≤ fejerInt (logPlusSq (2 * |C|)) κ * X⁻¹ := hmono.trans_eq heq
      _ ≤ (2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2) * crudeMaj κ * X⁻¹ :=
          mul_le_mul_of_nonneg_right hcrude (inv_nonneg.mpr hX0.le)
      _ = (2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2) * crudeMaj κ / X := by
          rw [div_eq_mul_inv]
  have hcoef : 0 ≤ 1 + 1 / l := add_nonneg zero_le_one (one_div_nonneg.mpr hl.le)
  constructor
  · -- `X I_f ≤ (1 + l) I_B + (1 + 1/l) I_R`
    have hrhs : ∫ t in Ioi (0 : ℝ),
          ((1 + l) * (fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
            + (1 + 1 / l) * (fejerKer κ t
              * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))))
        = (1 + l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
          + (1 + 1 / l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)) := by
      have h := integral_add (Integrable.const_mul hBint (1 + l))
        (Integrable.const_mul hRint (1 + 1 / l))
      rw [integral_const_mul, integral_const_mul] at h
      exact h
    have hmono : ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t)
        ≤ ∫ t in Ioi (0 : ℝ),
          ((1 + l) * (fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
            + (1 + 1 / l) * (fejerKer κ t
              * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)))) := by
      refine setIntegral_mono_on hAint
        ((Integrable.const_mul hBint (1 + l)).add (Integrable.const_mul hRint (1 + 1 / l)))
        measurableSet_Ioi (fun t _ => ?_)
      have h1 := normSq_le_weighted (zeroSide X Z t) (primeDirichlet X t - mainTerm X t) hl
      have hK := fejerKer_nonneg κ t
      show fejerKer κ t * Complex.normSq (zeroSide X Z t)
        ≤ (1 + l) * (fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t))
          + (1 + 1 / l) * (fejerKer κ t
            * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)))
      nlinarith [mul_le_mul_of_nonneg_left h1 hK]
    rw [hPeq, hQeq]
    calc ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t)
        ≤ (1 + l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
          + (1 + 1 / l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)) :=
          hmono.trans_eq hrhs
      _ ≤ (1 + l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
          + (1 + 1 / l) * ((2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2) * crudeMaj κ / X) := by
          have := mul_le_mul_of_nonneg_left hS hcoef
          linarith
  · -- `I_B ≤ (1 + l) X I_f + (1 + 1/l) I_R`
    have hrhs : ∫ t in Ioi (0 : ℝ),
          ((1 + l) * (fejerKer κ t * Complex.normSq (zeroSide X Z t))
            + (1 + 1 / l) * (fejerKer κ t
              * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t))))
        = (1 + l) * ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t)
          + (1 + 1 / l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)) := by
      have h := integral_add (Integrable.const_mul hAint (1 + l))
        (Integrable.const_mul hRint (1 + 1 / l))
      rw [integral_const_mul, integral_const_mul] at h
      exact h
    have hmono : ∫ t in Ioi (0 : ℝ),
          fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
        ≤ ∫ t in Ioi (0 : ℝ),
          ((1 + l) * (fejerKer κ t * Complex.normSq (zeroSide X Z t))
            + (1 + 1 / l) * (fejerKer κ t
              * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)))) := by
      refine setIntegral_mono_on hBint
        ((Integrable.const_mul hAint (1 + l)).add (Integrable.const_mul hRint (1 + 1 / l)))
        measurableSet_Ioi (fun t _ => ?_)
      have h1 := normSq_le_weighted (primeDirichlet X t - mainTerm X t) (zeroSide X Z t) hl
      rw [add_comm (primeDirichlet X t - mainTerm X t) (zeroSide X Z t)] at h1
      have hK := fejerKer_nonneg κ t
      show fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
        ≤ (1 + l) * (fejerKer κ t * Complex.normSq (zeroSide X Z t))
          + (1 + 1 / l) * (fejerKer κ t
            * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)))
      nlinarith [mul_le_mul_of_nonneg_left h1 hK]
    rw [hPeq, hQeq]
    calc ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (primeDirichlet X t - mainTerm X t)
        ≤ (1 + l) * ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t)
          + (1 + 1 / l) * ∫ t in Ioi (0 : ℝ),
              fejerKer κ t * Complex.normSq (zeroSide X Z t + (primeDirichlet X t - mainTerm X t)) :=
          hmono.trans_eq hrhs
      _ ≤ (1 + l) * ∫ t in Ioi (0 : ℝ), fejerKer κ t * Complex.normSq (zeroSide X Z t)
          + (1 + 1 / l) * ((2 + 2 * (2 * |C|) ^ 2 / Real.log 2 ^ 2) * crudeMaj κ / X) := by
          have := mul_le_mul_of_nonneg_left hS hcoef
          linarith

/-- **G2a.** Under RH and `ExplicitFormulaLemmaStatement`, there is `C₁ ≥ 0` such that for `X ≥ 1`,
the full zero sum `Z = Z(X, ·)` and `κ > 0`, with `f_X = 4|Z|²` and `B_X = D_X - M_X`:
`|√(X I_{f_X}(κ)) - √(I_{|B_X|²}(κ))| ≤ √(C₁ crudeMaj(κ)/X)`. -/
theorem g2a_holds (hEF : ExplicitFormulaLemmaStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℝ, 1 ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z → ∀ κ : ℝ, 0 < κ →
      |Real.sqrt (X * fejerInt (montF Z) κ)
          - Real.sqrt (fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ)|
        ≤ Real.sqrt (C₁ * crudeMaj κ / X) := by
  obtain ⟨C₁, hC₁, h⟩ := g2a_weighted hEF hRH Γ hΓ
  refine ⟨C₁, hC₁, fun X hX Z hZ κ hκ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hP : 0 ≤ X * fejerInt (montF Z) κ := mul_nonneg hX0.le (fejerInt_montF_nonneg Z κ)
  have hQ := fejerInt_normSq_nonneg (fun t => primeDirichlet X t - mainTerm X t) κ
  have hS : 0 ≤ C₁ * crudeMaj κ / X := div_nonneg (mul_nonneg hC₁ (crudeMaj_nonneg hκ)) hX0.le
  exact abs_sqrt_sub_le_of_forall_weighted hP hQ hS
    (fun l hl => (h X hX Z hZ κ hκ l hl).1) (fun l hl => (h X hX Z hZ κ hκ l hl).2)

/-- **G2a, squared form.** With `E = C₁ crudeMaj(κ)/X`:
`|X I_{f_X}(κ) - I_{|B_X|²}(κ)| ≤ E + 2√(I_{|B_X|²}(κ) E)`. -/
theorem g2a_sq_holds (hEF : ExplicitFormulaLemmaStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℝ, 1 ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z → ∀ κ : ℝ, 0 < κ →
      |X * fejerInt (montF Z) κ
          - fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ|
        ≤ C₁ * crudeMaj κ / X
          + 2 * Real.sqrt (fejerInt (fun t => Complex.normSq (primeDirichlet X t - mainTerm X t)) κ
            * (C₁ * crudeMaj κ / X)) := by
  obtain ⟨C₁, hC₁, h⟩ := g2a_holds hEF hRH Γ hΓ
  refine ⟨C₁, hC₁, fun X hX Z hZ κ hκ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hP : 0 ≤ X * fejerInt (montF Z) κ := mul_nonneg hX0.le (fejerInt_montF_nonneg Z κ)
  have hQ := fejerInt_normSq_nonneg (fun t => primeDirichlet X t - mainTerm X t) κ
  have hS : 0 ≤ C₁ * crudeMaj κ / X := div_nonneg (mul_nonneg hC₁ (crudeMaj_nonneg hκ)) hX0.le
  exact abs_sub_le_of_abs_sqrt_sub_le hP hQ hS (h X hX Z hZ κ hκ)

/-- **G2a with G2b**: `|X I_{f_X}(κ) - (π/4) ∫ W_X²| ≤ E + 2√((π/4) ∫ W_X² · E)` with
`E = C₁ crudeMaj(κ)/X`, `W_X` the window mass of `g2b_holds`. -/
theorem g2a_window_holds (hEF : ExplicitFormulaLemmaStatement) (hRH : RiemannHypothesis)
    (Γ : ℝ → Multiset ℝ) (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℝ, 1 ≤ X → ∀ Z : ℝ → ℂ, IsZeroSum Γ X Z → ∀ κ : ℝ, 0 < κ →
      |X * fejerInt (montF Z) κ - π / 4 * (∫ u, windowMass X κ u ^ 2)|
        ≤ C₁ * crudeMaj κ / X
          + 2 * Real.sqrt (π / 4 * (∫ u, windowMass X κ u ^ 2) * (C₁ * crudeMaj κ / X)) := by
  obtain ⟨C₁, hC₁, h⟩ := g2a_sq_holds hEF hRH Γ hΓ
  refine ⟨C₁, hC₁, fun X hX Z hZ κ hκ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hb := g2b_holds hX0 hκ.le
  have h' := h X hX Z hZ κ hκ
  rw [hb] at h'
  exact h'

end MPCClean

#print axioms MPCClean.sq_add_le_weighted
#print axioms MPCClean.normSq_le_weighted
#print axioms MPCClean.le_sq_add_of_forall_weighted
#print axioms MPCClean.sqrt_le_of_forall_weighted
#print axioms MPCClean.abs_sqrt_sub_le_of_forall_weighted
#print axioms MPCClean.abs_sub_le_of_abs_sqrt_sub_le
#print axioms MPCClean.norm_cpow_half_sub
#print axioms MPCClean.normSq_zeroSide
#print axioms MPCClean.measurable_zeroSide
#print axioms MPCClean.norm_add_le_of_explicit
#print axioms MPCClean.logSqBounded_logPlusSq
#print axioms MPCClean.crudeMaj_nonneg
#print axioms MPCClean.fejerInt_normSq_nonneg
#print axioms MPCClean.fejerInt_montF_nonneg
#print axioms MPCClean.g2a_weighted
#print axioms MPCClean.g2a_holds
#print axioms MPCClean.g2a_sq_holds
#print axioms MPCClean.g2a_window_holds
