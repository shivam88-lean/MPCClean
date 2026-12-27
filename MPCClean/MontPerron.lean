import Mathlib
import MPCClean.PsiOnePerron
import MPCClean.G2Plancherel

/-!
# Angle 13 step 42 (run 52): the Perron identity for Montgomery's explicit-formula lemma

`ExplicitFormulaLemmaStatement` (`MontgomeryInputs.lean`; Montgomery 1973, Goldston's notes
Prop. 1, eq. 3.11) is stated, not proved. Its proof is a contour shift of the same kind that
runs 43–51 carried out for `ψ₁`, with Montgomery's kernel in place of `1/(s(s + 1))`. This file
proves the first two links, with no hypothesis beyond `x > 0`.

Notation: `a(u) = min(u^{1/2}, u^{-3/2})` (`montA`, so `montWeight x n = a(n/x)`) and
`K(s) = 2/((s + 1/2)(3/2 - s))` (`montK`).

* **E1, the Mellin transform** (`hasMellin_montA`). For `-1/2 < Re s < 3/2`,
  `∫₀^∞ a(u) u^{s-1} du = 1/(s + 1/2) + 1/(3/2 - s) = K(s)`, from Mathlib's `hasMellin_cpow_Ioc`
  on `(0, 1]` and the integral `∫_{u>1} u^{b} du = -1/(b + 1)` (`Re b < -1`, Mathlib's
  `integral_Ioi_cpow_of_lt`) on `(1, ∞)` (`mont_hasMellin_Ioi`).
* **The line `Re s = 5/4`.** `‖(s + 1/2)(3/2 - s)‖ ≥ (2/5)(1 + y²)` at `s = 5/4 + iy`, so
  `‖K(5/4 + iy)‖ ≤ 5/(1 + y²)` (`norm_montK_line_le`) and `K` is integrable on the line.
* **The kernel identity** (`mont_kernel`). For `u > 0`,
  `∫_ℝ u^{-(5/4+iy)} K(5/4 + iy) dy = 2π a(u)`, by Mathlib's `mellinInv_mellin_eq`
  (`a` is continuous on `(0, ∞)`).
* **E2, the Perron identity** (`mont_perron`, `mont_perron_zeta`). For `x > 0` and real `t`,
  `2π ∑_n Λ(n) a(n/x) n^{-it} = ∫_ℝ (-ζ'/ζ)(5/4 + i(y + t)) x^{5/4+iy} K(5/4 + iy) dy`.
  At `u = n/x` the kernel identity gives term `n`; the norms of the terms integrate to
  `‖Λ(n) n^{-5/4}‖ x^{5/4} ∫ ‖K‖`, summable because `L(Λ, s)` converges absolutely at `s = 5/4`,
  so the sum and the integral can be swapped. The integrand is integrable on `ℝ`
  (`integrable_mont_integrand`), so the line integral can later be truncated at `|y| = T`.

Any line `1 < Re s < 3/2` would do: the Dirichlet series needs `Re s > 1` and the Mellin
transform needs `Re s < 3/2`; this file uses `Re s = 5/4`. The contour shift itself (residues at `s = 1 - it`, at `s = ρ - it`, at the
pole `s = -1/2` of `K` and at the trivial zeros, and the edge bounds) is not in this file.

Also stated here, not proved: `DigammaLogStatement`, the two-sided digamma estimate
`‖ψ(s) - log(|Im s| + 2)‖ ≤ 4` on `1 ≤ Re s ≤ 2`, which the residue at `s = -1/2` needs
(through `ζ'/ζ(-1/2 + iτ) = -log(|τ| + 2) + O(1)`). It is classical (Stirling's formula for the
digamma function, DLMF 5.11.2), not in Mathlib v4.36.0. `DigammaLog.lean` (run 57) proves it
(`digammaLog_holds`).

Classical (Montgomery 1973; Goldston's notes §3), only formalized here. Nothing here bears on
`AvgPairHyp η`.
-/

open Finset MeasureTheory Filter
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Montgomery's weight `a(u) = min(u^{1/2}, u^{-3/2})` -/

/-- Montgomery's weight `a(u) = min(u^{1/2}, u^{-3/2})` as a complex-valued function
(`contWeight 1 u`, `G2Plancherel.lean`). -/
noncomputable def montA (u : ℝ) : ℂ := ((contWeight 1 u : ℝ) : ℂ)

/-- Montgomery's `K(s) = 2/((s + 1/2)(3/2 - s))`, the Mellin transform of `a`. -/
noncomputable def montK (s : ℂ) : ℂ := 2 / ((s + 1 / 2) * (3 / 2 - s))

/-- `a_n(x) = a(n/x)`. -/
theorem montWeight_eq_contWeight_one (x : ℝ) (n : ℕ) :
    montWeight x n = contWeight 1 ((n : ℝ) / x) := by
  simp only [montWeight, contWeight, div_one, one_div_div]

theorem contWeight_one_of_le {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    contWeight 1 t = t ^ (1 / 2 : ℝ) := by
  have ha : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.le h1 (by norm_num)
  have hb : 1 ≤ (1 / t) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by rw [le_div_iff₀ ht]; linarith) (by norm_num)
  rw [contWeight, div_one, Real.sqrt_eq_rpow]
  exact min_eq_left (ha.trans hb)

theorem contWeight_one_of_one_lt {t : ℝ} (h1 : 1 < t) :
    contWeight 1 t = t ^ (-(3 / 2) : ℝ) := by
  have ht : 0 < t := by linarith
  have ha : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
  have hb : (1 / t) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (div_nonneg zero_le_one ht.le) ((div_le_one ht).mpr h1.le) (by norm_num)
  have hc : (1 / t) ^ ((3 : ℝ) / 2) = t ^ (-(3 / 2) : ℝ) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  rw [contWeight, div_one, Real.sqrt_eq_rpow, min_eq_right (hb.trans ha), hc]

/-- On `(0, ∞)`, `a = 1_{(0,1]} · u^{1/2} + 1_{(1,∞)} · u^{-3/2}`. -/
theorem montA_eq_indicator {t : ℝ} (ht : 0 < t) :
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) t +
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ ((-(3 / 2) : ℝ) : ℂ)) t =
      montA t := by
  by_cases h1 : t ≤ 1
  · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    have hnot : t ∉ Set.Ioi (1 : ℝ) := fun h => absurd h1 (not_le.mpr h)
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero, montA,
      contWeight_one_of_le ht h1, ← Complex.ofReal_cpow ht.le]
  · have hlt : 1 < t := not_le.mp h1
    have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => h1 h.2
    have hmem : t ∈ Set.Ioi (1 : ℝ) := hlt
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add, montA,
      contWeight_one_of_one_lt hlt, ← Complex.ofReal_cpow ht.le]

/-- `a` is continuous at every `u > 0`. -/
theorem continuousAt_montA {u : ℝ} (hu : 0 < u) : ContinuousAt montA u := by
  have h1 : ContinuousAt (fun v : ℝ => Real.sqrt (v / 1)) u :=
    (Real.continuous_sqrt.comp (continuous_id.div_const 1)).continuousAt
  have h0 : ContinuousAt (fun v : ℝ => 1 / v) u := continuousAt_const.div continuousAt_id hu.ne'
  have h2 : ContinuousAt (fun v : ℝ => (1 / v) ^ ((3 : ℝ) / 2)) u :=
    h0.rpow_const (Or.inr (by norm_num))
  have h3 : ContinuousAt (fun v : ℝ => min (Real.sqrt (v / 1)) ((1 / v) ^ ((3 : ℝ) / 2))) u :=
    h1.min h2
  show ContinuousAt (fun v : ℝ => ((min (Real.sqrt (v / 1)) ((1 / v) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ)) u
  exact Complex.continuous_ofReal.continuousAt.comp h3

/-! ## E1: the Mellin transform of `a` -/

/-- `Re(a + iy) = a`. -/
theorem re_line (a y : ℝ) : ((a : ℂ) + (y : ℂ) * I).re = a := by simp

/-- **The Mellin transform of a power on `(1, ∞)`.** For `Re s + Re a < 0`,
`∫_{t>1} t^{s-1} t^a dt = -1/(s + a)`. -/
theorem mont_hasMellin_Ioi (a : ℂ) {s : ℂ} (hs : s.re + a.re < 0) :
    HasMellin ((Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ a)) s (-1 / (s + a)) := by
  have hb : (s + a - 1).re < -1 := by
    rw [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ a) t
      = (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s + a - 1)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · have h1t : (1 : ℝ) < t := ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        ← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ a) t) =
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s + a - 1)) := funext hpt
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + a - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hb one_pos
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi zero_le_one)
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    rw [hfun]
    exact (hint.integrable_indicator measurableSet_Ioi).integrableOn
  · unfold mellin
    rw [hfun, setIntegral_indicator measurableSet_Ioi, hsub, integral_Ioi_cpow_of_lt hb one_pos,
      Complex.ofReal_one, Complex.one_cpow, show s + a - 1 + 1 = s + a by ring]

/-- **E1.** For `-1/2 < Re s < 3/2`, the Mellin transform of `a(u) = min(u^{1/2}, u^{-3/2})` is
`K(s) = 2/((s + 1/2)(3/2 - s)) = 1/(s + 1/2) + 1/(3/2 - s)`. -/
theorem hasMellin_montA {s : ℂ} (hs1 : -1 / 2 < s.re) (hs2 : s.re < 3 / 2) :
    HasMellin montA s (montK s) := by
  have h1 := hasMellin_cpow_Ioc ((1 / 2 : ℝ) : ℂ) (s := s) (by rw [Complex.ofReal_re]; linarith)
  have h2 := mont_hasMellin_Ioi ((-(3 / 2) : ℝ) : ℂ) (s := s) (by rw [Complex.ofReal_re]; linarith)
  have h3 := hasMellin_add h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have hA : s + ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h'
    linarith
  have hB : s + ((-(3 / 2) : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h'
    linarith
  have e1 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have e2 : ((-(3 / 2) : ℝ) : ℂ) = -(3 / 2) := by norm_num
  have hA' : s + 1 / 2 ≠ 0 := by rw [← e1]; exact hA
  have hB'' : s + -(3 / 2) ≠ 0 := by rw [← e2]; exact hB
  have hB' : (3 / 2 : ℂ) - s ≠ 0 := by
    intro h
    apply hB''
    linear_combination -h
  have hval : 1 / (s + ((1 / 2 : ℝ) : ℂ)) + -1 / (s + ((-(3 / 2) : ℝ) : ℂ)) = montK s := by
    rw [e1, e2, montK, div_add_div _ _ hA' hB'',
      div_eq_div_iff (mul_ne_zero hA' hB'') (mul_ne_zero hA' hB')]
    ring
  rw [hval] at h3
  exact hasMellin_congr_Ioi (fun t ht => montA_eq_indicator ht) h3

/-! ## `K` on the line `Re s = 5/4` -/

theorem montK_line_denom_eq (y : ℝ) :
    ((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I)) =
      (((7 / 4 : ℝ) : ℂ) + y * I) * (((1 / 4 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
  push_cast
  ring

/-- `‖(s + 1/2)(3/2 - s)‖ ≥ (2/5)(1 + y²)` at `s = 5/4 + iy`. -/
theorem montK_line_denom_lower (y : ℝ) :
    2 / 5 * (1 + y ^ 2) ≤
      ‖((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I))‖ := by
  rw [montK_line_denom_eq, norm_mul]
  have hA := norm_sq_ofReal_add_mul_I (7 / 4) y
  have hB := norm_sq_ofReal_add_mul_I (1 / 4) (-y)
  have hsq : (2 / 5 * (1 + y ^ 2)) ^ 2 ≤
      (‖((7 / 4 : ℝ) : ℂ) + y * I‖ * ‖((1 / 4 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I‖) ^ 2 := by
    rw [mul_pow ‖((7 / 4 : ℝ) : ℂ) + y * I‖ ‖((1 / 4 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I‖, hA, hB]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  nlinarith [hsq, mul_nonneg (norm_nonneg (((7 / 4 : ℝ) : ℂ) + y * I))
    (norm_nonneg (((1 / 4 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)), sq_nonneg y]

theorem montK_line_denom_ne_zero (y : ℝ) :
    ((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I)) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (montK_line_denom_lower y))

/-- `‖K(5/4 + iy)‖ ≤ 5 (1 + y²)⁻¹`. -/
theorem norm_montK_line_le (y : ℝ) :
    ‖montK (((5 / 4 : ℝ) : ℂ) + y * I)‖ ≤ 5 * (1 + y ^ 2)⁻¹ := by
  have h := montK_line_denom_lower y
  have hpos : 0 < 2 / 5 * (1 + y ^ 2) := by positivity
  have hD : 0 < ‖((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I))‖ :=
    lt_of_lt_of_le hpos h
  have hy : (1 + y ^ 2) ≠ 0 := by positivity
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [montK, norm_div, h2, div_le_iff₀ hD]
  calc (2 : ℝ) = 5 * (1 + y ^ 2)⁻¹ * (2 / 5 * (1 + y ^ 2)) := by
        rw [show 5 * (1 + y ^ 2)⁻¹ * (2 / 5 * (1 + y ^ 2)) = 2 * ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)) by
          ring, inv_mul_cancel₀ hy, mul_one]
    _ ≤ 5 * (1 + y ^ 2)⁻¹ *
        ‖((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I))‖ :=
        mul_le_mul_of_nonneg_left h (by positivity)

theorem continuous_montK_line : Continuous fun y : ℝ => montK (((5 / 4 : ℝ) : ℂ) + y * I) := by
  have hc : Continuous fun y : ℝ => ((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hd : Continuous fun y : ℝ =>
      ((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I)) :=
    (hc.add continuous_const).mul (continuous_const.sub hc)
  have h := hd.inv₀ montK_line_denom_ne_zero
  have heq : (fun y : ℝ => montK (((5 / 4 : ℝ) : ℂ) + y * I)) = fun y : ℝ =>
      2 * (((((5 / 4 : ℝ) : ℂ) + y * I) + 1 / 2) * (3 / 2 - (((5 / 4 : ℝ) : ℂ) + y * I)))⁻¹ := by
    funext y
    rw [montK, div_eq_mul_inv]
  rw [heq]
  exact continuous_const.mul h

theorem integrable_montK_line : Integrable fun y : ℝ => montK (((5 / 4 : ℝ) : ℂ) + y * I) :=
  (integrable_inv_one_add_sq.const_mul 5).mono' continuous_montK_line.aestronglyMeasurable
    (ae_of_all _ norm_montK_line_le)

theorem mellin_montA_line (y : ℝ) :
    mellin montA (((5 / 4 : ℝ) : ℂ) + y * I) = montK (((5 / 4 : ℝ) : ℂ) + y * I) :=
  (hasMellin_montA (by rw [re_line]; norm_num) (by rw [re_line]; norm_num)).2

/-! ## The kernel identity (Mellin inversion on `Re s = 5/4`) -/

/-- The integrand of Mellin inversion for `a` at `u`, on `Re s = 5/4`:
`u^{-(5/4+iy)} K(5/4 + iy)`. -/
noncomputable def montKint (u y : ℝ) : ℂ :=
  (u : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + y * I)) * montK (((5 / 4 : ℝ) : ℂ) + y * I)

theorem norm_montKint {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ‖montKint u y‖ = u ^ (-(5 / 4) : ℝ) * ‖montK (((5 / 4 : ℝ) : ℂ) + y * I)‖ := by
  have hre : (-(((5 / 4 : ℝ) : ℂ) + y * I)).re = -(5 / 4) := by
    rw [Complex.neg_re, re_line]
  rw [montKint, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, hre]

theorem continuous_montKint {u : ℝ} (hu : 0 < u) : Continuous (montKint u) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hc : Continuous fun y : ℝ => -(((5 / 4 : ℝ) : ℂ) + y * I) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  exact (hc.const_cpow (Or.inl hu0)).mul continuous_montK_line

theorem integrable_montKint {u : ℝ} (hu : 0 < u) : Integrable (montKint u) :=
  (integrable_montK_line.norm.const_mul (u ^ (-(5 / 4) : ℝ))).mono'
    (continuous_montKint hu).aestronglyMeasurable
    (ae_of_all _ fun y => (norm_montKint hu y).le)

/-- **Kernel identity.** For `u > 0`, `∫_ℝ u^{-(5/4+iy)} K(5/4 + iy) dy = 2π a(u)`: Mellin
inversion for `a` on `Re s = 5/4` (Mathlib's `mellinInv_mellin_eq`). -/
theorem mont_kernel {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, montKint u y = 2 * (π : ℂ) * montA u := by
  have hre1 : -1 / 2 < (((5 / 4 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; norm_num
  have hre2 : (((5 / 4 : ℝ) : ℂ)).re < 3 / 2 := by rw [Complex.ofReal_re]; norm_num
  have hconv : MellinConvergent montA ((5 / 4 : ℝ) : ℂ) := (hasMellin_montA hre1 hre2).1
  have hvert : Complex.VerticalIntegrable (mellin montA) (5 / 4) :=
    integrable_montK_line.congr (ae_of_all _ fun y => (mellin_montA_line y).symm)
  have h := mellinInv_mellin_eq (5 / 4) montA hu hconv hvert (continuousAt_montA hu)
  have h2 : ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, montKint u y = montA u := by
    rw [← h, mellinInv, Complex.real_smul]
    simp only [mellin_montA_line, smul_eq_mul, montKint]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  calc ∫ y : ℝ, montKint u y
      = (2 * (π : ℂ) * (1 / (2 * (π : ℂ)))) * ∫ y : ℝ, montKint u y := by
        rw [mul_one_div_cancel h2pi, one_mul]
    _ = 2 * (π : ℂ) * (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, montKint u y) := by
        push_cast
        ring
    _ = 2 * (π : ℂ) * montA u := by rw [h2]

/-! ## E2: the Perron identity on `Re s = 5/4` -/

/-- Term `n` of the Perron integrand at shift `t`:
`Λ(n) n^{-(5/4 + i(y + t))} · x^{5/4+iy} K(5/4 + iy)`. -/
noncomputable def efTerm (x t : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  LSeries.term (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) n *
    ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I))

theorem efTerm_zero (x t y : ℝ) : efTerm x t 0 y = 0 := by
  rw [efTerm, LSeries.term_zero, zero_mul]

theorem efTerm_eq {x : ℝ} (hx : 0 < x) (t : ℝ) {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    efTerm x t n y = (Λ n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * montKint ((n : ℝ) / x) y := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsplit : ((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I =
      (((5 / 4 : ℝ) : ℂ) + y * I) + (t : ℂ) * I := by
    push_cast
    ring
  simp only [efTerm, montKint, LSeries.term_def, hn, ↓reduceIte]
  rw [ofReal_div_cpow_neg hn0 hx, Complex.ofReal_natCast, hsplit,
    Complex.cpow_add (((5 / 4 : ℝ) : ℂ) + y * I) ((t : ℂ) * I) hnc,
    Complex.cpow_neg (n : ℂ) ((t : ℂ) * I)]
  ring

/-- `‖term Λ (a + iy) n‖ = ‖term Λ a n‖`: the norm of an `L`-series term depends only on `Re s`. -/
theorem norm_term_vonMangoldt_line (n : ℕ) (a y : ℝ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) ((a : ℂ) + y * I) n‖ =
      ‖LSeries.term (fun n => (Λ n : ℂ)) (a : ℂ) n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · simp only [LSeries.term_def, hn.ne', ↓reduceIte, norm_div,
      Complex.norm_natCast_cpow_of_pos hn, re_line, Complex.ofReal_re]

theorem norm_efTerm {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) (y : ℝ) :
    ‖efTerm x t n y‖ = ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ *
      x ^ (5 / 4 : ℝ) * ‖montK (((5 / 4 : ℝ) : ℂ) + y * I)‖ := by
  rw [efTerm, norm_mul, norm_mul, norm_term_vonMangoldt_line n (5 / 4) (y + t),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, re_line]
  ring

theorem integrable_efTerm {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) : Integrable (efTerm x t n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : efTerm x t 0 = fun _ => (0 : ℂ) := funext (efTerm_zero x t)
    rw [h0]
    exact integrable_zero _ _ _
  · have h0 : efTerm x t n =
        fun y => (Λ n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * montKint ((n : ℝ) / x) y :=
      funext (efTerm_eq hx t hn.ne')
    rw [h0]
    exact (integrable_montKint (div_pos (Nat.cast_pos.mpr hn) hx)).const_mul _

/-- Term `n` integrates to `2π Λ(n) a(n/x) n^{-it}`. -/
theorem integral_efTerm {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    ∫ y : ℝ, efTerm x t n y =
      2 * (π : ℂ) * ((((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [efTerm_zero]
  · have hu : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn) hx
    calc ∫ y : ℝ, efTerm x t n y
        = ∫ y : ℝ, (Λ n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * montKint ((n : ℝ) / x) y :=
          integral_congr_ae (ae_of_all _ (efTerm_eq hx t hn.ne'))
      _ = (Λ n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * ∫ y : ℝ, montKint ((n : ℝ) / x) y :=
          integral_const_mul _ _
      _ = 2 * (π : ℂ) * ((((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I))) := by
          rw [mont_kernel hu, montA, ← montWeight_eq_contWeight_one]
          push_cast
          ring

theorem summable_term_vonMangoldt_five_fourths :
    Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ :=
  summable_norm_iff.mpr
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; norm_num))

/-- The norms of the terms are summable after integration. -/
theorem summable_integral_norm_efTerm {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Summable fun n : ℕ => ∫ y : ℝ, ‖efTerm x t n y‖ := by
  have heq : (fun n : ℕ => ∫ y : ℝ, ‖efTerm x t n y‖) =
      fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ * x ^ (5 / 4 : ℝ) *
        ∫ y : ℝ, ‖montK (((5 / 4 : ℝ) : ℂ) + y * I)‖ := by
    funext n
    simp_rw [norm_efTerm hx t n]
    exact integral_const_mul _ _
  rw [heq]
  exact (summable_term_vonMangoldt_five_fourths.mul_right _).mul_right _

/-- For each `y`, the terms `‖efTerm x t n y‖` are summable in `n`. -/
theorem summable_norm_efTerm {x : ℝ} (hx : 0 < x) (t y : ℝ) :
    Summable fun n : ℕ => ‖efTerm x t n y‖ := by
  simp_rw [norm_efTerm hx t]
  exact (summable_term_vonMangoldt_five_fourths.mul_right _).mul_right _

/-- The Perron integrand is the sum of the `efTerm x t n`. -/
theorem mont_integrand_eq_tsum (x t y : ℝ) :
    LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
      ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) =
      ∑' n : ℕ, efTerm x t n y := by
  rw [LSeries, ← tsum_mul_right]
  rfl

/-- **The Perron integrand is integrable** on `ℝ`, with norm at most `5C (1 + y²)⁻¹`,
`C = x^{5/4} ∑ ‖Λ(n) n^{-5/4}‖`. -/
theorem integrable_mont_integrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable fun y : ℝ =>
      LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) := by
  have hfun : (fun y : ℝ =>
      LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I))) =
      fun y => ∑' n : ℕ, efTerm x t n y :=
    funext (mont_integrand_eq_tsum x t)
  rw [hfun]
  have hpart : ∀ N : ℕ, Integrable (fun y : ℝ => ∑ n ∈ Finset.range N, efTerm x t n y) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact integrable_zero _ _ _
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (integrable_efTerm hx t N)
  have hmeas : AEStronglyMeasurable (fun y : ℝ => ∑' n : ℕ, efTerm x t n y) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N : ℕ => fun y : ℝ => ∑ n ∈ Finset.range N, efTerm x t n y)
      (fun N => (hpart N).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (Summable.of_norm (summable_norm_efTerm hx t y)).hasSum.tendsto_sum_nat
  have hC0 : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ *
      x ^ (5 / 4 : ℝ) :=
    tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _)
  refine (integrable_inv_one_add_sq.const_mul
    ((∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ * x ^ (5 / 4 : ℝ)) *
      5)).mono' hmeas (ae_of_all _ fun y => ?_)
  calc ‖∑' n : ℕ, efTerm x t n y‖ ≤ ∑' n : ℕ, ‖efTerm x t n y‖ :=
        norm_tsum_le_tsum_norm (summable_norm_efTerm hx t y)
    _ = (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ * x ^ (5 / 4 : ℝ)) *
          ‖montK (((5 / 4 : ℝ) : ℂ) + y * I)‖ := by
        simp_rw [norm_efTerm hx t]
        rw [tsum_mul_right]
    _ ≤ (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ * x ^ (5 / 4 : ℝ)) *
          (5 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (norm_montK_line_le y) hC0
    _ = (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 4 : ℝ) : ℂ) n‖ * x ^ (5 / 4 : ℝ)) * 5 *
          (1 + y ^ 2)⁻¹ := by ring

/-- **E2, the Perron identity for Montgomery's prime sum.** For `x > 0` and real `t`,
`2π ∑_n Λ(n) a(n/x) n^{-it} = ∫_ℝ L(Λ, 5/4 + i(y + t)) x^{5/4+iy} K(5/4 + iy) dy`. -/
theorem mont_perron {x : ℝ} (hx : 0 < x) (t : ℝ) :
    2 * (π : ℂ) * ∑' n : ℕ, (((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) =
      ∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) := by
  have hI : (∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
      ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I))) =
      ∫ y : ℝ, ∑' n : ℕ, efTerm x t n y :=
    integral_congr_ae (ae_of_all _ (mont_integrand_eq_tsum x t))
  have hswap : ∫ y : ℝ, ∑' n : ℕ, efTerm x t n y = ∑' n : ℕ, ∫ y : ℝ, efTerm x t n y :=
    (integral_tsum_of_summable_integral_norm (integrable_efTerm hx t)
      (summable_integral_norm_efTerm hx t)).symm
  rw [hI, hswap]
  simp_rw [integral_efTerm hx t]
  rw [tsum_mul_left]

/-- **E2 with `-ζ'/ζ`.** For `x > 0` and real `t`,
`2π ∑_n Λ(n) a(n/x) n^{-it} = ∫_ℝ (-ζ'/ζ)(5/4 + i(y + t)) x^{5/4+iy} K(5/4 + iy) dy`. -/
theorem mont_perron_zeta {x : ℝ} (hx : 0 < x) (t : ℝ) :
    2 * (π : ℂ) * ∑' n : ℕ, (((Λ n : ℝ) * montWeight x n : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) =
      ∫ y : ℝ, (-deriv riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) /
          riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I)) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) := by
  have hfun : ∀ y : ℝ,
      LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) =
      (-deriv riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) /
          riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I)) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) := by
    intro y
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by rw [re_line]; norm_num)]
  have hI : (∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) *
      ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I))) =
      ∫ y : ℝ, (-deriv riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I) /
          riemannZeta (((5 / 4 : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I)) *
        ((x : ℂ) ^ (((5 / 4 : ℝ) : ℂ) + y * I) * montK (((5 / 4 : ℝ) : ℂ) + y * I)) :=
    integral_congr_ae (ae_of_all _ hfun)
  rw [mont_perron hx t, hI]

/-! ## A stated input for the residue at `s = -1/2` -/

/-- STATEMENT, classical, not proved here (Stirling's formula for the digamma function,
DLMF 5.11.2: `ψ(s) = log s - 1/(2s) + O(|s|⁻²)` uniformly on `Re s ≥ 1`): on the strip
`1 ≤ Re s ≤ 2`, `‖ψ(s) - log(|Im s| + 2)‖ ≤ 4`. On that strip `|log s - log(|Im s| + 2)| ≤ log 3 + π/2`
and `|ψ(s) - log s| ≤ 1/(2|s|) + 1/(6|s|²)`, so the bound holds with room to spare; numerically the
supremum is about `π/2`. Run 48 proved only the upper bound `‖ψ(s)‖ ≤ 7 + 6 log(|Im s| + 2)`
(`digammaStripBound_holds`). The residue of the Perron integrand at the pole `s = -1/2` of `K` is
`x^{-1/2} (-ζ'/ζ)(-1/2 + it)`, and this statement, with the functional equation and the recurrence
`ψ(s + 1) = ψ(s) + 1/s`, gives `‖ζ'/ζ(-1/2 + iτ) + log(|τ| + 2)‖ ≤ C`, which matches the
`x^{-1/2} log(|t| + 2)` term of `ExplicitFormulaLemmaStatement`. Proved in `DigammaLog.lean`
(run 57, `digammaLog_holds`). -/
def DigammaLogStatement : Prop :=
  ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖Complex.digamma s - (Real.log (|s.im| + 2) : ℂ)‖ ≤ 4

end MPCClean

#print axioms MPCClean.montWeight_eq_contWeight_one
#print axioms MPCClean.contWeight_one_of_le
#print axioms MPCClean.contWeight_one_of_one_lt
#print axioms MPCClean.montA_eq_indicator
#print axioms MPCClean.continuousAt_montA
#print axioms MPCClean.re_line
#print axioms MPCClean.mont_hasMellin_Ioi
#print axioms MPCClean.hasMellin_montA
#print axioms MPCClean.montK_line_denom_eq
#print axioms MPCClean.montK_line_denom_lower
#print axioms MPCClean.montK_line_denom_ne_zero
#print axioms MPCClean.norm_montK_line_le
#print axioms MPCClean.continuous_montK_line
#print axioms MPCClean.integrable_montK_line
#print axioms MPCClean.mellin_montA_line
#print axioms MPCClean.norm_montKint
#print axioms MPCClean.continuous_montKint
#print axioms MPCClean.integrable_montKint
#print axioms MPCClean.mont_kernel
#print axioms MPCClean.efTerm_zero
#print axioms MPCClean.efTerm_eq
#print axioms MPCClean.norm_term_vonMangoldt_line
#print axioms MPCClean.norm_efTerm
#print axioms MPCClean.integrable_efTerm
#print axioms MPCClean.integral_efTerm
#print axioms MPCClean.summable_term_vonMangoldt_five_fourths
#print axioms MPCClean.summable_integral_norm_efTerm
#print axioms MPCClean.summable_norm_efTerm
#print axioms MPCClean.mont_integrand_eq_tsum
#print axioms MPCClean.integrable_mont_integrand
#print axioms MPCClean.mont_perron
#print axioms MPCClean.mont_perron_zeta
