import Mathlib
import MPCClean.FejerTauber
import MPCClean.SVAvgReduce

/-!
# Angle 13 step 15 (run 25): the representation step L3

Proves `ConvReprStatement` (`FejerTauber.lean`), run 24's step L3 (`convRepr_holds`): for
`N > 0`, `a > 0` and `u ≠ 0`,
`φ_{N,a}(u) = sin(2Na)/(πN²) · (sin Nu/u)² + ∫₀ᴺ w_{N,a}(λ) (sin λu/u)² dλ`,
where `φ_{N,a}(u) = (πN)⁻¹ ∫_{u-a}^{u+a} (sin Nv/v)² dv` (`convCut`) and
`w_{N,a}(λ) = (4/(πN)) ∫_{-a}^{a} (s sin(2λs) - (N - λ) s² cos(2λs)) ds` (`convDensity`).

The chain, each step exact:

1. `fejerKer_eq_two_integral`: `(sin Nv/v)² = 2∫₀ᴺ (N - λ) cos(2λv) dλ` for `v ≠ 0`
   (`fejer_ibp` at `s = 0`); the point `v = 0` is a null set.
2. Swap `v` and `λ` on `[u - a, u + a] × [0, N]` (`intervalIntegral_swap_of_bound`).
3. `repr_integral_cos_shift`: `∫_{u-a}^{u+a} cos(2λv) dv = cos(2λu) ∫_{-a}^{a} cos(2λs) ds`
   (substitution `v = u + s`, and `∫_{-a}^{a} sin(2λs) ds = 0`, `repr_integral_sin_odd`).
4. Swap `λ` and `s` on `[0, N] × [-a, a]`.
5. `fejer_ibp` (run 24) for each `s`.
6. `repr_integral_cos_sym`: `∫_{-a}^{a} cos(2Ns) ds = sin(2Na)/N`; this gives the atom `β`.
7. Swap `λ` and `s` once more in the density term.

The swaps need only joint measurability and a bound on the rectangle; the parametric integral
in step 5 is interval integrable by `intervalIntegrable_param_of_bound` (Fubini).

This is Goldston–Montgomery's Lemma 3 (Chan, arXiv math/0206292, Lemma 3.3) on the Fourier side,
extended to a transform whose derivative jumps at `2N` (the jump is the atom). Known
mathematics; nothing here bears on `AvgPairHyp η` (the core barrier).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace MPCClean

/-! ## One-variable identities -/

/-- Cosine form of the Fejér kernel: `(sin Nv/v)² = 2∫₀ᴺ (N - λ) cos(2λv) dλ` for `v ≠ 0`
(`fejer_ibp` at `s = 0`). -/
theorem fejerKer_eq_two_integral {v : ℝ} (hv : v ≠ 0) (N : ℝ) :
    fejerKer N v = 2 * ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * v)) := by
  have h := fejer_ibp hv N 0
  simp only [mul_zero, Real.cos_zero, mul_one, zero_mul, sq, sub_zero,
    intervalIntegral.integral_zero, add_zero] at h
  linarith

/-- `∫_{-a}^{a} sin(2λs) ds = 0`. -/
theorem repr_integral_sin_odd (l a : ℝ) : ∫ s in (-a)..a, Real.sin (2 * (l * s)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a)
    (f := fun s : ℝ => Real.sin (2 * (l * s)))
  simp only [mul_neg, Real.sin_neg, neg_neg, intervalIntegral.integral_neg] at h
  linarith

/-- `∫_{u-a}^{u+a} cos(2λv) dv = cos(2λu) ∫_{-a}^{a} cos(2λs) ds`. -/
theorem repr_integral_cos_shift (l u a : ℝ) :
    ∫ v in (u - a)..(u + a), Real.cos (2 * (l * v))
      = Real.cos (2 * (l * u)) * ∫ s in (-a)..a, Real.cos (2 * (l * s)) := by
  have h := intervalIntegral.integral_comp_add_right (a := -a) (b := a)
    (fun v : ℝ => Real.cos (2 * (l * v))) u
  rw [show u - a = -a + u by ring, show u + a = a + u by ring, ← h]
  have e : ∀ x : ℝ, Real.cos (2 * (l * (x + u)))
      = Real.cos (2 * (l * u)) * Real.cos (2 * (l * x))
        - Real.sin (2 * (l * u)) * Real.sin (2 * (l * x)) := by
    intro x
    rw [show 2 * (l * (x + u)) = 2 * (l * x) + 2 * (l * u) by ring, Real.cos_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, repr_integral_sin_odd]
  · ring
  · exact (by fun_prop : Continuous fun x : ℝ =>
      Real.cos (2 * (l * u)) * Real.cos (2 * (l * x))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ =>
      Real.sin (2 * (l * u)) * Real.sin (2 * (l * x))).intervalIntegrable _ _

/-- `∫_{-a}^{a} cos(2Ns) ds = sin(2Na)/N` for `N ≠ 0`. -/
theorem repr_integral_cos_sym {N : ℝ} (hN : N ≠ 0) (a : ℝ) :
    ∫ s in (-a)..a, Real.cos (2 * (N * s)) = Real.sin (2 * (N * a)) / N := by
  have hd : ∀ x ∈ uIcc (-a) a,
      HasDerivAt (fun s : ℝ => Real.sin (2 * (N * s)) / (2 * N)) (Real.cos (2 * (N * x))) x := by
    intro x _
    have h0 : HasDerivAt (fun s : ℝ => 2 * (N * s)) (2 * (N * 1)) x :=
      ((hasDerivAt_id' x).const_mul N).const_mul 2
    refine (h0.sin.div_const (2 * N)).congr_deriv ?_
    first | (field_simp; done) | (field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => Real.cos (2 * (N * s))).intervalIntegrable _ _)]
  simp only [mul_neg, Real.sin_neg]
  ring

/-- The point `0` is a null set. -/
theorem ae_ne_zero_real : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  exact measure_singleton 0

/-! ## Bounds and measurability on the rectangles -/

theorem abs_sub_mul_cos_le {N l : ℝ} (hl : l ∈ Icc 0 N) (x : ℝ) : |(N - l) * Real.cos x| ≤ N := by
  have hN : 0 ≤ N := le_trans hl.1 hl.2
  have h1 : |N - l| ≤ N := abs_le.mpr ⟨by linarith [hl.1, hl.2], by linarith [hl.1, hl.2]⟩
  rw [abs_mul]
  have h2 := mul_le_mul h1 (Real.abs_cos_le_one x) (abs_nonneg _) hN
  linarith

theorem abs_sub_mul_cos_mul_cos_le {N l : ℝ} (hl : l ∈ Icc 0 N) (x y : ℝ) :
    |(N - l) * Real.cos x * Real.cos y| ≤ N := by
  have hN : 0 ≤ N := le_trans hl.1 hl.2
  rw [abs_mul]
  have h2 := mul_le_mul (abs_sub_mul_cos_le hl x) (Real.abs_cos_le_one y) (abs_nonneg _) hN
  linarith

/-- On `[0, N] × [-a, a]` the density integrand times the kernel is at most
`(a + a²N) N²` in absolute value. -/
theorem abs_reprD_mul_le {N a l s u : ℝ} (hl : l ∈ Icc 0 N) (hs : s ∈ Icc (-a) a) :
    |(s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u|
      ≤ (a + a ^ 2 * N) * N ^ 2 := by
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
  have hD : |s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))|
      ≤ a + a ^ 2 * N := by
    have f1 := abs_le.mp e1
    have f2 := abs_le.mp e2
    exact abs_le.mpr ⟨by linarith [f1.1, f2.2], by linarith [f1.2, f2.1]⟩
  have hK0 := fejerKer_nonneg l u
  have hK : fejerKer l u ≤ N ^ 2 := (fejerKer_le_sq l u).trans (pow_le_pow_left₀ hl.1 hl.2 2)
  rw [abs_mul, abs_of_nonneg hK0]
  exact mul_le_mul hD hK hK0 (by linarith [mul_nonneg (sq_nonneg a) hN])

theorem measurable_reprC1 (N : ℝ) :
    Measurable (Function.uncurry fun v l : ℝ => (N - l) * Real.cos (2 * (l * v))) := by
  have h : Continuous fun p : ℝ × ℝ => (N - p.2) * Real.cos (2 * (p.2 * p.1)) := by fun_prop
  exact h.measurable

theorem measurable_reprC2 (N u : ℝ) :
    Measurable (Function.uncurry fun l s : ℝ =>
      (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))) := by
  have h : Continuous fun p : ℝ × ℝ =>
      (N - p.1) * Real.cos (2 * (p.1 * p.2)) * Real.cos (2 * (p.1 * u)) := by fun_prop
  exact h.measurable

theorem measurable_reprD_ls (N u : ℝ) :
    Measurable (Function.uncurry fun l s : ℝ =>
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u) := by
  have h : Continuous fun p : ℝ × ℝ =>
      (p.2 * Real.sin (2 * (p.1 * p.2)) - p.2 ^ 2 * (N - p.1) * Real.cos (2 * (p.1 * p.2)))
        * (Real.sin (p.1 * u) / u) ^ 2 := by fun_prop
  exact h.measurable

theorem measurable_reprD_sl (N u : ℝ) :
    Measurable (Function.uncurry fun s l : ℝ =>
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u) := by
  have h : Continuous fun p : ℝ × ℝ =>
      (p.1 * Real.sin (2 * (p.2 * p.1)) - p.1 ^ 2 * (N - p.2) * Real.cos (2 * (p.2 * p.1)))
        * (Real.sin (p.2 * u) / u) ^ 2 := by fun_prop
  exact h.measurable

/-- A parametric interval integral of a jointly measurable function bounded on the rectangle is
interval integrable in the parameter (Fubini). -/
theorem intervalIntegrable_param_of_bound {F : ℝ → ℝ → ℝ} {a b c d M : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hF : Measurable (Function.uncurry F))
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |F x y| ≤ M) :
    IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  have hfin : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    refine Measure.integrableOn_of_bounded (M := M) hfin hF.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_of_all _ (fun p hp => ?_))
    rw [Real.norm_eq_abs]
    exact hM p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp only [intervalIntegral.integral_of_le hcd]
  exact hint.integral_prod_left

/-! ## The representation -/

/-- **L3, the representation step** (`ConvReprStatement`). -/
theorem convRepr_holds : ConvReprStatement := by
  intro N a u hN ha hu
  have hNa : (0 : ℝ) ≤ N := hN.le
  have hau : u - a ≤ u + a := by linarith
  have haa : -a ≤ a := by linarith
  -- Step 1: the cosine form inside `φ_{N,a}`.
  have h1 : convCut N a u = 2 / (π * N) *
      ∫ v in (u - a)..(u + a), ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * v)) := by
    unfold convCut
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_zero_real] with v hv _
    show fejerKer N v / (π * N)
      = 2 / (π * N) * ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * v))
    rw [fejerKer_eq_two_integral hv N]
    ring
  -- Step 2: swap `v` and `λ`.
  have h2 : ∫ v in (u - a)..(u + a), ∫ l in (0 : ℝ)..N, (N - l) * Real.cos (2 * (l * v))
      = ∫ l in (0 : ℝ)..N, ∫ v in (u - a)..(u + a), (N - l) * Real.cos (2 * (l * v)) :=
    intervalIntegral_swap_of_bound (F := fun v l => (N - l) * Real.cos (2 * (l * v))) (M := N)
      hau hNa (measurable_reprC1 N) (fun v _ l hl => abs_sub_mul_cos_le hl _)
  -- Step 3: the shift `v = u + s`.
  have h3 : ∫ l in (0 : ℝ)..N, ∫ v in (u - a)..(u + a), (N - l) * Real.cos (2 * (l * v))
      = ∫ l in (0 : ℝ)..N, ∫ s in (-a)..a,
          (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u)) := by
    refine intervalIntegral.integral_congr (fun l _ => ?_)
    show ∫ v in (u - a)..(u + a), (N - l) * Real.cos (2 * (l * v))
      = ∫ s in (-a)..a, (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))
    rw [intervalIntegral.integral_const_mul, repr_integral_cos_shift,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  -- Step 4: swap `λ` and `s`.
  have h4 : ∫ l in (0 : ℝ)..N, ∫ s in (-a)..a,
        (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))
      = ∫ s in (-a)..a, ∫ l in (0 : ℝ)..N,
          (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u)) :=
    intervalIntegral_swap_of_bound
      (F := fun l s => (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))) (M := N)
      hNa haa (measurable_reprC2 N u) (fun l hl s _ => abs_sub_mul_cos_mul_cos_le hl _ _)
  -- Step 5: `fejer_ibp` for each `s`.
  have h5 : ∫ s in (-a)..a, ∫ l in (0 : ℝ)..N,
        (N - l) * Real.cos (2 * (l * s)) * Real.cos (2 * (l * u))
      = ∫ s in (-a)..a, (Real.cos (2 * (N * s)) / 2 * fejerKer N u
          + 2 * ∫ l in (0 : ℝ)..N,
            (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
              * fejerKer l u) :=
    intervalIntegral.integral_congr (fun s _ => fejer_ibp hu N s)
  -- Step 6: split, and the atom.
  have hQint : IntervalIntegrable (fun s => ∫ l in (0 : ℝ)..N,
      (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u)
      volume (-a) a :=
    intervalIntegrable_param_of_bound
      (F := fun s l =>
        (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u)
      (M := (a + a ^ 2 * N) * N ^ 2) haa hNa (measurable_reprD_sl N u)
      (fun s hs l hl => abs_reprD_mul_le hl hs)
  have hAint : IntervalIntegrable (fun s : ℝ => Real.cos (2 * (N * s)) / 2 * fejerKer N u)
      volume (-a) a :=
    (by fun_prop : Continuous fun s : ℝ =>
      Real.cos (2 * (N * s)) / 2 * fejerKer N u).intervalIntegrable _ _
  have h6 : ∫ s in (-a)..a, (Real.cos (2 * (N * s)) / 2 * fejerKer N u
          + 2 * ∫ l in (0 : ℝ)..N,
            (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
              * fejerKer l u)
      = Real.sin (2 * (N * a)) / N / 2 * fejerKer N u
        + 2 * ∫ s in (-a)..a, ∫ l in (0 : ℝ)..N,
            (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
              * fejerKer l u := by
    rw [intervalIntegral.integral_add hAint (hQint.const_mul 2),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      repr_integral_cos_sym hN.ne', intervalIntegral.integral_const_mul]
  -- Step 7: the density term, with one more swap.
  have h7a : ∫ l in (0 : ℝ)..N, convDensity N a l * fejerKer l u
      = 4 / (π * N) * ∫ l in (0 : ℝ)..N, ∫ s in (-a)..a,
          (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
            * fejerKer l u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun l _ => ?_)
    show convDensity N a l * fejerKer l u
      = 4 / (π * N) * ∫ s in (-a)..a,
          (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u
    unfold convDensity
    rw [mul_assoc, intervalIntegral.integral_mul_const]
  have h7b : ∫ l in (0 : ℝ)..N, ∫ s in (-a)..a,
        (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u
      = ∫ s in (-a)..a, ∫ l in (0 : ℝ)..N,
          (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s)))
            * fejerKer l u :=
    intervalIntegral_swap_of_bound
      (F := fun l s =>
        (s * Real.sin (2 * (l * s)) - s ^ 2 * (N - l) * Real.cos (2 * (l * s))) * fejerKer l u)
      (M := (a + a ^ 2 * N) * N ^ 2) hNa haa (measurable_reprD_ls N u)
      (fun l hl s hs => abs_reprD_mul_le hl hs)
  rw [h1, h2, h3, h4, h5, h6, h7a, h7b]
  first | ring1 | (field_simp; ring1) | (field_simp; done)

end MPCClean

#print axioms MPCClean.fejerKer_eq_two_integral
#print axioms MPCClean.repr_integral_sin_odd
#print axioms MPCClean.repr_integral_cos_shift
#print axioms MPCClean.repr_integral_cos_sym
#print axioms MPCClean.ae_ne_zero_real
#print axioms MPCClean.abs_sub_mul_cos_le
#print axioms MPCClean.abs_sub_mul_cos_mul_cos_le
#print axioms MPCClean.abs_reprD_mul_le
#print axioms MPCClean.measurable_reprC1
#print axioms MPCClean.measurable_reprC2
#print axioms MPCClean.measurable_reprD_ls
#print axioms MPCClean.measurable_reprD_sl
#print axioms MPCClean.intervalIntegrable_param_of_bound
#print axioms MPCClean.convRepr_holds
