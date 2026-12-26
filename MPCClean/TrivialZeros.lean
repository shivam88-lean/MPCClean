import Mathlib
import MPCClean.MontResidues
import MPCClean.DigammaBound

/-!
# Angle 13 step 45 (run 55): E5a, the trivial zeros of `ζ` are simple

`MontResidues.lean` (run 54) proves the residue formula for Montgomery's integrand on
`[σ_k, 5/4] × [-T - t, T - t]`, with the trivial zeros `-2, …, -2k` entering through their
multiplicities `m_{-2(j+1)} = analyticOrderNatAt ζ (-2(j + 1))`, left unevaluated. This file proves
that they are `1` and bounds the trivial-zero terms.

* **The functional equation near a trivial zero.** For `Re w < 0`, Mathlib's `riemannZeta_one_sub`
  at `1 - w` gives `ζ(w) = A(w) C(w)` with `A(w) = 2 (2π)^{-(1-w)} Γ(1 - w) ζ(1 - w)` (`trivFactor`)
  and `C(w) = cos(π(1 - w)/2)` (`trivCos`) (`riemannZeta_eq_trivFactor_mul`). On `Re w < 0`, `A` is
  differentiable and nonzero (`Re(1 - w) > 1`, so `Γ(1 - w) ≠ 0` and `ζ(1 - w) ≠ 0`)
  (`differentiableAt_trivFactor`, `trivFactor_ne_zero`).
* **Simple zeros.** At `ρ = -2(n + 1)`, `C(ρ) = cos((2n + 3)π/2) = 0` (`trivCos_trivZero`) and
  `C'(ρ) = (π/2) sin(π(1 - ρ)/2)` with `sin ≠ 0` because `sin² + cos² = 1`. So
  `ζ'(ρ) = A(ρ) (π/2) sin(π(1 - ρ)/2) ≠ 0` (`deriv_riemannZeta_trivZero`,
  `deriv_riemannZeta_trivZero_ne_zero`), and with `ζ(ρ) = 0` (Mathlib's
  `riemannZeta_neg_two_mul_nat_add_one`) Mathlib's
  `AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero` gives order `1`
  (`analyticOrderAt_riemannZeta_trivZero`, `analyticOrderNatAt_riemannZeta_trivZero`). Hence
  `-ζ'/ζ + 1/(s - ρ)` is bounded near `ρ` (`negLogDeriv_riemannZeta_trivZero_isBigO`).
* **The residue sum.** `montResSum Γ x t k = montResMain Γ x t - ∑_{j<k} φ(-2(j + 1))`
  (`montResSum_eq`), where `montResMain` holds the main term, the term at `-1/2 + it` and the zero
  sum, which do not depend on `k`.
* **The trivial-zero terms.** For `x > 0`,
  `‖φ(-2(j + 1))‖ ≤ 2 x^{-2(j+1)}/((2j + 3/2)(2j + 7/2))` (`norm_montPhi_trivZero_le`), and for
  `x ≥ 1` this is at most `(1/2)(1 + j)⁻²` (`norm_montPhi_trivZero_le_inv_sq`). So for `x ≥ 1` the
  trivial-zero series converges absolutely (`summable_montPhi_trivZero`) and
  `montResSum Γ x t k → montResMain Γ x t - ∑' j, φ(-2(j + 1))` as `k → ∞`
  (`tendsto_montResSum`). For `0 < x < 1` the terms grow like `x^{-2j}/j²` and the series
  diverges, so the limit `k → ∞` needs `x ≥ 1`, as run 53's left-edge bound does.

Everything here is classical (the simplicity of the trivial zeros follows from the functional
equation: Titchmarsh, *The Theory of the Riemann Zeta-Function*, ch. II; Davenport, *Multiplicative
Number Theory*, ch. 12; the residue sum is Montgomery 1973 and Davenport ch. 17), only formalized.
Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology Asymptotics
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## The functional equation near the trivial zeros -/

/-- `A(w) = 2 (2π)^{-(1-w)} Γ(1 - w) ζ(1 - w)`. -/
noncomputable def trivFactor (w : ℂ) : ℂ :=
  2 * (2 * (π : ℂ)) ^ (-(1 - w)) * Complex.Gamma (1 - w) * riemannZeta (1 - w)

/-- `C(w) = cos(π(1 - w)/2)`. -/
noncomputable def trivCos (w : ℂ) : ℂ := Complex.cos ((π : ℂ) * (1 - w) / 2)

theorem re_one_sub (w : ℂ) : (1 - w).re = 1 - w.re := by
  rw [Complex.sub_re, Complex.one_re]

/-- For `Re w < 0`, `ζ(w) = A(w) C(w)` (Mathlib's `riemannZeta_one_sub` at `1 - w`). -/
theorem riemannZeta_eq_trivFactor_mul {w : ℂ} (hw : w.re < 0) :
    riemannZeta w = trivFactor w * trivCos w := by
  have h1 : ∀ m : ℕ, (1 - w) ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    rw [re_one_sub, Complex.neg_re, Complex.natCast_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : (1 - w) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [re_one_sub, Complex.one_re] at hre
    linarith
  have h := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at h
  rw [h, trivFactor, trivCos]
  ring

theorem riemannZeta_eventuallyEq_trivFactor_mul {ρ : ℂ} (hρ : ρ.re < 0) :
    riemannZeta =ᶠ[𝓝 ρ] fun w => trivFactor w * trivCos w := by
  have hU : {w : ℂ | w.re < 0} ∈ 𝓝 ρ :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hρ
  filter_upwards [hU] with w hw
  exact riemannZeta_eq_trivFactor_mul hw

/-- `A` is differentiable on `Re w < 0`. -/
theorem differentiableAt_trivFactor {w : ℂ} (hw : w.re < 0) :
    DifferentiableAt ℂ trivFactor w := by
  have hre : 1 < (1 - w).re := by
    rw [re_one_sub]
    linarith
  have hL : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w :=
    (hasDerivAt_id' w).const_sub (1 : ℂ) |>.differentiableAt
  have h2π : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hP : DifferentiableAt ℂ (fun z : ℂ => (2 * (π : ℂ)) ^ (-(1 - z))) w :=
    hL.neg.const_cpow (Or.inl h2π)
  have hG0 : DifferentiableAt ℂ Complex.Gamma (1 - w) := by
    refine Complex.differentiableAt_Gamma _ fun m hm => ?_
    have h := congrArg Complex.re hm
    rw [Complex.neg_re, Complex.natCast_re] at h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hZ0 : DifferentiableAt ℂ riemannZeta (1 - w) := by
    refine differentiableAt_riemannZeta fun h => ?_
    rw [h, Complex.one_re] at hre
    exact lt_irrefl _ hre
  have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) w :=
    DifferentiableAt.comp (g := Complex.Gamma) (f := fun z : ℂ => 1 - z) w hG0 hL
  have hZ : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 - z)) w :=
    DifferentiableAt.comp (g := riemannZeta) (f := fun z : ℂ => 1 - z) w hZ0 hL
  have hfun : trivFactor = fun z : ℂ =>
      2 * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) * riemannZeta (1 - z) := by
    funext z
    rfl
  rw [hfun]
  exact (((differentiableAt_const (2 : ℂ)).mul hP).mul hG).mul hZ

/-- `A(w) ≠ 0` on `Re w < 0`. -/
theorem trivFactor_ne_zero {w : ℂ} (hw : w.re < 0) : trivFactor w ≠ 0 := by
  have hre : 1 < (1 - w).re := by
    rw [re_one_sub]
    linarith
  have h2π : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hP : (2 * (π : ℂ)) ^ (-(1 - w)) ≠ 0 := fun h =>
    h2π ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hG : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hZ : riemannZeta (1 - w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  rw [trivFactor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hG) hZ

/-- `C'(w) = (π/2) sin(π(1 - w)/2)`. -/
theorem hasDerivAt_trivCos (w : ℂ) :
    HasDerivAt trivCos (Complex.sin ((π : ℂ) * (1 - w) / 2) * ((π : ℂ) / 2)) w := by
  have hL : HasDerivAt (fun z : ℂ => (π : ℂ) * (1 - z) / 2) ((π : ℂ) * (-1) / 2) w :=
    (((hasDerivAt_id' w).const_sub (1 : ℂ)).const_mul (π : ℂ)).div_const 2
  have h := hL.ccos
  have e : Complex.sin ((π : ℂ) * (1 - w) / 2) * ((π : ℂ) / 2) =
      -Complex.sin ((π : ℂ) * (1 - w) / 2) * ((π : ℂ) * (-1) / 2) := by ring
  rw [e]
  exact h

/-! ## The trivial zeros are simple -/

theorem trivZero_re_neg (n : ℕ) : (-2 * ((n : ℂ) + 1)).re < 0 := by
  rw [trivZero_re]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem trivZero_ne_one (n : ℕ) : -2 * ((n : ℂ) + 1) ≠ 1 := by
  intro h
  have h' := trivZero_re_neg n
  rw [h, Complex.one_re] at h'
  linarith

/-- `C(-2(n + 1)) = cos((2n + 3)π/2) = 0`. -/
theorem trivCos_trivZero (n : ℕ) : trivCos (-2 * ((n : ℂ) + 1)) = 0 := by
  rw [trivCos, Complex.cos_eq_zero_iff]
  refine ⟨(n : ℤ) + 1, ?_⟩
  push_cast
  ring

theorem sin_ne_zero_of_cos_eq_zero {θ : ℂ} (h : Complex.cos θ = 0) : Complex.sin θ ≠ 0 := by
  intro hs
  have h1 := Complex.sin_sq_add_cos_sq θ
  rw [hs, h] at h1
  norm_num at h1

/-- The product rule for `A C` on `Re w < 0`. -/
theorem hasDerivAt_trivProd {w : ℂ} (hw : w.re < 0) :
    HasDerivAt (fun z => trivFactor z * trivCos z)
      (deriv trivFactor w * trivCos w +
        trivFactor w * (Complex.sin ((π : ℂ) * (1 - w) / 2) * ((π : ℂ) / 2))) w := by
  have hA := (differentiableAt_trivFactor hw).hasDerivAt
  have hC := hasDerivAt_trivCos w
  exact hA.mul hC

/-- `ζ'(-2(n + 1)) = A(ρ) sin(π(1 - ρ)/2) (π/2)` at `ρ = -2(n + 1)`. -/
theorem deriv_riemannZeta_trivZero (n : ℕ) :
    deriv riemannZeta (-2 * ((n : ℂ) + 1)) =
      trivFactor (-2 * ((n : ℂ) + 1)) *
        (Complex.sin ((π : ℂ) * (1 - (-2 * ((n : ℂ) + 1))) / 2) * ((π : ℂ) / 2)) := by
  rw [(riemannZeta_eventuallyEq_trivFactor_mul (trivZero_re_neg n)).deriv_eq,
    (hasDerivAt_trivProd (trivZero_re_neg n)).deriv, trivCos_trivZero, mul_zero, zero_add]

/-- `ζ'(-2(n + 1)) ≠ 0`. -/
theorem deriv_riemannZeta_trivZero_ne_zero (n : ℕ) :
    deriv riemannZeta (-2 * ((n : ℂ) + 1)) ≠ 0 := by
  rw [deriv_riemannZeta_trivZero]
  have hpi : (π : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  have hc : Complex.cos ((π : ℂ) * (1 - (-2 * ((n : ℂ) + 1))) / 2) = 0 := trivCos_trivZero n
  exact mul_ne_zero (trivFactor_ne_zero (trivZero_re_neg n))
    (mul_ne_zero (sin_ne_zero_of_cos_eq_zero hc) hpi)

/-- **E5a.** The trivial zeros of `ζ` are simple: `ord_{-2(n+1)} ζ = 1`. -/
theorem analyticOrderAt_riemannZeta_trivZero (n : ℕ) :
    analyticOrderAt riemannZeta (-2 * ((n : ℂ) + 1)) = 1 :=
  (zeta_analyticAt (trivZero_ne_one n)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (riemannZeta_neg_two_mul_nat_add_one n) (deriv_riemannZeta_trivZero_ne_zero n)

/-- **E5a**, in the form used by `montResSum`: `m_{-2(n+1)} = 1`. -/
theorem analyticOrderNatAt_riemannZeta_trivZero (n : ℕ) :
    analyticOrderNatAt riemannZeta (-2 * ((n : ℂ) + 1)) = 1 := by
  rw [analyticOrderNatAt, analyticOrderAt_riemannZeta_trivZero, ENat.toNat_one]

/-- `-ζ'/ζ` has residue `-1` at each trivial zero: `-ζ'/ζ(s) + 1/(s - ρ)` is bounded near
`ρ = -2(n + 1)`. -/
theorem negLogDeriv_riemannZeta_trivZero_isBigO (n : ℕ) :
    (fun s => -deriv riemannZeta s / riemannZeta s + (s - (-2 * ((n : ℂ) + 1)))⁻¹) =O[𝓝[≠]
      (-2 * ((n : ℂ) + 1))] (fun _ => (1 : ℂ)) := by
  have h := negLogDeriv_riemannZeta_sub_isBigO (trivZero_ne_one n)
  rw [analyticOrderNatAt_riemannZeta_trivZero, Nat.cast_one] at h
  refine h.congr_left fun s => ?_
  ring

/-! ## The residue sum with the trivial zeros evaluated -/

/-- The part of `montResSum` that does not depend on `k`: the main term, the term at
`-1/2 + it` and the zero sum. -/
noncomputable def montResMain (Γ : Multiset ℝ) (x t : ℝ) : ℂ :=
  2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I) /
      (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I))
    + (-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    - 2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * zeroCauchySum Γ x t

/-- `montResSum Γ x t k = montResMain Γ x t - ∑_{j<k} φ(-2(j + 1))`. -/
theorem montResSum_eq (Γ : Multiset ℝ) (x t : ℝ) (k : ℕ) :
    montResSum Γ x t k =
      montResMain Γ x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1)) := by
  simp only [montResSum, montResMain, analyticOrderNatAt_riemannZeta_trivZero, Nat.cast_one,
    one_mul]

/-! ## The trivial-zero terms -/

/-- `‖φ(-2(j + 1))‖ ≤ 2 x^{-2(j+1)}/((2j + 3/2)(2j + 7/2))` for `x > 0`. -/
theorem norm_montPhi_trivZero_le {x : ℝ} (hx : 0 < x) (t : ℝ) (j : ℕ) :
    ‖montPhi x t (-2 * ((j : ℂ) + 1))‖ ≤
      2 * x ^ (-2 * ((j : ℝ) + 1)) / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [montPhi]
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = -2 * ((j : ℂ) + 1) - (t : ℂ) * I := ⟨_, rfl⟩
  rw [← hs]
  have hsre : s.re = -2 * ((j : ℝ) + 1) := by
    rw [hs, re_sub_mul_I, trivZero_re]
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hA : 2 * (j : ℝ) + 3 / 2 ≤ ‖s + 1 / 2‖ := by
    have h1 : (s + 1 / 2).re = -(2 * (j : ℝ) + 3 / 2) := by
      rw [Complex.add_re, hsre, hhalf]
      ring
    have h2 := Complex.abs_re_le_norm (s + 1 / 2)
    have h3 : |(s + 1 / 2).re| = 2 * (j : ℝ) + 3 / 2 := by
      rw [h1, abs_neg]
      exact abs_of_nonneg (by linarith)
    linarith
  have hB : 2 * (j : ℝ) + 7 / 2 ≤ ‖3 / 2 - s‖ := by
    have h1 : (3 / 2 - s).re = 2 * (j : ℝ) + 7 / 2 := by
      rw [re_three_halves_sub, hsre]
      ring
    have h2 := Complex.abs_re_le_norm (3 / 2 - s)
    have h3 : |(3 / 2 - s).re| = 2 * (j : ℝ) + 7 / 2 := by
      rw [h1]
      exact abs_of_nonneg (by linarith)
    linarith
  have hpos : 0 < (2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2) := by positivity
  have hK : ‖montK s‖ ≤ 2 / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [montK, norm_div, h2, norm_mul]
    exact div_le_div_of_nonneg_left (by norm_num) hpos
      (mul_le_mul hA hB (by linarith) (norm_nonneg _))
  have hP : ‖(x : ℂ) ^ s‖ = x ^ (-2 * ((j : ℝ) + 1)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hsre]
  rw [norm_mul, hP]
  calc x ^ (-2 * ((j : ℝ) + 1)) * ‖montK s‖
      ≤ x ^ (-2 * ((j : ℝ) + 1)) * (2 / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2))) :=
        mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hx.le _)
    _ = 2 * x ^ (-2 * ((j : ℝ) + 1)) / ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) := by
        rw [mul_div_assoc', mul_comm (x ^ (-2 * ((j : ℝ) + 1))) 2]

/-- For `x ≥ 1`, `‖φ(-2(j + 1))‖ ≤ (1/2)(1 + j)⁻²`. -/
theorem norm_montPhi_trivZero_le_inv_sq {x : ℝ} (hx : 1 ≤ x) (t : ℝ) (j : ℕ) :
    ‖montPhi x t (-2 * ((j : ℂ) + 1))‖ ≤ (1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h := norm_montPhi_trivZero_le (by linarith : (0 : ℝ) < x) t j
  have hpow : x ^ (-2 * ((j : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hden : 4 * (1 + (j : ℝ)) ^ 2 ≤ (2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2) := by
    nlinarith
  have hsq : 0 < 4 * (1 + (j : ℝ)) ^ 2 := by positivity
  have hstep : 2 * x ^ (-2 * ((j : ℝ) + 1)) /
      ((2 * (j : ℝ) + 3 / 2) * (2 * (j : ℝ) + 7 / 2)) ≤ 2 * 1 / (4 * (1 + (j : ℝ)) ^ 2) := by
    gcongr
  have heq : 2 * 1 / (4 * (1 + (j : ℝ)) ^ 2) = (1 / 2) * ((1 + (j : ℝ)) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  linarith

/-- For `x ≥ 1` the trivial-zero series `∑_j φ(-2(j + 1))` converges absolutely. -/
theorem summable_montPhi_trivZero {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Summable fun j : ℕ => montPhi x t (-2 * ((j : ℂ) + 1)) := by
  refine Summable.of_norm ?_
  exact Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => norm_montPhi_trivZero_le_inv_sq hx t j) (summable_inv_one_add_sq.mul_left (1 / 2))

/-- **The limit `k → ∞` of the residue sum**, for `x ≥ 1`:
`montResSum Γ x t k → montResMain Γ x t - ∑' j, φ(-2(j + 1))`. -/
theorem tendsto_montResSum (Γ : Multiset ℝ) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Tendsto (fun k : ℕ => montResSum Γ x t k) atTop
      (𝓝 (montResMain Γ x t - ∑' j : ℕ, montPhi x t (-2 * ((j : ℂ) + 1)))) := by
  have h := (summable_montPhi_trivZero hx t).hasSum.tendsto_sum_nat
  have hfun : (fun k : ℕ => montResSum Γ x t k) = fun k : ℕ =>
      montResMain Γ x t - ∑ j ∈ Finset.range k, montPhi x t (-2 * ((j : ℂ) + 1)) :=
    funext fun k => montResSum_eq Γ x t k
  rw [hfun]
  exact tendsto_const_nhds.sub h

end MPCClean

#print axioms MPCClean.re_one_sub
#print axioms MPCClean.riemannZeta_eq_trivFactor_mul
#print axioms MPCClean.riemannZeta_eventuallyEq_trivFactor_mul
#print axioms MPCClean.differentiableAt_trivFactor
#print axioms MPCClean.trivFactor_ne_zero
#print axioms MPCClean.hasDerivAt_trivCos
#print axioms MPCClean.trivZero_re_neg
#print axioms MPCClean.trivZero_ne_one
#print axioms MPCClean.trivCos_trivZero
#print axioms MPCClean.sin_ne_zero_of_cos_eq_zero
#print axioms MPCClean.hasDerivAt_trivProd
#print axioms MPCClean.deriv_riemannZeta_trivZero
#print axioms MPCClean.deriv_riemannZeta_trivZero_ne_zero
#print axioms MPCClean.analyticOrderAt_riemannZeta_trivZero
#print axioms MPCClean.analyticOrderNatAt_riemannZeta_trivZero
#print axioms MPCClean.negLogDeriv_riemannZeta_trivZero_isBigO
#print axioms MPCClean.montResSum_eq
#print axioms MPCClean.norm_montPhi_trivZero_le
#print axioms MPCClean.norm_montPhi_trivZero_le_inv_sq
#print axioms MPCClean.summable_montPhi_trivZero
#print axioms MPCClean.tendsto_montResSum
