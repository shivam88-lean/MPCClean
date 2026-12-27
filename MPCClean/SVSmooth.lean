import Mathlib
import MPCClean.VonKoch

/-!
# Angle 13 step 49 (run 58): SV1–SV2, the smoothed difference behind the Saffari–Vaughan bound

`SaffariVaughanBoundStatement` (`FejerPlancherel.lean`) is the last stated classical input of the
backbone: under RH, `relVar X δ = ∫₁^X (ψ((1 + δ)y) - ψ(y) - δy)² dy ≤ C δ X² log²(2/δ)`
(Saffari–Vaughan 1977; Chan, arXiv math/0206292, eq. (2)). Run 58's paper route (Run notes):

* SV0 (no RH): the range `δX ≤ 16` by counting integers.
* SV1 (no RH, run 42): `h ψ(x) ≤ ψ₁(x + h) - ψ₁(x) ≤ h ψ(x + h)` (`psiOne_sub_ge`, `psiOne_sub_le`).
* SV2: on a dyadic block `[Y, 2Y]` with `δY ≥ 1`, `ε = (δ/Y)^{1/2}` and `h = εy`, the exact formula
  `ψ₁(x) = x²/2 - κx - Z(x) + R(x)` (`x ≥ 2`, RH) gives
  `-h - D₋Z + D₋R ≤ Δ(y) ≤ h - D₊Z + D₊R`, `D₊Z(y) = ∑_ρ c⁺_ρ y^ρ`, `D₋Z(y) = ∑_ρ c⁻_ρ y^ρ`.
* SV3: the mean square of `∑_ρ c_ρ y^ρ` on `[Y, 2Y]` with the Fejér majorant `(sin(u/2)/u)²`,
  whose Fourier transform is supported in `[-1, 1]`, and the local zero count.
* SV4: dyadic assembly.

This file proves the parts of SV1–SV2 that need no analytic input:

1. **The sandwich** (`sv_sandwich_upper`, `sv_sandwich_lower`, no RH): with the four-point smoothed
   differences `svDplus f δ ε y = (f((1+δ+ε)y) - f((1+δ)y) - f(y) + f((1-ε)y))/(εy)` and
   `svDminus f δ ε y = (f((1+δ)y) - f((1+δ-ε)y) - f((1+ε)y) + f(y))/(εy)`,
   `svDminus ψ₁ ≤ ψ((1+δ)y) - ψ(y) ≤ svDplus ψ₁` for `δ ≥ 0`, `ε > 0`, `y > 0`.
2. **The main terms** (`svDplus_psiOne_eq`, `svDminus_psiOne_eq`): if `ψ₁(x) = x²/2 - κx - Z(x) + R(x)`
   for every `x ≥ 2` (any `κ`, `Z`, `R`) and `(1 - ε)y ≥ 2`, then `svDplus ψ₁ = δy + εy - D₊Z + D₊R`
   and `svDminus ψ₁ = δy - εy - D₋Z + D₋R`. Hence the two-sided bound for `Δ(y)` (`sv_delta_bounds`)
   and `Δ(y)² ≤ 5((εy)² + (D₊Z)² + (D₋Z)² + (D₊R)² + (D₋R)²)` (`sv_delta_sq_le`).
3. **The coefficients** (`svCoefPlus`, `svCoefMinus`). With `q_γ(u) = u^{ρ+1}/(ρ(ρ+1))` (`vkQuot`),
   `c⁺_γ = (q(1+δ+ε) - q(1+δ) - q(1) + q(1-ε))/ε`, `c⁻_γ = (q(1+δ) - q(1+δ-ε) - q(1+ε) + q(1))/ε`, and
   `svDplus (2 Re q_γ(·)) δ ε y = 2 Re(y^ρ c⁺_γ)` (`svDplus_zeroTerm`; likewise `svDminus_zeroTerm`;
   summed over a multiset of ordinates in `svDplus_zeroSum`, `svDminus_zeroSum`). Bounds, for
   `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`: `‖c⁺_γ‖ ≤ 2(δ + ε)`, `‖c⁻_γ‖ ≤ 2δ` (if `ε ≤ δ`), both `≤ 12/(1 + |γ|)`
   and `≤ 128/(ε(1 + γ²))` (`norm_svCoefPlus_le_A`, `_B`, `_C` and the `Minus` versions). The first comes
   from `q(p + ε) - q(p) - (q(q₀ + ε) - q(q₀)) = ρ⁻¹∫₀^ε ((s + p)^ρ - (s + q₀)^ρ) ds` and
   `‖B^ρ - A^ρ‖ = ‖ρ ∫_A^B t^{ρ-1} dt‖ ≤ 2‖ρ‖(B - A)` for `1/2 ≤ A ≤ B` (`norm_cpow_crit_sub_le`).

Everything here is classical and elementary (Ingham ch. IV's differencing of `ψ₁`; Saffari–Vaughan
1977), only formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The four-point smoothed differences -/

/-- `D₊f(y) = (f((1+δ+ε)y) - f((1+δ)y) - f(y) + f((1-ε)y))/(εy)`. -/
noncomputable def svDplus (f : ℝ → ℝ) (δ ε y : ℝ) : ℝ :=
  (f ((1 + δ + ε) * y) - f ((1 + δ) * y) - f y + f ((1 - ε) * y)) / (ε * y)

/-- `D₋f(y) = (f((1+δ)y) - f((1+δ-ε)y) - f((1+ε)y) + f(y))/(εy)`. -/
noncomputable def svDminus (f : ℝ → ℝ) (δ ε y : ℝ) : ℝ :=
  (f ((1 + δ) * y) - f ((1 + δ - ε) * y) - f ((1 + ε) * y) + f y) / (ε * y)

theorem svDplus_add (f g : ℝ → ℝ) (δ ε y : ℝ) :
    svDplus (fun x => f x + g x) δ ε y = svDplus f δ ε y + svDplus g δ ε y := by
  simp only [svDplus]
  ring

theorem svDminus_add (f g : ℝ → ℝ) (δ ε y : ℝ) :
    svDminus (fun x => f x + g x) δ ε y = svDminus f δ ε y + svDminus g δ ε y := by
  simp only [svDminus]
  ring

/-! ## SV1: the sandwich -/

/-- **Upper sandwich** (no RH): `ψ((1+δ)y) - ψ(y) ≤ svDplus ψ₁ δ ε y` for `δ ≥ 0`, `ε > 0`, `y > 0`. -/
theorem sv_sandwich_upper {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) :
    Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y ≤ svDplus psiOne δ ε y := by
  have hh : 0 < ε * y := mul_pos hε hy
  have hb : 0 ≤ (1 + δ) * y := mul_nonneg (by linarith) hy.le
  have h1 := psiOne_sub_ge hb hh.le
  have h2 := psiOne_sub_le (x := y - ε * y) hh.le
  rw [sub_add_cancel] at h2
  have e1 : (1 + δ) * y + ε * y = (1 + δ + ε) * y := by ring
  have e2 : y - ε * y = (1 - ε) * y := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold svDplus
  rw [le_div_iff₀ hh]
  calc (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y) * (ε * y)
      = ε * y * Chebyshev.psi ((1 + δ) * y) - ε * y * Chebyshev.psi y := by ring
    _ ≤ psiOne ((1 + δ + ε) * y) - psiOne ((1 + δ) * y) - psiOne y + psiOne ((1 - ε) * y) := by
        linarith

/-- **Lower sandwich** (no RH): `svDminus ψ₁ δ ε y ≤ ψ((1+δ)y) - ψ(y)` for `δ ≥ 0`, `ε > 0`, `y > 0`. -/
theorem sv_sandwich_lower {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) :
    svDminus psiOne δ ε y ≤ Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y := by
  have hh : 0 < ε * y := mul_pos hε hy
  have h1 := psiOne_sub_le (x := (1 + δ) * y - ε * y) hh.le
  rw [sub_add_cancel] at h1
  have h2 := psiOne_sub_ge hy.le hh.le
  have e1 : (1 + δ) * y - ε * y = (1 + δ - ε) * y := by ring
  have e2 : y + ε * y = (1 + ε) * y := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold svDminus
  rw [div_le_iff₀ hh]
  calc psiOne ((1 + δ) * y) - psiOne ((1 + δ - ε) * y) - psiOne ((1 + ε) * y) + psiOne y
      ≤ ε * y * Chebyshev.psi ((1 + δ) * y) - ε * y * Chebyshev.psi y := by linarith
    _ = (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y) * (ε * y) := by ring

/-! ## SV2: the main terms of the explicit formula -/

/-- `svDplus ψ₁ = δy + εy - D₊Z + D₊R` when `ψ₁(x) = x²/2 - κx - Z(x) + R(x)` for `x ≥ 2` and
`(1 - ε)y ≥ 2`. -/
theorem svDplus_psiOne_eq {Z R : ℝ → ℝ} {κ δ ε y : ℝ}
    (hE : ∀ x : ℝ, 2 ≤ x → psiOne x = x ^ 2 / 2 - κ * x - Z x + R x)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    svDplus psiOne δ ε y = δ * y + ε * y - svDplus Z δ ε y + svDplus R δ ε y := by
  have hεy : 0 < ε * y := mul_pos hε hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ + ε) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ) * y := by nlinarith
  have p3 : 2 ≤ y := by nlinarith
  have hne : ε * y ≠ 0 := hεy.ne'
  unfold svDplus
  rw [hE _ p1, hE _ p2, hE _ p3, hE _ h2]
  field_simp <;> ring

/-- `svDminus ψ₁ = δy - εy - D₋Z + D₋R` under the same hypotheses. -/
theorem svDminus_psiOne_eq {Z R : ℝ → ℝ} {κ δ ε y : ℝ}
    (hE : ∀ x : ℝ, 2 ≤ x → psiOne x = x ^ 2 / 2 - κ * x - Z x + R x)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    svDminus psiOne δ ε y = δ * y - ε * y - svDminus Z δ ε y + svDminus R δ ε y := by
  have hεy : 0 < ε * y := mul_pos hε hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ - ε) * y := by nlinarith
  have p3 : 2 ≤ (1 + ε) * y := by nlinarith
  have p4 : 2 ≤ y := by nlinarith
  have hne : ε * y ≠ 0 := hεy.ne'
  unfold svDminus
  rw [hE _ p1, hE _ p2, hE _ p3, hE _ p4]
  field_simp <;> ring

/-- **SV2, the two-sided bound.** Under the explicit formula for `x ≥ 2`, with `Δ(y) = ψ((1+δ)y) -
ψ(y) - δy` and `h = εy`: `-h - D₋Z + D₋R ≤ Δ(y) ≤ h - D₊Z + D₊R`. -/
theorem sv_delta_bounds {Z R : ℝ → ℝ} {κ δ ε y : ℝ}
    (hE : ∀ x : ℝ, 2 ≤ x → psiOne x = x ^ 2 / 2 - κ * x - Z x + R x)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y ≤
        ε * y - svDplus Z δ ε y + svDplus R δ ε y ∧
      -(ε * y) - svDminus Z δ ε y + svDminus R δ ε y ≤
        Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y := by
  have hu := sv_sandwich_upper hδ hε hy
  have hl := sv_sandwich_lower hδ hε hy
  rw [svDplus_psiOne_eq hE hδ hε hy h2] at hu
  rw [svDminus_psiOne_eq hE hδ hε hy h2] at hl
  constructor <;> linarith

/-- From `D ≤ h - a + c` and `-h - b + d ≤ D` with `h ≥ 0`: `D² ≤ 5(h² + a² + b² + c² + d²)`. -/
theorem sq_le_five_of_bounds {D h a b c d : ℝ} (hh : 0 ≤ h) (hu : D ≤ h - a + c)
    (hl : -h - b + d ≤ D) : D ^ 2 ≤ 5 * (h ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have hS : |D| ≤ h + |a| + |b| + |c| + |d| := by
    rw [abs_le]
    constructor
    · linarith [le_abs_self b, neg_abs_le d, abs_nonneg a, abs_nonneg c]
    · linarith [neg_le_abs a, le_abs_self c, abs_nonneg b, abs_nonneg d]
  have h0 : 0 ≤ |D| := abs_nonneg D
  have hsq : D ^ 2 ≤ (h + |a| + |b| + |c| + |d|) ^ 2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ h0 hS 2
  have hcs : (h + |a| + |b| + |c| + |d|) ^ 2 ≤
      5 * (h ^ 2 + |a| ^ 2 + |b| ^ 2 + |c| ^ 2 + |d| ^ 2) := by
    nlinarith [sq_nonneg (h - |a|), sq_nonneg (h - |b|), sq_nonneg (h - |c|), sq_nonneg (h - |d|),
      sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|a| - |d|),
      sq_nonneg (|b| - |c|), sq_nonneg (|b| - |d|), sq_nonneg (|c| - |d|)]
  rw [sq_abs, sq_abs, sq_abs, sq_abs] at hcs
  linarith

/-- **SV2, squared.** `Δ(y)² ≤ 5((εy)² + (D₊Z)² + (D₋Z)² + (D₊R)² + (D₋R)²)`. -/
theorem sv_delta_sq_le {Z R : ℝ → ℝ} {κ δ ε y : ℝ}
    (hE : ∀ x : ℝ, 2 ≤ x → psiOne x = x ^ 2 / 2 - κ * x - Z x + R x)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
      5 * ((ε * y) ^ 2 + svDplus Z δ ε y ^ 2 + svDminus Z δ ε y ^ 2 +
        svDplus R δ ε y ^ 2 + svDminus R δ ε y ^ 2) := by
  obtain ⟨hu, hl⟩ := sv_delta_bounds hE hδ hε hy h2
  exact sq_le_five_of_bounds (mul_pos hε hy).le hu hl

/-! ## SV2: the zero terms and their coefficients -/

/-- `q_γ(b) - q_γ(a) = ρ⁻¹ ∫_a^b t^ρ dt`. -/
theorem vkQuot_sub_eq (γ a b : ℝ) :
    vkQuot b γ - vkQuot a γ = (∫ t in a..b, (t : ℂ) ^ (critPt γ)) / critPt γ := by
  have hre : -1 < (critPt γ).re := by rw [critPt_re]; norm_num
  rw [integral_cpow (Or.inl hre)]
  unfold vkQuot
  have h0 := vk_critPt_ne_zero γ
  have h1 := vk_critPt_add_one_ne_zero γ
  field_simp <;> ring

/-- `‖B^ρ - A^ρ‖ ≤ 2‖ρ‖(B - A)` for `1/2 ≤ A ≤ B`, from `B^ρ - A^ρ = ρ ∫_A^B t^{ρ-1} dt` and
`|t^{ρ-1}| = √t/t ≤ 2`. -/
theorem norm_cpow_crit_sub_le (γ : ℝ) {A B : ℝ} (hA : 1 / 2 ≤ A) (hAB : A ≤ B) :
    ‖(B : ℂ) ^ (critPt γ) - (A : ℂ) ^ (critPt γ)‖ ≤ 2 * ‖critPt γ‖ * (B - A) := by
  have hre : -1 < (critPt γ - 1).re := by
    rw [Complex.sub_re, Complex.one_re, critPt_re]; norm_num
  have hI := integral_cpow (a := A) (b := B) (Or.inl hre)
  rw [sub_add_cancel] at hI
  have hne := vk_critPt_ne_zero γ
  have heq : (B : ℂ) ^ (critPt γ) - (A : ℂ) ^ (critPt γ) =
      critPt γ * ∫ t in A..B, (t : ℂ) ^ (critPt γ - 1) := by
    rw [hI]
    field_simp <;> ring
  have hbd : ‖∫ t in A..B, (t : ℂ) ^ (critPt γ - 1)‖ ≤ 2 * |B - A| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hAB] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re, critPt_re,
      Real.rpow_sub_one ht0.ne', ← Real.sqrt_eq_rpow]
    have hs : (1 / 2 : ℝ) ≤ Real.sqrt t := by
      have h := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ t by nlinarith [ht.1])
      rwa [Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h
    rw [div_le_iff₀ ht0]
    nlinarith [Real.mul_self_sqrt ht0.le, Real.sqrt_nonneg t]
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hbd
  rw [heq, norm_mul]
  calc ‖critPt γ‖ * ‖∫ t in A..B, (t : ℂ) ^ (critPt γ - 1)‖
      ≤ ‖critPt γ‖ * (2 * (B - A)) := mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    _ = 2 * ‖critPt γ‖ * (B - A) := by ring

/-- `∫_p^{p+ε} t^ρ dt = ∫₀^ε (s + p)^ρ ds`. -/
theorem integral_crit_shift (γ p ε : ℝ) :
    (∫ s in (0 : ℝ)..ε, (((s + p : ℝ)) : ℂ) ^ (critPt γ)) =
      ∫ t in p..(p + ε), (t : ℂ) ^ (critPt γ) := by
  have h := intervalIntegral.integral_comp_add_right (fun t : ℝ => (t : ℂ) ^ (critPt γ))
    (a := 0) (b := ε) p
  simp only [zero_add] at h
  rw [show p + ε = ε + p by ring]
  exact h

/-- **The first coefficient bound, general form.** For `1/2 ≤ q ≤ p` and `ε > 0`:
`‖(q_γ(p + ε) - q_γ(p)) - (q_γ(q + ε) - q_γ(q))‖ ≤ 2(p - q)ε`. -/
theorem norm_vkQuot_dd_le_A (γ : ℝ) {p q ε : ℝ} (hq : 1 / 2 ≤ q) (hqp : q ≤ p) (hε : 0 < ε) :
    ‖(vkQuot (p + ε) γ - vkQuot p γ) - (vkQuot (q + ε) γ - vkQuot q γ)‖ ≤ 2 * (p - q) * ε := by
  have hne := vk_critPt_ne_zero γ
  have hpos : 0 < (critPt γ).re := by rw [critPt_re]; norm_num
  have hc : ∀ d : ℝ, Continuous (fun s : ℝ => (((s + d : ℝ)) : ℂ) ^ (critPt γ)) := fun d =>
    (Complex.continuous_ofReal_cpow_const hpos).comp (continuous_id.add continuous_const)
  have hrep : (vkQuot (p + ε) γ - vkQuot p γ) - (vkQuot (q + ε) γ - vkQuot q γ) =
      (∫ s in (0 : ℝ)..ε, ((((s + p : ℝ)) : ℂ) ^ (critPt γ) - (((s + q : ℝ)) : ℂ) ^ (critPt γ))) /
        critPt γ := by
    rw [intervalIntegral.integral_sub ((hc p).intervalIntegrable 0 ε)
      ((hc q).intervalIntegrable 0 ε), integral_crit_shift, integral_crit_shift,
      vkQuot_sub_eq, vkQuot_sub_eq]
    ring
  have hbd : ‖∫ s in (0 : ℝ)..ε, ((((s + p : ℝ)) : ℂ) ^ (critPt γ) -
      (((s + q : ℝ)) : ℂ) ^ (critPt γ))‖ ≤ 2 * ‖critPt γ‖ * (p - q) * |ε - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hε.le] at hs
    have hA : 1 / 2 ≤ s + q := by linarith [hs.1]
    have hAB : s + q ≤ s + p := by linarith
    have h := norm_cpow_crit_sub_le γ hA hAB
    rw [show s + p - (s + q) = p - q by ring] at h
    exact h
  rw [sub_zero, abs_of_pos hε] at hbd
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr hne
  rw [hrep, norm_div, div_le_iff₀ hn0]
  calc _ ≤ 2 * ‖critPt γ‖ * (p - q) * ε := hbd
    _ = 2 * (p - q) * ε * ‖critPt γ‖ := by ring

/-- `‖t^ρ‖ ≤ 2` for `0 < t ≤ 4`. -/
theorem norm_cpow_crit_le_two (γ : ℝ) {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 4) :
    ‖(t : ℂ) ^ (critPt γ)‖ ≤ 2 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, critPt_re, ← Real.sqrt_eq_rpow]
  have h := Real.sqrt_le_sqrt (show t ≤ (2 : ℝ) ^ 2 by norm_num; linarith)
  rwa [Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)] at h

/-- **The second coefficient bound, general form.** For `0 < q`, `0 < p`, `ε > 0`, `p + ε ≤ 4`,
`q + ε ≤ 4`: `‖(q_γ(p + ε) - q_γ(p)) - (q_γ(q + ε) - q_γ(q))‖ ≤ 4ε/‖ρ‖`. -/
theorem norm_vkQuot_dd_le_B (γ : ℝ) {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε)
    (hp4 : p + ε ≤ 4) (hq4 : q + ε ≤ 4) :
    ‖(vkQuot (p + ε) γ - vkQuot p γ) - (vkQuot (q + ε) γ - vkQuot q γ)‖ ≤
      4 * ε / ‖critPt γ‖ := by
  have hne := vk_critPt_ne_zero γ
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr hne
  have hI : ∀ a : ℝ, 0 < a → a + ε ≤ 4 →
      ‖∫ t in a..(a + ε), (t : ℂ) ^ (critPt γ)‖ ≤ 2 * ε := by
    intro a ha ha4
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + ε) (C := 2)
      (f := fun t : ℝ => (t : ℂ) ^ (critPt γ)) (fun t ht => by
        rw [Set.uIoc_of_le (show a ≤ a + ε by linarith)] at ht
        exact norm_cpow_crit_le_two γ (by linarith [ht.1]) (by linarith [ht.2]))
    rwa [show a + ε - a = ε by ring, abs_of_pos hε] at h
  rw [vkQuot_sub_eq, vkQuot_sub_eq, ← sub_div, norm_div, div_le_div_iff_of_pos_right hn0]
  calc ‖(∫ t in p..(p + ε), (t : ℂ) ^ (critPt γ)) - ∫ t in q..(q + ε), (t : ℂ) ^ (critPt γ)‖
      ≤ ‖∫ t in p..(p + ε), (t : ℂ) ^ (critPt γ)‖ + ‖∫ t in q..(q + ε), (t : ℂ) ^ (critPt γ)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ε + 2 * ε := add_le_add (hI p hp hp4) (hI q hq hq4)
    _ = 4 * ε := by ring

/-- `‖q_γ(u)‖ ≤ 32/(1 + γ²)` for `0 < u ≤ 4`. -/
theorem norm_vkQuot_le (γ : ℝ) {u : ℝ} (hu : 0 < u) (hu4 : u ≤ 4) :
    ‖vkQuot u γ‖ ≤ 32 / (1 + γ ^ 2) := by
  unfold vkQuot
  rw [norm_div, vk_norm_cpow_succ hu]
  have hD := vk_norm_mul_ge γ
  have hD0 : 0 < (1 + γ ^ 2) / 4 := by positivity
  have hs : Real.sqrt u ≤ 2 := by
    have h := Real.sqrt_le_sqrt (show u ≤ (2 : ℝ) ^ 2 by norm_num; linarith)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)] at h
  have hn : u * Real.sqrt u ≤ 8 := by
    have := mul_le_mul hu4 hs (Real.sqrt_nonneg u) (by norm_num)
    linarith
  calc u * Real.sqrt u / ‖critPt γ * (critPt γ + 1)‖
      ≤ 8 / ‖critPt γ * (critPt γ + 1)‖ := by
        apply div_le_div_of_nonneg_right hn (norm_nonneg _)
    _ ≤ 8 / ((1 + γ ^ 2) / 4) := div_le_div_of_nonneg_left (by norm_num) hD0 hD
    _ = 32 / (1 + γ ^ 2) := by rw [div_div_eq_mul_div]; ring

/-- **The third coefficient bound, general form.** For points in `(0, 4]`:
`‖(q_γ(p + ε) - q_γ(p)) - (q_γ(q + ε) - q_γ(q))‖ ≤ 128/(1 + γ²)`. -/
theorem norm_vkQuot_dd_le_C (γ : ℝ) {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε)
    (hp4 : p + ε ≤ 4) (hq4 : q + ε ≤ 4) :
    ‖(vkQuot (p + ε) γ - vkQuot p γ) - (vkQuot (q + ε) γ - vkQuot q γ)‖ ≤ 128 / (1 + γ ^ 2) := by
  have h1 := norm_vkQuot_le γ (u := p + ε) (by linarith) hp4
  have h2 := norm_vkQuot_le γ (u := p) hp (by linarith)
  have h3 := norm_vkQuot_le γ (u := q + ε) (by linarith) hq4
  have h4 := norm_vkQuot_le γ (u := q) hq (by linarith)
  calc ‖(vkQuot (p + ε) γ - vkQuot p γ) - (vkQuot (q + ε) γ - vkQuot q γ)‖
      ≤ ‖vkQuot (p + ε) γ - vkQuot p γ‖ + ‖vkQuot (q + ε) γ - vkQuot q γ‖ := norm_sub_le _ _
    _ ≤ (‖vkQuot (p + ε) γ‖ + ‖vkQuot p γ‖) + (‖vkQuot (q + ε) γ‖ + ‖vkQuot q γ‖) :=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (32 / (1 + γ ^ 2) + 32 / (1 + γ ^ 2)) + (32 / (1 + γ ^ 2) + 32 / (1 + γ ^ 2)) := by
        gcongr
    _ = 128 / (1 + γ ^ 2) := by ring

/-- `c⁺_γ(δ, ε) = (q_γ(1+δ+ε) - q_γ(1+δ) - q_γ(1) + q_γ(1-ε))/ε`. -/
noncomputable def svCoefPlus (γ δ ε : ℝ) : ℂ :=
  (vkQuot (1 + δ + ε) γ - vkQuot (1 + δ) γ - vkQuot 1 γ + vkQuot (1 - ε) γ) / (ε : ℂ)

/-- `c⁻_γ(δ, ε) = (q_γ(1+δ) - q_γ(1+δ-ε) - q_γ(1+ε) + q_γ(1))/ε`. -/
noncomputable def svCoefMinus (γ δ ε : ℝ) : ℂ :=
  (vkQuot (1 + δ) γ - vkQuot (1 + δ - ε) γ - vkQuot (1 + ε) γ + vkQuot 1 γ) / (ε : ℂ)

theorem svCoefPlus_eq (γ δ ε : ℝ) : svCoefPlus γ δ ε =
    ((vkQuot (1 + δ + ε) γ - vkQuot (1 + δ) γ) - (vkQuot (1 - ε + ε) γ - vkQuot (1 - ε) γ)) /
      (ε : ℂ) := by
  unfold svCoefPlus
  rw [show (1 : ℝ) - ε + ε = 1 by ring]
  ring

theorem svCoefMinus_eq (γ δ ε : ℝ) : svCoefMinus γ δ ε =
    ((vkQuot (1 + δ - ε + ε) γ - vkQuot (1 + δ - ε) γ) - (vkQuot (1 + ε) γ - vkQuot 1 γ)) /
      (ε : ℂ) := by
  unfold svCoefMinus
  rw [show (1 : ℝ) + δ - ε + ε = 1 + δ by ring]
  ring

theorem norm_div_ofReal_pos {z : ℂ} {ε : ℝ} (hε : 0 < ε) : ‖z / (ε : ℂ)‖ = ‖z‖ / ε := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]

/-- `‖c⁺_γ‖ ≤ 2(δ + ε)` for `δ ≥ 0`, `0 < ε ≤ 1/2`. -/
theorem norm_svCoefPlus_le_A (γ : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖svCoefPlus γ δ ε‖ ≤ 2 * (δ + ε) := by
  rw [svCoefPlus_eq, norm_div_ofReal_pos hε0, div_le_iff₀ hε0]
  have h := norm_vkQuot_dd_le_A γ (p := 1 + δ) (q := 1 - ε) (by linarith) (by linarith) hε0
  calc _ ≤ 2 * (1 + δ - (1 - ε)) * ε := h
    _ = 2 * (δ + ε) * ε := by ring

/-- `‖c⁻_γ‖ ≤ 2δ` for `0 < ε ≤ δ`. -/
theorem norm_svCoefMinus_le_A (γ : ℝ) {δ ε : ℝ} (hε0 : 0 < ε) (hεδ : ε ≤ δ) :
    ‖svCoefMinus γ δ ε‖ ≤ 2 * δ := by
  rw [svCoefMinus_eq, norm_div_ofReal_pos hε0, div_le_iff₀ hε0]
  have h := norm_vkQuot_dd_le_A γ (p := 1 + δ - ε) (q := 1) (by norm_num) (by linarith) hε0
  calc _ ≤ 2 * (1 + δ - ε - 1) * ε := h
    _ ≤ 2 * δ * ε := by nlinarith

/-- `4/‖ρ‖ ≤ 12/(1 + |γ|)`. -/
theorem four_div_norm_crit_le (γ : ℝ) : 4 / ‖critPt γ‖ ≤ 12 / (1 + |γ|) := by
  have h3 := vk_norm_critPt_ge γ
  have hg : 0 < 1 + |γ| := by positivity
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr (vk_critPt_ne_zero γ)
  rw [div_le_div_iff₀ hn0 hg]
  linarith

/-- `‖c⁺_γ‖ ≤ 12/(1 + |γ|)` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svCoefPlus_le_B (γ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svCoefPlus γ δ ε‖ ≤ 12 / (1 + |γ|) := by
  rw [svCoefPlus_eq, norm_div_ofReal_pos hε0]
  have h := norm_vkQuot_dd_le_B γ (p := 1 + δ) (q := 1 - ε) (by linarith) (by linarith) hε0
    (by linarith) (by linarith)
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr (vk_critPt_ne_zero γ)
  calc _ ≤ 4 * ε / ‖critPt γ‖ / ε := div_le_div_of_nonneg_right h hε0.le
    _ = 4 / ‖critPt γ‖ := by
        rw [div_div, div_eq_div_iff (mul_pos hn0 hε0).ne' hn0.ne']; ring
    _ ≤ 12 / (1 + |γ|) := four_div_norm_crit_le γ

/-- `‖c⁻_γ‖ ≤ 12/(1 + |γ|)` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svCoefMinus_le_B (γ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svCoefMinus γ δ ε‖ ≤ 12 / (1 + |γ|) := by
  rw [svCoefMinus_eq, norm_div_ofReal_pos hε0]
  have h := norm_vkQuot_dd_le_B γ (p := 1 + δ - ε) (q := 1) (by linarith) (by norm_num) hε0
    (by linarith) (by linarith)
  have hn0 : 0 < ‖critPt γ‖ := norm_pos_iff.mpr (vk_critPt_ne_zero γ)
  calc _ ≤ 4 * ε / ‖critPt γ‖ / ε := div_le_div_of_nonneg_right h hε0.le
    _ = 4 / ‖critPt γ‖ := by
        rw [div_div, div_eq_div_iff (mul_pos hn0 hε0).ne' hn0.ne']; ring
    _ ≤ 12 / (1 + |γ|) := four_div_norm_crit_le γ

/-- `‖c⁺_γ‖ ≤ 128/(ε(1 + γ²))` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svCoefPlus_le_C (γ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svCoefPlus γ δ ε‖ ≤ 128 / (ε * (1 + γ ^ 2)) := by
  rw [svCoefPlus_eq, norm_div_ofReal_pos hε0]
  have h := norm_vkQuot_dd_le_C γ (p := 1 + δ) (q := 1 - ε) (by linarith) (by linarith) hε0
    (by linarith) (by linarith)
  calc _ ≤ 128 / (1 + γ ^ 2) / ε := div_le_div_of_nonneg_right h hε0.le
    _ = 128 / (ε * (1 + γ ^ 2)) := by rw [div_div, mul_comm (1 + γ ^ 2) ε]

/-- `‖c⁻_γ‖ ≤ 128/(ε(1 + γ²))` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`. -/
theorem norm_svCoefMinus_le_C (γ : ℝ) {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : ‖svCoefMinus γ δ ε‖ ≤ 128 / (ε * (1 + γ ^ 2)) := by
  rw [svCoefMinus_eq, norm_div_ofReal_pos hε0]
  have h := norm_vkQuot_dd_le_C γ (p := 1 + δ - ε) (q := 1) (by linarith) (by norm_num) hε0
    (by linarith) (by linarith)
  calc _ ≤ 128 / (1 + γ ^ 2) / ε := div_le_div_of_nonneg_right h hε0.le
    _ = 128 / (ε * (1 + γ ^ 2)) := by rw [div_div, mul_comm (1 + γ ^ 2) ε]

/-! ## The zero terms after differencing -/

/-- `q_γ(uy) = y^{ρ+1} q_γ(u)` for `u, y ≥ 0`. -/
theorem vkQuot_mul (γ : ℝ) {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    vkQuot (u * y) γ = (y : ℂ) ^ (critPt γ + 1) * vkQuot u γ := by
  unfold vkQuot
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu hy]
  ring

/-- `y^{ρ+1} = y^ρ y` for `y > 0`. -/
theorem cpow_crit_succ {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    (y : ℂ) ^ (critPt γ + 1) = (y : ℂ) ^ (critPt γ) * (y : ℂ) := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]

/-- **The zero term after `D₊`**: `svDplus (2 Re q_γ) δ ε y = 2 Re(y^ρ c⁺_γ)` for `y > 0`,
`δ ≥ 0`, `0 < ε ≤ 1`. -/
theorem svDplus_zeroTerm (γ : ℝ) {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hy : 0 < y) :
    svDplus (fun x => psiOneZeroTerm x γ) δ ε y =
      2 * ((y : ℂ) ^ (critPt γ) * svCoefPlus γ δ ε).re := by
  have hy1 : vkQuot y γ = (y : ℂ) ^ (critPt γ + 1) * vkQuot 1 γ := by
    have h := vkQuot_mul γ (u := 1) (y := y) (by norm_num) hy.le
    rwa [one_mul] at h
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
  have hnum : vkQuot ((1 + δ + ε) * y) γ - vkQuot ((1 + δ) * y) γ - vkQuot y γ +
      vkQuot ((1 - ε) * y) γ = ((ε * y : ℝ) : ℂ) * ((y : ℂ) ^ (critPt γ) * svCoefPlus γ δ ε) := by
    rw [vkQuot_mul γ (u := 1 + δ + ε) (by linarith) hy.le,
      vkQuot_mul γ (u := 1 + δ) (by linarith) hy.le,
      vkQuot_mul γ (u := 1 - ε) (by linarith) hy.le, hy1, cpow_crit_succ hy]
    unfold svCoefPlus
    push_cast
    field_simp <;> ring
  have hre : psiOneZeroTerm ((1 + δ + ε) * y) γ - psiOneZeroTerm ((1 + δ) * y) γ -
      psiOneZeroTerm y γ + psiOneZeroTerm ((1 - ε) * y) γ =
      2 * (vkQuot ((1 + δ + ε) * y) γ - vkQuot ((1 + δ) * y) γ - vkQuot y γ +
        vkQuot ((1 - ε) * y) γ).re := by
    unfold psiOneZeroTerm
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hεy : 0 < ε * y := mul_pos hε0 hy
  simp only [svDplus]
  rw [hre, hnum, Complex.re_ofReal_mul, div_eq_iff hεy.ne']
  ring

/-- **The zero term after `D₋`**: `svDminus (2 Re q_γ) δ ε y = 2 Re(y^ρ c⁻_γ)` for `y > 0`,
`δ ≥ 0`, `0 < ε ≤ 1`. -/
theorem svDminus_zeroTerm (γ : ℝ) {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hy : 0 < y) :
    svDminus (fun x => psiOneZeroTerm x γ) δ ε y =
      2 * ((y : ℂ) ^ (critPt γ) * svCoefMinus γ δ ε).re := by
  have hy1 : vkQuot y γ = (y : ℂ) ^ (critPt γ + 1) * vkQuot 1 γ := by
    have h := vkQuot_mul γ (u := 1) (y := y) (by norm_num) hy.le
    rwa [one_mul] at h
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
  have hnum : vkQuot ((1 + δ) * y) γ - vkQuot ((1 + δ - ε) * y) γ - vkQuot ((1 + ε) * y) γ +
      vkQuot y γ = ((ε * y : ℝ) : ℂ) * ((y : ℂ) ^ (critPt γ) * svCoefMinus γ δ ε) := by
    rw [vkQuot_mul γ (u := 1 + δ) (by linarith) hy.le,
      vkQuot_mul γ (u := 1 + δ - ε) (by linarith) hy.le,
      vkQuot_mul γ (u := 1 + ε) (by linarith) hy.le, hy1, cpow_crit_succ hy]
    unfold svCoefMinus
    push_cast
    field_simp <;> ring
  have hre : psiOneZeroTerm ((1 + δ) * y) γ - psiOneZeroTerm ((1 + δ - ε) * y) γ -
      psiOneZeroTerm ((1 + ε) * y) γ + psiOneZeroTerm y γ =
      2 * (vkQuot ((1 + δ) * y) γ - vkQuot ((1 + δ - ε) * y) γ - vkQuot ((1 + ε) * y) γ +
        vkQuot y γ).re := by
    unfold psiOneZeroTerm
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hεy : 0 < ε * y := mul_pos hε0 hy
  simp only [svDminus]
  rw [hre, hnum, Complex.re_ofReal_mul, div_eq_iff hεy.ne']
  ring

/-- **The truncated zero sum after `D₊`**: for a multiset `s` of ordinates,
`svDplus (psiOneZeroSum s) δ ε y = ∑_{γ∈s} 2 Re(y^ρ c⁺_γ)`. -/
theorem svDplus_zeroSum (s : Multiset ℝ) {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hy : 0 < y) :
    svDplus (fun x => psiOneZeroSum s x) δ ε y =
      (s.map fun γ => 2 * ((y : ℂ) ^ (critPt γ) * svCoefPlus γ δ ε).re).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [svDplus, psiOneZeroSum]
  | cons a s ih =>
    have e : (fun x => psiOneZeroSum (a ::ₘ s) x) =
        fun x => psiOneZeroTerm x a + psiOneZeroSum s x := by
      funext x
      simp [psiOneZeroSum, Multiset.map_cons, Multiset.sum_cons]
    rw [e, svDplus_add (fun x => psiOneZeroTerm x a) (fun x => psiOneZeroSum s x),
      svDplus_zeroTerm a hδ hε0 hε1 hy, ih, Multiset.map_cons, Multiset.sum_cons]

/-- **The truncated zero sum after `D₋`**. -/
theorem svDminus_zeroSum (s : Multiset ℝ) {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hy : 0 < y) :
    svDminus (fun x => psiOneZeroSum s x) δ ε y =
      (s.map fun γ => 2 * ((y : ℂ) ^ (critPt γ) * svCoefMinus γ δ ε).re).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [svDminus, psiOneZeroSum]
  | cons a s ih =>
    have e : (fun x => psiOneZeroSum (a ::ₘ s) x) =
        fun x => psiOneZeroTerm x a + psiOneZeroSum s x := by
      funext x
      simp [psiOneZeroSum, Multiset.map_cons, Multiset.sum_cons]
    rw [e, svDminus_add (fun x => psiOneZeroTerm x a) (fun x => psiOneZeroSum s x),
      svDminus_zeroTerm a hδ hε0 hε1 hy, ih, Multiset.map_cons, Multiset.sum_cons]

end MPCClean

#print axioms MPCClean.svDplus_add
#print axioms MPCClean.svDminus_add
#print axioms MPCClean.sv_sandwich_upper
#print axioms MPCClean.sv_sandwich_lower
#print axioms MPCClean.svDplus_psiOne_eq
#print axioms MPCClean.svDminus_psiOne_eq
#print axioms MPCClean.sv_delta_bounds
#print axioms MPCClean.sq_le_five_of_bounds
#print axioms MPCClean.sv_delta_sq_le
#print axioms MPCClean.vkQuot_sub_eq
#print axioms MPCClean.norm_cpow_crit_sub_le
#print axioms MPCClean.integral_crit_shift
#print axioms MPCClean.norm_vkQuot_dd_le_A
#print axioms MPCClean.norm_cpow_crit_le_two
#print axioms MPCClean.norm_vkQuot_dd_le_B
#print axioms MPCClean.norm_vkQuot_le
#print axioms MPCClean.norm_vkQuot_dd_le_C
#print axioms MPCClean.svCoefPlus_eq
#print axioms MPCClean.svCoefMinus_eq
#print axioms MPCClean.norm_div_ofReal_pos
#print axioms MPCClean.norm_svCoefPlus_le_A
#print axioms MPCClean.norm_svCoefMinus_le_A
#print axioms MPCClean.four_div_norm_crit_le
#print axioms MPCClean.norm_svCoefPlus_le_B
#print axioms MPCClean.norm_svCoefMinus_le_B
#print axioms MPCClean.norm_svCoefPlus_le_C
#print axioms MPCClean.norm_svCoefMinus_le_C
#print axioms MPCClean.vkQuot_mul
#print axioms MPCClean.cpow_crit_succ
#print axioms MPCClean.svDplus_zeroTerm
#print axioms MPCClean.svDminus_zeroTerm
#print axioms MPCClean.svDplus_zeroSum
#print axioms MPCClean.svDminus_zeroSum
