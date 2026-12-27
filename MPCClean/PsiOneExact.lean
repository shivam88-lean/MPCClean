import Mathlib
import MPCClean.PsiOneLimit
import MPCClean.DigammaBound
import MPCClean.LandauLemma
import MPCClean.SVSmooth

/-!
# Angle 13 step 49, SV2a (run 58): the exact explicit formula for `ψ₁` under RH

`PsiOneExplicitStatement` (run 42; a theorem since run 51) keeps only `|ψ₁(x) - x²/2 + Z(x)| ≤ Cx`.
Differenced at step `h`, an `O(x)` error costs `O(x/h)`, too much for the Saffari–Vaughan bound
(run 58's SV2). This file keeps the left edge as an integral:

* `perronEdges x (-1/2) T` is the horizontal part `perronHoriz x T` plus the left edge
  `∫_{-T}^{T} h_x(-1/2 + iy) dy` (`perronEdges_eq_horiz_add`, by definition).
* At the good heights of `exists_good_height`, under RH,
  `‖(x/2π) perronHoriz x T‖ ≤ K₂ (3 + 9/c) x³/T₀` for some `T ∈ [T₀, T₀ + 1]` with
  `ζ(1/2 + iT) ≠ 0` (`perronHoriz_good_height`, from run 49's `horizEdges_le`, run 51's
  `landauLemma_holds` and run 50's `edgeErr_div_le`).
* **SV2a** (`psiOne_exact`, under RH): for zero data `Γ`, `x ≥ 2` and `Z` the limit of
  `psiOneZeroSum (Γ T) x`,
  `ψ₁(x) = x²/2 - x ζ'(0)/ζ(0) - Z + (x/2π) ∫_ℝ h_x(-1/2 + iy) dy`,
  along good heights `T_n → ∞`: the truncation error `x³ perronSum/(πT_n)` (run 46) and the horizontal
  part tend to `0`, and `∫_{-T_n}^{T_n} → ∫_ℝ` by integrability (`leftEdge_holds`, run 48). Real form:
  `ψ₁(x) = x²/2 - κx - Z + R(x)` with `κ = Re(ζ'(0)/ζ(0))` and `R = psiOneLeftR`
  (`psiOne_exact_re`).
* **SV2 under RH** (`sv_delta_bounds_rh`): run 58's `sv_delta_bounds` with these `κ`, `Z`, `R`.
* The differenced zero sum is the limit of the finite sums of `svDplus_zeroSum`
  (`tendsto_svDplus_zeroSum`, `tendsto_svDminus_zeroSum`).

Classical (Ingham, *The Distribution of Prime Numbers*, ch. IV, Thm 28; Davenport ch. 17), only
formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology MeasureTheory
open Complex (I)
open scoped Real

namespace MPCClean

/-- The horizontal part of `perronEdges x (-1/2) T`:
`i (∫_{-1/2}^{2} h_x(σ - iT) dσ - ∫_{-1/2}^{2} h_x(σ + iT) dσ)`. -/
noncomputable def perronHoriz (x T : ℝ) : ℂ :=
  I * ((∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      ∫ σ : ℝ in (-1 / 2)..2, perronH x ((σ : ℂ) + (T : ℂ) * I))

theorem perronEdges_eq_horiz_add (x T : ℝ) :
    perronEdges x (-1 / 2) T = perronHoriz x T + ∫ y : ℝ in (-T)..T, perronH x (leftPt y) := rfl

/-- **The horizontal part at good heights**, under RH: there are `K₂ ≥ 0`, `c > 0` such that for
`x ≥ 1`, `T₀ ≥ 4` some `T ∈ [T₀, T₀ + 1]` has `ζ(1/2 + iT) ≠ 0` and
`‖(x/2π) perronHoriz x T‖ ≤ K₂ (3 + 9/c) x³/T₀`. -/
theorem perronHoriz_good_height (hRH : RiemannHypothesis) :
    ∃ K₂ c : ℝ, 0 ≤ K₂ ∧ 0 < c ∧ ∀ x T₀ : ℝ, 1 ≤ x → 4 ≤ T₀ →
      ∃ T ∈ Set.Icc T₀ (T₀ + 1), riemannZeta (critPt T) ≠ 0 ∧
        ‖(x : ℂ) / (2 * π) * perronHoriz x T‖ ≤ K₂ * (3 + 9 / c) * x ^ 3 / T₀ := by
  obtain ⟨K, hK0, hK⟩ := horizEdges_le landauLemma_holds hRH
  obtain ⟨c, hc, hgood⟩ := exists_good_height
  have hpi := Real.pi_pos
  have hK2 : 0 ≤ 5 * K / (2 * π) := div_nonneg (by linarith) (by linarith)
  refine ⟨5 * K / (2 * π), c, hK2, hc, fun x T₀ hx hT₀ => ?_⟩
  obtain ⟨T, hT, hfar⟩ := hgood T₀ (by linarith)
  have hlog : 0 < Real.log (T₀ + 3) := Real.log_pos (by linarith)
  have hε : 0 < c / Real.log (T₀ + 3) := div_pos hc hlog
  refine ⟨T, hT, good_height_ne_zero hc (by linarith) hfar, ?_⟩
  have hh := hK x T (c / Real.log (T₀ + 3)) hx (by linarith [hT.1]) hε hfar
  rw [one_div_div] at hh
  have hh' : ‖perronHoriz x T‖ ≤
      5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T + 2) * x ^ 2 / T ^ 2 := hh
  have hx0 : 0 ≤ x := by linarith
  have hxc : (x : ℂ) / (2 * π) = ((x / (2 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  have hxn : ‖(x : ℂ) / (2 * π)‖ = x / (2 * π) := by
    rw [hxc, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0 (by linarith))]
  have hT0pos : 0 < T₀ := by linarith
  have hlT : Real.log (T + 2) ≤ Real.log (T₀ + 3) :=
    Real.log_le_log (by linarith [hT.1]) (by linarith [hT.2])
  have hq0 : 0 ≤ Real.log (T₀ + 3) / c := div_nonneg hlog.le hc.le
  have hA : 0 ≤ 5 * K * (1 + Real.log (T₀ + 3) / c) := mul_nonneg (by linarith) (by linarith)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hT₀2 : 0 < T₀ ^ 2 := pow_pos hT0pos 2
  have hTT : T₀ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hT0pos.le hT.1 2
  have hnum : 0 ≤ 5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 :=
    mul_nonneg (mul_nonneg hA hlog.le) hx2
  have s1 : 5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T + 2) * x ^ 2 / T ^ 2 ≤
      5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 / T ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlT hA) hx2) (sq_nonneg T)
  have s2 : 5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 / T ^ 2 ≤
      5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 / T₀ ^ 2 :=
    div_le_div_of_nonneg_left hnum hT₀2 hTT
  have hxpi : 0 ≤ x / (2 * π) := div_nonneg hx0 (by linarith)
  have s3 := edgeErr_div_le hT₀ hc hK2 hx0
  have e : x / (2 * π) *
      (5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 / T₀ ^ 2) =
      5 * K / (2 * π) * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T₀ ^ 2 := by
    ring
  rw [norm_mul, hxn]
  calc x / (2 * π) * ‖perronHoriz x T‖
      ≤ x / (2 * π) *
          (5 * K * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 2 / T₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (hh'.trans (s1.trans s2)) hxpi
    _ = 5 * K / (2 * π) * (1 + Real.log (T₀ + 3) / c) * Real.log (T₀ + 3) * x ^ 3 / T₀ ^ 2 := e
    _ ≤ 5 * K / (2 * π) * (3 + 9 / c) * x ^ 3 / T₀ := s3

/-- **SV2a, the exact explicit formula for `ψ₁`**, under RH: for zero data `Γ`, `x ≥ 2` and `Z` the
limit of the truncations `psiOneZeroSum (Γ T) x`,
`ψ₁(x) = x²/2 - x ζ'(0)/ζ(0) - Z + (x/2π) ∫_ℝ h_x(-1/2 + iy) dy`. -/
theorem psiOne_exact (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {x Z : ℝ} (hx : 2 ≤ x)
    (hZ : Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 Z)) :
    (psiOne x : ℂ) = (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) - (Z : ℂ) +
      (x : ℂ) / (2 * π) * ∫ y : ℝ, perronH x (leftPt y) := by
  obtain ⟨K₂, c, hK₂, hc, hH⟩ := perronHoriz_good_height hRH
  obtain ⟨KL, hKL⟩ := leftEdge_holds
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hint := (hKL x hx0).1
  have hgood : ∀ n : ℕ, ∃ T ∈ Set.Icc ((n : ℝ) + 4) ((n : ℝ) + 4 + 1),
      riemannZeta (critPt T) ≠ 0 ∧
        ‖(x : ℂ) / (2 * π) * perronHoriz x T‖ ≤ K₂ * (3 + 9 / c) * x ^ 3 / ((n : ℝ) + 4) :=
    fun n => hH x ((n : ℝ) + 4) hx1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  choose T hTI hTz hTH using hgood
  have hT0 : ∀ n : ℕ, 0 < T n := fun n => by
    linarith [(hTI n).1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hTtend : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [(hTI n).1]) tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  -- the truncated formula, at the heights `T n`
  have hF1 : Tendsto (fun n : ℕ => (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) -
      (psiOneZeroSum (Γ (T n)) x : ℂ) + (x : ℂ) / (2 * π) * perronEdges x (-1 / 2) (T n))
      atTop (𝓝 (psiOne x : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => x ^ 3 * perronSum / π / T n) atTop (𝓝 0) :=
      hTtend.const_div_atTop _
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev, div_div]
    exact psiOne_explicit_trunc hRH hx0 (hT0 n) (hΓ (T n)) (hTz n)
  -- the limit of each piece
  have hc0 : Tendsto (fun _ : ℕ => (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0))
      atTop (𝓝 ((x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0))) :=
    tendsto_const_nhds
  have hZc : Tendsto (fun n : ℕ => (psiOneZeroSum (Γ (T n)) x : ℂ)) atTop (𝓝 (Z : ℂ)) :=
    (Complex.continuous_ofReal.tendsto Z).comp (hZ.comp hTtend)
  have hHo : Tendsto (fun n : ℕ => (x : ℂ) / (2 * π) * perronHoriz x (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm hTH (hN.const_div_atTop _)
  have hLe : Tendsto (fun n : ℕ => ∫ y : ℝ in (-(T n))..(T n), perronH x (leftPt y)) atTop
      (𝓝 (∫ y : ℝ, perronH x (leftPt y))) :=
    intervalIntegral_tendsto_integral hint (tendsto_neg_atTop_atBot.comp hTtend) hTtend
  have hF2 : Tendsto (fun n : ℕ => (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) -
      (psiOneZeroSum (Γ (T n)) x : ℂ) + (x : ℂ) / (2 * π) * perronEdges x (-1 / 2) (T n))
      atTop (𝓝 (((x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) - (Z : ℂ)) +
        (0 + (x : ℂ) / (2 * π) * ∫ y : ℝ, perronH x (leftPt y)))) := by
    have h := (hc0.sub hZc).add (hHo.add (hLe.const_mul ((x : ℂ) / (2 * π))))
    refine h.congr (fun n => ?_)
    rw [perronEdges_eq_horiz_add]
    ring
  have h := tendsto_nhds_unique hF1 hF2
  rw [h]
  ring

/-- `R(x) = Re((x/2π) ∫_ℝ h_x(-1/2 + iy) dy)`, the left-edge part of the exact formula. -/
noncomputable def psiOneLeftR (x : ℝ) : ℝ :=
  ((x : ℂ) / (2 * π) * ∫ y : ℝ, perronH x (leftPt y)).re

/-- **SV2a, real form**, under RH: `ψ₁(x) = x²/2 - κx - Z + R(x)` with `κ = Re(ζ'(0)/ζ(0))` and
`R = psiOneLeftR`, for `x ≥ 2`. -/
theorem psiOne_exact_re (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {x Z : ℝ} (hx : 2 ≤ x)
    (hZ : Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 Z)) :
    psiOne x = x ^ 2 / 2 - (deriv riemannZeta 0 / riemannZeta 0).re * x - Z + psiOneLeftR x := by
  have h := psiOne_exact hRH hΓ hx hZ
  have h' : (psiOne x : ℂ) = ((x ^ 2 / 2 - Z : ℝ) : ℂ) - (x : ℂ) *
      (deriv riemannZeta 0 / riemannZeta 0) +
      (x : ℂ) / (2 * π) * ∫ y : ℝ, perronH x (leftPt y) := by
    rw [h]
    push_cast
    ring
  have h2 := congrArg Complex.re h'
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h2
  unfold psiOneLeftR
  linarith

/-- **SV2 under RH.** For zero data `Γ` and `Z x` the limit of `psiOneZeroSum (Γ T) x` for every
`x ≥ 2`: with `κ = Re(ζ'(0)/ζ(0))`, `R = psiOneLeftR`, `Δ(y) = ψ((1+δ)y) - ψ(y) - δy`, `δ ≥ 0`,
`ε > 0`, `y > 0` and `(1 - ε)y ≥ 2`: `-εy - D₋Z + D₋R ≤ Δ(y) ≤ εy - D₊Z + D₊R`. -/
theorem sv_delta_bounds_rh (hRH : RiemannHypothesis) {Γ : ℝ → Multiset ℝ}
    (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)))
    {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y ≤
        ε * y - svDplus Z δ ε y + svDplus psiOneLeftR δ ε y ∧
      -(ε * y) - svDminus Z δ ε y + svDminus psiOneLeftR δ ε y ≤
        Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y :=
  sv_delta_bounds (κ := (deriv riemannZeta 0 / riemannZeta 0).re)
    (fun x hx => psiOne_exact_re hRH hΓ hx (hZ x hx)) hδ hε hy h2

/-- The differenced full zero sum is the limit of the differenced truncations:
`∑_{γ∈Γ T} 2 Re(y^ρ c⁺_γ) → svDplus Z δ ε y`. -/
theorem tendsto_svDplus_zeroSum {Γ : ℝ → Multiset ℝ} {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)))
    {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Tendsto (fun T : ℝ =>
      ((Γ T).map fun γ => 2 * ((y : ℂ) ^ (critPt γ) * svCoefPlus γ δ ε).re).sum)
      atTop (𝓝 (svDplus Z δ ε y)) := by
  have hεy : 0 < ε * y := mul_pos hε0 hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ + ε) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ) * y := by nlinarith
  have p3 : 2 ≤ y := by nlinarith
  have h := ((((hZ _ p1).sub (hZ _ p2)).sub (hZ _ p3)).add (hZ _ h2)).div_const (ε * y)
  refine h.congr (fun T => ?_)
  rw [← svDplus_zeroSum (Γ T) hδ hε0 hε1 hy]
  rfl

/-- The same for `svDminus`. -/
theorem tendsto_svDminus_zeroSum {Γ : ℝ → Multiset ℝ} {Z : ℝ → ℝ}
    (hZ : ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => psiOneZeroSum (Γ T) x) atTop (𝓝 (Z x)))
    {δ ε y : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hy : 0 < y) (h2 : 2 ≤ (1 - ε) * y) :
    Tendsto (fun T : ℝ =>
      ((Γ T).map fun γ => 2 * ((y : ℂ) ^ (critPt γ) * svCoefMinus γ δ ε).re).sum)
      atTop (𝓝 (svDminus Z δ ε y)) := by
  have hεy : 0 < ε * y := mul_pos hε0 hy
  have hδy : 0 ≤ δ * y := mul_nonneg hδ hy.le
  have p1 : 2 ≤ (1 + δ) * y := by nlinarith
  have p2 : 2 ≤ (1 + δ - ε) * y := by nlinarith
  have p3 : 2 ≤ (1 + ε) * y := by nlinarith
  have p4 : 2 ≤ y := by nlinarith
  have h := ((((hZ _ p1).sub (hZ _ p2)).sub (hZ _ p3)).add (hZ _ p4)).div_const (ε * y)
  refine h.congr (fun T => ?_)
  rw [← svDminus_zeroSum (Γ T) hδ hε0 hε1 hy]
  rfl

end MPCClean

#print axioms MPCClean.perronEdges_eq_horiz_add
#print axioms MPCClean.perronHoriz_good_height
#print axioms MPCClean.psiOne_exact
#print axioms MPCClean.psiOne_exact_re
#print axioms MPCClean.sv_delta_bounds_rh
#print axioms MPCClean.tendsto_svDplus_zeroSum
#print axioms MPCClean.tendsto_svDminus_zeroSum
