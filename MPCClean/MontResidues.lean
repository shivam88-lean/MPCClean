import Mathlib
import MPCClean.MontLeftEdge
import MPCClean.PsiOneLeftEdge
import MPCClean.MontgomeryInputs

/-!
# Angle 13 step 44 (run 54): E3, the residues of Montgomery's integrand on the rectangle

`MontPerron.lean` (run 52) writes `2π ∑ Λ(n) a(n/x) n^{-it}` as `∫_ℝ h(5/4 + iy) dy` with
`h(s) = (-ζ'/ζ)(s + it) x^s K(s)` (`montH`, `K = montK`), and `MontLeftEdge.lean` (run 53) bounds
`h` on the left lines `Re s = σ_k = -(2k + 1)`. This file computes the closed contour: the residue
theorem for `h` on `[σ_k, 5/4] × [-T - t, T - t]`.

Work in `w = s + it`: `h(s) = g(s + it)` with `g(w) = (-ζ'/ζ)(w) φ(w)`, `φ(w) = x^{w - it} K(w - it)`
(`montG`, `montPhi`, `montH_eq_montG`), and the rectangle moves to `[σ_k, 5/4] × [-T, T]`
(`rectBdry_comp_add_mul_I`).

* **Poles and principal parts of `g`** (`x > 0`). At `w = 1`, residue `φ(1)`
  (`montG_sub_isBigO_at_one`); at every `ρ ≠ 1` with `ρ ≠ -1/2 + it` and `Re ρ < 3/2`, residue
  `-m_ρ φ(ρ)`, `m_ρ = analyticOrderNatAt ζ ρ` (`montG_sub_isBigO_at_ne`); at `w₀ = -1/2 + it`
  (`leftPt t`), the pole of `K(w - it)`, residue `(-ζ'/ζ)(w₀) x^{-1/2}`, because
  `g(w) = (w - w₀)⁻¹ ψ₀(w)` with `ψ₀(w₀) = (-ζ'/ζ)(w₀) x^{-1/2}` (`montG_eq_inv_mul`,
  `montG_sub_isBigO_at_leftPt`, `montPsi0_leftPt`). The other pole of `K(w - it)`, at
  `3/2 + it`, lies outside every rectangle used here.
* **The rectangle formula** (`rectBdry_montG`). For `a < -1/2`, `1 < b < 3/2`, `c < min(0, t)`,
  `max(0, t) < d` and a finite set `Z` of interior points (none equal to `1` or `w₀`) holding every
  zero of `ζ` in the closed rectangle:
  `∮ g = 2πi (φ(1) + ψ₀(w₀) - ∑_{ρ∈Z} m_ρ φ(ρ))`.
* **The zero set under RH** (`rectBdry_montG_zeros`, `rectBdry_montH_zeros`). For `|t| < T`,
  `ζ(1/2 + iT) ≠ 0` and zero data `Γ` at height `T`, take `Z` = run 46's `zeroSet Γ` together with
  the trivial zeros `-2, …, -2k` (`trivZeroSet`). The nontrivial part of the residue sum is
  `2 x^{1/2 - it} zeroCauchySum Γ x t`, the zero sum of `ExplicitFormulaLemmaStatement`
  (`sum_zeroSet_montPhi`, from `φ(1/2 + iγ) = 2 x^{1/2 - it} x^{iγ}/(1 + (t - γ)²)`), and
  `φ(1) = 2 x^{1 - it}/((1/2 + it)(3/2 - it))` is its main term (`montPhi_one`). So
  `∮_{∂([σ_k, 5/4] × [-T - t, T - t])} h = 2πi · montResSum Γ x t k`, with
  `montResSum = 2x^{1-it}/((1/2+it)(3/2-it)) + (-ζ'/ζ)(-1/2+it) x^{-1/2}
    - 2x^{1/2-it} zeroCauchySum Γ x t - ∑_{j<k} m_{-2(j+1)} φ(-2(j+1))`.
* **The right edge** (`montRight_eq`). `∫_{-T-t}^{T-t} h(5/4 + iy) dy = 2π montResSum + i E`, where
  `E = montEdges x t k T` holds the two horizontal edges and the left edge exactly.

The trivial-zero multiplicities `m_{-2(j+1)}` are kept as `analyticOrderNatAt` values; that they are
`1` is not proved here. Everything here is classical (Montgomery 1973; Goldston's notes §3;
Davenport, *Multiplicative Number Theory*, ch. 17), only formalized. Nothing here bears on
`AvgPairHyp η`.
-/

open Filter Topology Asymptotics
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## The integrand in the variable `w = s + it` -/

/-- `φ(w) = x^{w - it} K(w - it)`. -/
noncomputable def montPhi (x t : ℝ) (w : ℂ) : ℂ :=
  (x : ℂ) ^ (w - (t : ℂ) * I) * montK (w - (t : ℂ) * I)

/-- `g(w) = (-ζ'/ζ)(w) φ(w)`, Montgomery's integrand in the variable `w = s + it`. -/
noncomputable def montG (x t : ℝ) (w : ℂ) : ℂ :=
  (-deriv riemannZeta w / riemannZeta w) * montPhi x t w

/-- `ψ₀(w) = (-ζ'/ζ)(w) x^{w - it} · 2/(3/2 - (w - it))`, so that `g(w) = (w - w₀)⁻¹ ψ₀(w)`. -/
noncomputable def montPsi0 (x t : ℝ) (w : ℂ) : ℂ :=
  (-deriv riemannZeta w / riemannZeta w) *
    ((x : ℂ) ^ (w - (t : ℂ) * I) * (2 / (3 / 2 - (w - (t : ℂ) * I))))

theorem montH_eq_montG (x t : ℝ) (s : ℂ) : montH x t s = montG x t (s + (t : ℂ) * I) := by
  unfold montH montG montPhi
  rw [show s + (t : ℂ) * I - (t : ℂ) * I = s by ring]

/-- Translating the integrand by `it` moves the rectangle down by `t`. -/
theorem rectBdry_comp_add_mul_I (f : ℂ → ℂ) (a b c d t : ℝ) :
    rectBdry (fun s => f (s + (t : ℂ) * I)) a b (c - t) (d - t) = rectBdry f a b c d := by
  have hh : ∀ e : ℝ, (∫ u : ℝ in a..b, f ((u : ℂ) + ((e - t : ℝ) : ℂ) * I + (t : ℂ) * I)) =
      ∫ u : ℝ in a..b, f ((u : ℂ) + (e : ℂ) * I) := fun e =>
    intervalIntegral.integral_congr fun u _ => congrArg f (by push_cast; ring)
  have hv : ∀ r : ℝ, (∫ y : ℝ in (c - t)..(d - t), f ((r : ℂ) + (y : ℂ) * I + (t : ℂ) * I)) =
      ∫ y : ℝ in c..d, f ((r : ℂ) + (y : ℂ) * I) := by
    intro r
    have h1 : (∫ y : ℝ in (c - t)..(d - t), f ((r : ℂ) + ((y + t : ℝ) : ℂ) * I)) =
        ∫ y : ℝ in (c - t + t)..(d - t + t), f ((r : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_comp_add_right (fun z : ℝ => f ((r : ℂ) + (z : ℂ) * I)) t
    rw [sub_add_cancel, sub_add_cancel] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun y _ => congrArg f (by push_cast; ring)
  simp only [rectBdry]
  rw [hh c, hh d, hv b, hv a]

/-! ## Real parts and nonvanishing denominators -/

theorem re_sub_mul_I (w : ℂ) (t : ℝ) : (w - (t : ℂ) * I).re = w.re := by simp

theorem re_three_halves_sub (s : ℂ) : (3 / 2 - s).re = 3 / 2 - s.re := by
  have h : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  rw [Complex.sub_re, h]

/-- `w - it + 1/2 = w - w₀` with `w₀ = -1/2 + it = leftPt t`. -/
theorem sub_mul_I_add_half (w : ℂ) (t : ℝ) : w - (t : ℂ) * I + 1 / 2 = w - leftPt t := by
  simp only [leftPt]
  push_cast
  ring

theorem three_halves_sub_ne_zero (t : ℝ) {w : ℂ} (hw : w.re < 3 / 2) :
    3 / 2 - (w - (t : ℂ) * I) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [re_three_halves_sub, re_sub_mul_I, Complex.zero_re] at h'
  linarith

theorem differentiableAt_montK {s : ℂ} (h1 : s + 1 / 2 ≠ 0) (h2 : 3 / 2 - s ≠ 0) :
    DifferentiableAt ℂ montK s := by
  have hd : DifferentiableAt ℂ (fun s : ℂ => (s + 1 / 2) * (3 / 2 - s)) s :=
    (differentiableAt_id.add_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
  exact (differentiableAt_const (2 : ℂ)).div hd (mul_ne_zero h1 h2)

theorem differentiableAt_montPhi {x : ℝ} (hx : 0 < x) (t : ℝ) {w : ℂ}
    (h1 : w - (t : ℂ) * I + 1 / 2 ≠ 0) (h2 : 3 / 2 - (w - (t : ℂ) * I) ≠ 0) :
    DifferentiableAt ℂ (montPhi x t) w := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - (t : ℂ) * I) w :=
    differentiableAt_id.sub_const _
  have hd : DifferentiableAt ℂ
      (fun w : ℂ => (w - (t : ℂ) * I + 1 / 2) * (3 / 2 - (w - (t : ℂ) * I))) w :=
    (hsub.add_const _).mul ((differentiableAt_const _).sub hsub)
  have hK : DifferentiableAt ℂ (fun w : ℂ => montK (w - (t : ℂ) * I)) w :=
    (differentiableAt_const (2 : ℂ)).div hd (mul_ne_zero h1 h2)
  exact (hsub.const_cpow (Or.inl hxc)).mul hK

/-- `g` is differentiable at every `w ∉ {1, w₀}` with `ζ(w) ≠ 0` and `Re w < 3/2`. -/
theorem differentiableAt_montG {x : ℝ} (hx : 0 < x) (t : ℝ) {w : ℂ} (hw1 : w ≠ 1)
    (hz : riemannZeta w ≠ 0) (hw0 : w ≠ leftPt t) (hw2 : w.re < 3 / 2) :
    DifferentiableAt ℂ (montG x t) w :=
  (differentiableAt_negLogDeriv_zeta hw1 hz).mul
    (differentiableAt_montPhi hx t (by rw [sub_mul_I_add_half]; exact sub_ne_zero.mpr hw0)
      (three_halves_sub_ne_zero t hw2))

theorem differentiableAt_montPsi0 {x : ℝ} (hx : 0 < x) (t : ℝ) :
    DifferentiableAt ℂ (montPsi0 x t) (leftPt t) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - (t : ℂ) * I) (leftPt t) :=
    differentiableAt_id.sub_const _
  have hre : (leftPt t).re < 3 / 2 := by
    rw [leftPt_re]
    norm_num
  have hden : DifferentiableAt ℂ (fun w : ℂ => 2 / (3 / 2 - (w - (t : ℂ) * I))) (leftPt t) :=
    (differentiableAt_const (2 : ℂ)).div ((differentiableAt_const _).sub hsub)
      (three_halves_sub_ne_zero t hre)
  exact (differentiableAt_negLogDeriv_zeta (leftPt_ne_one t) (riemannZeta_leftPt_ne_zero t)).mul
    ((hsub.const_cpow (Or.inl hxc)).mul hden)

/-! ## Principal parts of `g` -/

/-- **Residue of `g` at `1`:** `g(w) - φ(1)/(w - 1)` is bounded near `1`. -/
theorem montG_sub_isBigO_at_one {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (fun w => montG x t w - montPhi x t 1 * (w - 1)⁻¹) =O[𝓝[≠] 1] (fun _ => (1 : ℂ)) := by
  have hφ : DifferentiableAt ℂ (montPhi x t) 1 :=
    differentiableAt_montPhi hx t
      (by rw [sub_mul_I_add_half]; exact sub_ne_zero.mpr (leftPt_ne_one t).symm)
      (three_halves_sub_ne_zero t (by norm_num))
  have h := mul_sub_isBigO_of_isBigO (f := fun s => -deriv riemannZeta s / riemannZeta s)
    (R := 1) hφ (negLogDeriv_riemannZeta_sub_isBigO_one.congr_left fun s => by simp only [one_mul])
  refine h.congr_left fun s => ?_
  simp only [montG]
  ring

/-- **Residue of `g` at a point `ρ ≠ 1, w₀` with `Re ρ < 3/2`:** with `m = analyticOrderNatAt ζ ρ`,
`g(w) - (-m φ(ρ))/(w - ρ)` is bounded near `ρ` (`m = 0` if `ζ(ρ) ≠ 0`). -/
theorem montG_sub_isBigO_at_ne {x : ℝ} (hx : 0 < x) (t : ℝ) {ρ : ℂ} (h1 : ρ ≠ 1)
    (h0 : ρ ≠ leftPt t) (h2 : ρ.re < 3 / 2) :
    (fun w => montG x t w - (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * montPhi x t ρ *
      (w - ρ)⁻¹) =O[𝓝[≠] ρ] (fun _ => (1 : ℂ)) :=
  mul_sub_isBigO_of_isBigO (f := fun s => -deriv riemannZeta s / riemannZeta s)
    (φ := montPhi x t)
    (differentiableAt_montPhi hx t (by rw [sub_mul_I_add_half]; exact sub_ne_zero.mpr h0)
      (three_halves_sub_ne_zero t h2))
    (negLogDeriv_riemannZeta_sub_isBigO h1)

/-- `g(w) = (w - w₀)⁻¹ ψ₀(w)` for every `w` (both sides are `0` at `w₀`). -/
theorem montG_eq_inv_mul (x t : ℝ) (w : ℂ) :
    montG x t w = (w - leftPt t)⁻¹ * montPsi0 x t w := by
  simp only [montG, montPhi, montK, montPsi0]
  rw [← sub_mul_I_add_half]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Residue of `g` at `w₀ = -1/2 + it`**, the pole of `K(w - it)`: `g(w) - ψ₀(w₀)/(w - w₀)` is
bounded near `w₀`. -/
theorem montG_sub_isBigO_at_leftPt {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (fun w => montG x t w - montPsi0 x t (leftPt t) * (w - leftPt t)⁻¹) =O[𝓝[≠] (leftPt t)]
      (fun _ => (1 : ℂ)) := by
  have hf : (fun w : ℂ => (w - leftPt t)⁻¹ - 1 * (w - leftPt t)⁻¹) =O[𝓝[≠] (leftPt t)]
      (fun _ => (1 : ℂ)) := by
    refine (isBigO_zero (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] (leftPt t))).congr_left fun w => ?_
    ring
  have h := mul_sub_isBigO_of_isBigO (f := fun w : ℂ => (w - leftPt t)⁻¹)
    (differentiableAt_montPsi0 hx t) hf
  refine h.congr_left fun w => ?_
  show (w - leftPt t)⁻¹ * montPsi0 x t w - 1 * montPsi0 x t (leftPt t) * (w - leftPt t)⁻¹ = _
  rw [montG_eq_inv_mul]
  ring

/-- `ψ₀(w₀) = (-ζ'/ζ)(-1/2 + it) x^{-1/2}`. -/
theorem montPsi0_leftPt {x : ℝ} (hx : 0 < x) (t : ℝ) :
    montPsi0 x t (leftPt t) = (-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) *
      ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have e : leftPt t - (t : ℂ) * I = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    simp only [leftPt]
    push_cast
    ring
  have e2 : (2 : ℂ) / (3 / 2 - ((-(1 / 2 : ℝ) : ℝ) : ℂ)) = 1 := by norm_num
  rw [montPsi0, e, e2, mul_one, ← Complex.ofReal_cpow hx.le]

/-- `φ(1) = 2 x^{1 - it}/((1/2 + it)(3/2 - it))`, the main term of `ExplicitFormulaLemmaStatement`. -/
theorem montPhi_one (x t : ℝ) : montPhi x t 1 = 2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I) /
    (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I)) := by
  have e : ((1 : ℂ) - (t : ℂ) * I + 1 / 2) * (3 / 2 - ((1 : ℂ) - (t : ℂ) * I)) =
      ((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I) := by ring
  rw [montPhi, montK, e]
  ring

/-! ## The rectangle formula for `g` -/

/-- The residues of `g` used by the rectangle formula. -/
noncomputable def montRes (x t : ℝ) (p : ℂ) : ℂ :=
  if p = 1 then montPhi x t 1
  else if p = leftPt t then montPsi0 x t (leftPt t)
  else (-(analyticOrderNatAt riemannZeta p : ℂ)) * montPhi x t p

/-- **The rectangle formula for `g`.** Let `x > 0`, `a < -1/2`, `1 < b < 3/2`, `c < 0 < d` and
`c < t < d`, and let `Z` be a finite set of points strictly inside `[a, b] × [c, d]`, none equal to
`1` or `w₀ = -1/2 + it`, containing every zero of `ζ` in the closed rectangle. Then
`∮ g = 2πi (φ(1) + ψ₀(w₀) - ∑_{ρ∈Z} m_ρ φ(ρ))`, `m_ρ = analyticOrderNatAt ζ ρ`. -/
theorem rectBdry_montG {x a b c d t : ℝ} (hx : 0 < x) (ha : a < -1 / 2) (hb1 : 1 < b)
    (hb2 : b < 3 / 2) (hc0 : c < 0) (hd0 : 0 < d) (hct : c < t) (htd : t < d) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d)
    (hZ1 : ∀ ρ ∈ Z, ρ ≠ 1 ∧ ρ ≠ leftPt t)
    (hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ≠ 1 →
      riemannZeta s = 0 → s ∈ Z) :
    rectBdry (montG x t) a b c d = 2 * π * I * (montPhi x t 1 + montPsi0 x t (leftPt t) +
      ∑ ρ ∈ Z, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * montPhi x t ρ) := by
  classical
  have h1Z : (1 : ℂ) ∉ Z := fun h => (hZ1 1 h).1 rfl
  have h0Z : leftPt t ∉ Z := fun h => (hZ1 _ h).2 rfl
  have hne : (1 : ℂ) ≠ leftPt t := (leftPt_ne_one t).symm
  have h10 : (1 : ℂ) ∉ insert (leftPt t) Z := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hne, h1Z⟩
  have hre_le : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s.re ≤ b := by
    intro s hs
    have h := (Complex.mem_reProdIm.mp hs).1
    rw [Set.uIcc_of_le (by linarith)] at h
    exact h.2
  have hPin : ∀ p ∈ insert (1 : ℂ) (insert (leftPt t) Z),
      a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.one_re, Complex.one_im] <;> linarith
    rcases Finset.mem_insert.mp hp' with rfl | hpZ
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [leftPt_re, leftPt_im] <;> linarith
    · exact hZ p hpZ
  have hdf : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d),
      s ∉ insert (1 : ℂ) (insert (leftPt t) Z) → DifferentiableAt ℂ (montG x t) s := by
    intro s hs hsP
    have hs1 : s ≠ 1 := fun h => hsP (by rw [h]; exact Finset.mem_insert_self 1 _)
    have hs0 : s ≠ leftPt t := fun h => hsP (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ Z))
    have hsZ : s ∉ Z := fun h => hsP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hz : riemannZeta s ≠ 0 := fun h => hsZ (hzeros s hs hs1 h)
    exact differentiableAt_montG hx t hs1 hz hs0 (by linarith [hre_le s hs])
  have hpp : ∀ p ∈ insert (1 : ℂ) (insert (leftPt t) Z),
      (fun s => montG x t s - montRes x t p * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rw [montRes, if_pos rfl]
      exact montG_sub_isBigO_at_one hx t
    rcases Finset.mem_insert.mp hp' with rfl | hpZ
    · rw [montRes, if_neg (fun h => hne h.symm), if_pos rfl]
      exact montG_sub_isBigO_at_leftPt hx t
    · rw [montRes, if_neg (hZ1 p hpZ).1, if_neg (hZ1 p hpZ).2]
      exact montG_sub_isBigO_at_ne hx t (hZ1 p hpZ).1 (hZ1 p hpZ).2
        (by linarith [(hZ p hpZ).2.1])
  rw [rectBdry_residues_of_isBigO _ _ hPin hdf hpp, Finset.sum_insert h10, Finset.sum_insert h0Z]
  have hsumZ : ∑ ρ ∈ Z, montRes x t ρ =
      ∑ ρ ∈ Z, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * montPhi x t ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [montRes, if_neg (hZ1 ρ hρ).1, if_neg (hZ1 ρ hρ).2]
  have hR1 : montRes x t 1 = montPhi x t 1 := by rw [montRes, if_pos rfl]
  have hR0 : montRes x t (leftPt t) = montPsi0 x t (leftPt t) := by
    rw [montRes, if_neg (fun h => hne h.symm), if_pos rfl]
  rw [hsumZ, hR1, hR0]
  ring

/-! ## The zero sum -/

/-- `x^{iγ}` as a complex power. -/
theorem xPowI_eq_cpow {x : ℝ} (hx : 0 < x) (γ : ℝ) : xPowI x γ = (x : ℂ) ^ ((γ : ℂ) * I) := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [xPowI, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  ring

/-- `K(1/2 + iu) = 2/(1 + u²)`. -/
theorem montK_crit (u : ℝ) : montK ((1 / 2 : ℂ) + (u : ℂ) * I) = 2 / (((1 + u ^ 2 : ℝ)) : ℂ) := by
  have h : ((1 / 2 : ℂ) + (u : ℂ) * I + 1 / 2) * (3 / 2 - ((1 / 2 : ℂ) + (u : ℂ) * I)) =
      (((1 + u ^ 2 : ℝ)) : ℂ) := by
    push_cast
    linear_combination (-(u : ℂ) ^ 2) * Complex.I_sq
  rw [montK, h]

theorem critPt_sub_mul_I (γ t : ℝ) :
    critPt γ - (t : ℂ) * I = (1 / 2 : ℂ) + ((γ - t : ℝ) : ℂ) * I := by
  simp only [critPt]
  push_cast
  ring

/-- `φ(1/2 + iγ) = 2 x^{1/2 - it} x^{iγ}/(1 + (t - γ)²)`. -/
theorem montPhi_critPt {x : ℝ} (hx : 0 < x) (t γ : ℝ) :
    montPhi x t (critPt γ) = 2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) *
      (xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ)) := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have e1 : (1 / 2 : ℂ) + ((γ - t : ℝ) : ℂ) * I = ((1 / 2 : ℂ) - (t : ℂ) * I) + (γ : ℂ) * I := by
    push_cast
    ring
  have e2 : (1 + (γ - t) ^ 2 : ℝ) = 1 + (t - γ) ^ 2 := by ring
  rw [montPhi, critPt_sub_mul_I, montK_crit, e2, e1, Complex.cpow_add _ _ hne,
    ← xPowI_eq_cpow hx]
  ring

/-- **The nontrivial residue sum is Montgomery's zero sum.** For `x > 0` and zero data `Γ` at
height `T`: `∑_{ρ ∈ zeroSet Γ} m_ρ φ(ρ) = 2 x^{1/2 - it} zeroCauchySum Γ x t`. -/
theorem sum_zeroSet_montPhi [DecidableEq ℂ] {T x t : ℝ} (hx : 0 < x) {Γ : Multiset ℝ}
    (hΓ : IsCriticalOrdinates T Γ) :
    ∑ ρ ∈ zeroSet Γ, (analyticOrderNatAt riemannZeta ρ : ℂ) * montPhi x t ρ =
      2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * zeroCauchySum Γ x t := by
  have hmem : ∀ γ ∈ Γ.toFinset, 0 < γ ∧ γ ≤ T := fun γ hγ => by
    obtain ⟨h0, h1, _⟩ := (mem_of_isCriticalOrdinates hΓ).mp (Multiset.mem_toFinset.mp hγ)
    exact ⟨h0, h1⟩
  have hdisj : Disjoint (Γ.toFinset.image critPt) (Γ.toFinset.image fun γ => critPt (-γ)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨γ', hγ', h⟩ := Finset.mem_image.mp hz2
    have h' := congrArg Complex.im h
    simp only [critPt_im] at h'
    linarith [(hmem γ hγ).1, (hmem γ' hγ').1]
  have hinj2 : Set.InjOn (fun γ => critPt (-γ)) (Γ.toFinset : Set ℝ) := fun a _ b _ h =>
    neg_injective (critPt_injective h)
  unfold zeroSet
  rw [Finset.sum_union hdisj, Finset.sum_image critPt_injective.injOn, Finset.sum_image hinj2,
    ← Finset.sum_add_distrib, zeroCauchySum, Finset.sum_multiset_map_count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [analyticOrderNatAt_critPt_neg, montPhi_critPt hx, montPhi_critPt hx, sub_neg_eq_add, hΓ γ,
    critOrder, if_pos (hmem γ hγ), nsmul_eq_mul]
  ring

/-! ## The trivial zeros -/

/-- The trivial zeros `-2, -4, …, -2k`. -/
noncomputable def trivZeroSet [DecidableEq ℂ] (k : ℕ) : Finset ℂ :=
  (Finset.range k).image fun j : ℕ => -2 * ((j : ℂ) + 1)

theorem trivZero_injective : Function.Injective fun j : ℕ => -2 * ((j : ℂ) + 1) := by
  intro i j h
  have h2 : (-2 : ℂ) ≠ 0 := by norm_num
  have h' : (i : ℂ) + 1 = (j : ℂ) + 1 := mul_left_cancel₀ h2 h
  exact_mod_cast add_right_cancel h'

theorem trivZero_eq (j : ℕ) : -2 * ((j : ℂ) + 1) = ((-2 * ((j : ℝ) + 1) : ℝ) : ℂ) := by
  push_cast
  ring

theorem trivZero_re (j : ℕ) : (-2 * ((j : ℂ) + 1)).re = -2 * ((j : ℝ) + 1) := by
  rw [trivZero_eq, Complex.ofReal_re]

theorem trivZero_im (j : ℕ) : (-2 * ((j : ℂ) + 1)).im = 0 := by
  rw [trivZero_eq, Complex.ofReal_im]

theorem sum_trivZeroSet_montRes [DecidableEq ℂ] (x t : ℝ) (k : ℕ) :
    ∑ ρ ∈ trivZeroSet k, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * montPhi x t ρ =
      -∑ j ∈ Finset.range k, (analyticOrderNatAt riemannZeta (-2 * ((j : ℂ) + 1)) : ℂ) *
        montPhi x t (-2 * ((j : ℂ) + 1)) := by
  rw [trivZeroSet, Finset.sum_image trivZero_injective.injOn, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The rectangle formula under RH -/

/-- The residue sum of `h` on `[σ_k, 5/4] × [-T - t, T - t]`:
`2x^{1-it}/((1/2+it)(3/2-it)) + (-ζ'/ζ)(-1/2+it) x^{-1/2} - 2x^{1/2-it} zeroCauchySum Γ x t
 - ∑_{j<k} m_{-2(j+1)} φ(-2(j+1))`. -/
noncomputable def montResSum (Γ : Multiset ℝ) (x t : ℝ) (k : ℕ) : ℂ :=
  2 * (x : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I) /
      (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) - (t : ℂ) * I))
    + (-deriv riemannZeta (leftPt t) / riemannZeta (leftPt t)) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    - 2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * zeroCauchySum Γ x t
    - ∑ j ∈ Finset.range k, (analyticOrderNatAt riemannZeta (-2 * ((j : ℂ) + 1)) : ℂ) *
        montPhi x t (-2 * ((j : ℂ) + 1))

/-- **E3 in the variable `w`, under RH.** For `x > 0`, `k ∈ ℕ`, `|t| < T`, `ζ(1/2 + iT) ≠ 0` and
zero data `Γ` at height `T`: `∮_{∂([σ_k, 5/4] × [-T, T])} g = 2πi · montResSum Γ x t k`. -/
theorem rectBdry_montG_zeros (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x t T : ℝ} (hx : 0 < x)
    (k : ℕ) (hT : |t| < T) (hΓ : IsCriticalOrdinates T Γ) (hTz : riemannZeta (critPt T) ≠ 0) :
    rectBdry (montG x t) (-(2 * (k : ℝ) + 1)) (5 / 4) (-T) T = 2 * π * I * montResSum Γ x t k := by
  classical
  have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg t) hT
  have htT : -T < t ∧ t < T := abs_lt.mp hT
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdisj : Disjoint (zeroSet Γ) (trivZeroSet k) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hre1 := (zeroSet_mem_box hΓ hTz h1).1
    obtain ⟨j, _, hjρ⟩ := Finset.mem_image.mp h2
    have hre2 : ρ.re = -2 * ((j : ℝ) + 1) := by
      rw [← hjρ]
      exact trivZero_re j
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hZ : ∀ ρ ∈ zeroSet Γ ∪ trivZeroSet k,
      -(2 * (k : ℝ) + 1) < ρ.re ∧ ρ.re < 5 / 4 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · obtain ⟨h1, h2, h3⟩ := zeroSet_mem_box hΓ hTz h
      refine ⟨?_, ?_, h2, h3⟩ <;> rw [h1] <;> linarith
    · obtain ⟨j, hj, hjρ⟩ := Finset.mem_image.mp h
      have hjk' : j + 1 ≤ k := Finset.mem_range.mp hj
      have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk'
      have hre : ρ.re = -2 * ((j : ℝ) + 1) := by
        rw [← hjρ]
        exact trivZero_re j
      have him : ρ.im = 0 := by
        rw [← hjρ]
        exact trivZero_im j
      have := Nat.cast_nonneg (α := ℝ) j
      rw [hre, him]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hZ1 : ∀ ρ ∈ zeroSet Γ ∪ trivZeroSet k, ρ ≠ 1 ∧ ρ ≠ leftPt t := by
    intro ρ hρ
    have hre : ρ.re = 1 / 2 ∨ ρ.re ≤ -2 := by
      rcases Finset.mem_union.mp hρ with h | h
      · exact Or.inl (zeroSet_mem_box hΓ hTz h).1
      · obtain ⟨j, _, hjρ⟩ := Finset.mem_image.mp h
        have hre' : ρ.re = -2 * ((j : ℝ) + 1) := by
          rw [← hjρ]
          exact trivZero_re j
        have := Nat.cast_nonneg (α := ℝ) j
        right
        linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, Complex.one_re] at hre
      norm_num at hre
    · rw [h, leftPt_re] at hre
      norm_num at hre
  have hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc (-(2 * (k : ℝ) + 1)) (5 / 4)) (Set.uIcc (-T) T),
      s ≠ 1 → riemannZeta s = 0 → s ∈ zeroSet Γ ∪ trivZeroSet k := by
    intro s hs hs1 hz
    have hmem := Complex.mem_reProdIm.mp hs
    have hab : -(2 * (k : ℝ) + 1) ≤ 5 / 4 := by linarith
    have hcd : -T ≤ T := by linarith
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd] at hmem
    obtain ⟨⟨hre1, _⟩, him1, him2⟩ := hmem
    by_cases htriv : ∃ n : ℕ, s = -2 * (n + 1)
    · obtain ⟨n, hn⟩ := htriv
      have hre' : s.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]
        exact trivZero_re n
      have hnk : n < k := by
        by_contra hnk
        push_neg at hnk
        have : (k : ℝ) ≤ n := by exact_mod_cast hnk
        linarith
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnk, hn.symm⟩)
    · have hhalf : s.re = 1 / 2 := hRH s hz htriv hs1
      exact Finset.mem_union_left _ (zeroSet_complete hRH hΓ (by linarith) him1 him2 hs1 hz)
  have hnt : ∑ ρ ∈ zeroSet Γ, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * montPhi x t ρ =
      -(2 * (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * zeroCauchySum Γ x t) := by
    rw [← sum_zeroSet_montPhi hx hΓ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [rectBdry_montG hx (by linarith) (by norm_num) (by norm_num) (by linarith) hT0 htT.1 htT.2
    _ hZ hZ1 hzeros, Finset.sum_union hdisj, hnt, sum_trivZeroSet_montRes, montPsi0_leftPt hx,
    montPhi_one, montResSum]
  ring

/-- **E3, under RH.** For `x > 0`, `k ∈ ℕ`, `|t| < T`, `ζ(1/2 + iT) ≠ 0` and zero data `Γ` at
height `T`, Montgomery's integrand `h(s) = (-ζ'/ζ)(s + it) x^s K(s)` satisfies
`∮_{∂([σ_k, 5/4] × [-T - t, T - t])} h = 2πi · montResSum Γ x t k`, `σ_k = -(2k + 1)`. -/
theorem rectBdry_montH_zeros (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x t T : ℝ} (hx : 0 < x)
    (k : ℕ) (hT : |t| < T) (hΓ : IsCriticalOrdinates T Γ) (hTz : riemannZeta (critPt T) ≠ 0) :
    rectBdry (montH x t) (-(2 * (k : ℝ) + 1)) (5 / 4) (-T - t) (T - t) =
      2 * π * I * montResSum Γ x t k := by
  have e : montH x t = fun s => montG x t (s + (t : ℂ) * I) := funext (montH_eq_montG x t)
  rw [e, rectBdry_comp_add_mul_I, rectBdry_montG_zeros hRH hx k hT hΓ hTz]

/-! ## The right edge -/

/-- If `∮ f = 2πi S` on a rectangle, the right edge is `2π S` plus `i` times the other three. -/
theorem rightEdge_eq_of_rectBdry {f : ℂ → ℂ} {a b c d : ℝ} {S : ℂ}
    (h : rectBdry f a b c d = 2 * π * I * S) :
    ∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I) = 2 * π * S + I *
      (((∫ u : ℝ in a..b, f ((u : ℂ) + (c : ℂ) * I)) - ∫ u : ℝ in a..b, f ((u : ℂ) + (d : ℂ) * I)) -
        I * ∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := by
  rw [rectBdry] at h
  simp only [smul_eq_mul] at h
  linear_combination (-I) * h +
    ((∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) - 2 * π * S) * Complex.I_sq

/-- The two horizontal edges and the left edge of `[σ_k, 5/4] × [-T - t, T - t]` for `h`. -/
noncomputable def montEdges (x t : ℝ) (k : ℕ) (T : ℝ) : ℂ :=
  ((∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((-T - t : ℝ) : ℂ) * I)) -
      ∫ u : ℝ in (-(2 * (k : ℝ) + 1))..(5 / 4), montH x t ((u : ℂ) + ((T - t : ℝ) : ℂ) * I)) -
    I * ∫ y : ℝ in (-T - t)..(T - t), montH x t (((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)

/-- **The right edge, under RH.** With the edges kept exactly:
`∫_{-T-t}^{T-t} h(5/4 + iy) dy = 2π montResSum Γ x t k + i montEdges x t k T`. As `T → ∞` the left
side tends to `2π ∑ Λ(n) a(n/x) n^{-it}` (`mont_perron_montH`). -/
theorem montRight_eq (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x t T : ℝ} (hx : 0 < x)
    (k : ℕ) (hT : |t| < T) (hΓ : IsCriticalOrdinates T Γ) (hTz : riemannZeta (critPt T) ≠ 0) :
    ∫ y : ℝ in (-T - t)..(T - t), montH x t (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I) =
      2 * π * montResSum Γ x t k + I * montEdges x t k T :=
  rightEdge_eq_of_rectBdry (rectBdry_montH_zeros hRH hx k hT hΓ hTz)

end MPCClean

#print axioms MPCClean.montH_eq_montG
#print axioms MPCClean.rectBdry_comp_add_mul_I
#print axioms MPCClean.re_sub_mul_I
#print axioms MPCClean.re_three_halves_sub
#print axioms MPCClean.sub_mul_I_add_half
#print axioms MPCClean.three_halves_sub_ne_zero
#print axioms MPCClean.differentiableAt_montK
#print axioms MPCClean.differentiableAt_montPhi
#print axioms MPCClean.differentiableAt_montG
#print axioms MPCClean.differentiableAt_montPsi0
#print axioms MPCClean.montG_sub_isBigO_at_one
#print axioms MPCClean.montG_sub_isBigO_at_ne
#print axioms MPCClean.montG_eq_inv_mul
#print axioms MPCClean.montG_sub_isBigO_at_leftPt
#print axioms MPCClean.montPsi0_leftPt
#print axioms MPCClean.montPhi_one
#print axioms MPCClean.rectBdry_montG
#print axioms MPCClean.xPowI_eq_cpow
#print axioms MPCClean.montK_crit
#print axioms MPCClean.critPt_sub_mul_I
#print axioms MPCClean.montPhi_critPt
#print axioms MPCClean.sum_zeroSet_montPhi
#print axioms MPCClean.trivZero_injective
#print axioms MPCClean.trivZero_eq
#print axioms MPCClean.trivZero_re
#print axioms MPCClean.trivZero_im
#print axioms MPCClean.sum_trivZeroSet_montRes
#print axioms MPCClean.rectBdry_montG_zeros
#print axioms MPCClean.rectBdry_montH_zeros
#print axioms MPCClean.rightEdge_eq_of_rectBdry
#print axioms MPCClean.montRight_eq
