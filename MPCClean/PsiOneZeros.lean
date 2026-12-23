import Mathlib
import MPCClean.PsiOneResidues
import MPCClean.ZetaGrowth

/-!
# Angle 13 step 36 (run 46): the explicit formula for `ψ₁` at height `T`, under RH

`PsiOneResidues.lean` (run 45) proves the rectangle formula for the Perron integrand
`h_x(s) = (-ζ'/ζ)(s) x^s/(s(s + 1))` (`rectBdry_perronH`): for any finite set `Z` of interior points
holding the zeros of the closed rectangle, `∮ h_x = 2πi (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1)))`.
This file turns it into the explicit formula for `ψ₁` at height `T`, with the three remaining edges
of the rectangle `[-1/2, 2] × [-T, T]` kept exactly.

* **M0, the algebra** (no hypothesis about ζ). For `-1 < a < 0`, `T > 0` and `Z` as in
  `rectBdry_perronH` with `b = 2`, `c = -T`, `d = T`:
  `∫_{-T}^{T} h_x(2 + iy) dy = 2π (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1))) + E`, where
  `E = i (∫_a^2 h_x(σ - iT) dσ - ∫_a^2 h_x(σ + iT) dσ) + ∫_{-T}^{T} h_x(a + iy) dy` (`perronEdges`)
  (`integral_perronIntegrand_eq`), and with the factor `x/2π` of `psiOne_perron_zeta`
  (`perron_integral_eq_rect`).
* **`ζ(1/2) ≠ 0`** (`riemannZeta_half_ne_zero`). By the identity theorem on the convex open set
  `{Re s > 0, Re s - Im s < 1}` (which contains `1/2` and `2 + 2i` but not `1`),
  `ζ(1/2) = -1 - G(1/2)/2` with `G(s) = ∫_{t>1} {t} t^{-s-1} dt` (`riemannZeta_half_eq`, from
  `ZetaGrowth.lean`'s `riemannZeta_eq_on_convex`), and `G(1/2) = ∫_{t>1} {t} t^{-3/2} dt ≥ 0` is real
  (`fracIntegral_half_eq`), so `ζ(1/2) ≤ -1`.
* **Equal orders at `ρ` and `ρ̄`** (`analyticOrderAt_riemannZeta_conj`), from Mathlib's
  `riemannZeta_conj`: a factorization `ζ = (s - ρ)^n u` near `ρ` gives `ζ = (s - ρ̄)^n ū(s̄)` near `ρ̄`.
* **The zero set at height `T`.** For zero data `Γ` at height `T` (`IsCriticalOrdinates T Γ`),
  `zeroSet Γ = {1/2 ± iγ : γ ∈ Γ}`. If `ζ(1/2 + iT) ≠ 0` it lies inside `[-1/2, 2] × (-T, T)`
  (`zeroSet_mem_box`), and under RH it holds every zero `s ≠ 1` of the closed rectangle
  (`zeroSet_complete`: trivial zeros have `Re s ≤ -2`, and `ζ(1/2) ≠ 0`). Its residue sum is the
  truncated zero sum of `VonKoch.lean`: `x ∑_{ρ∈zeroSet Γ} m_ρ x^ρ/(ρ(ρ + 1)) = psiOneZeroSum Γ x`
  for `x > 0` (`sum_zeroSet_eq`; conjugate pairs combine to `2 Re(x^{ρ+1}/(ρ(ρ + 1)))`).
* **The explicit formula at height `T`, under RH** (`perron_integral_eq_zeroSum`): for `x > 0`,
  `T > 0` with `ζ(1/2 + iT) ≠ 0` and zero data `Γ` at height `T`,
  `(x/2π) ∫_{-T}^{T} h_x(2 + iy) dy = x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) E`,
  and with run 44's truncation bound (`psiOne_explicit_trunc`)
  `‖ψ₁(x) - (x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) E)‖ ≤ x³ perronSum/(πT)`.
  Such heights exist in every interval `[T₀, T₀ + 1]` (`exists_height_ne_zero`).

What is still missing for `PsiOneExplicitStatement` (`VonKoch.lean`): bounds for `E` along a
sequence `T_k → ∞` of good heights, that is `ζ'/ζ` bounds on the horizontal edges (Landau's lemma
and growth bounds left of `Re s = 1/4`) and on `Re s = -1/2` (functional equation), and the limit.
Everything here is classical (Ingham, *The Distribution of Prime Numbers*, ch. IV, Thm 28 and its
proof; Davenport, *Multiplicative Number Theory*, chs. 12 and 17), only formalized. Nothing here
bears on `AvgPairHyp η`.
-/

open Filter Topology Asymptotics MeasureTheory
open Complex (I)
open scoped Real ComplexConjugate

namespace MPCClean

/-! ## M0: from the rectangle formula to the Perron integral at height `T` -/

/-- The three edges of `[a, 2] × [-T, T]` other than `Re s = 2`, as the contour shift leaves them:
`i (∫_a^2 h_x(σ - iT) dσ - ∫_a^2 h_x(σ + iT) dσ) + ∫_{-T}^{T} h_x(a + iy) dy`. -/
noncomputable def perronEdges (x a T : ℝ) : ℂ :=
  I * ((∫ σ : ℝ in a..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      ∫ σ : ℝ in a..2, perronH x ((σ : ℂ) + (T : ℂ) * I)) +
    ∫ y : ℝ in (-T)..T, perronH x ((a : ℂ) + (y : ℂ) * I)

/-- **M0.** With `Z` as in `rectBdry_perronH` for the rectangle `[a, 2] × [-T, T]`,
`∫_{-T}^{T} h_x(2 + iy) dy = 2π (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1))) + perronEdges x a T`. -/
theorem integral_perronIntegrand_eq {x a T : ℝ} (hx : 0 < x) (ha1 : -1 < a) (ha0 : a < 0)
    (hT : 0 < T) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T)
    (hZ01 : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ≠ 1)
    (hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc a 2) (Set.uIcc (-T) T), s ≠ 1 →
      riemannZeta s = 0 → s ∈ Z) :
    ∫ y in (-T)..T, perronIntegrand x y =
      2 * π * ((x / 2 : ℂ) - deriv riemannZeta 0 / riemannZeta 0 -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)))) +
      perronEdges x a T := by
  have h := rectBdry_perronH hx ha1 ha0 (by norm_num : (1 : ℝ) < 2) (by linarith : -T < 0) hT Z
    hZ hZ01 hzeros
  have hright : ∫ y in (-T)..T, perronH x (((2 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (-T)..T, perronIntegrand x y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    first
      | simp only [perronIntegrand_eq_perronH, Complex.ofReal_ofNat]
      | (rw [perronIntegrand_eq_perronH]; norm_num)
  have hsum : ∑ ρ ∈ Z, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) =
      -∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => neg_mul _ _
  unfold rectBdry at h
  rw [hright, hsum] at h
  simp only [smul_eq_mul] at h
  unfold perronEdges
  set P := ∫ y in (-T)..T, perronIntegrand x y with hP
  set A := ∫ σ : ℝ in a..2, perronH x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) with hA
  set B := ∫ σ : ℝ in a..2, perronH x ((σ : ℂ) + (T : ℂ) * I) with hB
  set D := ∫ y : ℝ in (-T)..T, perronH x ((a : ℂ) + (y : ℂ) * I) with hD
  set S := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)))
    with hS
  linear_combination (-I) * h +
    (P - D - 2 * π * ((x / 2 : ℂ) - deriv riemannZeta 0 / riemannZeta 0 - S)) * Complex.I_mul_I

/-- **M0 with the factor `x/2π`** of `psiOne_perron_zeta`:
`(x/2π) ∫_{-T}^{T} h_x(2 + iy) dy = x²/2 - x ζ'(0)/ζ(0) - x ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1)) + (x/2π) E`. -/
theorem perron_integral_eq_rect {x a T : ℝ} (hx : 0 < x) (ha1 : -1 < a) (ha0 : a < 0)
    (hT : 0 < T) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T)
    (hZ01 : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ≠ 1)
    (hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc a 2) (Set.uIcc (-T) T), s ≠ 1 →
      riemannZeta s = 0 → s ∈ Z) :
    (x : ℂ) / (2 * π) * ∫ y in (-T)..T, perronIntegrand x y =
      (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) -
        x * ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) +
      (x : ℂ) / (2 * π) * perronEdges x a T := by
  rw [integral_perronIntegrand_eq hx ha1 ha0 hT Z hZ hZ01 hzeros]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (x : ℂ) / (2 * π) * (2 * π) = x := by
    first
      | exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hpi)
      | field_simp
  linear_combination ((x / 2 : ℂ) - deriv riemannZeta 0 / riemannZeta 0 -
    ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)))) * h2

/-! ## `ζ(1/2) ≠ 0` -/

/-- **`ζ(1/2) = -1 - G(1/2)/2`**, by the identity theorem on `{Re s > 0, Re s - Im s < 1}`, a convex
open set that contains `1/2` and `2 + 2i` but not `1` (`riemannZeta_eq_on_convex`). -/
theorem riemannZeta_half_eq : riemannZeta (1 / 2) = -1 - 1 / 2 * fracIntegral (1 / 2) := by
  have hUo : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re - z.im < 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const)
  have hlin : IsLinearMap ℝ (fun z : ℂ => z.re - z.im) :=
    ⟨fun z w => by simp only [Complex.add_re, Complex.add_im]; ring,
     fun c z => by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩
  have hconv : Convex ℝ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re - z.im < 1}) :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_lt hlin 1)
  have hU1 : ∀ z ∈ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re - z.im < 1}), z ≠ 1 := by
    intro z hz h1
    have h2 : z.re - z.im < 1 := hz.2
    rw [h1, Complex.one_re, Complex.one_im] at h2
    norm_num at h2
  have hhalf : (1 / 2 : ℂ) ∈ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re - z.im < 1}) := by
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) < (1 / 2 : ℂ).re
      norm_num
    · show (1 / 2 : ℂ).re - (1 / 2 : ℂ).im < 1
      norm_num
  have h := riemannZeta_eq_on_convex hUo hconv (fun z hz => hz.1) hU1 (z₀ := ⟨2, 2⟩)
    ⟨by show (0 : ℝ) < 2; norm_num, by show (2 : ℝ) - 2 < 1; norm_num⟩
    (by show (1 : ℝ) < 2; norm_num) (1 / 2) hhalf
  rw [h]
  congr 1
  norm_num

/-- **`G(1/2)` is real**: `G(1/2) = ∫_{t>1} {t} t^{-3/2} dt`. -/
theorem fracIntegral_half_eq :
    fracIntegral (1 / 2) =
      ((∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
  unfold fracIntegral
  first
    | rw [← integral_complex_ofReal]
    | rw [← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  have he : -((1 / 2 : ℂ) + 1) = ((-(3 / 2) : ℝ) : ℂ) := by
    first
      | norm_num
      | (push_cast; ring)
  rw [he, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]

/-- **`ζ(1/2) ≠ 0`**: `ζ(1/2) = -1 - G(1/2)/2` with `G(1/2) ≥ 0`, so `ζ(1/2) ≤ -1`. -/
theorem riemannZeta_half_ne_zero : riemannZeta (1 / 2) ≠ 0 := by
  rw [riemannZeta_half_eq, fracIntegral_half_eq]
  have hr0 : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(3 / 2) : ℝ) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (lt_trans one_pos ht).le _)
  generalize (∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(3 / 2) : ℝ)) = r at hr0 ⊢
  have hc : (-1 : ℂ) - 1 / 2 * (r : ℂ) = ((-1 - r / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, ne_eq, Complex.ofReal_eq_zero]
  intro h
  linarith

/-! ## Conjugate symmetry of the orders of the zeros -/

/-- Mathlib's `riemannZeta_conj`, in the form used here. -/
theorem zeta_conj' (s : ℂ) : riemannZeta (conj s) = conj (riemannZeta s) := by
  first
    | exact riemannZeta_conj s
    | exact riemannZeta_conj
    | exact (riemannZeta_conj s).symm
    | simpa using riemannZeta_conj (conj s)

/-- `z ↦ z̄` tends to `ρ` along `𝓝 ρ̄`. -/
theorem tendsto_conj_nhds (ρ : ℂ) : Tendsto (starRingEnd ℂ) (𝓝 (conj ρ)) (𝓝 ρ) := by
  have h := Complex.continuous_conj.tendsto (conj ρ)
  rwa [Complex.conj_conj] at h

/-- If `u` is analytic at `ρ`, then `z ↦ conj (u z̄)` is analytic at `ρ̄`. -/
theorem analyticAt_conj_comp {u : ℂ → ℂ} {ρ : ℂ} (hu : AnalyticAt ℂ u ρ) :
    AnalyticAt ℂ (fun z => conj (u (conj z))) (conj ρ) := by
  have hev : ∀ᶠ z in 𝓝 (conj ρ), AnalyticAt ℂ u (conj z) :=
    (tendsto_conj_nhds ρ).eventually hu.eventually_analyticAt
  have hd : ∀ᶠ z in 𝓝 (conj ρ), DifferentiableAt ℂ (fun z => conj (u (conj z))) z := by
    filter_upwards [hev] with z hz
    have h : DifferentiableAt ℂ (conj ∘ u ∘ conj) (conj (conj z)) := by
      first
        | exact hz.differentiableAt.conj_conj
        | exact hz.differentiableAt.hasDerivAt.conj_conj.differentiableAt
    rw [Complex.conj_conj] at h
    exact h
  first
    | exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hd
    | exact (show DifferentiableOn ℂ (fun z => conj (u (conj z)))
        {z | DifferentiableAt ℂ (fun z => conj (u (conj z))) z} from
          fun z hz => hz.differentiableWithinAt).analyticAt hd

/-- **Equal orders at `ρ` and `ρ̄`**: `ord_{ρ̄} ζ = ord_ρ ζ` (from `riemannZeta_conj`). -/
theorem analyticOrderAt_riemannZeta_conj (ρ : ℂ) :
    analyticOrderAt riemannZeta (conj ρ) = analyticOrderAt riemannZeta ρ := by
  by_cases hρ : ρ = 1
  · rw [hρ, map_one]
  have hρ' : conj ρ ≠ 1 := fun h => hρ (by rw [← Complex.conj_conj ρ, h, map_one])
  have hord : analyticOrderAt riemannZeta ρ = (analyticOrderNatAt riemannZeta ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (riemannZeta_analyticOrderAt_ne_top hρ)).symm
  obtain ⟨u, hu, hu0, hF⟩ := (zeta_analyticAt hρ).analyticOrderAt_eq_natCast.mp hord
  rw [hord]
  refine (zeta_analyticAt hρ').analyticOrderAt_eq_natCast.mpr
    ⟨fun z => conj (u (conj z)), analyticAt_conj_comp hu, ?_, ?_⟩
  · show conj (u (conj (conj ρ))) ≠ 0
    rw [Complex.conj_conj]
    first
      | exact (map_ne_zero _).mpr hu0
      | simpa using hu0
  · filter_upwards [(tendsto_conj_nhds ρ).eventually hF] with z hz
    show riemannZeta z = (z - conj ρ) ^ analyticOrderNatAt riemannZeta ρ • conj (u (conj z))
    have hc := zeta_conj' (conj z)
    rw [Complex.conj_conj] at hc
    rw [hc, hz]
    simp only [smul_eq_mul]
    rw [map_mul, map_pow, map_sub, Complex.conj_conj]

/-- The same for `analyticOrderNatAt`. -/
theorem analyticOrderNatAt_riemannZeta_conj (ρ : ℂ) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_riemannZeta_conj]

/-! ## The zero set at height `T` -/

/-- `conj (1/2 + iγ) = 1/2 - iγ`. -/
theorem conj_critPt (γ : ℝ) : conj (critPt γ) = critPt (-γ) := by
  apply Complex.ext
  · rw [Complex.conj_re, critPt_re, critPt_re]
  · rw [Complex.conj_im, critPt_im, critPt_im]

theorem critPt_zero : critPt 0 = 1 / 2 := by
  simp [critPt]

theorem analyticOrderNatAt_critPt_neg (γ : ℝ) :
    analyticOrderNatAt riemannZeta (critPt (-γ)) = analyticOrderNatAt riemannZeta (critPt γ) := by
  rw [← conj_critPt, analyticOrderNatAt_riemannZeta_conj]

/-- Membership in the zero data: `γ ∈ Γ` iff `0 < γ ≤ T` and `ζ(1/2 + iγ) = 0`. -/
theorem mem_of_isCriticalOrdinates {T : ℝ} {Γ : Multiset ℝ} (hΓ : IsCriticalOrdinates T Γ)
    {γ : ℝ} : γ ∈ Γ ↔ 0 < γ ∧ γ ≤ T ∧ riemannZeta (critPt γ) = 0 := by
  rw [← Multiset.count_ne_zero, hΓ γ, critOrder_ne_zero_iff]

/-- The zeros `1/2 ± iγ`, `γ ∈ Γ`, as a finite set. -/
noncomputable def zeroSet [DecidableEq ℂ] (Γ : Multiset ℝ) : Finset ℂ :=
  Γ.toFinset.image critPt ∪ Γ.toFinset.image (fun γ => critPt (-γ))

theorem mem_zeroSet [DecidableEq ℂ] {Γ : Multiset ℝ} {ρ : ℂ} :
    ρ ∈ zeroSet Γ ↔ ∃ γ ∈ Γ, ρ = critPt γ ∨ ρ = critPt (-γ) := by
  unfold zeroSet
  simp only [Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro (⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · exact ⟨γ, hγ, Or.inl rfl⟩
    · exact ⟨γ, hγ, Or.inr rfl⟩
  · rintro ⟨γ, hγ, rfl | rfl⟩
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨γ, hγ, rfl⟩

/-- If `T` is not an ordinate, the zero set lies on `Re s = 1/2` strictly between heights `-T`
and `T`. -/
theorem zeroSet_mem_box [DecidableEq ℂ] {T : ℝ} {Γ : Multiset ℝ} (hΓ : IsCriticalOrdinates T Γ)
    (hTz : riemannZeta (critPt T) ≠ 0) {ρ : ℂ} (hρ : ρ ∈ zeroSet Γ) :
    ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
  obtain ⟨γ, hγ, hργ⟩ := mem_zeroSet.mp hρ
  obtain ⟨h0, hT', hz⟩ := (mem_of_isCriticalOrdinates hΓ).mp hγ
  have hlt : γ < T := by
    refine lt_of_le_of_ne hT' fun hγT => hTz ?_
    rw [← hγT]
    exact hz
  rcases hργ with rfl | rfl
  · refine ⟨critPt_re γ, ?_, ?_⟩ <;> rw [critPt_im] <;> linarith
  · refine ⟨critPt_re (-γ), ?_, ?_⟩ <;> rw [critPt_im] <;> linarith

/-- **Under RH the zero set holds every zero of the rectangle.** If `ζ(s) = 0`, `s ≠ 1`,
`Re s ≥ -1/2` and `-T ≤ Im s ≤ T`, then `s ∈ zeroSet Γ`: `s` is not a trivial zero
(`Re(-2(n + 1)) ≤ -2`), so RH puts it on `Re s = 1/2`; `Im s ≠ 0` since `ζ(1/2) ≠ 0`, and for
`Im s < 0` the conjugate `s̄` is a zero with ordinate in `(0, T]`. -/
theorem zeroSet_complete [DecidableEq ℂ] (hRH : RiemannHypothesis) {T : ℝ} {Γ : Multiset ℝ}
    (hΓ : IsCriticalOrdinates T Γ) {s : ℂ} (hre : -1 / 2 ≤ s.re) (him1 : -T ≤ s.im)
    (him2 : s.im ≤ T) (hs1 : s ≠ 1) (hz : riemannZeta s = 0) : s ∈ zeroSet Γ := by
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have h1 : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      first
        | simp
        | norm_num [Complex.mul_re]
    rw [h1] at hre
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hhalf : s.re = 1 / 2 := hRH s hz htriv hs1
  have hs : s = critPt s.im := by
    apply Complex.ext
    · rw [critPt_re, hhalf]
    · rw [critPt_im]
  rw [mem_zeroSet]
  rcases lt_trichotomy s.im 0 with hneg | hzero | hpos
  · refine ⟨-s.im, (mem_of_isCriticalOrdinates hΓ).mpr ⟨by linarith, by linarith, ?_⟩,
      Or.inr (by rw [neg_neg]; exact hs)⟩
    rw [← conj_critPt, ← hs, zeta_conj', hz, map_zero]
  · exfalso
    rw [hs, hzero, critPt_zero] at hz
    exact riemannZeta_half_ne_zero hz
  · refine ⟨s.im, (mem_of_isCriticalOrdinates hΓ).mpr ⟨hpos, him2, ?_⟩, Or.inl hs⟩
    rw [← hs]
    exact hz

/-! ## The residue sum is `psiOneZeroSum` -/

/-- `x^{ρ̄}/(ρ̄(ρ̄ + 1)) = conj (x^ρ/(ρ(ρ + 1)))` for `x > 0`. -/
theorem cpow_div_conj {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (x : ℂ) ^ (conj ρ) / (conj ρ * (conj ρ + 1)) = conj ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) := by
  have harg : (x : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  have hc : (x : ℂ) ^ (conj ρ) = conj ((x : ℂ) ^ ρ) := by
    first
      | rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
      | rw [Complex.cpow_conj harg, Complex.conj_ofReal]
  rw [map_div₀, map_mul, map_add, map_one, hc]

/-- `vkQuot x γ = x^{ρ+1}/(ρ(ρ + 1)) = x · x^ρ/(ρ(ρ + 1))` with `ρ = 1/2 + iγ`, for `x > 0`. -/
theorem vkQuot_eq {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    vkQuot x γ = (x : ℂ) * ((x : ℂ) ^ critPt γ / (critPt γ * (critPt γ + 1))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [vkQuot, Complex.cpow_add _ _ hx0, Complex.cpow_one]
  ring

/-- **A conjugate pair.** `x (m q(ρ) + m q(ρ̄)) = m · 2 Re(x^{ρ+1}/(ρ(ρ + 1)))` for `ρ = 1/2 + iγ`,
`q(ρ) = x^ρ/(ρ(ρ + 1))`, `x > 0`: the pair's contribution `psiOneZeroTerm x γ`. -/
theorem pair_term_eq {x : ℝ} (hx : 0 < x) (γ : ℝ) (m : ℂ) :
    (x : ℂ) * (m * ((x : ℂ) ^ critPt γ / (critPt γ * (critPt γ + 1))) +
      m * ((x : ℂ) ^ critPt (-γ) / (critPt (-γ) * (critPt (-γ) + 1)))) =
      m * (psiOneZeroTerm x γ : ℂ) := by
  rw [← conj_critPt, cpow_div_conj hx, psiOneZeroTerm, ← Complex.add_conj, vkQuot_eq hx,
    map_mul, Complex.conj_ofReal]
  ring

/-- **The residue sum is the truncated zero sum.** For `x > 0` and zero data `Γ` at height `T`,
`x ∑_{ρ∈zeroSet Γ} m_ρ x^ρ/(ρ(ρ + 1)) = psiOneZeroSum Γ x`. -/
theorem sum_zeroSet_eq [DecidableEq ℂ] {T x : ℝ} (hx : 0 < x) {Γ : Multiset ℝ}
    (hΓ : IsCriticalOrdinates T Γ) :
    (x : ℂ) * ∑ ρ ∈ zeroSet Γ,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) =
      (psiOneZeroSum Γ x : ℂ) := by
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
    ← Finset.sum_add_distrib, Finset.mul_sum, psiOneZeroSum, Finset.sum_multiset_map_count,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [analyticOrderNatAt_critPt_neg, pair_term_eq hx γ, hΓ γ, critOrder, if_pos (hmem γ hγ),
    nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-! ## The explicit formula at height `T` -/

/-- **The explicit formula for `ψ₁` at height `T`, under RH**, with the edges kept exactly. For
`x > 0`, `T > 0` with `ζ(1/2 + iT) ≠ 0`, and zero data `Γ` at height `T`:
`(x/2π) ∫_{-T}^{T} h_x(2 + iy) dy = x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) E`,
`E = perronEdges x (-1/2) T`. -/
theorem perron_integral_eq_zeroSum (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (hΓ : IsCriticalOrdinates T Γ)
    (hTz : riemannZeta (critPt T) ≠ 0) :
    (x : ℂ) / (2 * π) * ∫ y in (-T)..T, perronIntegrand x y =
      (x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) - (psiOneZeroSum Γ x : ℂ) +
      (x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T := by
  classical
  have hZ : ∀ ρ ∈ zeroSet Γ, (-1 / 2 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := zeroSet_mem_box hΓ hTz hρ
    refine ⟨?_, ?_, h2, h3⟩ <;> rw [h1] <;> norm_num
  have hZ01 : ∀ ρ ∈ zeroSet Γ, ρ ≠ 0 ∧ ρ ≠ 1 := by
    intro ρ hρ
    have h1 := (zeroSet_mem_box hΓ hTz hρ).1
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at h1 <;> norm_num at h1
  have hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc (-1 / 2 : ℝ) 2) (Set.uIcc (-T) T), s ≠ 1 →
      riemannZeta s = 0 → s ∈ zeroSet Γ := by
    intro s hs hs1 hz
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2),
      Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    exact zeroSet_complete hRH hΓ hs.1.1 hs.2.1 hs.2.2 hs1 hz
  rw [perron_integral_eq_rect hx (by norm_num) (by norm_num) hT (zeroSet Γ) hZ hZ01 hzeros,
    sum_zeroSet_eq hx hΓ]

/-- **The explicit formula for `ψ₁` at height `T`, with error**, under RH: with run 44's truncation
bound, `‖ψ₁(x) - (x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) E)‖ ≤ x³ perronSum/(πT)`. -/
theorem psiOne_explicit_trunc (hRH : RiemannHypothesis) {Γ : Multiset ℝ} {x T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (hΓ : IsCriticalOrdinates T Γ)
    (hTz : riemannZeta (critPt T) ≠ 0) :
    ‖(psiOne x : ℂ) - ((x : ℂ) ^ 2 / 2 - x * (deriv riemannZeta 0 / riemannZeta 0) -
        (psiOneZeroSum Γ x : ℂ) + (x : ℂ) / (2 * π) * perronEdges x (-1 / 2) T)‖ ≤
      x ^ 3 * perronSum / (π * T) := by
  rw [← perron_integral_eq_zeroSum hRH hx hT hΓ hTz]
  exact psiOne_perron_trunc hx hT

/-- **Heights off the ordinates exist in every unit interval**: for every `T₀` there is
`T ∈ [T₀, T₀ + 1]` with `ζ(1/2 + iT) ≠ 0` (the zeros in a compact set are finite), so the
hypotheses of `perron_integral_eq_zeroSum` hold along a sequence `T → ∞`. -/
theorem exists_height_ne_zero (T₀ : ℝ) :
    ∃ T ∈ Set.Icc T₀ (T₀ + 1), riemannZeta (critPt T) ≠ 0 := by
  have hK : IsCompact (critPt '' Set.Icc T₀ (T₀ + 1)) := isCompact_Icc.image continuous_critPt
  have hfin := hK.inter_riemannZetaZeros_finite.preimage critPt_injective.injOn
  by_contra hcon
  push_neg at hcon
  apply Set.Icc_infinite (by linarith : T₀ < T₀ + 1)
  refine hfin.subset fun γ hγ => ⟨⟨γ, hγ, rfl⟩, ?_⟩
  exact mem_riemannZetaZeros.mpr (hcon γ hγ)

end MPCClean

#print axioms MPCClean.perronEdges
#print axioms MPCClean.integral_perronIntegrand_eq
#print axioms MPCClean.perron_integral_eq_rect
#print axioms MPCClean.riemannZeta_half_eq
#print axioms MPCClean.fracIntegral_half_eq
#print axioms MPCClean.riemannZeta_half_ne_zero
#print axioms MPCClean.zeta_conj'
#print axioms MPCClean.tendsto_conj_nhds
#print axioms MPCClean.analyticAt_conj_comp
#print axioms MPCClean.analyticOrderAt_riemannZeta_conj
#print axioms MPCClean.analyticOrderNatAt_riemannZeta_conj
#print axioms MPCClean.conj_critPt
#print axioms MPCClean.critPt_zero
#print axioms MPCClean.analyticOrderNatAt_critPt_neg
#print axioms MPCClean.mem_of_isCriticalOrdinates
#print axioms MPCClean.mem_zeroSet
#print axioms MPCClean.zeroSet_mem_box
#print axioms MPCClean.zeroSet_complete
#print axioms MPCClean.cpow_div_conj
#print axioms MPCClean.vkQuot_eq
#print axioms MPCClean.pair_term_eq
#print axioms MPCClean.sum_zeroSet_eq
#print axioms MPCClean.perron_integral_eq_zeroSum
#print axioms MPCClean.psiOne_explicit_trunc
#print axioms MPCClean.exists_height_ne_zero
