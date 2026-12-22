import Mathlib
import MPCClean.PsiOneContour
import MPCClean.AtomTarget

/-!
# Angle 13 step 35 (run 45): principal parts of the Perron integrand on a rectangle

`PsiOneContour.lean` (run 44) proves the residue theorem on a rectangle *given* a decomposition
`f = ∑_{p∈P} R(p)/(s - p) + g` with `g` differentiable on the closed rectangle (`rectBdry_residues`).
This file removes that assumption and computes the principal parts of the Perron integrand

  `h_x(s) = (-ζ'/ζ)(s) · x^s / (s(s + 1))` (`perronH`),

which on `Re s = 2` is run 44's `perronIntegrand` (`perronIntegrand_eq_perronH`), so that
`ψ₁(x) = (x/2π) ∫_ℝ h_x(2 + iy) dy` (`psiOne_perron_zeta`). So `h_x` is `x⁻¹` times Ingham's integrand
`(-ζ'/ζ)(s) x^{s+1}/(s(s + 1))` (the `h` of `PsiOneContour.lean`'s docstring), and its residues times
`x` are Ingham's terms `x²/2`, `-x ζ'(0)/ζ(0)` and `-m_ρ x^{ρ+1}/(ρ(ρ + 1))`.

* **S4′, the residue theorem from local principal parts.** If `f` is complex differentiable at every
  point of the closed rectangle outside the finite set `P` of interior points, and
  `f(s) - R(p)/(s - p) = O(1)` on a punctured neighbourhood of each `p ∈ P`, then
  `∮ f = 2πi ∑_{p∈P} R(p)` (`rectBdry_residues_of_isBigO`). The function `g` of `rectBdry_residues` is
  built by Riemann's removable-singularity theorem (Mathlib's
  `Complex.differentiableOn_update_limUnder_of_isLittleO`), one point of `P` at a time
  (`differentiableAt_ite_limUnder`).
* **S5a, local principal parts.**
  (i) If `F = (s - ρ)^n u` near `ρ` (punctured) with `n ∈ ℤ`, `u` analytic at `ρ`, `u(ρ) ≠ 0`, then
  `-F'/F + n/(s - ρ) = O(1)` near `ρ` (`negLogDeriv_sub_isBigO_of_eq`). For `ζ` at `ρ ≠ 1` this holds
  with `n = analyticOrderNatAt ζ ρ`, so `-ζ'/ζ` has residue `-m_ρ` there (`m_ρ = 0` off the zeros)
  (`negLogDeriv_riemannZeta_sub_isBigO`); this uses that `ζ` is not locally zero
  (`riemannZeta_analyticOrderAt_ne_top`, `AtomTarget.lean`).
  (ii) `-ζ'/ζ - 1/(s - 1) = O(1)` near `1` (`negLogDeriv_riemannZeta_sub_isBigO_one`), from
  `(s - 1)ζ(s)` extended by `1` at `s = 1` (`zetaMulSubOne`, differentiable on `ℂ` by
  `riemannZeta_residue_one`).
  (iii) If `φ` is differentiable at `p` and `f - R/(s - p) = O(1)` near `p`, then
  `fφ - Rφ(p)/(s - p) = O(1)` near `p` (`mul_sub_isBigO_of_isBigO`).
* **Residues of `h_x`** (`x > 0`): `x/2` at `1` (`perronH_sub_isBigO_at_one`), `-ζ'(0)/ζ(0)` at `0`
  (`perronH_sub_isBigO_at_zero`, using `ζ(0) = -1/2`), and `-m_ρ x^ρ/(ρ(ρ + 1))` at every
  `ρ ∉ {0, -1, 1}` (`perronH_sub_isBigO_at_ne`); `h_x` is differentiable off these points and the
  zeros of `ζ` (`differentiableAt_perronH`).
* **The rectangle formula** (`rectBdry_perronH`). For `-1 < a < 0`, `1 < b`, `c < 0 < d` and a finite
  set `Z` of interior points, none equal to `0` or `1`, that contains every zero of `ζ` in the closed
  rectangle:
  `∮ h_x = 2πi (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1)))`.
  In particular no zero may lie on the boundary, so the heights `c`, `d` must avoid the ordinates.

What is still missing for `PsiOneExplicitStatement` (`VonKoch.lean`): building `Z` from the zero data
`Γ T` (with `ζ(1/2) ≠ 0` and equal orders at `ρ` and `ρ̄`, so that the zero sum becomes
`psiOneZeroSum (Γ T) x`); bounds for `ζ'/ζ` on `Re s = a` and on horizontal lines at good heights;
and the limit `T → ∞`. Everything here is classical (Ingham ch. IV, Thm 28 and its proof; Davenport,
*Multiplicative Number Theory*, chs. 12 and 17), only formalized. Nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology Asymptotics
open Complex (I)
open scoped Real

namespace MPCClean

/-! ## Helpers -/

/-- The open rectangle is open. -/
theorem isOpen_reProdIm_Ioo (a b c d : ℝ) :
    IsOpen (Complex.reProdIm (Set.Ioo a b) (Set.Ioo c d)) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- The open rectangle lies in the closed one. -/
theorem reProdIm_Ioo_subset {a b c d : ℝ} {z : ℂ}
    (hz : z ∈ Complex.reProdIm (Set.Ioo a b) (Set.Ioo c d)) :
    z ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d) := by
  rw [Complex.mem_reProdIm] at hz ⊢
  exact ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hz.1),
    Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hz.2)⟩

/-- `1 = o((s - p)⁻¹)` as `s → p`, `s ≠ p`. -/
theorem one_isLittleO_inv_sub (p : ℂ) :
    (fun _ : ℂ => (1 : ℂ)) =o[𝓝[≠] p] fun s => (s - p)⁻¹ := by
  rw [isLittleO_one_left_iff]
  have h1 : Tendsto (fun s : ℂ => ‖s - p‖) (𝓝[≠] p) (𝓝[>] 0) := tendsto_norm_sub_self_nhdsNE p
  have h2 := tendsto_inv_nhdsGT_zero.comp h1
  refine h2.congr fun s => ?_
  simp [norm_inv]

/-- A finite sum of principal parts is differentiable off its poles. -/
theorem differentiableAt_sum_inv_sub (P : Finset ℂ) (R : ℂ → ℂ) {s : ℂ} (hs : s ∉ P) :
    DifferentiableAt ℂ (fun z => ∑ p ∈ P, R p * (z - p)⁻¹) s := by
  classical
  revert hs
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact differentiableAt_const _
  · intro q P hq ih hs
    have hsq : s - q ≠ 0 :=
      sub_ne_zero.mpr fun h => hs (by rw [h]; exact Finset.mem_insert_self q P)
    have hsP : s ∉ P := fun h => hs (Finset.mem_insert_of_mem h)
    have hfun : (fun z : ℂ => ∑ p ∈ insert q P, R p * (z - p)⁻¹) =
        fun z => R q * (z - q)⁻¹ + ∑ p ∈ P, R p * (z - p)⁻¹ := by
      funext z
      rw [Finset.sum_insert hq]
    rw [hfun]
    exact ((differentiableAt_const (R q)).mul
      ((differentiableAt_id.sub_const q).inv hsq)).add (ih hsP)

/-! ## S4′: the residue theorem from local principal parts -/

/-- Riemann's removable-singularity theorem at one point `p` of a finite set `P`: if `g₀` is
differentiable at the points of an open `O ∋ p` outside `P` and bounded near `p`, then
`s ↦ if s ∈ P then lim_{z→s, z≠s} g₀ z else g₀ s` is differentiable at `p`. -/
theorem differentiableAt_ite_limUnder {g₀ : ℂ → ℂ} {P : Finset ℂ} {p : ℂ} (hp : p ∈ P)
    {O : Set ℂ} (hO : IsOpen O) (hpO : p ∈ O)
    (hd : ∀ z ∈ O, z ∉ P → DifferentiableAt ℂ g₀ z)
    (hb : (fun s => g₀ s) =O[𝓝[≠] p] (fun _ => (1 : ℂ))) :
    DifferentiableAt ℂ (fun s => if s ∈ P then limUnder (𝓝[≠] s) g₀ else g₀ s) p := by
  classical
  have hO'open : IsOpen (O ∩ ((P.erase p : Finset ℂ) : Set ℂ)ᶜ) :=
    hO.inter (P.erase p).finite_toSet.isClosed.isOpen_compl
  have hpO' : p ∈ O ∩ ((P.erase p : Finset ℂ) : Set ℂ)ᶜ := ⟨hpO, by simp⟩
  have hO'nhds : O ∩ ((P.erase p : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 p := hO'open.mem_nhds hpO'
  have hdiffOn : DifferentiableOn ℂ g₀ ((O ∩ ((P.erase p : Finset ℂ) : Set ℂ)ᶜ) \ {p}) := by
    intro z hz
    have hzp : z ≠ p := hz.2
    have hzP : z ∉ P := by
      intro hzP
      exact hz.1.2 (by simp [Finset.mem_erase, hzp, hzP])
    exact (hd z hz.1.1 hzP).differentiableWithinAt
  have hconst : (fun _ : ℂ => g₀ p) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) :=
    tendsto_const_nhds.isBigO_one ℂ
  have ho : (fun z => g₀ z - g₀ p) =o[𝓝[≠] p] fun z => (z - p)⁻¹ :=
    (hb.sub hconst).trans_isLittleO (one_isLittleO_inv_sub p)
  have hupd := (Complex.differentiableOn_update_limUnder_of_isLittleO hO'nhds hdiffOn
    ho).differentiableAt hO'nhds
  refine hupd.congr_of_eventuallyEq ?_
  filter_upwards [hO'nhds] with z hz
  by_cases hzp : z = p
  · rw [hzp]
    simp [hp]
  · have hzP : z ∉ P := by
      intro hzP
      exact hz.2 (by simp [Finset.mem_erase, hzp, hzP])
    simp [hzP, hzp]

/-- **S4′, the residue theorem on a rectangle from local principal parts.** Let `P` be a finite set
of points strictly inside `[a, b] × [c, d]`. If `f` is complex differentiable at every point of the
closed rectangle outside `P`, and `f(s) - R(p)/(s - p)` is bounded on a punctured neighbourhood of
each `p ∈ P`, then `∮_{∂([a,b]×[c,d])} f = 2πi ∑_{p∈P} R(p)` (Mathlib's orientation). -/
theorem rectBdry_residues_of_isBigO {a b c d : ℝ} {f : ℂ → ℂ} (P : Finset ℂ) (R : ℂ → ℂ)
    (hP : ∀ p ∈ P, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hf : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ∉ P → DifferentiableAt ℂ f s)
    (hpp : ∀ p ∈ P, (fun s => f s - R p * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ))) :
    rectBdry f a b c d = 2 * π * I * ∑ p ∈ P, R p := by
  classical
  set S : ℂ → ℂ := fun s => ∑ p ∈ P, R p * (s - p)⁻¹ with hSdef
  set g₀ : ℂ → ℂ := fun s => f s - S s with hg₀def
  set g : ℂ → ℂ := fun s => if s ∈ P then limUnder (𝓝[≠] s) g₀ else g₀ s with hgdef
  have hg₀ : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ∉ P →
      DifferentiableAt ℂ g₀ s := fun s hs hsP =>
    (hf s hs hsP).sub (differentiableAt_sum_inv_sub P R hsP)
  have hdiff : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), DifferentiableAt ℂ g s := by
    intro s hs
    by_cases hsP : s ∈ P
    · have hsplit : ∀ z, g₀ z =
          (f z - R s * (z - s)⁻¹) - ∑ p ∈ P.erase s, R p * (z - p)⁻¹ := by
        intro z
        have h := Finset.add_sum_erase P (fun p => R p * (z - p)⁻¹) hsP
        simp only [hg₀def, hSdef]
        linear_combination h
      have hE : (fun z => ∑ p ∈ P.erase s, R p * (z - p)⁻¹) =O[𝓝[≠] s] (fun _ => (1 : ℂ)) :=
        ((differentiableAt_sum_inv_sub (P.erase s) R (by simp)).continuousAt.tendsto.isBigO_one
          ℂ).mono nhdsWithin_le_nhds
      have hb : (fun z => g₀ z) =O[𝓝[≠] s] (fun _ => (1 : ℂ)) :=
        ((hpp s hsP).sub hE).congr_left fun z => (hsplit z).symm
      obtain ⟨h1, h2, h3, h4⟩ := hP s hsP
      exact differentiableAt_ite_limUnder hsP (isOpen_reProdIm_Ioo a b c d)
        (Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
        (fun z hz hzP => hg₀ z (reProdIm_Ioo_subset hz) hzP) hb
    · have hev : g =ᶠ[𝓝 s] g₀ := by
        have hmem : s ∈ ((P : Set ℂ))ᶜ := by simpa using hsP
        filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hmem] with z hz
        have hz' : z ∉ P := by simpa using hz
        simp only [hgdef, if_neg hz']
      exact (hg₀ s hs hsP).congr_of_eventuallyEq hev
  refine rectBdry_residues P R hP (g := g) (fun s hs => (hdiff s hs).differentiableWithinAt) ?_
  intro s _ hsP
  simp only [hgdef, hg₀def, hSdef, if_neg hsP]
  ring

/-! ## S5a (i): `-F'/F` at a zero or pole of finite order -/

/-- **S5a (i).** If `F(s) = (s - ρ)^n u(s)` on a punctured neighbourhood of `ρ`, with `n ∈ ℤ`,
`u` analytic at `ρ` and `u(ρ) ≠ 0`, then `-F'/F - (-n)/(s - ρ)` is bounded near `ρ`: `-F'/F` has a
simple pole with residue `-n` (a zero of order `n ≥ 1`, or a pole of order `-n`). -/
theorem negLogDeriv_sub_isBigO_of_eq {F u : ℂ → ℂ} {ρ : ℂ} {n : ℤ} (hu : AnalyticAt ℂ u ρ)
    (hu0 : u ρ ≠ 0) (hF : ∀ᶠ s in 𝓝[≠] ρ, F s = (s - ρ) ^ n * u s) :
    (fun s => -deriv F s / F s - (-(n : ℂ)) * (s - ρ)⁻¹) =O[𝓝[≠] ρ] (fun _ => (1 : ℂ)) := by
  have hcont : ContinuousAt (fun s => -deriv u s / u s) ρ :=
    (hu.deriv.continuousAt.neg).div hu.continuousAt hu0
  have hO : (fun s => -deriv u s / u s) =O[𝓝[≠] ρ] (fun _ => (1 : ℂ)) :=
    (hcont.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  refine hO.congr' ?_ (EventuallyEq.refl _ _)
  have hF' : ∀ᶠ s in 𝓝[≠] ρ, F =ᶠ[𝓝 s] fun z => (z - ρ) ^ n * u z := by
    rw [eventually_nhdsWithin_iff] at hF ⊢
    filter_upwards [hF.eventually_nhds] with y hy hyρ
    filter_upwards [hy, isOpen_compl_singleton.mem_nhds hyρ] with x hx hxρ
    exact hx hxρ
  have hu0' : ∀ᶠ s in 𝓝[≠] ρ, u s ≠ 0 :=
    (hu.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds
  have hua : ∀ᶠ s in 𝓝[≠] ρ, AnalyticAt ℂ u s :=
    hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  filter_upwards [hF', hu0', hua, self_mem_nhdsWithin] with s hs hus hua' hsρ
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsρ)
  have hder : HasDerivAt (fun z => (z - ρ) ^ n * u z)
      ((n : ℂ) * (s - ρ) ^ (n - 1) * 1 * u s + (s - ρ) ^ n * deriv u s) s := by
    have h1 : HasDerivAt (fun z : ℂ => z - ρ) 1 s := (hasDerivAt_id s).sub_const ρ
    have h0 : HasDerivAt (fun x : ℂ => x ^ n) ((n : ℂ) * (s - ρ) ^ (n - 1)) (s - ρ) :=
      hasDerivAt_zpow n (s - ρ) (Or.inl hsρ')
    have h2 : HasDerivAt (fun z : ℂ => (z - ρ) ^ n) ((n : ℂ) * (s - ρ) ^ (n - 1) * 1) s := by
      first
        | exact HasDerivAt.comp (h₂ := fun x : ℂ => x ^ n) (h := fun z : ℂ => z - ρ) s h0 h1
        | exact h0.comp s h1
        | (rw [mul_one]; exact h0.comp_sub_const s ρ)
    have h3 : HasDerivAt u (deriv u s) s := hua'.differentiableAt.hasDerivAt
    first
      | exact h2.mul h3
      | exact h2.fun_mul h3
      | exact (h2.mul h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => rfl)
  have hFs : F s = (s - ρ) ^ n * u s := hs.eq_of_nhds
  have hdF : deriv F s = (n : ℂ) * (s - ρ) ^ (n - 1) * 1 * u s + (s - ρ) ^ n * deriv u s := by
    rw [hs.deriv_eq]
    exact hder.deriv
  have hpow : (s - ρ) ^ n ≠ 0 := zpow_ne_zero n hsρ'
  rw [hdF, hFs, zpow_sub_one₀ hsρ']
  field_simp
  ring

/-! ## S5a (ii): the pole of `ζ` at `1` -/

/-- `(s - 1) ζ(s)`, extended by its limit `1` at `s = 1`. -/
noncomputable def zetaMulSubOne : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zetaMulSubOne_of_ne {s : ℂ} (hs : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  simp [zetaMulSubOne, hs]

theorem zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  simp [zetaMulSubOne]

/-- `(s - 1) ζ(s)` extends to an entire function (removable singularity at `1`,
`riemannZeta_residue_one`). -/
theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  have h : DifferentiableOn ℂ zetaMulSubOne Set.univ := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
    refine ⟨fun z hz => ?_, ?_⟩
    · have hz1 : z ≠ 1 := hz.2
      have hev : zetaMulSubOne =ᶠ[𝓝 z] fun s => (s - 1) * riemannZeta s := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hz1)]
          with w hw
        exact zetaMulSubOne_of_ne (Set.mem_compl_singleton_iff.mp hw)
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq hev).differentiableWithinAt
    · show ContinuousAt (Function.update (fun s => (s - 1) * riemannZeta s) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  intro z
  exact h.differentiableAt Filter.univ_mem

theorem riemannZeta_eq_zpow_mul {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = (s - 1) ^ (-1 : ℤ) * zetaMulSubOne s := by
  rw [zetaMulSubOne_of_ne hs, zpow_neg_one, inv_mul_cancel_left₀ (sub_ne_zero.mpr hs)]

/-- **S5a (ii).** `-ζ'/ζ - 1/(s - 1)` is bounded near `1`: residue `1`. -/
theorem negLogDeriv_riemannZeta_sub_isBigO_one :
    (fun s => -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹) =O[𝓝[≠] 1]
      (fun _ => (1 : ℂ)) := by
  have h := negLogDeriv_sub_isBigO_of_eq (F := riemannZeta) (u := zetaMulSubOne) (ρ := 1)
    (n := -1) (differentiable_zetaMulSubOne.analyticAt 1)
    (by rw [zetaMulSubOne_one]; exact one_ne_zero)
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact riemannZeta_eq_zpow_mul (Set.mem_compl_singleton_iff.mp hs))
  refine h.congr_left fun s => ?_
  simp

/-! ## S5a (i) for `ζ`: the zeros -/

/-- `ζ` is analytic at every `s ≠ 1` (from `riemannZeta_analyticOnNhd`, `AtomTarget.lean`). -/
theorem zeta_analyticAt {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  riemannZeta_analyticOnNhd s (Set.mem_compl_singleton_iff.mpr hs)

/-- **S5a (i) for `ζ`.** At every `ρ ≠ 1`, with `m = analyticOrderNatAt ζ ρ` (the multiplicity of
`ρ` as a zero, `0` if `ζ(ρ) ≠ 0`), `-ζ'/ζ + m/(s - ρ)` is bounded near `ρ`: residue `-m`. -/
theorem negLogDeriv_riemannZeta_sub_isBigO {ρ : ℂ} (hρ : ρ ≠ 1) :
    (fun s => -deriv riemannZeta s / riemannZeta s -
      (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * (s - ρ)⁻¹) =O[𝓝[≠] ρ]
      (fun _ => (1 : ℂ)) := by
  have hord : analyticOrderAt riemannZeta ρ = (analyticOrderNatAt riemannZeta ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (riemannZeta_analyticOrderAt_ne_top hρ)).symm
  obtain ⟨u, hu, hu0, hF⟩ := (zeta_analyticAt hρ).analyticOrderAt_eq_natCast.mp hord
  have h := negLogDeriv_sub_isBigO_of_eq (F := riemannZeta) (u := u) (ρ := ρ)
    (n := (analyticOrderNatAt riemannZeta ρ : ℤ)) hu hu0
    ((hF.filter_mono nhdsWithin_le_nhds).mono fun s hs => by
      rw [hs, zpow_natCast]
      simp only [smul_eq_mul])
  refine h.congr_left fun s => ?_
  simp

/-! ## S5a (iii): multiplying a principal part by a differentiable function -/

/-- **S5a (iii).** If `φ` is differentiable at `p` and `f - R/(s - p)` is bounded near `p`, then
`f φ - R φ(p)/(s - p)` is bounded near `p`. -/
theorem mul_sub_isBigO_of_isBigO {f φ : ℂ → ℂ} {p R : ℂ} (hφ : DifferentiableAt ℂ φ p)
    (hf : (fun s => f s - R * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ))) :
    (fun s => f s * φ s - R * φ p * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
  have hφ1 : φ =O[𝓝[≠] p] (fun _ => (1 : ℂ)) :=
    (hφ.continuousAt.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  have h1 : (fun s => (f s - R * (s - p)⁻¹) * φ s) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
    simpa using hf.mul hφ1
  have hsl : (fun s => φ s - φ p) =O[𝓝[≠] p] (fun s => s - p) :=
    hφ.hasDerivAt.isBigO_sub.mono nhdsWithin_le_nhds
  have h2 : (fun s => (φ s - φ p) * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
    have h := hsl.mul (isBigO_refl (fun s : ℂ => (s - p)⁻¹) (𝓝[≠] p))
    refine h.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))
  have h3 := h1.add (h2.const_mul_left R)
  refine h3.congr_left fun s => ?_
  ring

/-! ## The Perron integrand `h_x(s) = (-ζ'/ζ)(s) x^s/(s(s + 1))` and its residues -/

/-- `h_x(s) = (-ζ'/ζ)(s) · x^s / (s(s + 1))`. -/
noncomputable def perronH (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta s / riemannZeta s) * ((x : ℂ) ^ s / (s * (s + 1)))

/-- On `Re s = 2`, `h_x` is run 44's `perronIntegrand`, so `ψ₁(x) = (x/2π) ∫ h_x(2 + iy) dy`. -/
theorem perronIntegrand_eq_perronH (x y : ℝ) :
    perronIntegrand x y = perronH x ((2 : ℂ) + y * I) := by
  unfold perronIntegrand perronH perronM
  have h3 : (2 : ℂ) + y * I + 1 = 3 + y * I := by ring
  rw [h3, mul_one_div]

/-- `-ζ'/ζ` is differentiable wherever `s ≠ 1` and `ζ(s) ≠ 0`. -/
theorem differentiableAt_negLogDeriv_zeta {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun s => -deriv riemannZeta s / riemannZeta s) s :=
  ((zeta_analyticAt hs).deriv.differentiableAt.neg).div (differentiableAt_riemannZeta hs) hz

/-- `s ↦ x^s/(s(s + 1))` is differentiable off `0` and `-1`, for `x > 0`. -/
theorem differentiableAt_cpow_div {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : s ≠ 0) (h1 : s + 1 ≠ 0) :
    DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))) s := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact (differentiableAt_id.const_cpow (Or.inl hxc)).div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero h0 h1)

/-- `h_x` is differentiable at every `s ∉ {0, -1, 1}` with `ζ(s) ≠ 0`. -/
theorem differentiableAt_perronH {x : ℝ} (hx : 0 < x) {s : ℂ} (h1 : s ≠ 1) (h0 : s ≠ 0)
    (hm1 : s + 1 ≠ 0) (hz : riemannZeta s ≠ 0) : DifferentiableAt ℂ (perronH x) s :=
  (differentiableAt_negLogDeriv_zeta h1 hz).mul (differentiableAt_cpow_div hx h0 hm1)

/-- **Residue of `h_x` at `1`:** `h_x(s) - (x/2)/(s - 1)` is bounded near `1`. -/
theorem perronH_sub_isBigO_at_one {x : ℝ} (hx : 0 < x) :
    (fun s => perronH x s - (x / 2 : ℂ) * (s - 1)⁻¹) =O[𝓝[≠] 1] (fun _ => (1 : ℂ)) := by
  have hφ := differentiableAt_cpow_div hx (s := 1) one_ne_zero (by norm_num)
  have h := mul_sub_isBigO_of_isBigO (f := fun s => -deriv riemannZeta s / riemannZeta s)
    (R := 1) hφ (negLogDeriv_riemannZeta_sub_isBigO_one.congr_left fun s => by simp only [one_mul])
  refine h.congr_left fun s => ?_
  simp only [perronH, Complex.cpow_one]
  ring

/-- **Residue of `h_x` at `0`:** `h_x(s) - (-ζ'(0)/ζ(0))/s` is bounded near `0` (`ζ(0) = -1/2`). -/
theorem perronH_sub_isBigO_at_zero {x : ℝ} (hx : 0 < x) :
    (fun s => perronH x s - (-deriv riemannZeta 0 / riemannZeta 0) * s⁻¹) =O[𝓝[≠] 0]
      (fun _ => (1 : ℂ)) := by
  have hz0 : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hφ : DifferentiableAt ℂ
      (fun s => (-deriv riemannZeta s / riemannZeta s) * ((x : ℂ) ^ s / (s + 1))) 0 :=
    (differentiableAt_negLogDeriv_zeta zero_ne_one hz0).mul
      ((differentiableAt_id.const_cpow (Or.inl hxc)).div (differentiableAt_id.add_const 1)
        (by norm_num))
  have hf : (fun s : ℂ => s⁻¹ - 1 * (s - 0)⁻¹) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    refine (isBigO_zero (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] (0 : ℂ))).congr_left fun s => ?_
    simp
  have h := mul_sub_isBigO_of_isBigO (f := fun s : ℂ => s⁻¹) hφ hf
  refine h.congr_left fun s => ?_
  simp only [perronH, div_eq_mul_inv, mul_inv, Complex.cpow_zero, sub_zero, zero_add, inv_one]
  ring

/-- **Residue of `h_x` at `ρ ∉ {0, -1, 1}`:** with `m = analyticOrderNatAt ζ ρ`,
`h_x(s) - (-m x^ρ/(ρ(ρ + 1)))/(s - ρ)` is bounded near `ρ`. -/
theorem perronH_sub_isBigO_at_ne {x : ℝ} (hx : 0 < x) {ρ : ℂ} (h1 : ρ ≠ 1) (h0 : ρ ≠ 0)
    (hm1 : ρ + 1 ≠ 0) :
    (fun s => perronH x s - (-(analyticOrderNatAt riemannZeta ρ : ℂ)) *
      ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) * (s - ρ)⁻¹) =O[𝓝[≠] ρ] (fun _ => (1 : ℂ)) :=
  mul_sub_isBigO_of_isBigO (f := fun s => -deriv riemannZeta s / riemannZeta s)
    (φ := fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))) (differentiableAt_cpow_div hx h0 hm1)
    (negLogDeriv_riemannZeta_sub_isBigO h1)

/-! ## The rectangle formula for `h_x` -/

/-- The residues of `h_x` at the points the rectangle formula uses: `x/2` at `1`, `-ζ'(0)/ζ(0)` at `0`,
and `-m_ρ x^ρ/(ρ(ρ + 1))` at every other `ρ ≠ -1`. At `ρ = -1` the formula gives `0`, which is not the
residue there (`ζ'(-1)/(x ζ(-1))`); `rectBdry_perronH` never uses that point, since `a > -1`. -/
noncomputable def perronRes (x : ℝ) (p : ℂ) : ℂ :=
  if p = 1 then (x / 2 : ℂ)
  else if p = 0 then -deriv riemannZeta 0 / riemannZeta 0
  else (-(analyticOrderNatAt riemannZeta p : ℂ)) * ((x : ℂ) ^ p / (p * (p + 1)))

/-- **The rectangle formula for `h_x`.** Let `x > 0`, `-1 < a < 0`, `1 < b`, `c < 0 < d`, and let `Z`
be a finite set of points strictly inside `[a, b] × [c, d]`, none equal to `0` or `1`, containing
every zero of `ζ` in the closed rectangle. Then
`∮ h_x = 2πi (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1)))`, `m_ρ = analyticOrderNatAt ζ ρ`. -/
theorem rectBdry_perronH {x a b c d : ℝ} (hx : 0 < x) (ha1 : -1 < a) (ha0 : a < 0) (hb : 1 < b)
    (hc : c < 0) (hd : 0 < d) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d)
    (hZ01 : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ≠ 1)
    (hzeros : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ≠ 1 →
      riemannZeta s = 0 → s ∈ Z) :
    rectBdry (perronH x) a b c d = 2 * π * I * ((x / 2 : ℂ) +
      (-deriv riemannZeta 0 / riemannZeta 0) +
      ∑ ρ ∈ Z, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)))) := by
  classical
  have h1Z : (1 : ℂ) ∉ Z := fun h => (hZ01 1 h).2 rfl
  have h0Z : (0 : ℂ) ∉ Z := fun h => (hZ01 0 h).1 rfl
  have h10 : (1 : ℂ) ∉ insert (0 : ℂ) Z := by
    rw [Finset.mem_insert, not_or]
    exact ⟨one_ne_zero, h1Z⟩
  have hre : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), a ≤ s.re := by
    intro s hs
    have h := (Complex.mem_reProdIm.mp hs).1
    rw [Set.uIcc_of_le (by linarith)] at h
    exact h.1
  have hm1 : ∀ s : ℂ, a ≤ s.re → s + 1 ≠ 0 := by
    intro s hs h
    have h' : (s + 1).re = 0 := by rw [h, Complex.zero_re]
    simp at h'
    linarith
  have hPin : ∀ p ∈ insert (1 : ℂ) (insert 0 Z), a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.one_re, Complex.one_im] <;> linarith
    rcases Finset.mem_insert.mp hp' with rfl | hpZ
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Complex.zero_re, Complex.zero_im] <;> linarith
    · exact hZ p hpZ
  have hdf : ∀ s ∈ Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d), s ∉ insert (1 : ℂ) (insert 0 Z) →
      DifferentiableAt ℂ (perronH x) s := by
    intro s hs hsP
    have hs1 : s ≠ 1 := fun h => hsP (by rw [h]; exact Finset.mem_insert_self 1 _)
    have hs0 : s ≠ 0 := fun h => hsP (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self 0 Z))
    have hsZ : s ∉ Z := fun h => hsP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hz : riemannZeta s ≠ 0 := fun h => hsZ (hzeros s hs hs1 h)
    exact differentiableAt_perronH hx hs1 hs0 (hm1 s (hre s hs)) hz
  have hpp : ∀ p ∈ insert (1 : ℂ) (insert 0 Z),
      (fun s => perronH x s - perronRes x p * (s - p)⁻¹) =O[𝓝[≠] p] (fun _ => (1 : ℂ)) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rw [perronRes, if_pos rfl]
      exact perronH_sub_isBigO_at_one hx
    rcases Finset.mem_insert.mp hp' with rfl | hpZ
    · rw [perronRes, if_neg zero_ne_one, if_pos rfl]
      refine (perronH_sub_isBigO_at_zero hx).congr_left fun s => ?_
      simp only [sub_zero]
    · rw [perronRes, if_neg (hZ01 p hpZ).2, if_neg (hZ01 p hpZ).1]
      have hpre : a < p.re := (hZ p hpZ).1
      exact perronH_sub_isBigO_at_ne hx (hZ01 p hpZ).2 (hZ01 p hpZ).1 (hm1 p hpre.le)
  rw [rectBdry_residues_of_isBigO _ _ hPin hdf hpp, Finset.sum_insert h10, Finset.sum_insert h0Z]
  have hsumZ : ∑ ρ ∈ Z, perronRes x ρ =
      ∑ ρ ∈ Z, (-(analyticOrderNatAt riemannZeta ρ : ℂ)) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [perronRes, if_neg (hZ01 ρ hρ).2, if_neg (hZ01 ρ hρ).1]
  have hR1 : perronRes x 1 = (x / 2 : ℂ) := by rw [perronRes, if_pos rfl]
  have hR0 : perronRes x 0 = -deriv riemannZeta 0 / riemannZeta 0 := by
    rw [perronRes, if_neg zero_ne_one, if_pos rfl]
  rw [hsumZ, hR1, hR0]
  ring

end MPCClean

#print axioms MPCClean.isOpen_reProdIm_Ioo
#print axioms MPCClean.reProdIm_Ioo_subset
#print axioms MPCClean.one_isLittleO_inv_sub
#print axioms MPCClean.differentiableAt_sum_inv_sub
#print axioms MPCClean.differentiableAt_ite_limUnder
#print axioms MPCClean.rectBdry_residues_of_isBigO
#print axioms MPCClean.negLogDeriv_sub_isBigO_of_eq
#print axioms MPCClean.zetaMulSubOne_of_ne
#print axioms MPCClean.zetaMulSubOne_one
#print axioms MPCClean.differentiable_zetaMulSubOne
#print axioms MPCClean.riemannZeta_eq_zpow_mul
#print axioms MPCClean.negLogDeriv_riemannZeta_sub_isBigO_one
#print axioms MPCClean.zeta_analyticAt
#print axioms MPCClean.negLogDeriv_riemannZeta_sub_isBigO
#print axioms MPCClean.mul_sub_isBigO_of_isBigO
#print axioms MPCClean.perronIntegrand_eq_perronH
#print axioms MPCClean.differentiableAt_negLogDeriv_zeta
#print axioms MPCClean.differentiableAt_cpow_div
#print axioms MPCClean.differentiableAt_perronH
#print axioms MPCClean.perronH_sub_isBigO_at_one
#print axioms MPCClean.perronH_sub_isBigO_at_zero
#print axioms MPCClean.perronH_sub_isBigO_at_ne
#print axioms MPCClean.rectBdry_perronH
