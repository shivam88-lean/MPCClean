import MPCClean.PCCStatement
import MPCClean.AHWitness
import MPCClean.AHTarget

/-!
# The Fourier side of the `K₂` pair sum (angle 8)

`K₂(u) = 2 (sin 2πu / 2πu)²` is the Fourier transform of the Fejér weight `(1 - |α|/2)₊`:
`∫_{-2}^{2} (1 - |α|/2) cos(2παu) dα = K₂(u)`. So integrating Montgomery's `F(α, T)` against that
weight gives the normalized `K₂` pair sum exactly, at every finite `T`:

  `∫_{-2}^{2} (1 - |α|/2) F(α, T) dα = (T/2π · log T)⁻¹ ∑_{γ, γ'} K₂((γ - γ') log T / 2π) w(γ - γ')`,

the sum running over ordered pairs from the multiset `Γ`, multiplicity counted. `AHWitness.lean`
left this step out. This file proves, for any finite multiset `Γ` of reals (no hypothesis on `ζ`):

* `integral_fejer2_cos`, `integral_fejer2_K2`: the Fourier identity;
* `integral_multiset_sum_map`: interval integrals commute with finite multiset sums;
* `integral_fejer2_montgomeryF`: the identity above, for every `T`;
* `offDiagK2_zero_eq`: for `T ≥ 1`, `offDiagK2` at gap `0` (diagonal included) equals this
  integral; for a gap `η > 0` the near-diagonal pairs it drops are not determined by `F`;
* `fejer2_integral_ge_card`: positivity at finite `T`: for `T > 1` the integral is at least
  `2 · #Γ · (T/2π · log T)⁻¹` (the diagonal pairs);
* `montgomeryF_neg`, `integral_fejer2_split`: `F` is even in `α`, and the integral equals
  `2 ∫₀¹ (1 - α/2) F + ∫₁² (2 - α) F`;
* `integral_two_sub_F_ge`: hence `∫₁² (2 - α) F ≥ 2 · #Γ · (T/2π · log T)⁻¹ - 2 ∫₀¹ (1 - α/2) F`.

Run 4's bound `∫₁² (2 - α) F ≥ 1/3 - o(1)` follows from the last line once one adds, for the zero
data under RH, `#Γ ~ (T/2π) log T` and Montgomery's theorem on all of `[0, 1]`, including the term
`T^{-2α} log T` that carries the mass at `α = 0` (so `2 ∫₀¹ (1 - α/2) F → 5/3`). Those inputs are
not proved here; `MontgomerySmallAlphaStatement` covers only `[δ, 1]` and does not suffice.
-/

namespace MPCClean

open Real

/-- `∫₀² (1 - α/2) cos(cα) dα = sinc(c)²`. -/
theorem integral_tri_right (c : ℝ) :
    ∫ α in (0 : ℝ)..2, (1 - α / 2) * Real.cos (c * α) = Real.sinc c ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    have h : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun α : ℝ => α - α * α / 4) ((1 - x / 2) * Real.cos (0 * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => α - α * α / 4) (1 - (1 * x + x * 1) / 4) x :=
        (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 4)
      convert h1 using 1
      rw [zero_mul, Real.cos_zero]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((by fun_prop : Continuous fun x : ℝ => (1 - x / 2) * Real.cos (0 * x)).intervalIntegrable
        0 2)]
    rw [Real.sinc_zero]
    norm_num
  · have hc' : c ≠ 0 := hc
    have h : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt
          (fun α : ℝ => (1 - α / 2) * Real.sin (c * α) / c - Real.cos (c * α) / (2 * c ^ 2))
          ((1 - x / 2) * Real.cos (c * x)) x := by
      intro x _
      have hl : HasDerivAt (fun α : ℝ => 1 - α / 2) (-(1 / 2)) x :=
        ((hasDerivAt_id' x).div_const 2).const_sub 1
      have hlin : HasDerivAt (fun α : ℝ => c * α) (c * 1) x := (hasDerivAt_id' x).const_mul c
      have h1 := ((hl.mul hlin.sin).div_const c).sub (hlin.cos.div_const (2 * c ^ 2))
      convert h1 using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((by fun_prop : Continuous fun x : ℝ => (1 - x / 2) * Real.cos (c * x)).intervalIntegrable
        0 2)]
    have h2 : Real.cos (c * 2) = 1 - 2 * Real.sin c ^ 2 := by
      rw [show c * 2 = 2 * c by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq c]
    rw [Real.sinc_of_ne_zero hc']
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, h2]
    field_simp
    ring

/-- The Fejér identity of width 2: `∫_{-2}^{2} (1 - |α|/2) cos(cα) dα = 2 sinc(c)²`. -/
theorem integral_fejer2_cos (c : ℝ) :
    ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * Real.cos (c * α) = 2 * Real.sinc c ^ 2 := by
  have hcont : Continuous (fun α : ℝ => (1 - |α| / 2) * Real.cos (c * α)) := by fun_prop
  have hR : ∫ α in (0 : ℝ)..2, (1 - |α| / 2) * Real.cos (c * α) = Real.sinc c ^ 2 := by
    rw [← integral_tri_right c]
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hα
    simp only [abs_of_nonneg hα.1]
  have hL : ∫ α in (-2 : ℝ)..0, (1 - |α| / 2) * Real.cos (c * α) = Real.sinc c ^ 2 := by
    rw [← hR]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 2)
      (f := fun α : ℝ => (1 - |α| / 2) * Real.cos (c * α))
    simp only [neg_zero, abs_neg, mul_neg, Real.cos_neg] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-2) 0)
    (hcont.intervalIntegrable 0 2), hL, hR]
  ring

/-- `K₂` is the Fourier transform of the Fejér weight `(1 - |α|/2)₊`. -/
theorem integral_fejer2_K2 (u : ℝ) :
    ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * Real.cos (2 * π * u * α) = K2 u := by
  unfold K2
  exact integral_fejer2_cos _

/-- Interval integrals commute with finite multiset sums of continuous functions. -/
theorem integral_multiset_sum_map {ι : Type*} (s : Multiset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) :
    ∫ x in a..b, (s.map (fun i => f i x)).sum = (s.map (fun i => ∫ x in a..b, f i x)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro i s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [intervalIntegral.integral_add ((hf i).intervalIntegrable a b)
      ((continuous_multiset_sum s (fun j _ => hf j)).intervalIntegrable a b), ih]

/-- The Fourier side of the `K₂` pair sum, exact at every `T`:
`∫_{-2}^{2} (1 - |α|/2) F(α, T) dα = (T/2π · log T)⁻¹ ∑ K₂((γ - γ') log T / 2π) w(γ - γ')`. -/
theorem integral_fejer2_montgomeryF (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          K2 ((p.1 - p.2) * Real.log T / (2 * π)) * mWeight (p.1 - p.2))).sum := by
  have h1 : ∀ α : ℝ, (1 - |α| / 2) * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => (1 - |α| / 2) *
          (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)))).sum := by
    intro α
    unfold montgomeryF
    rw [Multiset.sum_map_mul_left]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, integral_multiset_sum_map]
  · congr 1
    congr 1
    refine Multiset.map_congr rfl (fun p _ => ?_)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have h2 : ∀ α : ℝ, (1 - |α| / 2) *
        (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
        = (1 - |α| / 2) * Real.cos (2 * π * ((p.1 - p.2) * Real.log T / (2 * π)) * α)
          * mWeight (p.1 - p.2) := by
      intro α
      have h3 : 2 * π * ((p.1 - p.2) * Real.log T / (2 * π)) * α
          = α * (p.1 - p.2) * Real.log T := by
        field_simp
      rw [h3]
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_mul_const, integral_fejer2_K2]
  · intro p
    show Continuous (fun α : ℝ =>
      (1 - |α| / 2) * (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)))
    fun_prop

/-- A sum over the pair multiset `s ×ˢ t` of a function of the difference is an iterated sum. -/
theorem multiset_sum_product_sub (s t : Multiset ℝ) (g : ℝ → ℝ) :
    ((s ×ˢ t).map (fun p : ℝ × ℝ => g (p.1 - p.2))).sum
      = (s.map (fun a => (t.map (fun b => g (a - b))).sum)).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp [Multiset.cons_product, ih]

/-- Positivity on a multiset: for `g ≥ 0`, the pair sum over `Γ ×ˢ Γ` is at least
`#Γ · g 0` (the diagonal pairs, one per element counted with multiplicity). -/
theorem multiset_pair_sum_ge (Γ : Multiset ℝ) (g : ℝ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (Γ.card : ℝ) * g 0 ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => g (p.1 - p.2))).sum := by
  rw [multiset_sum_product_sub]
  have hrow : ∀ a ∈ Γ, g 0 ≤ (Γ.map (fun b => g (a - b))).sum := by
    intro a ha
    have hmem : g (a - a) ∈ Γ.map (fun b => g (a - b)) :=
      Multiset.mem_map_of_mem (fun b => g (a - b)) ha
    rw [sub_self] at hmem
    refine Multiset.single_le_sum (fun x hx => ?_) _ hmem
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hg _
  calc (Γ.card : ℝ) * g 0 = (Γ.map (fun _ => g 0)).sum := by simp
    _ ≤ (Γ.map (fun a => (Γ.map (fun b => g (a - b))).sum)).sum :=
      Multiset.sum_map_le_sum_map _ _ hrow

/-- Positivity at finite `T`: for `T > 1`,
`∫_{-2}^{2} (1 - |α|/2) F(α, T) dα ≥ 2 · #Γ · (T/2π · log T)⁻¹`. -/
theorem fejer2_integral_ge_card (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) :
    2 * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
      ≤ ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α := by
  rw [integral_fejer2_montgomeryF]
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 : 0 < Real.log T := Real.log_pos hT
    have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
    positivity
  have key := multiset_pair_sum_ge Γ (fun u => K2 (u * Real.log T / (2 * π)) * mWeight u)
    (fun u => mul_nonneg (K2_nonneg _) (by unfold mWeight; positivity))
  have hg0 : K2 (0 * Real.log T / (2 * π)) * mWeight 0 = 2 := by
    rw [zero_mul, zero_div, K2_zero]
    norm_num [mWeight]
  have key' : (Γ.card : ℝ) * 2 ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
      K2 ((p.1 - p.2) * Real.log T / (2 * π)) * mWeight (p.1 - p.2))).sum :=
    calc (Γ.card : ℝ) * 2
        = (Γ.card : ℝ) * (K2 (0 * Real.log T / (2 * π)) * mWeight 0) := by rw [hg0]
      _ ≤ _ := key
  have hmul := mul_le_mul_of_nonneg_left key' hC
  calc 2 * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
      = (T / (2 * π) * Real.log T)⁻¹ * ((Γ.card : ℝ) * 2) := by ring
    _ ≤ _ := hmul

/-- For `T ≥ 1`, `offDiagK2` at gap `0` (all pairs, diagonal included) equals the Fejér integral
of `F`. For a gap `η > 0` it is that integral minus the near-diagonal pairs, which `F` does not
determine, so `AHOffDiagTarget` is not a statement about `F` alone. -/
theorem offDiagK2_zero_eq (Γ : Multiset ℝ) {T : ℝ} (hT : 1 ≤ T) :
    offDiagK2 0 Γ T = ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α := by
  rw [integral_fejer2_montgomeryF]
  unfold offDiagK2
  rw [Multiset.filter_eq_self.mpr]
  intro p _
  exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hT)) (by positivity)

/-- `F(α, T)` is even in `α`. -/
theorem montgomeryF_neg (Γ : Multiset ℝ) (T α : ℝ) :
    montgomeryF Γ T (-α) = montgomeryF Γ T α := by
  simp only [montgomeryF, neg_mul, Real.cos_neg]

/-- `∫_{-2}^{2} (1 - |α|/2) F = 2 ∫₀¹ (1 - α/2) F + ∫₁² (2 - α) F`. -/
theorem integral_fejer2_split (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α
      = 2 * (∫ α in (0 : ℝ)..1, (1 - α / 2) * montgomeryF Γ T α)
        + ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF Γ T α := by
  have hF := montgomeryF_continuous Γ T
  have hcont : Continuous (fun α : ℝ => (1 - |α| / 2) * montgomeryF Γ T α) :=
    (by fun_prop : Continuous fun α : ℝ => 1 - |α| / 2).mul hF
  have hcont' : Continuous (fun α : ℝ => (1 - α / 2) * montgomeryF Γ T α) :=
    (by fun_prop : Continuous fun α : ℝ => 1 - α / 2).mul hF
  have hR : ∫ α in (0 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α
      = ∫ α in (0 : ℝ)..2, (1 - α / 2) * montgomeryF Γ T α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hα
    simp only [abs_of_nonneg hα.1]
  have hL : ∫ α in (-2 : ℝ)..0, (1 - |α| / 2) * montgomeryF Γ T α
      = ∫ α in (0 : ℝ)..2, (1 - |α| / 2) * montgomeryF Γ T α := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 2)
      (f := fun α : ℝ => (1 - |α| / 2) * montgomeryF Γ T α)
    simp only [neg_zero, abs_neg, montgomeryF_neg] at h
    exact h.symm
  have h02 : ∫ α in (0 : ℝ)..2, (1 - α / 2) * montgomeryF Γ T α
      = (∫ α in (0 : ℝ)..1, (1 - α / 2) * montgomeryF Γ T α)
        + ∫ α in (1 : ℝ)..2, (1 - α / 2) * montgomeryF Γ T α := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont'.intervalIntegrable 0 1)
      (hcont'.intervalIntegrable 1 2)]
  have h12 : ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF Γ T α
      = 2 * ∫ α in (1 : ℝ)..2, (1 - α / 2) * montgomeryF Γ T α := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    show (2 - α) * montgomeryF Γ T α = 2 * ((1 - α / 2) * montgomeryF Γ T α)
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-2) 0)
    (hcont.intervalIntegrable 0 2), hL, hR, h02, h12]
  ring

/-- Finite-`T` form of run 4's positivity bound on `(1, 2)`: for `T > 1`,
`∫₁² (2 - α) F ≥ 2 · #Γ · (T/2π · log T)⁻¹ - 2 ∫₀¹ (1 - α/2) F`. -/
theorem integral_two_sub_F_ge (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) :
    2 * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
        - 2 * (∫ α in (0 : ℝ)..1, (1 - α / 2) * montgomeryF Γ T α)
      ≤ ∫ α in (1 : ℝ)..2, (2 - α) * montgomeryF Γ T α := by
  have h1 := fejer2_integral_ge_card Γ hT
  rw [integral_fejer2_split] at h1
  linarith

end MPCClean

#print axioms MPCClean.integral_tri_right
#print axioms MPCClean.integral_fejer2_cos
#print axioms MPCClean.integral_fejer2_K2
#print axioms MPCClean.integral_multiset_sum_map
#print axioms MPCClean.integral_fejer2_montgomeryF
#print axioms MPCClean.multiset_pair_sum_ge
#print axioms MPCClean.fejer2_integral_ge_card
#print axioms MPCClean.offDiagK2_zero_eq
#print axioms MPCClean.montgomeryF_neg
#print axioms MPCClean.integral_fejer2_split
#print axioms MPCClean.integral_two_sub_F_ge
