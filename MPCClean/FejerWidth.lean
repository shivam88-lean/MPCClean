import MPCClean.PCCStatement
import MPCClean.AHWitness
import MPCClean.AHTarget
import MPCClean.FejerSide

/-!
# Fejér weights of every width `L > 0` (run 8)

`FejerSide.lean` treats the width-2 weight `(1 - |α|/2)₊`. This file does every width `L > 0`.
With `K_L(u) = L · sinc(πLu)²`,

  `∫_{-L}^{L} (1 - |α|/L) cos(cα) dα = L · sinc(cL/2)²`,   so   `∫_{-L}^{L} (1 - |α|/L) cos(2παu) dα = K_L(u)`,

and integrating Montgomery's `F(α, T)` against the weight gives the normalized `K_L` pair sum
exactly, at every finite `T`. For any finite multiset `Γ` of reals (no hypothesis on `ζ`):

* `integral_triL_right`, `integral_fejerL_cos`, `integral_fejerL_KL`: the Fourier identity;
  `integral_fejerL_two` recovers `FejerSide`'s width-2 case, and `KL_two` says `K_2 = K2`;
* `integral_fejerL_montgomeryF`: `∫_{-L}^{L} (1 - |α|/L) F(α, T) dα
  = (T/2π · log T)⁻¹ ∑_{γ, γ'} K_L((γ - γ') log T / 2π) w(γ - γ')`, for every `L > 0`, every `T`;
* `fejerL_integral_ge_card`: positivity at finite `T > 1`: the integral is at least
  `L · #Γ · (T/2π · log T)⁻¹` (the diagonal pairs, multiplicity counted);
* `integral_fejerL_split`, `integral_tailL_ge`: for `L ≥ 1` the integral is
  `2 ∫₀¹ (1 - α/L) F + 2 ∫₁ᴸ (1 - α/L) F`, hence a finite-`T` lower bound for the tail;
* `KL_eq_zero_of_mul`, `KL_even_halfInt`, `KL_pair_sum_halfInt_even`: `K_L` vanishes at nonzero
  multiples of `1/L`; for every even width `L = 2m`, distinct points whose differences all lie in
  `½ℤ` (Alternative-Hypothesis configurations) attain the positivity bound `L · n` exactly.

Not formalized: the asymptotic reading. With `#Γ ~ (T/2π) log T` and Montgomery's theorem on all
of `[0, 1]` (including the `T^{-2α} log T` term), the tail bound becomes
`2 ∫₁ᴸ (1 - α/L) F ≥ L - 2 + 2/(3L) - o(1)`, while PCC gives `(L - 1)²/L = L - 2 + 1/L`: the
positivity bound misses PCC by `1/(3L)` at every width, and AH meets it at every even width.
-/

namespace MPCClean

open Real

/-- `∫₀ᴸ (1 - α/L) cos(cα) dα = (L/2) · sinc(cL/2)²` for `L > 0`. -/
theorem integral_triL_right {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ∫ α in (0 : ℝ)..L, (1 - α / L) * Real.cos (c * α) = L / 2 * Real.sinc (c * L / 2) ^ 2 := by
  have hL0 : L ≠ 0 := hL.ne'
  by_cases hc : c = 0
  · subst hc
    have h : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun α : ℝ => α - α * α / (2 * L)) ((1 - x / L) * Real.cos (0 * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => α - α * α / (2 * L))
          (1 - (1 * x + x * 1) / (2 * L)) x :=
        (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const (2 * L))
      convert h1 using 1
      rw [zero_mul, Real.cos_zero, mul_one]
      field_simp
      try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((by fun_prop : Continuous fun x : ℝ => (1 - x / L) * Real.cos (0 * x)).intervalIntegrable
        0 L)]
    simp only [zero_mul, mul_zero, zero_div, sub_zero, sub_self, Real.sinc_zero, one_pow, mul_one]
    field_simp
    try ring
  · have h : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt
          (fun α : ℝ => (L - α) * Real.sin (c * α) / (L * c) - Real.cos (c * α) / (L * c ^ 2))
          ((1 - x / L) * Real.cos (c * x)) x := by
      intro x _
      have hl : HasDerivAt (fun α : ℝ => L - α) (-1) x := (hasDerivAt_id' x).const_sub L
      have hlin : HasDerivAt (fun α : ℝ => c * α) (c * 1) x := (hasDerivAt_id' x).const_mul c
      have h1 := ((hl.mul hlin.sin).div_const (L * c)).sub (hlin.cos.div_const (L * c ^ 2))
      convert h1 using 1
      field_simp
      try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((by fun_prop : Continuous fun x : ℝ => (1 - x / L) * Real.cos (c * x)).intervalIntegrable
        0 L)]
    have hcl : c * L / 2 ≠ 0 := div_ne_zero (mul_ne_zero hc hL0) two_ne_zero
    have h2' : ∀ y : ℝ, Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := fun y => by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq y]
    have h2 : Real.cos (c * L) = 1 - 2 * Real.sin (c * L / 2) ^ 2 := by
      have h3 := h2' (c * L / 2)
      rwa [show 2 * (c * L / 2) = c * L by ring] at h3
    rw [Real.sinc_of_ne_zero hcl]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_self, zero_mul, zero_div, h2]
    field_simp
    try ring

/-- The Fejér identity of width `L > 0`: `∫_{-L}^{L} (1 - |α|/L) cos(cα) dα = L · sinc(cL/2)²`. -/
theorem integral_fejerL_cos {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ∫ α in (-L)..L, (1 - |α| / L) * Real.cos (c * α) = L * Real.sinc (c * L / 2) ^ 2 := by
  have hcont : Continuous (fun α : ℝ => (1 - |α| / L) * Real.cos (c * α)) := by fun_prop
  have hR : ∫ α in (0 : ℝ)..L, (1 - |α| / L) * Real.cos (c * α)
      = L / 2 * Real.sinc (c * L / 2) ^ 2 := by
    rw [← integral_triL_right hL c]
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le hL.le] at hα
    simp only [abs_of_nonneg hα.1]
  have hLeft : ∫ α in (-L)..0, (1 - |α| / L) * Real.cos (c * α)
      = L / 2 * Real.sinc (c * L / 2) ^ 2 := by
    rw [← hR]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := L)
      (f := fun α : ℝ => (1 - |α| / L) * Real.cos (c * α))
    simp only [neg_zero, abs_neg, mul_neg, Real.cos_neg] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-L) 0)
    (hcont.intervalIntegrable 0 L), hLeft, hR]
  ring

/-- Cross-check: at `L = 2` this is `FejerSide`'s `integral_fejer2_cos`. -/
theorem integral_fejerL_two (c : ℝ) :
    ∫ α in (-2 : ℝ)..2, (1 - |α| / 2) * Real.cos (c * α) = 2 * Real.sinc c ^ 2 := by
  rw [integral_fejerL_cos (by norm_num : (0 : ℝ) < 2), show c * 2 / 2 = c by ring]

/-- The Fejér kernel of width `L`: `K_L(u) = L · sinc(πLu)²`. -/
noncomputable def KL (L u : ℝ) : ℝ := L * Real.sinc (π * L * u) ^ 2

/-- Width 2 gives `AHWitness`'s `K2`. -/
theorem KL_two : KL 2 = K2 := by
  funext u
  unfold KL K2
  rw [show π * 2 * u = 2 * π * u by ring]

theorem KL_nonneg {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : 0 ≤ KL L u :=
  mul_nonneg hL (sq_nonneg _)

theorem KL_zero (L : ℝ) : KL L 0 = L := by
  simp [KL]

/-- `K_L` is the Fourier transform of the Fejér weight `(1 - |α|/L)₊`. -/
theorem integral_fejerL_KL {L : ℝ} (hL : 0 < L) (u : ℝ) :
    ∫ α in (-L)..L, (1 - |α| / L) * Real.cos (2 * π * u * α) = KL L u := by
  unfold KL
  rw [integral_fejerL_cos hL, show 2 * π * u * L / 2 = π * L * u by ring]

/-- The Fourier side of the `K_L` pair sum, exact at every `T`, for every width `L > 0`. -/
theorem integral_fejerL_montgomeryF {L : ℝ} (hL : 0 < L) (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (-L)..L, (1 - |α| / L) * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
          KL L ((p.1 - p.2) * Real.log T / (2 * π)) * mWeight (p.1 - p.2))).sum := by
  have h1 : ∀ α : ℝ, (1 - |α| / L) * montgomeryF Γ T α
      = (T / (2 * π) * Real.log T)⁻¹ *
        ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ => (1 - |α| / L) *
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
    have h2 : ∀ α : ℝ, (1 - |α| / L) *
        (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2))
        = (1 - |α| / L) * Real.cos (2 * π * ((p.1 - p.2) * Real.log T / (2 * π)) * α)
          * mWeight (p.1 - p.2) := by
      intro α
      have h3 : 2 * π * ((p.1 - p.2) * Real.log T / (2 * π)) * α
          = α * (p.1 - p.2) * Real.log T := by
        field_simp
      rw [h3]
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_mul_const, integral_fejerL_KL hL]
  · intro p
    show Continuous (fun α : ℝ =>
      (1 - |α| / L) * (Real.cos (α * (p.1 - p.2) * Real.log T) * mWeight (p.1 - p.2)))
    fun_prop

/-- Positivity at finite `T > 1`, width `L > 0`:
`∫_{-L}^{L} (1 - |α|/L) F(α, T) dα ≥ L · #Γ · (T/2π · log T)⁻¹`. -/
theorem fejerL_integral_ge_card {L : ℝ} (hL : 0 < L) (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) :
    L * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
      ≤ ∫ α in (-L)..L, (1 - |α| / L) * montgomeryF Γ T α := by
  rw [integral_fejerL_montgomeryF hL]
  have hC : 0 ≤ (T / (2 * π) * Real.log T)⁻¹ := by
    have h1 : 0 < Real.log T := Real.log_pos hT
    have h2 : 0 < T / (2 * π) := div_pos (by linarith) (by positivity)
    positivity
  have key := multiset_pair_sum_ge Γ (fun u => KL L (u * Real.log T / (2 * π)) * mWeight u)
    (fun u => mul_nonneg (KL_nonneg hL.le _) (by unfold mWeight; positivity))
  have hg0 : KL L (0 * Real.log T / (2 * π)) * mWeight 0 = L := by
    rw [zero_mul, zero_div, KL_zero]
    norm_num [mWeight]
  have key' : (Γ.card : ℝ) * L ≤ ((Γ ×ˢ Γ).map (fun p : ℝ × ℝ =>
      KL L ((p.1 - p.2) * Real.log T / (2 * π)) * mWeight (p.1 - p.2))).sum :=
    calc (Γ.card : ℝ) * L
        = (Γ.card : ℝ) * (KL L (0 * Real.log T / (2 * π)) * mWeight 0) := by rw [hg0]
      _ ≤ _ := key
  have hmul := mul_le_mul_of_nonneg_left key' hC
  calc L * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
      = (T / (2 * π) * Real.log T)⁻¹ * ((Γ.card : ℝ) * L) := by ring
    _ ≤ _ := hmul

/-- For `L ≥ 1`: `∫_{-L}^{L} (1 - |α|/L) F = 2 ∫₀¹ (1 - α/L) F + 2 ∫₁ᴸ (1 - α/L) F`. -/
theorem integral_fejerL_split {L : ℝ} (hL : 1 ≤ L) (Γ : Multiset ℝ) (T : ℝ) :
    ∫ α in (-L)..L, (1 - |α| / L) * montgomeryF Γ T α
      = 2 * (∫ α in (0 : ℝ)..1, (1 - α / L) * montgomeryF Γ T α)
        + 2 * ∫ α in (1 : ℝ)..L, (1 - α / L) * montgomeryF Γ T α := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hF := montgomeryF_continuous Γ T
  have hcont : Continuous (fun α : ℝ => (1 - |α| / L) * montgomeryF Γ T α) :=
    (by fun_prop : Continuous fun α : ℝ => 1 - |α| / L).mul hF
  have hcont' : Continuous (fun α : ℝ => (1 - α / L) * montgomeryF Γ T α) :=
    (by fun_prop : Continuous fun α : ℝ => 1 - α / L).mul hF
  have hR : ∫ α in (0 : ℝ)..L, (1 - |α| / L) * montgomeryF Γ T α
      = ∫ α in (0 : ℝ)..L, (1 - α / L) * montgomeryF Γ T α := by
    refine intervalIntegral.integral_congr (fun α hα => ?_)
    rw [Set.uIcc_of_le hL0] at hα
    simp only [abs_of_nonneg hα.1]
  have hLeft : ∫ α in (-L)..0, (1 - |α| / L) * montgomeryF Γ T α
      = ∫ α in (0 : ℝ)..L, (1 - |α| / L) * montgomeryF Γ T α := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := L)
      (f := fun α : ℝ => (1 - |α| / L) * montgomeryF Γ T α)
    simp only [neg_zero, abs_neg, montgomeryF_neg] at h
    exact h.symm
  have h0L : ∫ α in (0 : ℝ)..L, (1 - α / L) * montgomeryF Γ T α
      = (∫ α in (0 : ℝ)..1, (1 - α / L) * montgomeryF Γ T α)
        + ∫ α in (1 : ℝ)..L, (1 - α / L) * montgomeryF Γ T α := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont'.intervalIntegrable 0 1)
      (hcont'.intervalIntegrable 1 L)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-L) 0)
    (hcont.intervalIntegrable 0 L), hLeft, hR, h0L]
  ring

/-- Finite-`T` tail bound, width `L ≥ 1`, `T > 1`:
`2 ∫₁ᴸ (1 - α/L) F ≥ L · #Γ · (T/2π · log T)⁻¹ - 2 ∫₀¹ (1 - α/L) F`. -/
theorem integral_tailL_ge {L : ℝ} (hL : 1 ≤ L) (Γ : Multiset ℝ) {T : ℝ} (hT : 1 < T) :
    L * (Γ.card : ℝ) * (T / (2 * π) * Real.log T)⁻¹
        - 2 * (∫ α in (0 : ℝ)..1, (1 - α / L) * montgomeryF Γ T α)
      ≤ 2 * ∫ α in (1 : ℝ)..L, (1 - α / L) * montgomeryF Γ T α := by
  have h1 := fejerL_integral_ge_card (by linarith : (0 : ℝ) < L) Γ hT
  rw [integral_fejerL_split hL] at h1
  linarith

/-- `K_L(u) = 0` whenever `L · u` is a nonzero integer. -/
theorem KL_eq_zero_of_mul {L u : ℝ} {k : ℤ} (hk : k ≠ 0) (hu : L * u = k) : KL L u = 0 := by
  unfold KL
  have hx : π * L * u = (k : ℝ) * π := by
    rw [mul_assoc, hu, mul_comm]
  have hne : (k : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  rw [hx, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi]
  simp

/-- At every even width `L = 2m`, `K_L` vanishes at every nonzero half-integer. -/
theorem KL_even_halfInt (m : ℕ) (hm : 0 < m) {j : ℤ} (hj : j ≠ 0) :
    KL (2 * m) ((j : ℝ) / 2) = 0 := by
  have hk : (m : ℤ) * j ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hj
  refine KL_eq_zero_of_mul hk ?_
  push_cast
  ring

/-- At every even width `L = 2m`, distinct points whose differences all lie in `½ℤ` attain the
positivity bound: `∑_{i,j} K_L(x_i - x_j) = L · n`. -/
theorem KL_pair_sum_halfInt_even {n : ℕ} (m : ℕ) (hm : 0 < m) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hhalf : ∀ i j, ∃ k : ℤ, x i - x j = (k : ℝ) / 2) :
    ∑ i, ∑ j, KL (2 * m) (x i - x j) = 2 * m * n := by
  have hrow : ∀ i, ∑ j, KL (2 * m) (x i - x j) = 2 * m := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [sub_self, KL_zero]
    · intro j _ hji
      obtain ⟨k, hk⟩ := hhalf i j
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hji
        apply hx
        have h0 : x i - x j = 0 := by
          rw [hk]
          simp
        linarith
      rw [hk, KL_even_halfInt m hm hk0]
    · intro h
      exact absurd (Finset.mem_univ i) h
  calc ∑ i, ∑ j, KL (2 * m) (x i - x j) = ∑ _i : Fin n, (2 * (m : ℝ)) :=
        Finset.sum_congr rfl (fun i _ => hrow i)
    _ = 2 * m * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end MPCClean

#print axioms MPCClean.integral_triL_right
#print axioms MPCClean.integral_fejerL_cos
#print axioms MPCClean.integral_fejerL_two
#print axioms MPCClean.KL_two
#print axioms MPCClean.KL_nonneg
#print axioms MPCClean.KL_zero
#print axioms MPCClean.integral_fejerL_KL
#print axioms MPCClean.integral_fejerL_montgomeryF
#print axioms MPCClean.fejerL_integral_ge_card
#print axioms MPCClean.integral_fejerL_split
#print axioms MPCClean.integral_tailL_ge
#print axioms MPCClean.KL_eq_zero_of_mul
#print axioms MPCClean.KL_even_halfInt
#print axioms MPCClean.KL_pair_sum_halfInt_even
