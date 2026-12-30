import Mathlib
import MPCClean.SVNearOne
import MPCClean.SVSector
import MPCClean.SVAssembly
import MPCClean.LandauLemma
import MPCClean.G2Asymp

/-!
# Angle 16 (run 67): R4, the fixed-`h` bound under RH

`SVWindowStatement` (`SVRelFixed.lean`) has a paper route R1, R2, R4, R5 (run 66 notes). R4 is
Saffari–Vaughan's fixed-`h` bound under RH, used for the bottom range `y ≤ Y₀` of the block sum.
This file proves it in the form

`J(Y, l) = ∫₀^Y (ψ(y + l) - ψ(y) - l)² dy ≤ C · l · Y · log⁴(2Y)` for `Y ≥ 2` and `1 ≤ l ≤ Y`

(`svFixedBound_holds`, under RH, which enters through `saffariVaughanBound_holds` and
`vonKoch_holds`). Saffari–Vaughan (1977, Part II, Lemma 6, eq. (6.20), read through OCR; the
equation number is not verified) have `l Y log²(2Y/l)`;
the `log⁴(2Y)` here is weaker, and it is enough for R5, where `J(Y₀, h) = o(hX log X)` is needed
at `Y₀ ≤ X^(1-κ)` for some `κ > 0`.

The steps:

* Bottom (`fb_psi_sub_le`, `fb_contVar_crude`): von Koch's bound `|ψ(x) - x| ≤ C √x log² x` for
  `x ≥ 2`, and Chebyshev's bound below `2`, give `J(Y, u) ≤ K Y² log⁴(2Y)` for `0 ≤ u ≤ Y`.
* One block (`fb_window_step`): R1's inner rectangle (`sector_lower`, `SVSector.lean`) with
  `Y' = Z/2`, `δ ∈ [u/Z, 4u/Z]`, `v ∈ [u, 2u]`, and the Saffari–Vaughan bound
  `I(X, δ) ≤ C₁ δ X² log²(2/δ)` give
  `∫_u^{2u} (J(Z, v) - J(Z/2, v)) dv ≤ 12 C₁ u² Z log²(2Z)` for `u ≥ 1`, `Z ≥ 4u`.
* Telescoping (`fb_window_bottom`, `fb_window_tele`, `fb_window_uniform`): halve `Z` down to
  `[4u, 8u)`, where the bottom bound applies, so
  `∫_u^{2u} J(Z, v) dv ≤ (24 C₁ + 256 K) u² Z log⁴(2Z)` for `u ≥ 1`, `Z ≥ 4u`.
* Pointwise (`svFixedBound_holds`): R3′ (`contVar_le_avg`, `SVRelFixed.lean`) for `8l ≤ Y`, and
  the bottom bound for `Y < 8l`.

Everything here is classical (Saffari–Vaughan 1977, Part II, §6; Goldston–Montgomery 1987), only
formalized, and nothing here bears on whether `AvgPairHyp η` (the core barrier) holds. R2 and R5,
the other links of `SVWindowStatement`'s route, are formalized in run 69 (`SVWindow.lean`).
-/

open Filter Set
open scoped Topology Interval

namespace MPCClean

/-- **STATEMENT (R4)**, proved below (`svFixedBound_holds`): under RH,
`J(Y, l) ≤ C l Y log⁴(2Y)` for `Y ≥ 2` and `1 ≤ l ≤ Y`. -/
def SVFixedBoundStatement : Prop :=
  RiemannHypothesis → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ l : ℝ, 1 ≤ l → l ≤ Y →
    contVar Y l ≤ C * l * Y * Real.log (2 * Y) ^ 4

/-- `log(2Y) ≥ 1` for `Y ≥ 2` (`log 4 = 2 log 2 > 1.38`). -/
theorem fb_one_le_log_two_mul {Y : ℝ} (hY : 2 ≤ Y) : 1 ≤ Real.log (2 * Y) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h := Real.log_two_gt_d9
  have hle : Real.log 4 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
  linarith

/-! ## The bottom range: von Koch's bound -/

/-- With von Koch's bound `|ψ(x) - x| ≤ C √x log² x` (`x ≥ 2`), for `0 ≤ x ≤ M`, `M ≥ 2`:
`|ψ(x) - x| ≤ max(C, 0) √M log² M + 20`. -/
theorem fb_psi_sub_le {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2)
    {M x : ℝ} (hM : 2 ≤ M) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |Chebyshev.psi x - x| ≤ max C 0 * Real.sqrt M * Real.log M ^ 2 + 20 := by
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hA : 0 ≤ max C 0 * Real.sqrt M * Real.log M ^ 2 :=
    mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg M)) (sq_nonneg _)
  rcases le_or_gt 2 x with h2 | h2
  · have k := hC x h2
    have hs : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hl : Real.log x ≤ Real.log M := Real.log_le_log (by linarith) hxM
    have hl2 : Real.log x ^ 2 ≤ Real.log M ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have k1 : C * Real.sqrt x * Real.log x ^ 2 ≤ max C 0 * Real.sqrt x * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x)) (sq_nonneg _)
    have k2 : max C 0 * Real.sqrt x * Real.log x ^ 2
        ≤ max C 0 * Real.sqrt M * Real.log M ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hC0) hl2 (sq_nonneg _)
        (mul_nonneg hC0 (Real.sqrt_nonneg M))
    linarith
  · have k0 := Chebyshev.psi_nonneg x
    have k1 := Chebyshev.psi_le_const_mul_self hx0
    have hl4 : Real.log 4 ≤ 3 := by
      have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 4)
      linarith
    have k2 : (Real.log 4 + 4) * x ≤ 7 * 2 := mul_le_mul (by linarith) h2.le hx0 (by norm_num)
    rw [abs_le]
    constructor <;> linarith

/-- **The bottom bound** under RH: `J(Y, u) ≤ K Y² log⁴(2Y)` for `Y ≥ 2` and `0 ≤ u ≤ Y`. -/
theorem fb_contVar_crude (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∀ u : ℝ, 0 ≤ u → u ≤ Y → contVar Y u ≤ K * Y ^ 2 * Real.log (2 * Y) ^ 4 := by
  obtain ⟨C, hC⟩ := vonKoch_holds hRH
  refine ⟨16 * max C 0 ^ 2 + 3200, by positivity, fun Y hY u hu0 huY => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hM : (2 : ℝ) ≤ 2 * Y := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max C 0 * Real.sqrt (2 * Y) * Real.log (2 * Y) ^ 2 :=
    ⟨_, rfl⟩
  have hpt : ∀ y ∈ Ι (0 : ℝ) Y, ‖winSq u y‖ ≤ (2 * (a + 20)) ^ 2 := by
    intro y hy
    rw [Set.uIoc_of_le hY0] at hy
    have k1 := fb_psi_sub_le hC hM (x := y + u) (by linarith [hy.1]) (by linarith [hy.2])
    have k2 := fb_psi_sub_le hC hM (x := y) (by linarith [hy.1]) (by linarith [hy.2])
    rw [← ha] at k1 k2
    rw [abs_le] at k1 k2
    rw [Real.norm_eq_abs, abs_of_nonneg (winSq_nonneg u y)]
    unfold winSq
    exact sq_le_sq' (by linarith) (by linarith)
  have hJ := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hY0] at hJ
  have hJ' : contVar Y u ≤ (2 * (a + 20)) ^ 2 * Y := by
    unfold contVar
    exact le_trans (le_abs_self _) hJ
  have hs2 : Real.sqrt (2 * Y) ^ 2 = 2 * Y := Real.sq_sqrt (by linarith)
  have ha2 : a ^ 2 = 2 * (max C 0 ^ 2 * Y * Real.log (2 * Y) ^ 4) := by
    rw [ha, mul_pow, mul_pow, hs2]
    ring
  have hL1 := fb_one_le_log_two_mul hY
  have hL4 : 1 ≤ Real.log (2 * Y) ^ 4 := one_le_pow₀ hL1
  have e1 : (2 * (a + 20)) ^ 2 ≤ 16 * (max C 0 ^ 2 * Y * Real.log (2 * Y) ^ 4) + 3200 := by
    linarith [sq_nonneg (a - 20), ha2]
  have k1 : 1 * Real.log (2 * Y) ^ 4 ≤ Y * Real.log (2 * Y) ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k2 : Y * 1 ≤ Y * (Y * Real.log (2 * Y) ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hY0
  have k3 := mul_le_mul_of_nonneg_right e1 hY0
  linarith

/-! ## One dyadic block: the sector and the Saffari–Vaughan bound -/

/-- **One block**: with `I(X, δ) ≤ C₁ δ X² log²(2/δ)` (`X ≥ 2`, `0 < δ ≤ 1`, `C₁ ≥ 0`), for
`u ≥ 1` and `Z ≥ 4u`: `∫_u^{2u} (J(Z, v) - J(Z/2, v)) dv ≤ 12 C₁ u² Z log²(2Z)`. -/
theorem fb_window_step {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hSV : ∀ X : ℝ, 2 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar X δ ≤ C₁ * δ * X ^ 2 * Real.log (2 / δ) ^ 2)
    {u Z : ℝ} (hu : 1 ≤ u) (huZ : 4 * u ≤ Z) :
    ∫ v in u..(2 * u), (contVar Z v - contVar (Z / 2) v)
      ≤ 12 * C₁ * u ^ 2 * Z * Real.log (2 * Z) ^ 2 := by
  have hZ0 : 0 < Z := by linarith
  have ha0 : 0 ≤ u / Z := div_nonneg (by linarith) hZ0.le
  have hapos : 0 < u / Z := div_pos (by linarith) hZ0
  have hab' : 4 * u / Z - u / Z = 3 * u / Z := by ring
  have h3 : 0 ≤ 3 * u / Z := div_nonneg (by linarith) hZ0.le
  have hab : u / Z ≤ 4 * u / Z := by linarith
  have hb1 : 4 * u / Z ≤ 1 := (div_le_one hZ0).mpr huZ
  have hap : u / Z * Z ≤ u := le_of_eq (div_mul_cancel₀ u hZ0.ne')
  have e : 4 * u / Z * (Z / 2) = 2 * u * (Z / Z) := by ring
  have e' : 4 * u / Z * (Z / 2) = 2 * u := by rw [e, div_self hZ0.ne', mul_one]
  have hqb : 2 * u ≤ 4 * u / Z * (Z / 2) := le_of_eq e'.symm
  have hlow := sector_lower ha0 hab (show (1 : ℝ) ≤ Z / 2 by linarith)
    (show Z / 2 ≤ Z by linarith) (show (0 : ℝ) ≤ u by linarith) (show u ≤ 2 * u by linarith)
    hap hqb
  have hpt : ∀ δ ∈ Ι (u / Z) (4 * u / Z),
      ‖relVar Z δ - relVar (Z / 2) δ‖ ≤ 4 * C₁ * u * Z * Real.log (2 * Z) ^ 2 := by
    intro δ hδ
    rw [Set.uIoc_of_le hab] at hδ
    have hδ0 : 0 < δ := lt_trans hapos hδ.1
    have hδ1 : δ ≤ 1 := le_trans hδ.2 hb1
    have hδu : u < δ * Z := (div_lt_iff₀ hZ0).mp hδ.1
    have hr1 := hSV Z (by linarith) δ hδ0 hδ1
    have hr2 := hSV (Z / 2) (by linarith) δ hδ0 hδ1
    have hn1 := relVar_nonneg (show (1 : ℝ) ≤ Z by linarith) δ
    have hn2 := relVar_nonneg (show (1 : ℝ) ≤ Z / 2 by linarith) δ
    have hq0 : 0 < 2 / δ := div_pos (by norm_num) hδ0
    have hq1 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
    have hq2 : 2 / δ ≤ 2 * Z := by
      rw [div_le_iff₀ hδ0]
      linarith
    have hl0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg hq1
    have hl1 : Real.log (2 / δ) ≤ Real.log (2 * Z) := Real.log_le_log hq0 hq2
    have hl2 : Real.log (2 / δ) ^ 2 ≤ Real.log (2 * Z) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    have k1 : δ * Real.log (2 / δ) ^ 2 ≤ 4 * u / Z * Real.log (2 * Z) ^ 2 :=
      mul_le_mul hδ.2 hl2 (sq_nonneg _) (by linarith)
    have hCZ : 0 ≤ C₁ * Z ^ 2 := mul_nonneg hC₁ (sq_nonneg Z)
    have k2 := mul_le_mul_of_nonneg_left k1 hCZ
    have hZZ : C₁ * Z ^ 2 * (4 * u / Z * Real.log (2 * Z) ^ 2)
        = 4 * C₁ * u * Z * Real.log (2 * Z) ^ 2 * (Z / Z) := by ring
    rw [hZZ, div_self hZ0.ne', mul_one] at k2
    have hP : 0 ≤ C₁ * δ * Z ^ 2 * Real.log (2 / δ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₁ hδ0.le) (sq_nonneg Z)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * u / Z - u / Z), hab'] at hI
  have hR : ∫ δ in (u / Z)..(4 * u / Z), (relVar Z δ - relVar (Z / 2) δ)
      ≤ 4 * C₁ * u * Z * Real.log (2 * Z) ^ 2 * (3 * u / Z) := le_trans (le_abs_self _) hI
  have hW := le_trans hlow hR
  have k := mul_le_mul_of_nonneg_left hW hZ0.le
  have e1 : Z * (Z⁻¹ * ∫ v in u..(2 * u), (contVar Z v - contVar (Z / 2) v))
      = ∫ v in u..(2 * u), (contVar Z v - contVar (Z / 2) v) := by
    rw [← mul_assoc, mul_inv_cancel₀ hZ0.ne', one_mul]
  have e2 : Z * (4 * C₁ * u * Z * Real.log (2 * Z) ^ 2 * (3 * u / Z))
      = 12 * C₁ * u ^ 2 * Z * Real.log (2 * Z) ^ 2 * (Z / Z) := by ring
  rw [e1, e2, div_self hZ0.ne', mul_one] at k
  exact k

/-! ## Telescoping over dyadic blocks -/

/-- **The bottom block**: for `4u ≤ Z < 8u`, `∫_u^{2u} J(Z, v) dv ≤ u · K (8u)² log⁴(16u)`. -/
theorem fb_window_bottom {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ Y : ℝ, 2 ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ Y →
      contVar Y u ≤ K * Y ^ 2 * Real.log (2 * Y) ^ 4)
    {u Z : ℝ} (hu : 1 ≤ u) (huZ : 4 * u ≤ Z) (hZ8 : Z < 8 * u) :
    ∫ v in u..(2 * u), contVar Z v ≤ u * (K * (8 * u) ^ 2 * Real.log (16 * u) ^ 4) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hint := contVar_intervalIntegrable_h hZ0 (show (0 : ℝ) ≤ u by linarith)
    (show u ≤ 2 * u by linarith)
  have hmono : ∫ v in u..(2 * u), contVar Z v
      ≤ ∫ _ in u..(2 * u), K * Z ^ 2 * Real.log (2 * Z) ^ 4 :=
    intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
      (fun v hv => hK Z (by linarith) v (by linarith [hv.1]) (by linarith [hv.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hL0 : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * Z) ≤ Real.log (16 * u) := Real.log_le_log (by linarith) (by linarith)
  have hL4 : Real.log (2 * Z) ^ 4 ≤ Real.log (16 * u) ^ 4 := pow_le_pow_left₀ hL0 hL 4
  have hZ2 : Z ^ 2 ≤ (8 * u) ^ 2 := pow_le_pow_left₀ hZ0 hZ8.le 2
  have k1 : K * Z ^ 2 * Real.log (2 * Z) ^ 4 ≤ K * (8 * u) ^ 2 * Real.log (16 * u) ^ 4 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hZ2 hK0) hL4 (pow_nonneg hL0 4)
      (mul_nonneg hK0 (sq_nonneg _))
  have k2 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ u by linarith)
  have k3 : (2 * u - u) * (K * Z ^ 2 * Real.log (2 * Z) ^ 4)
      = u * (K * Z ^ 2 * Real.log (2 * Z) ^ 4) := by ring
  linarith

/-- **Telescoping**: for `u ≥ 1`, every `n` and `4u ≤ Z < 2ⁿ · 8u`,
`∫_u^{2u} J(Z, v) dv ≤ 24 C₁ u² Z log²(2Z) + u · K (8u)² log⁴(16u)`. -/
theorem fb_window_tele {C₁ K : ℝ} (hC₁ : 0 ≤ C₁) (hK0 : 0 ≤ K)
    (hSV : ∀ X : ℝ, 2 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar X δ ≤ C₁ * δ * X ^ 2 * Real.log (2 / δ) ^ 2)
    (hK : ∀ Y : ℝ, 2 ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ Y →
      contVar Y u ≤ K * Y ^ 2 * Real.log (2 * Y) ^ 4)
    {u : ℝ} (hu : 1 ≤ u) : ∀ n : ℕ, ∀ Z : ℝ, 4 * u ≤ Z → Z < 2 ^ n * (8 * u) →
      ∫ v in u..(2 * u), contVar Z v
        ≤ 24 * C₁ * u ^ 2 * Z * Real.log (2 * Z) ^ 2
          + u * (K * (8 * u) ^ 2 * Real.log (16 * u) ^ 4) := by
  have hfirst : ∀ Z : ℝ, 4 * u ≤ Z → 0 ≤ 24 * C₁ * u ^ 2 * Z * Real.log (2 * Z) ^ 2 :=
    fun Z hZ => mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg u)) (by linarith))
      (sq_nonneg _)
  intro n
  induction n with
  | zero =>
    intro Z hZ hZn
    rw [pow_zero, one_mul] at hZn
    have k := fb_window_bottom hK0 hK hu hZ hZn
    linarith [hfirst Z hZ]
  | succ n ih =>
    intro Z hZ hZn
    by_cases hZ8 : Z < 8 * u
    · have k := fb_window_bottom hK0 hK hu hZ hZ8
      linarith [hfirst Z hZ]
    · have hZ8' : 8 * u ≤ Z := not_lt.mp hZ8
      have hZ0 : 0 ≤ Z := by linarith
      have hZ2 : 4 * u ≤ Z / 2 := by linarith
      have hZn' : Z / 2 < 2 ^ n * (8 * u) := by
        rw [pow_succ] at hZn
        linarith
      have hIH := ih (Z / 2) hZ2 hZn'
      rw [show 2 * (Z / 2) = Z by ring] at hIH
      have hstep := fb_window_step hC₁ hSV hu (show 4 * u ≤ Z by linarith)
      have i1 := contVar_intervalIntegrable_h hZ0 (show (0 : ℝ) ≤ u by linarith)
        (show u ≤ 2 * u by linarith)
      have i2 := contVar_intervalIntegrable_h (show (0 : ℝ) ≤ Z / 2 by linarith)
        (show (0 : ℝ) ≤ u by linarith) (show u ≤ 2 * u by linarith)
      rw [intervalIntegral.integral_sub i1 i2] at hstep
      have hL0 : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
      have hL : Real.log Z ≤ Real.log (2 * Z) := Real.log_le_log (by linarith) (by linarith)
      have hL2 : Real.log Z ^ 2 ≤ Real.log (2 * Z) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      have hc : 0 ≤ 12 * C₁ * u ^ 2 * Z := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg u)) hZ0
      have k := mul_le_mul_of_nonneg_left hL2 hc
      linarith

/-- **The window bound**: for `u ≥ 1` and `Z ≥ 4u`,
`∫_u^{2u} J(Z, v) dv ≤ (24 C₁ + 256 K) u² Z log⁴(2Z)`. -/
theorem fb_window_uniform {C₁ K : ℝ} (hC₁ : 0 ≤ C₁) (hK0 : 0 ≤ K)
    (hSV : ∀ X : ℝ, 2 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar X δ ≤ C₁ * δ * X ^ 2 * Real.log (2 / δ) ^ 2)
    (hK : ∀ Y : ℝ, 2 ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ Y →
      contVar Y u ≤ K * Y ^ 2 * Real.log (2 * Y) ^ 4)
    {u Z : ℝ} (hu : 1 ≤ u) (huZ : 4 * u ≤ Z) :
    ∫ v in u..(2 * u), contVar Z v ≤ (24 * C₁ + 256 * K) * u ^ 2 * Z * Real.log (2 * Z) ^ 4 := by
  have hu0 : 0 < 8 * u := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Z / (8 * u)) (by norm_num : (1 : ℝ) < 2)
  have hZn : Z < 2 ^ n * (8 * u) := (div_lt_iff₀ hu0).mp hn
  have h := fb_window_tele hC₁ hK0 hSV hK hu n Z huZ hZn
  have hZ0 : 0 ≤ Z := by linarith
  have hL1 : 1 ≤ Real.log (2 * Z) := fb_one_le_log_two_mul (by linarith)
  have hL0 : 0 ≤ Real.log (2 * Z) := by linarith
  have hL2 : 1 ≤ Real.log (2 * Z) ^ 2 := one_le_pow₀ hL1
  have hL24 : Real.log (2 * Z) ^ 2 * 1 ≤ Real.log (2 * Z) ^ 2 * Real.log (2 * Z) ^ 2 :=
    mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
  have hl16 : Real.log (16 * u) ≤ 2 * Real.log (2 * Z) := by
    have k1 : Real.log (16 * u) ≤ Real.log (2 * (2 * Z)) :=
      Real.log_le_log (by linarith) (by linarith)
    have k2 : Real.log (2 * (2 * Z)) = Real.log 2 + Real.log (2 * Z) :=
      Real.log_mul (by norm_num) (show (0 : ℝ) < 2 * Z by linarith).ne'
    have k3 : Real.log 2 ≤ Real.log (2 * Z) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hl16' : 0 ≤ Real.log (16 * u) := Real.log_nonneg (by linarith)
  have hl4 : Real.log (16 * u) ^ 4 ≤ (2 * Real.log (2 * Z)) ^ 4 := pow_le_pow_left₀ hl16' hl16 4
  have hu3 : u ^ 2 * u ≤ u ^ 2 * (Z / 4) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg u)
  have hKu : 0 ≤ K * u ^ 3 := mul_nonneg hK0 (pow_nonneg (by linarith) 3)
  have b1 : K * u ^ 3 * Real.log (16 * u) ^ 4 ≤ K * u ^ 3 * (2 * Real.log (2 * Z)) ^ 4 :=
    mul_le_mul_of_nonneg_left hl4 hKu
  have hKL : 0 ≤ K * Real.log (2 * Z) ^ 4 := mul_nonneg hK0 (pow_nonneg hL0 4)
  have b2 : K * Real.log (2 * Z) ^ 4 * (u ^ 2 * u) ≤ K * Real.log (2 * Z) ^ 4 * (u ^ 2 * (Z / 4)) :=
    mul_le_mul_of_nonneg_left hu3 hKL
  have hcu : 0 ≤ 24 * C₁ * u ^ 2 * Z := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg u)) hZ0
  have f1 := mul_le_mul_of_nonneg_left hL24 hcu
  linarith

/-! ## R4 -/

/-- **R4 holds**: under RH, `J(Y, l) ≤ C l Y log⁴(2Y)` for `Y ≥ 2` and `1 ≤ l ≤ Y`. For
`8l ≤ Y`, R3′ (`contVar_le_avg`) and the window bound at `(2l, Y)` and `(l, Y + l)`; for
`Y < 8l`, the bottom bound. -/
theorem svFixedBound_holds : SVFixedBoundStatement := by
  intro hRH
  obtain ⟨C₀, hC₀⟩ := saffariVaughanBound_holds hRH
  obtain ⟨K, hK0, hK⟩ := fb_contVar_crude hRH
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = max C₀ 0 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by rw [hC₁def]; exact le_max_right _ _
  have hSV : ∀ X : ℝ, 2 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      relVar X δ ≤ C₁ * δ * X ^ 2 * Real.log (2 / δ) ^ 2 := by
    intro X hX δ hδ0 hδ1
    have k := hC₀ X hX δ hδ0 hδ1
    have hP : 0 ≤ δ * X ^ 2 * Real.log (2 / δ) ^ 2 :=
      mul_nonneg (mul_nonneg hδ0.le (sq_nonneg X)) (sq_nonneg _)
    have k2 : C₀ * (δ * X ^ 2 * Real.log (2 / δ) ^ 2) ≤ C₁ * (δ * X ^ 2 * Real.log (2 / δ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hC₁def]; exact le_max_left _ _) hP
    linarith
  obtain ⟨C₃, hC₃def⟩ : ∃ C₃ : ℝ, C₃ = 24 * C₁ + 256 * K := ⟨_, rfl⟩
  have hC₃ : 0 ≤ C₃ := by rw [hC₃def]; linarith
  refine ⟨72 * C₃ + 8 * K, fun Y hY l hl1 hlY => ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hL1 : 1 ≤ Real.log (2 * Y) := fb_one_le_log_two_mul hY
  have hL0 : 0 ≤ Real.log (2 * Y) := by linarith
  have hL4 : 0 ≤ Real.log (2 * Y) ^ 4 := pow_nonneg hL0 4
  have hK' : 0 ≤ 8 * K * l * Y * Real.log (2 * Y) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hl0) hY0) hL4
  have hC' : 0 ≤ 72 * C₃ * l * Y * Real.log (2 * Y) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃) hl0) hY0) hL4
  rcases le_or_gt (8 * l) Y with h8 | h8
  · have havg := contVar_le_avg hY0 hl0
    have i1 := contVar_intervalIntegrable_h hY0 (show (0 : ℝ) ≤ 2 * l by linarith)
      (show 2 * l ≤ 3 * l by linarith)
    have i2 := contVar_intervalIntegrable_h hY0 (show (0 : ℝ) ≤ 3 * l by linarith)
      (show 3 * l ≤ 2 * (2 * l) by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have hnn : 0 ≤ ∫ k in (3 * l)..(2 * (2 * l)), contVar Y k :=
      intervalIntegral.integral_nonneg (by linarith) (fun k _ => contVar_nonneg hY0 k)
    have w1 := fb_window_uniform hC₁ hK0 hSV hK (u := 2 * l) (Z := Y) (by linarith)
      (by linarith)
    have w2 := fb_window_uniform hC₁ hK0 hSV hK (u := l) (Z := Y + l) hl1 (by linarith)
    rw [← hC₃def] at w1 w2
    have hlog : Real.log (2 * (Y + l)) ≤ 2 * Real.log (2 * Y) := by
      have k1 : Real.log (2 * (Y + l)) ≤ Real.log (2 * (2 * Y)) :=
        Real.log_le_log (by linarith) (by linarith)
      have k2 : Real.log (2 * (2 * Y)) = Real.log 2 + Real.log (2 * Y) :=
        Real.log_mul (by norm_num) (show (0 : ℝ) < 2 * Y by linarith).ne'
      have k3 : Real.log 2 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog0 : 0 ≤ Real.log (2 * (Y + l)) := Real.log_nonneg (by linarith)
    have hlog4 : Real.log (2 * (Y + l)) ^ 4 ≤ (2 * Real.log (2 * Y)) ^ 4 :=
      pow_le_pow_left₀ hlog0 hlog 4
    have hCl : 0 ≤ C₃ * l ^ 2 := mul_nonneg hC₃ (sq_nonneg l)
    have m1 : C₃ * l ^ 2 * (Y + l) * Real.log (2 * (Y + l)) ^ 4
        ≤ C₃ * l ^ 2 * (2 * Y) * (2 * Real.log (2 * Y)) ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCl) hlog4 (pow_nonneg hlog0 4)
        (mul_nonneg hCl (by linarith))
    have hlJ : l * contVar Y l ≤ l * (72 * C₃ * l * Y * Real.log (2 * Y) ^ 4) := by
      linarith [havg, hadd, hnn, w1, w2, m1]
    have hJ := le_of_mul_le_mul_left hlJ (by linarith : (0 : ℝ) < l)
    linarith
  · have hc := hK Y hY l hl0 hlY
    have hY2 : Y * Y ≤ 8 * l * Y := mul_le_mul_of_nonneg_right h8.le hY0
    have hKL : 0 ≤ K * Real.log (2 * Y) ^ 4 := mul_nonneg hK0 hL4
    have k := mul_le_mul_of_nonneg_left hY2 hKL
    linarith

end MPCClean

#print axioms MPCClean.fb_one_le_log_two_mul
#print axioms MPCClean.fb_psi_sub_le
#print axioms MPCClean.fb_contVar_crude
#print axioms MPCClean.fb_window_step
#print axioms MPCClean.fb_window_bottom
#print axioms MPCClean.fb_window_tele
#print axioms MPCClean.fb_window_uniform
#print axioms MPCClean.svFixedBound_holds
