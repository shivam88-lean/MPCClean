import MPCClean.EdgeWindows
import MPCClean.Diagonal

/-!
# Angle 13 step 8 (run 18): windows shorter than 1 in `DiscreteToContStatement`

`DiscreteToContStatement` (`GMSplit.lean`) asks for the continuous fixed-`h` asymptotic
`ContVarAsymp θ`:

`J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy = hX log(X/h) + o(hX log X)`,
uniformly for real `h` with `(log X)⁻⁴ ≤ h ≤ X^θ`.

This file proves the part of that range with `h < 1`, unconditionally
(`contVarAsymp_small`). It needs only the prime number theorem, which Mathlib has, through
`vonMangoldtSqStatement_holds` (`Diagonal.lean`) and Chebyshev's bound `ψ(x) ≤ (log 4 + 4)x`.

The steps:

* `contVar_small_sub_le`: for natural `N` and `0 ≤ h < 1`,
  `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ h · smallC · N` with `smallC = 2(log 4 + 4) + 1`, from the
  exact identity `J(N, h) = h ∑ Λ² - 2h² ψ(N) + Nh²` (`contVar_small`, `GMSplit.lean`).
* `contVar_nat_small_bounds`: with `∑_{m≤N} Λ(m)² = N log N + o(N log N)`, two-sided bounds
  `h(1 - δ) N log N - h · smallC · N ≤ J(N, h) ≤ h(1 + δ) N log N + h · smallC · N` for `N ≥ N₀(δ)`.
* `contVar_floor_sandwich`: `J(⌊X⌋, h) ≤ J(X, h) ≤ J(⌊X⌋ + 1, h)`, since the integrand is
  `≥ 0`; this passes from natural to real `X` (it holds for every `h ≥ 0`).
* `contVarAsymp_small`: the assembly. `hX log(X/h) = hX log X - hX log h`, and
  `0 ≤ -log h ≤ 4 log log X = o(log X)` on the range `(log X)⁻⁴ ≤ h < 1`.

Nothing here is new mathematics, and nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds. The part `1 ≤ h ≤ X^θ`, which needs `VarianceAsymp η`, is not in this file.
-/

open Finset Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Index shifts -/

/-- `∑_{n<N} f(n + 1) = ∑_{m=1}^{N} f(m)`. -/
theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, f (n + 1) = ∑ m ∈ Icc 1 N, f m := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_Icc] at hm
    exfalso
    omega
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- `∑_{n<N} Λ(n + 1) = ψ(N)`. -/
theorem sum_range_vonMangoldt_succ (N : ℕ) :
    ∑ n ∈ range N, (Λ (n + 1) : ℝ) = Chebyshev.psi N := by
  rw [← sum_Icc_vonMangoldt_eq_psi]
  exact sum_range_succ_eq_sum_Icc (fun m => (Λ m : ℝ)) N

/-- `∑_{n<N} Λ(n + 1)² = ∑_{m=1}^{N} Λ(m)²`. -/
theorem sum_range_vonMangoldt_sq_succ (N : ℕ) :
    ∑ n ∈ range N, (Λ (n + 1) : ℝ) ^ 2 = ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 :=
  sum_range_succ_eq_sum_Icc (fun m => (Λ m : ℝ) ^ 2) N

theorem psi_natCast_nonneg (N : ℕ) : 0 ≤ Chebyshev.psi N := by
  rw [← sum_Icc_vonMangoldt_eq_psi]
  exact Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)

/-! ## Natural `N` -/

/-- The constant `2(log 4 + 4) + 1` in the bound for windows shorter than 1. -/
noncomputable def smallC : ℝ := 2 * (Real.log 4 + 4) + 1

theorem smallC_pos : 0 < smallC := by
  unfold smallC
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

/-- For natural `N` and `0 ≤ h < 1`: `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ h · smallC · N`. -/
theorem contVar_small_sub_le (h : ℝ) (hh : 0 ≤ h) (h1 : h < 1) (N : ℕ) :
    |contVar N h - h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2| ≤ h * smallC * N := by
  rw [contVar_small h hh h1 N, sum_range_vonMangoldt_sq_succ, sum_range_vonMangoldt_succ]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hψ0 := psi_natCast_nonneg N
  have hψ1 : Chebyshev.psi N ≤ (Real.log 4 + 4) * N := Chebyshev.psi_le_const_mul_self hN0
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have a1 : h ^ 2 * Chebyshev.psi N ≤ h * ((Real.log 4 + 4) * N) :=
    mul_le_mul hh2 hψ1 hψ0 hh
  have a2 : 0 ≤ h ^ 2 * Chebyshev.psi N := mul_nonneg (sq_nonneg h) hψ0
  have a3 : (N : ℝ) * h ^ 2 ≤ N * h := mul_le_mul_of_nonneg_left hh2 hN0
  have a4 : 0 ≤ (N : ℝ) * h ^ 2 := mul_nonneg hN0 (sq_nonneg h)
  have a5 : 0 ≤ h * ((Real.log 4 + 4) * N) := mul_nonneg hh (mul_nonneg (by linarith) hN0)
  have a6 : 0 ≤ h * N := mul_nonneg hh hN0
  unfold smallC
  rw [abs_le]
  constructor <;> linarith

/-- Two-sided bounds for natural `N ≥ N₀(δ)`, uniformly in `0 ≤ h < 1`:
`h(1 - δ) N log N - h · smallC · N ≤ J(N, h) ≤ h(1 + δ) N log N + h · smallC · N`. -/
theorem contVar_nat_small_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℝ,
    0 ≤ h → h < 1 →
      h * ((1 - δ) * (N * Real.log N)) - h * smallC * N ≤ contVar N h ∧
        contVar N h ≤ h * ((1 + δ) * (N * Real.log N)) + h * smallC * N := by
  obtain ⟨N₀, hN₀⟩ := vonMangoldtSqStatement_holds δ hδ
  refine ⟨N₀, fun N hN h hh h1 => ?_⟩
  have hS := hN₀ N hN
  have hJ := contVar_small_sub_le h hh h1 N
  rw [abs_le] at hS hJ
  obtain ⟨hS1, hS2⟩ := hS
  obtain ⟨hJ1, hJ2⟩ := hJ
  have k1 : h * ((1 - δ) * (N * Real.log N)) ≤ h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hh
  have k2 : h * ∑ m ∈ Icc 1 N, (Λ m : ℝ) ^ 2 ≤ h * ((1 + δ) * (N * Real.log N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hh
  constructor <;> linarith

/-! ## From natural to real `X` -/

theorem winSq_nonneg (h y : ℝ) : 0 ≤ winSq h y := by
  unfold winSq
  exact sq_nonneg _

/-- **Sandwich**: for `h ≥ 0` and `X ≥ 0`, `J(⌊X⌋, h) ≤ J(X, h) ≤ J(⌊X⌋ + 1, h)`. -/
theorem contVar_floor_sandwich (h : ℝ) (hh : 0 ≤ h) (X : ℝ) (hX : 0 ≤ X) :
    contVar (⌊X⌋₊ : ℝ) h ≤ contVar X h ∧ contVar X h ≤ contVar ((⌊X⌋₊ : ℝ) + 1) h := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  rw [← hN]
  have hN1 : (N : ℝ) ≤ X := by rw [hN]; exact Nat.floor_le hX
  have hN2 : X ≤ (N : ℝ) + 1 := by rw [hN]; exact (Nat.lt_floor_add_one X).le
  have i0N : IntervalIntegrable (winSq h) MeasureTheory.volume 0 (N : ℝ) :=
    (contVar_aux h hh N).1
  have iN1 : IntervalIntegrable (winSq h) MeasureTheory.volume (N : ℝ) ((N : ℝ) + 1) :=
    (unit_piece h hh N).1
  have iNX : IntervalIntegrable (winSq h) MeasureTheory.volume (N : ℝ) X := by
    apply iN1.mono_set
    rw [Set.uIcc_of_le hN1, Set.uIcc_of_le (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith)]
    exact Set.Icc_subset_Icc le_rfl hN2
  have iX1 : IntervalIntegrable (winSq h) MeasureTheory.volume X ((N : ℝ) + 1) := by
    apply iN1.mono_set
    rw [Set.uIcc_of_le hN2, Set.uIcc_of_le (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith)]
    exact Set.Icc_subset_Icc hN1 le_rfl
  have hnn : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ y in a..b, winSq h y := fun a b hab =>
    intervalIntegral.integral_nonneg hab (fun y _ => winSq_nonneg h y)
  have e1 : contVar X h = contVar N h + ∫ y in (N : ℝ)..X, winSq h y := by
    unfold contVar
    rw [intervalIntegral.integral_add_adjacent_intervals i0N iNX]
  have e2 : contVar ((N : ℝ) + 1) h = contVar X h + ∫ y in X..((N : ℝ) + 1), winSq h y := by
    unfold contVar
    rw [intervalIntegral.integral_add_adjacent_intervals (i0N.trans iNX) iX1]
  constructor
  · rw [e1]
    linarith [hnn _ _ hN1]
  · rw [e2]
    linarith [hnn _ _ hN2]

/-! ## The assembly -/

/-- `log x ≤ x - 1` for `x > 0`. -/
theorem log_le_sub_one_of_pos' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

/-- `log log X = o(log X)`. -/
theorem isLittleO_log_log_log :
    (fun x : ℝ => Real.log (Real.log x)) =o[atTop] (fun x => Real.log x) := by
  first
    | exact Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
    | exact ((isLittleO_log_rpow_atTop one_pos).comp_tendsto Real.tendsto_log_atTop).congr
        (fun _ => rfl) (fun x => Real.rpow_one (Real.log x))

/-- **Windows shorter than 1** (the `h < 1` part of `ContVarAsymp θ`, for every `θ`; no
hypothesis beyond the prime number theorem, which Mathlib proves): for every `ε > 0` and all large
real `X`, `|J(X, h) - hX log(X/h)| ≤ ε hX log X` for every real `h` with `(log X)⁻⁴ ≤ h < 1`. -/
theorem contVarAsymp_small {ε : ℝ} (hε : 0 < ε) : ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ h : ℝ,
    (Real.log X)⁻¹ ^ 4 ≤ h → h < 1 →
      |contVar X h - h * X * Real.log (X / h)| ≤ ε * h * X * Real.log X := by
  have hC := smallC_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 3) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_right _ _
  have hδε : δ ≤ ε / 3 := by rw [hδdef]; exact min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := contVar_nat_small_bounds hδ0
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (isLittleO_log_log_log.def (show (0 : ℝ) < ε / 12 by linarith))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max (3 * (6 + 2 * smallC) / ε) 1)))
  refine ⟨max (max ((N₀ : ℝ) + 1) X₁) (max X₂ 1), fun X hX h hhlo hh1 => ?_⟩
  have hX' : max (max ((N₀ : ℝ) + 1) X₁) (max X₂ 1) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨⟨hXN, hXX₁⟩, hXX₂, hX1⟩ := hX'
  have hLmax : max (3 * (6 + 2 * smallC) / ε) 1 ≤ Real.log X := hX₂ X hXX₂
  have hL1 : 1 ≤ Real.log X := le_trans (le_max_right _ _) hLmax
  have hLK : 3 * (6 + 2 * smallC) / ε ≤ Real.log X := le_trans (le_max_left _ _) hLmax
  rw [div_le_iff₀ hε] at hLK
  have hX0 : 0 < X := by linarith
  have hLX : Real.log X ≤ X - 1 := log_le_sub_one_of_pos' hX0
  have hLpos : 0 < Real.log X := by linarith
  have hll : Real.log (Real.log X) ≤ ε / 12 * Real.log X := by
    have h1 := hX₁ X hXX₁
    simp only [Real.norm_eq_abs] at h1
    rw [abs_of_pos hLpos] at h1
    exact le_trans (le_abs_self _) h1
  have hpow : 0 < (Real.log X)⁻¹ ^ 4 := pow_pos (inv_pos.mpr hLpos) 4
  have hh0 : 0 < h := lt_of_lt_of_le hpow hhlo
  have hlogh : -(4 * Real.log (Real.log X)) ≤ Real.log h := by
    have h1 := Real.log_le_log hpow hhlo
    rw [Real.log_pow, Real.log_inv] at h1
    push_cast at h1
    linarith
  have hlogh1 : Real.log h < 0 := by
    have h1 := Real.log_lt_log hh0 hh1
    rwa [Real.log_one] at h1
  -- the floor of `X`
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0.le
  have hN2 : X < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one X
  have hNN₀ : N₀ ≤ N := by rw [hNdef]; exact Nat.le_floor (by linarith)
  have hX2 : 2 ≤ X := by linarith
  have hNpos : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hsw1, hsw2⟩ := contVar_floor_sandwich h hh0.le X hX0.le
  rw [← hNdef] at hsw1 hsw2
  obtain ⟨lo, -⟩ := hN₀ N hNN₀ h hh0.le hh1
  obtain ⟨-, up⟩ := hN₀ (N + 1) (by omega) h hh0.le hh1
  push_cast at up
  -- logarithms of `N`, `N + 1` and `X`
  have hlog2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have hNpos' : (0 : ℝ) < N := by linarith
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log X + 1 := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at h1
    linarith
  have hLN1' : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLNl : Real.log X ≤ Real.log N + 1 := by
    have h1 : Real.log X ≤ Real.log (2 * N) := Real.log_le_log hX0 (by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos'.ne'] at h1
    linarith
  -- the upper bound
  have u1 : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ (X + 1) * (Real.log X + 1) :=
    mul_le_mul (by linarith) hLN1 hLN1' (by linarith)
  have u1' : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ≤ X * Real.log X + 2 * X := by
    linarith
  have u2 : h * ((1 + δ) * (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)))
      ≤ h * ((1 + δ) * (X * Real.log X + 2 * X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1' (by linarith)) hh0.le
  have u3 : h * smallC * ((N : ℝ) + 1) ≤ h * smallC * (X + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh0.le hC.le)
  -- the lower bound
  have l1 : (X - 1) * (Real.log X - 1) ≤ (N : ℝ) * Real.log N :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hNpos'.le
  have l1' : X * Real.log X - 2 * X ≤ (N : ℝ) * Real.log N := by linarith
  have l2 : h * ((1 - δ) * (X * Real.log X - 2 * X))
      ≤ h * ((1 - δ) * ((N : ℝ) * Real.log N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1' (by linarith)) hh0.le
  have l3 : h * smallC * (N : ℝ) ≤ h * smallC * X :=
    mul_le_mul_of_nonneg_left hN1 (mul_nonneg hh0.le hC.le)
  -- comparison terms
  have hP0 : 0 ≤ h * X := mul_nonneg hh0.le hX0.le
  have g1 : h * X * δ ≤ h * X * 1 := mul_le_mul_of_nonneg_left hδ1 hP0
  have g2 : 0 ≤ h * X * δ := mul_nonneg hP0 hδ0.le
  have g3 : h * smallC * 1 ≤ h * smallC * X :=
    mul_le_mul_of_nonneg_left hX1 (mul_nonneg hh0.le hC.le)
  have g4 : 0 ≤ h * smallC * X := mul_nonneg (mul_nonneg hh0.le hC.le) hX0.le
  have g5 : 0 ≤ h * X * (ε / 3 * Real.log X) :=
    mul_nonneg hP0 (mul_nonneg (by linarith) hLpos.le)
  have f1 : h * X * (δ * Real.log X) ≤ h * X * (ε / 3 * Real.log X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδε hLpos.le) hP0
  have f2 : h * X * (4 + 2 * smallC) ≤ h * X * (ε / 3 * Real.log X) :=
    mul_le_mul_of_nonneg_left (by linarith) hP0
  have f3 : h * X * (4 * Real.log (Real.log X)) ≤ h * X * (ε / 3 * Real.log X) :=
    mul_le_mul_of_nonneg_left (by linarith) hP0
  have f4 : h * X * (-(4 * Real.log (Real.log X))) ≤ h * X * Real.log h :=
    mul_le_mul_of_nonneg_left hlogh hP0
  have f5 : h * X * Real.log h ≤ h * X * 0 := mul_le_mul_of_nonneg_left hlogh1.le hP0
  have hmain : Real.log (X / h) = Real.log X - Real.log h := Real.log_div hX0.ne' hh0.ne'
  rw [hmain, abs_le]
  constructor <;> linarith

end MPCClean

#print axioms MPCClean.sum_range_succ_eq_sum_Icc
#print axioms MPCClean.sum_range_vonMangoldt_succ
#print axioms MPCClean.sum_range_vonMangoldt_sq_succ
#print axioms MPCClean.psi_natCast_nonneg
#print axioms MPCClean.smallC_pos
#print axioms MPCClean.contVar_small_sub_le
#print axioms MPCClean.contVar_nat_small_bounds
#print axioms MPCClean.winSq_nonneg
#print axioms MPCClean.contVar_floor_sandwich
#print axioms MPCClean.log_le_sub_one_of_pos'
#print axioms MPCClean.isLittleO_log_log_log
#print axioms MPCClean.contVarAsymp_small
