import Mathlib
import MPCClean.SVDyadic
import MPCClean.SVLimit
import MPCClean.DigammaLog

/-!
# Angle 13 step 53 (run 62): `SaffariVaughanBoundStatement` from one block

Run 61's `sv4_block` bounds one dyadic block under RH: there is `C ≥ 0` with
`∫_Y^{2Y} Δ(y)² dy ≤ C δY² log²(4/δ)` for `0 < δ ≤ 1`, `Y ≥ 4` and `δY ≥ 1`, where
`Δ(y) = ψ((1 + δ)y) - ψ(y) - δy`. This file sums the blocks and handles the bottom range, so that
`SaffariVaughanBoundStatement` holds (`saffariVaughanBound_holds`).

* **An increment bound for `ψ`** (`psiN_add_sub_le`, `psi_sub_le_of_le`): for `0 ≤ a ≤ b` and
  `1 ≤ b`, `ψ(b) - ψ(a) ≤ (b - a + 1) log b`, from `Λ(n) ≤ log n` and
  `⌊b⌋ - ⌊a⌋ ≤ b - a + 1`.
* **A first moment** (`integral_psi_shift_sub_le`): for `h ≥ 0` and `Z ≥ 1`,
  `∫₁^Z (ψ(y + h) - ψ(y)) dy ≤ h ψ(Z + h)`. The translate `∫_{1+h}^{Z+h} ψ` minus `∫₁^Z ψ` is
  `∫_Z^{Z+h} ψ - ∫₁^{1+h} ψ`, and `ψ ≥ 0` is monotone.
* **The small range** (`relSq_integral_le_small`): for `0 < δ ≤ 1`, `Z ≥ 1` and `δZ ≤ 8`,
  `∫₁^Z Δ² ≤ 256 δZ² log²(4/δ)`. With `D(y) = ψ(y + δy) - ψ(y)`, the increment bound gives
  `0 ≤ D ≤ 9 log(2Z) ≤ 18 log(4/δ)` on `[1, Z]` (since `2Z ≤ (4/δ)²`), so
  `Δ² = (D - δy)² ≤ D² + δ²y² ≤ 18 log(4/δ) D + δ²y²`; the first moment with `h = δZ` and
  Chebyshev's `ψ(x) ≤ (log 4 + 4)x` give `∫₁^Z D ≤ 14 δZ²`, and `δ² ∫₁^Z y² ≤ 3δZ²`. No pointwise
  bound for `Δ²` alone would do when `δZ < 1`: the first moment is what makes the bound linear in
  `δ`. This covers both the case `δX < 1` (run 58's SV0) and the bottom range `[1, 2Y₀]`.
* **The dyadic sum** (`relSq_integral_le_of_sv4`, `relSq_integral_le_all`): with `W = max(8, 2/δ)`,
  `Z < W` gives `δZ ≤ 8`, and `Z ≥ W` gives a block `[Z/2, Z]` with `Z/2 ≥ 4` and `δZ/2 ≥ 1`. By
  induction on the number of halvings, `∫₁^Z Δ² ≤ (256 + C) δZ² log²(4/δ)` for every `Z ≥ 1`, since
  `((256 + C) + C)/4 ≤ 256 + C`.
* **`saffariVaughanBound_holds`**: with `log(4/δ) ≤ 2 log(2/δ)` (`log_four_div_le_two_mul`),
  `relVar X δ ≤ 4(256 + C) δX² log²(2/δ)` for `X ≥ 2` and `0 < δ ≤ 1`, under RH.
* **The backbone** (`fNearOne_of_avgPairHyp`, `avgPairImpliesFNearOne_holds`): for `0 < η < 1`,
  `AvgPairHyp η` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`, with no other input (RH is
  the hypothesis inside `FNearOne`); that is, run 1's `AvgPairImpliesFNearOneStatement η` holds.

Two hypotheses are redundant and kept as stated (run 62 review): `0 ≤ a` in `psi_sub_le_of_le`
(for `a < 0`, `ψ(a) = 0` and the bound still holds) and `1 ≤ Z` in `integral_psi_shift_sub_le`.

The result is classical (Saffari–Vaughan 1977, Ann. Inst. Fourier 27, Part II, §6, Lemma 5;
Selberg 1943), only formalized here. Nothing here bears on whether `AvgPairHyp η`, the core
barrier, holds.
-/

open Filter Set MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## An increment bound for `ψ` -/

/-- `log a ≤ log b` for natural numbers `a ≤ b` (with `log 0 = 0`). -/
theorem log_natCast_le_of_le {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- Along the integers: `ψ(m + H) - ψ(m) ≤ H log(m + H)`. -/
theorem psiN_add_sub_le (m H : ℕ) :
    psiN (m + H) - psiN m ≤ (H : ℝ) * Real.log ((m + H : ℕ) : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show m + (H + 1) = m + H + 1 by omega, psiN_succ]
    have hΛ : (Λ (m + H + 1) : ℝ) ≤ Real.log ((m + H + 1 : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hl : Real.log ((m + H : ℕ) : ℝ) ≤ Real.log ((m + H + 1 : ℕ) : ℝ) :=
      log_natCast_le_of_le (by omega)
    have hH : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have h1 : (H : ℝ) * Real.log ((m + H : ℕ) : ℝ) ≤ (H : ℝ) * Real.log ((m + H + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hl hH
    have e : ((H + 1 : ℕ) : ℝ) * Real.log ((m + H + 1 : ℕ) : ℝ)
        = (H : ℝ) * Real.log ((m + H + 1 : ℕ) : ℝ) + Real.log ((m + H + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    linarith

/-- **The increment bound**: for `0 ≤ a ≤ b` and `1 ≤ b`, `ψ(b) - ψ(a) ≤ (b - a + 1) log b`. -/
theorem psi_sub_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a ≤ (b - a + 1) * Real.log b := by
  rw [psi_eq_psiN b, psi_eq_psiN a]
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ⌊b⌋₊ = ⌊a⌋₊ + H := ⟨⌊b⌋₊ - ⌊a⌋₊, by omega⟩
  have h1 := psiN_add_sub_le ⌊a⌋₊ H
  rw [← hH] at h1
  have hbfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hafl : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hHcast : (H : ℝ) = (⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ) := by
    rw [hH, Nat.cast_add]
    ring
  have hHle : (H : ℝ) ≤ b - a + 1 := by
    rw [hHcast]
    linarith
  have hb1 : (1 : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff b).mpr hb
  have hlog0 : 0 ≤ Real.log (⌊b⌋₊ : ℝ) := Real.log_nonneg hb1
  have hlogle : Real.log (⌊b⌋₊ : ℝ) ≤ Real.log b := Real.log_le_log (by linarith) hbfl
  calc psiN ⌊b⌋₊ - psiN ⌊a⌋₊ ≤ (H : ℝ) * Real.log (⌊b⌋₊ : ℝ) := h1
    _ ≤ (b - a + 1) * Real.log (⌊b⌋₊ : ℝ) := mul_le_mul_of_nonneg_right hHle hlog0
    _ ≤ (b - a + 1) * Real.log b := mul_le_mul_of_nonneg_left hlogle (by linarith)

/-! ## A first moment -/

/-- For `h ≥ 0` and `Z ≥ 1`: `∫₁^Z (ψ(y + h) - ψ(y)) dy ≤ h ψ(Z + h)`. -/
theorem integral_psi_shift_sub_le {h Z : ℝ} (hh : 0 ≤ h) (hZ : 1 ≤ Z) :
    ∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + h) - Chebyshev.psi y) ≤
      h * Chebyshev.psi (Z + h) := by
  have hψ : Monotone Chebyshev.psi := Chebyshev.psi_mono
  have hI : ∀ a b : ℝ, IntervalIntegrable Chebyshev.psi volume a b :=
    fun a b => hψ.intervalIntegrable
  have hmono : Monotone fun y : ℝ => Chebyshev.psi (y + h) :=
    fun x y hxy => hψ (show x + h ≤ y + h by linarith)
  have hIs : IntervalIntegrable (fun y : ℝ => Chebyshev.psi (y + h)) volume 1 Z :=
    hmono.intervalIntegrable
  have e1 : ∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + h) - Chebyshev.psi y)
      = (∫ y in (1 : ℝ)..Z, Chebyshev.psi (y + h)) - ∫ y in (1 : ℝ)..Z, Chebyshev.psi y :=
    intervalIntegral.integral_sub hIs (hI 1 Z)
  have e2 : ∫ y in (1 : ℝ)..Z, Chebyshev.psi (y + h) = ∫ y in (1 + h)..(Z + h), Chebyshev.psi y :=
    intervalIntegral.integral_comp_add_right Chebyshev.psi h
  have e3 : (∫ y in (1 + h)..Z, Chebyshev.psi y) + ∫ y in Z..(Z + h), Chebyshev.psi y
      = ∫ y in (1 + h)..(Z + h), Chebyshev.psi y :=
    intervalIntegral.integral_add_adjacent_intervals (hI (1 + h) Z) (hI Z (Z + h))
  have e4 : (∫ y in (1 : ℝ)..(1 + h), Chebyshev.psi y) + ∫ y in (1 + h)..Z, Chebyshev.psi y
      = ∫ y in (1 : ℝ)..Z, Chebyshev.psi y :=
    intervalIntegral.integral_add_adjacent_intervals (hI 1 (1 + h)) (hI (1 + h) Z)
  have h1 : 0 ≤ ∫ y in (1 : ℝ)..(1 + h), Chebyshev.psi y :=
    intervalIntegral.integral_nonneg (by linarith) (fun y _ => Chebyshev.psi_nonneg y)
  have h2 : ∫ y in Z..(Z + h), Chebyshev.psi y ≤ ∫ _ in Z..(Z + h), Chebyshev.psi (Z + h) :=
    intervalIntegral.integral_mono_on (by linarith) (hI Z (Z + h)) intervalIntegrable_const
      (fun y hy => hψ hy.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have e5 : Z + h - Z = h := by ring
  rw [e5] at h2
  rw [e1, e2]
  linarith

/-! ## The small range -/

/-- `log(4/δ) ≥ 1` for `0 < δ ≤ 1`. -/
theorem one_le_log_four_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ Real.log (4 / δ) := by
  have h4δ : 4 ≤ 4 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  exact (one_lt_log_four.trans_le (Real.log_le_log (by norm_num) h4δ)).le

/-- **The small range**: for `0 < δ ≤ 1`, `Z ≥ 1` and `δZ ≤ 8`,
`∫₁^Z (ψ(y + δy) - ψ(y) - δy)² dy ≤ 256 δZ² log²(4/δ)`. -/
theorem relSq_integral_le_small {δ Z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hZ : 1 ≤ Z)
    (hδZ : δ * Z ≤ 8) :
    ∫ y in (1 : ℝ)..Z, relSq δ y ≤ 256 * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
  have hℓ1 : 1 ≤ Real.log (4 / δ) := one_le_log_four_div hδ0 hδ1
  set ℓ := Real.log (4 / δ) with hℓ
  have hZ0 : 0 ≤ Z := by linarith
  -- `log(2Z) ≤ 2ℓ`
  have h2Z : 2 * Z ≤ (4 / δ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hδ0 2)]
    have h := mul_le_mul hδZ hδ1 hδ0.le (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith
  have hlog2Z : Real.log (2 * Z) ≤ 2 * ℓ := by
    have h := Real.log_le_log (by linarith) h2Z
    rw [Real.log_pow, ← hℓ] at h
    push_cast at h
    linarith
  have hψ : Monotone Chebyshev.psi := Chebyshev.psi_mono
  -- the pointwise bound on `[1, Z]`
  have hpt : ∀ y ∈ Icc (1 : ℝ) Z, relSq δ y ≤
      18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) + δ ^ 2 * y ^ 2 := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hdy0 : 0 ≤ δ * y := mul_nonneg hδ0.le hy0
    have hdyZ : δ * y ≤ δ * Z := mul_le_mul_of_nonneg_left hy.2 hδ0.le
    have hdyy : δ * y ≤ y := by
      have := mul_le_mul_of_nonneg_right hδ1 hy0
      linarith
    have hD0 : 0 ≤ Chebyshev.psi (y + δ * y) - Chebyshev.psi y :=
      sub_nonneg.mpr (hψ (by linarith))
    have hb1 : 1 ≤ y + δ * y := by linarith [hy.1]
    have hinc := psi_sub_le_of_le hy0 (by linarith : y ≤ y + δ * y) hb1
    have hlb0 : 0 ≤ Real.log (y + δ * y) := Real.log_nonneg hb1
    have hlb : Real.log (y + δ * y) ≤ Real.log (2 * Z) :=
      Real.log_le_log (by linarith) (by linarith [hy.2])
    have hD : Chebyshev.psi (y + δ * y) - Chebyshev.psi y ≤ 18 * ℓ := by
      have h9 : y + δ * y - y + 1 ≤ 9 := by linarith
      calc Chebyshev.psi (y + δ * y) - Chebyshev.psi y
          ≤ (y + δ * y - y + 1) * Real.log (y + δ * y) := hinc
        _ ≤ 9 * Real.log (y + δ * y) := mul_le_mul_of_nonneg_right h9 hlb0
        _ ≤ 9 * Real.log (2 * Z) := mul_le_mul_of_nonneg_left hlb (by norm_num)
        _ ≤ 9 * (2 * ℓ) := mul_le_mul_of_nonneg_left hlog2Z (by norm_num)
        _ = 18 * ℓ := by ring
    have hsq : (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) *
        (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) ≤
          18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) :=
      mul_le_mul_of_nonneg_right hD hD0
    have hcross : 0 ≤ (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) * (δ * y) :=
      mul_nonneg hD0 hdy0
    show (Chebyshev.psi (y + δ * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
      18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) + δ ^ 2 * y ^ 2
    nlinarith
  -- integrability
  have hmono : Monotone fun y : ℝ => Chebyshev.psi (y + δ * y) := by
    intro x y hxy
    have := mul_le_mul_of_nonneg_left hxy hδ0.le
    exact hψ (by linarith)
  have hID : IntervalIntegrable (fun y : ℝ => Chebyshev.psi (y + δ * y) - Chebyshev.psi y)
      volume 1 Z :=
    hmono.intervalIntegrable.sub hψ.intervalIntegrable
  have hA : IntervalIntegrable
      (fun y : ℝ => 18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y)) volume 1 Z :=
    hID.const_mul (18 * ℓ)
  have hB : IntervalIntegrable (fun y : ℝ => δ ^ 2 * y ^ 2) volume 1 Z :=
    (by fun_prop : Continuous fun y : ℝ => δ ^ 2 * y ^ 2).intervalIntegrable 1 Z
  have hI1 : ∫ y in (1 : ℝ)..Z, relSq δ y ≤ ∫ y in (1 : ℝ)..Z,
      (18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) + δ ^ 2 * y ^ 2) :=
    intervalIntegral.integral_mono_on hZ
      (relSq_intervalIntegrable hδ0.le zero_le_one hZ0) (hA.add hB) hpt
  have e1 : ∫ y in (1 : ℝ)..Z,
      (18 * ℓ * (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) + δ ^ 2 * y ^ 2)
      = 18 * ℓ * (∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + δ * y) - Chebyshev.psi y))
        + δ ^ 2 * ∫ y in (1 : ℝ)..Z, y ^ 2 := by
    rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have e2 : ∫ y in (1 : ℝ)..Z, y ^ 2 = (Z ^ 3 - 1) / 3 := by
    rw [integral_pow]
    norm_num
  rw [e1, e2] at hI1
  -- the first moment
  have hδZ0 : 0 ≤ δ * Z := mul_nonneg hδ0.le hZ0
  have hDZ : ∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) ≤
      ∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + δ * Z) - Chebyshev.psi y) := by
    have hmono2 : Monotone fun y : ℝ => Chebyshev.psi (y + δ * Z) :=
      fun x y hxy => hψ (show x + δ * Z ≤ y + δ * Z by linarith)
    refine intervalIntegral.integral_mono_on hZ hID
      (hmono2.intervalIntegrable.sub hψ.intervalIntegrable) (fun y hy => ?_)
    have : δ * y ≤ δ * Z := mul_le_mul_of_nonneg_left hy.2 hδ0.le
    have := hψ (show y + δ * y ≤ y + δ * Z by linarith)
    linarith
  have hmom := integral_psi_shift_sub_le hδZ0 hZ
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hψ2 : Chebyshev.psi (Z + δ * Z) ≤ 14 * Z := by
    have h1 : Chebyshev.psi (Z + δ * Z) ≤ Chebyshev.psi (2 * Z) := by
      have : δ * Z ≤ Z := by
        have := mul_le_mul_of_nonneg_right hδ1 hZ0
        linarith
      exact hψ (by linarith)
    have h2 := Chebyshev.psi_le_const_mul_self (by linarith : (0 : ℝ) ≤ 2 * Z)
    have h3 : (Real.log 4 + 4) * (2 * Z) ≤ 7 * (2 * Z) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hP0 : 0 ≤ δ * Z ^ 2 := by positivity
  have hDb : ∫ y in (1 : ℝ)..Z, (Chebyshev.psi (y + δ * y) - Chebyshev.psi y) ≤
      14 * (δ * Z ^ 2) := by
    have := mul_le_mul_of_nonneg_left hψ2 hδZ0
    have e : δ * Z * (14 * Z) = 14 * (δ * Z ^ 2) := by ring
    linarith
  have hℓ0 : 0 ≤ 18 * ℓ := by linarith
  have h18 := mul_le_mul_of_nonneg_left hDb hℓ0
  have hcube : δ ^ 2 * ((Z ^ 3 - 1) / 3) ≤ 3 * (δ * Z ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hδZ hP0
    have e : δ ^ 2 * ((Z ^ 3 - 1) / 3) = (δ * Z * (δ * Z ^ 2) - δ ^ 2) / 3 := by ring
    rw [e]
    nlinarith [sq_nonneg δ]
  have hl2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hl1 : 1 ≤ ℓ ^ 2 := by nlinarith
  have hq1 := mul_le_mul_of_nonneg_right hl2 hP0
  have hq2 := mul_le_mul_of_nonneg_right hl1 hP0
  have e3 : 256 * δ * Z ^ 2 * ℓ ^ 2 = 252 * (ℓ ^ 2 * (δ * Z ^ 2)) + 4 * (ℓ ^ 2 * (δ * Z ^ 2)) := by
    ring
  have e4 : 18 * ℓ * (14 * (δ * Z ^ 2)) = 252 * (ℓ * (δ * Z ^ 2)) := by ring
  rw [e3]
  rw [e4] at h18
  linarith

/-! ## The dyadic sum -/

/-- From a block bound of `sv4_block`'s shape: for `0 < δ ≤ 1`, by induction on the number of
halvings, `∫₁^Z (ψ(y + δy) - ψ(y) - δy)² dy ≤ (256 + C) δZ² log²(4/δ)` whenever
`1 ≤ Z < 2^n max(8, 2/δ)`. -/
theorem relSq_integral_le_of_sv4 {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ δ Y : ℝ, 0 < δ → δ ≤ 1 → 4 ≤ Y → 1 ≤ δ * Y →
      ∫ y in Y..2 * Y, (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
        C * δ * Y ^ 2 * Real.log (4 / δ) ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ n : ℕ, ∀ Z : ℝ, 1 ≤ Z → Z < 2 ^ n * max 8 (2 / δ) →
      ∫ y in (1 : ℝ)..Z, relSq δ y ≤ (256 + C) * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
  have hsmall : ∀ Z : ℝ, 1 ≤ Z → Z < max 8 (2 / δ) →
      ∫ y in (1 : ℝ)..Z, relSq δ y ≤ (256 + C) * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
    intro Z hZ1 hZW
    have hδZ : δ * Z ≤ 8 := by
      rcases le_total 8 (2 / δ) with h | h
      · rw [max_eq_right h] at hZW
        have h2 := (lt_div_iff₀ hδ0).mp hZW
        rw [mul_comm]
        linarith
      · rw [max_eq_left h] at hZW
        have h2 := mul_le_mul_of_nonneg_right hδ1 (by linarith : (0 : ℝ) ≤ Z)
        linarith
    have h1 := relSq_integral_le_small hδ0 hδ1 hZ1 hδZ
    have h2 : 0 ≤ C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by positivity
    have e : (256 + C) * δ * Z ^ 2 * Real.log (4 / δ) ^ 2
        = 256 * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 + C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
      ring
    rw [e]
    linarith
  intro n
  induction n with
  | zero =>
    intro Z hZ1 hZn
    rw [pow_zero, one_mul] at hZn
    exact hsmall Z hZ1 hZn
  | succ n ih =>
    intro Z hZ1 hZn
    by_cases hW : Z < max 8 (2 / δ)
    · exact hsmall Z hZ1 hW
    push_neg at hW
    have h8 : 8 ≤ Z := le_trans (le_max_left _ _) hW
    have h2δ : 2 / δ ≤ Z := le_trans (le_max_right _ _) hW
    have hδZ2 : 2 ≤ Z * δ := (div_le_iff₀ hδ0).mp h2δ
    have hY4 : 4 ≤ Z / 2 := by linarith
    have hδY : 1 ≤ δ * (Z / 2) := by
      have e : δ * (Z / 2) = Z * δ / 2 := by ring
      rw [e]
      linarith
    have hZn' : Z / 2 < 2 ^ n * max 8 (2 / δ) := by
      rw [pow_succ] at hZn
      linarith
    have hih := ih (Z / 2) (by linarith) hZn'
    have hsplit := relSq_integral_split hδ0.le (by linarith : (2 : ℝ) ≤ Z)
    have hblock := hC δ (Z / 2) hδ0 hδ1 hY4 hδY
    have e2 : 2 * (Z / 2) = Z := by ring
    rw [e2] at hblock
    have e3 : svB Z δ =
        ∫ y in (Z / 2)..Z, (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 := by
      rw [svB_eq_relSq]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      show (Chebyshev.psi (y + δ * y) - Chebyshev.psi y - δ * y) ^ 2 =
        (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2
      rw [show (1 + δ) * y = y + δ * y by ring]
    rw [hsplit, e3]
    have hM : 0 ≤ δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by positivity
    have hN : 0 ≤ C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by positivity
    have e4 : (256 + C) * δ * (Z / 2) ^ 2 * Real.log (4 / δ) ^ 2
        = 64 * (δ * Z ^ 2 * Real.log (4 / δ) ^ 2) + (C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2) / 4 := by
      ring
    have e5 : C * δ * (Z / 2) ^ 2 * Real.log (4 / δ) ^ 2
        = (C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2) / 4 := by
      ring
    have e6 : (256 + C) * δ * Z ^ 2 * Real.log (4 / δ) ^ 2
        = 256 * (δ * Z ^ 2 * Real.log (4 / δ) ^ 2) + C * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
      ring
    rw [e4] at hih
    rw [e5] at hblock
    rw [e6]
    linarith

/-- **The dyadic sum**: from a block bound of `sv4_block`'s shape, for `0 < δ ≤ 1` and every
`Z ≥ 1`, `∫₁^Z (ψ(y + δy) - ψ(y) - δy)² dy ≤ (256 + C) δZ² log²(4/δ)`. -/
theorem relSq_integral_le_all {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ δ Y : ℝ, 0 < δ → δ ≤ 1 → 4 ≤ Y → 1 ≤ δ * Y →
      ∫ y in Y..2 * Y, (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2 ≤
        C * δ * Y ^ 2 * Real.log (4 / δ) ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {Z : ℝ} (hZ1 : 1 ≤ Z) :
    ∫ y in (1 : ℝ)..Z, relSq δ y ≤ (256 + C) * δ * Z ^ 2 * Real.log (4 / δ) ^ 2 := by
  apply relSq_integral_le_of_sv4 hC0 hC hδ0 hδ1 ⌈Z⌉₊ Z hZ1
  have h1 : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
  have h2 : ((⌈Z⌉₊ : ℕ) : ℝ) < 2 ^ ⌈Z⌉₊ := by exact_mod_cast (⌈Z⌉₊).lt_two_pow_self
  have hW : (1 : ℝ) ≤ max 8 (2 / δ) := le_trans (by norm_num) (le_max_left _ _)
  have h3 : (2 : ℝ) ^ ⌈Z⌉₊ ≤ 2 ^ ⌈Z⌉₊ * max 8 (2 / δ) :=
    le_mul_of_one_le_right (by positivity) hW
  linarith

/-! ## `SaffariVaughanBoundStatement` -/

/-- `log(4/δ) ≤ 2 log(2/δ)` for `0 < δ ≤ 1`, since `log(2/δ) ≥ log 2`. -/
theorem log_four_div_le_two_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (4 / δ) ≤ 2 * Real.log (2 / δ) := by
  have e : 4 / δ = 2 * (2 / δ) := by ring
  have h22 : 2 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have := Real.log_le_log (by norm_num) h22
  linarith

/-- **The Saffari–Vaughan bound is a theorem** (under RH, its own hypothesis): there is `C` with
`∫₁^X (ψ((1 + δ)y) - ψ(y) - δy)² dy ≤ C δX² log²(2/δ)` for `X ≥ 2` and `0 < δ ≤ 1`. -/
theorem saffariVaughanBound_holds : SaffariVaughanBoundStatement := by
  intro hRH
  obtain ⟨C, hC0, hC⟩ := sv4_block hRH
  refine ⟨4 * (256 + C), fun X hX δ hδ0 hδ1 => ?_⟩
  rw [relVar_eq_relSq]
  have h1 := relSq_integral_le_all hC0 (fun δ Y h0 h1 h4 hY => (hC δ Y h0 h1 h4 hY).2) hδ0 hδ1
    (by linarith : (1 : ℝ) ≤ X)
  have hl := log_four_div_le_two_mul hδ0 hδ1
  have hl0 : 0 ≤ Real.log (4 / δ) := le_trans zero_le_one (one_le_log_four_div hδ0 hδ1)
  have hsq : Real.log (4 / δ) ^ 2 ≤ (2 * Real.log (2 / δ)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hP : 0 ≤ (256 + C) * δ * X ^ 2 := by positivity
  calc ∫ y in (1 : ℝ)..X, relSq δ y ≤ (256 + C) * δ * X ^ 2 * Real.log (4 / δ) ^ 2 := h1
    _ ≤ (256 + C) * δ * X ^ 2 * (2 * Real.log (2 / δ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hP
    _ = 4 * (256 + C) * δ * X ^ 2 * Real.log (2 / δ) ^ 2 := by ring

/-! ## The backbone -/

/-- **The backbone with no stated input.** For `0 < η < 1`, `AvgPairHyp η` gives
`FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`. RH is the hypothesis inside `FNearOne`;
`AvgPairHyp η` (the averaged prime-pair estimate, the core barrier) is open. -/
theorem fNearOne_of_avgPairHyp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_sv saffariVaughanBound_holds hη0 hη1 hP

/-- Run 1's derived link, `AvgPairImpliesFNearOneStatement η`, holds for `0 < η < 1`. -/
theorem avgPairImpliesFNearOne_holds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    AvgPairImpliesFNearOneStatement η :=
  fun hP => fNearOne_of_avgPairHyp hη0 hη1 hP

end MPCClean

#print axioms MPCClean.log_natCast_le_of_le
#print axioms MPCClean.psiN_add_sub_le
#print axioms MPCClean.psi_sub_le_of_le
#print axioms MPCClean.integral_psi_shift_sub_le
#print axioms MPCClean.one_le_log_four_div
#print axioms MPCClean.relSq_integral_le_small
#print axioms MPCClean.relSq_integral_le_of_sv4
#print axioms MPCClean.relSq_integral_le_all
#print axioms MPCClean.log_four_div_le_two_mul
#print axioms MPCClean.saffariVaughanBound_holds
#print axioms MPCClean.fNearOne_of_avgPairHyp
#print axioms MPCClean.avgPairImpliesFNearOne_holds
