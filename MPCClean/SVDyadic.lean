import MPCClean.SVPieces

/-!
# Angle 13 step 10 (run 20): the dyadic step of the Saffari–Vaughan passage

`SVDyadicStatement` (`SVPieces.lean`) is the last of the three steps into which run 19 split
`SaffariVaughanStatement`: the block asymptotic `BlockAsymp θ` gives Goldston's relative-`δ`
asymptotic `RelVarAsymp A₂` when `1 - 1/A₂ < θ`. This file proves it (`svDyadic_holds`).

Write `g_δ(y) = f(y, δy)² = (ψ(y + δy) - ψ(y) - δy)²` (`relSq`), so that
`I(X, δ) = ∫₁^X g_δ` and `B(Y, δ) = ∫_{Y/2}^Y g_δ`.

Proved here:

* `relSq_intervalIntegrable`: `g_δ` is interval integrable on every `[a, b] ⊆ [0, ∞)` for `δ ≥ 0`
  (it is measurable and bounded by `(ψ(b + δb) + δb)²` there, `relSq_le`).
* `relSq_integral_dyadic`: the exact decomposition
  `I(X, δ) = ∑_{k<K} B(X/2^k, δ) + ∫₁^{X/2^K} g_δ` whenever `X/2^K ≥ 1`.
* `relSq_integral_le_blocks`: if `B(Y, δ) ≤ C δ Y² log Y` for every `Y ∈ [Y₁, X]` (`Y₁ ≥ 1`,
  `0 ≤ δ ≤ 1`, `C ≥ 0`), then `∫₁^Z g_δ ≤ M(Y₁) + (4/3) C δ Z² log Z` for every `Z ∈ [1, X]`, with
  `M(Y₁) = 2Y₁ (ψ(4Y₁) + 2Y₁)²` independent of `δ`, `X` and `Z`. (Induction on the number of
  halvings; the windows below `2Y₁` are bounded crudely.)
* `block_lower_cond`, `upper_cond`: on the range of `RelVarAsymp A₂`, the blocks `Y = X/2^k`,
  `k ≤ K`, satisfy the hypotheses `(log Y)⁻⁴ ≤ δY` and `2δY ≤ (Y/2)^θ` of `BlockAsymp θ`, the second
  for every `0 < Y ≤ X`.
* `svDyadic_holds : SVDyadicStatement`. The `K` blocks give
  `½(1 - 4^{-K}) δX² log(1/δ) + O(ε₁ δX² log X)`; the rest is at most
  `M(Y₁) + (4/3) C 4^{-K} δX² log X`; `log X ≤ 2A₂ log(1/δ)` on the range; and
  `δX² log(1/δ) ≥ X/(log X)³ → ∞` absorbs `M(Y₁)`. `K` is chosen from `ε` before `X₀`.

So `SaffariVaughanStatement` rested on two unproved steps, `SVAvgStatement` and
`SVUnsmoothStatement` (`fNearOne_of_avgPair_sv_two`); run 21 proves the second
(`svUnsmooth_holds` in `SVUnsmooth.lean`), leaving `SVAvgStatement` (`fNearOne_of_avgPair_sv_one`), which run 23 proves (`svAvg_holds`).

This is a variant of the dyadic summation in Chan's proof of Theorem 2.1 (arXiv math/0206292), at
leading order: here the blocks are unsmoothed before they are summed, `K` is fixed rather than of
size `log log X`, and the rest uses the upper bound in `BlockAsymp θ` instead of RH.
Nothing here is new mathematics, and nothing here bears on whether `AvgPairHyp η` (the core
barrier) holds.
-/

open Filter Set
open scoped Topology

namespace MPCClean

/-! ## The integrand `g_δ` -/

/-- `g_δ(y) = f(y, δy)² = (ψ(y + δy) - ψ(y) - δy)²`, the integrand of `I(X, δ)` and of the blocks
`B(Y, δ)`. -/
noncomputable def relSq (δ y : ℝ) : ℝ := winSq (δ * y) y

theorem relSq_nonneg (δ y : ℝ) : 0 ≤ relSq δ y := winSq_nonneg (δ * y) y

theorem svB_eq_relSq (Y δ : ℝ) : svB Y δ = ∫ y in (Y / 2)..Y, relSq δ y := rfl

theorem relVar_eq_relSq (X δ : ℝ) : relVar X δ = ∫ y in (1 : ℝ)..X, relSq δ y := relVar_eq X δ

theorem measurable_relSq (δ : ℝ) : Measurable (relSq δ) := by
  have e : relSq δ = fun y => (Chebyshev.psi (y + δ * y) - Chebyshev.psi y - δ * y) ^ 2 := by
    funext y
    rfl
  rw [e]
  have h1 : Measurable fun y : ℝ => y + δ * y := measurable_id.add (measurable_id.const_mul δ)
  exact (((measurable_psi.comp h1).sub measurable_psi).sub (measurable_id.const_mul δ)).pow_const 2

/-- For `δ ≥ 0` and `0 ≤ y ≤ W`: `g_δ(y) ≤ (ψ(W + δW) + δW)²`. -/
theorem relSq_le {δ y W : ℝ} (hδ0 : 0 ≤ δ) (hy0 : 0 ≤ y) (hyW : y ≤ W) :
    relSq δ y ≤ (Chebyshev.psi (W + δ * W) + δ * W) ^ 2 := by
  have hdy0 : 0 ≤ δ * y := mul_nonneg hδ0 hy0
  have hdyW : δ * y ≤ δ * W := mul_le_mul_of_nonneg_left hyW hδ0
  have hm1 : Chebyshev.psi y ≤ Chebyshev.psi (y + δ * y) := Chebyshev.psi_mono (by linarith)
  have hm2 : Chebyshev.psi (y + δ * y) ≤ Chebyshev.psi (W + δ * W) :=
    Chebyshev.psi_mono (by linarith)
  have hp0 : 0 ≤ Chebyshev.psi y := Chebyshev.psi_nonneg y
  have hpW : 0 ≤ Chebyshev.psi (W + δ * W) := Chebyshev.psi_nonneg _
  show (Chebyshev.psi (y + δ * y) - Chebyshev.psi y - δ * y) ^ 2
      ≤ (Chebyshev.psi (W + δ * W) + δ * W) ^ 2
  exact sq_le_sq' (by linarith) (by linarith)

/-- For `0 ≤ δ ≤ 1` and `0 ≤ y ≤ W`: `g_δ(y) ≤ (ψ(2W) + W)²`, a bound independent of `δ`. -/
theorem relSq_le_two {δ y W : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hy0 : 0 ≤ y) (hyW : y ≤ W) :
    relSq δ y ≤ (Chebyshev.psi (2 * W) + W) ^ 2 := by
  have hW : 0 ≤ W := le_trans hy0 hyW
  have h1 := relSq_le hδ0 hy0 hyW
  have hdW : δ * W ≤ W := mul_le_of_le_one_left hW hδ1
  have hdW0 : 0 ≤ δ * W := mul_nonneg hδ0 hW
  have hm : Chebyshev.psi (W + δ * W) ≤ Chebyshev.psi (2 * W) := Chebyshev.psi_mono (by linarith)
  have hp : 0 ≤ Chebyshev.psi (W + δ * W) := Chebyshev.psi_nonneg _
  have h2 : (Chebyshev.psi (W + δ * W) + δ * W) ^ 2 ≤ (Chebyshev.psi (2 * W) + W) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

theorem relSq_integrableOn {δ a b : ℝ} (hδ0 : 0 ≤ δ) (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (relSq δ) (Set.Icc a b) MeasureTheory.volume := by
  refine MeasureTheory.Measure.integrableOn_of_bounded
    (M := (Chebyshev.psi (b + δ * b) + δ * b) ^ 2)
    measure_Icc_lt_top.ne (measurable_relSq δ).aestronglyMeasurable ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
    (MeasureTheory.ae_of_all _ (fun y hy => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (relSq_nonneg δ y)]
  exact relSq_le hδ0 (le_trans ha hy.1) hy.2

/-- `g_δ` is interval integrable between any two nonnegative points (`δ ≥ 0`). -/
theorem relSq_intervalIntegrable {δ a b : ℝ} (hδ0 : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (relSq δ) MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (relSq_integrableOn hδ0 ha)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (relSq_integrableOn hδ0 hb)).symm

theorem relSq_integral_nonneg {δ a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ y in a..b, relSq δ y :=
  intervalIntegral.integral_nonneg hab (fun y _ => relSq_nonneg δ y)

/-! ## The dyadic decomposition -/

/-- One halving: `∫₁^Y g_δ = ∫₁^{Y/2} g_δ + B(Y, δ)` for `Y ≥ 2`. -/
theorem relSq_integral_split {δ : ℝ} (hδ : 0 ≤ δ) {Y : ℝ} (hY : 2 ≤ Y) :
    ∫ y in (1 : ℝ)..Y, relSq δ y = (∫ y in (1 : ℝ)..(Y / 2), relSq δ y) + svB Y δ := by
  have h1 : IntervalIntegrable (relSq δ) MeasureTheory.volume 1 (Y / 2) :=
    relSq_intervalIntegrable hδ zero_le_one (by linarith)
  have h2 : IntervalIntegrable (relSq δ) MeasureTheory.volume (Y / 2) Y :=
    relSq_intervalIntegrable hδ (by linarith) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rfl

/-- **The dyadic decomposition**: for `δ ≥ 0` and `X/2^K ≥ 1`,
`∫₁^X g_δ = ∑_{k<K} B(X/2^k, δ) + ∫₁^{X/2^K} g_δ`. -/
theorem relSq_integral_dyadic {δ : ℝ} (hδ : 0 ≤ δ) {X : ℝ} : ∀ K : ℕ, 1 ≤ X / 2 ^ K →
    ∫ y in (1 : ℝ)..X, relSq δ y
      = ∑ k ∈ Finset.range K, svB (X / 2 ^ k) δ + ∫ y in (1 : ℝ)..(X / 2 ^ K), relSq δ y
  | 0 => by
    intro _
    simp
  | K + 1 => by
    intro hK
    have e : X / 2 ^ (K + 1) = X / 2 ^ K / 2 := by rw [pow_succ, div_div]
    have hK' : 1 ≤ X / 2 ^ K := by
      rw [e] at hK
      linarith
    have h2 : 2 ≤ X / 2 ^ K := by
      rw [e] at hK
      linarith
    rw [relSq_integral_dyadic hδ K hK', Finset.sum_range_succ, relSq_integral_split hδ h2, ← e]
    ring

/-! ## The rest: windows below `X/2^K` -/

/-- The crude bound: for `0 ≤ δ ≤ 1` and `1 ≤ Z ≤ W`, `∫₁^Z g_δ ≤ W (ψ(2W) + W)²`. -/
theorem relSq_integral_le_const {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {Z W : ℝ} (hZ : 1 ≤ Z)
    (hZW : Z ≤ W) : ∫ y in (1 : ℝ)..Z, relSq δ y ≤ W * (Chebyshev.psi (2 * W) + W) ^ 2 := by
  have hint : IntervalIntegrable (relSq δ) MeasureTheory.volume 1 Z :=
    relSq_intervalIntegrable hδ0 zero_le_one (by linarith)
  have h1 : ∫ y in (1 : ℝ)..Z, relSq δ y ≤ ∫ _ in (1 : ℝ)..Z, (Chebyshev.psi (2 * W) + W) ^ 2 :=
    intervalIntegral.integral_mono_on hZ hint intervalIntegrable_const
      (fun y hy => relSq_le_two hδ0 hδ1 (by linarith [hy.1]) (le_trans hy.2 hZW))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hc : 0 ≤ (Chebyshev.psi (2 * W) + W) ^ 2 := sq_nonneg _
  have h2 : (Z - 1) * (Chebyshev.psi (2 * W) + W) ^ 2 ≤ W * (Chebyshev.psi (2 * W) + W) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  linarith

/-- The rest by induction on the number of halvings: if `B(Y, δ) ≤ C δ Y² log Y` for every
`Y ∈ [Y₁, X]`, then `∫₁^Z g_δ ≤ M(Y₁) + (4/3) C δ Z² log Z` for `1 ≤ Z ≤ X`, `Z < 2^n · 2Y₁`. -/
theorem relSq_integral_le_of_blocks {δ C Y₁ X : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hY₁ : 1 ≤ Y₁) (hB : ∀ Y, Y₁ ≤ Y → Y ≤ X → svB Y δ ≤ C * δ * Y ^ 2 * Real.log Y) :
    ∀ n : ℕ, ∀ Z : ℝ, 1 ≤ Z → Z ≤ X → Z < 2 ^ n * (2 * Y₁) →
      ∫ y in (1 : ℝ)..Z, relSq δ y
        ≤ 2 * Y₁ * (Chebyshev.psi (2 * (2 * Y₁)) + 2 * Y₁) ^ 2
          + 4 / 3 * (C * δ * Z ^ 2 * Real.log Z)
  | 0 => by
    intro Z hZ1 _ hZn
    rw [pow_zero, one_mul] at hZn
    have h1 := relSq_integral_le_const hδ0 hδ1 hZ1 hZn.le
    have h2 : 0 ≤ C * δ * Z ^ 2 * Real.log Z :=
      mul_nonneg (mul_nonneg (mul_nonneg hC hδ0) (sq_nonneg Z)) (Real.log_nonneg hZ1)
    linarith
  | n + 1 => by
    intro Z hZ1 hZX hZn
    rcases lt_or_ge Z (2 * Y₁) with hlt | hge
    · have h1 := relSq_integral_le_const hδ0 hδ1 hZ1 hlt.le
      have h2 : 0 ≤ C * δ * Z ^ 2 * Real.log Z :=
        mul_nonneg (mul_nonneg (mul_nonneg hC hδ0) (sq_nonneg Z)) (Real.log_nonneg hZ1)
      linarith
    · have hZ2 : 2 ≤ Z := by linarith
      rw [pow_succ] at hZn
      have hih := relSq_integral_le_of_blocks hδ0 hδ1 hC hY₁ hB n (Z / 2) (by linarith)
        (by linarith) (by linarith)
      have hsplit := relSq_integral_split hδ0 hZ2
      have hBZ := hB Z (by linarith) hZX
      have hlog : Real.log (Z / 2) ≤ Real.log Z := Real.log_le_log (by linarith) (by linarith)
      have hD : 0 ≤ C * δ * Z ^ 2 := mul_nonneg (mul_nonneg hC hδ0) (sq_nonneg Z)
      have hm : C * δ * Z ^ 2 * Real.log (Z / 2) ≤ C * δ * Z ^ 2 * Real.log Z :=
        mul_le_mul_of_nonneg_left hlog hD
      have he : C * δ * (Z / 2) ^ 2 * Real.log (Z / 2)
          = C * δ * Z ^ 2 * Real.log (Z / 2) / 4 := by ring
      rw [he] at hih
      rw [hsplit]
      linarith

/-- **The rest**: if `B(Y, δ) ≤ C δ Y² log Y` for every `Y ∈ [Y₁, X]` (`Y₁ ≥ 1`, `0 ≤ δ ≤ 1`,
`C ≥ 0`), then for every `Z ∈ [1, X]`,
`∫₁^Z g_δ ≤ 2Y₁ (ψ(4Y₁) + 2Y₁)² + (4/3) C δ Z² log Z`. -/
theorem relSq_integral_le_blocks {δ C Y₁ X : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hY₁ : 1 ≤ Y₁) (hB : ∀ Y, Y₁ ≤ Y → Y ≤ X → svB Y δ ≤ C * δ * Y ^ 2 * Real.log Y)
    {Z : ℝ} (hZ1 : 1 ≤ Z) (hZX : Z ≤ X) :
    ∫ y in (1 : ℝ)..Z, relSq δ y
      ≤ 2 * Y₁ * (Chebyshev.psi (2 * (2 * Y₁)) + 2 * Y₁) ^ 2
        + 4 / 3 * (C * δ * Z ^ 2 * Real.log Z) := by
  apply relSq_integral_le_of_blocks hδ0 hδ1 hC hY₁ hB ⌈Z⌉₊ Z hZ1 hZX
  have h1 : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
  have h2 : ((⌈Z⌉₊ : ℕ) : ℝ) < 2 ^ ⌈Z⌉₊ := by exact_mod_cast (⌈Z⌉₊).lt_two_pow_self
  have h3 : (2 : ℝ) ^ ⌈Z⌉₊ ≤ 2 ^ ⌈Z⌉₊ * (2 * Y₁) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  linarith

/-! ## Geometric sums -/

theorem sq_div_two_pow (X : ℝ) (k : ℕ) : (X / 2 ^ k) ^ 2 = X ^ 2 * (1 / 4) ^ k := by
  have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_pow X ((2 : ℝ) ^ k) 2, h4, one_div_pow, mul_one_div]

theorem sum_quarter_pow (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k = 4 / 3 * (1 - (1 / 4) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-! ## The hypotheses of `BlockAsymp θ` on the range of `RelVarAsymp A₂` -/

/-- The lower condition for the blocks: if `δX (log X)³ ≥ 1`, `log X ≥ 16 · 2^K` and
`log X ≥ 2K`, then `(log Y)⁻⁴ ≤ δY` for `Y = X/2^k`, `k ≤ K`. -/
theorem block_lower_cond {X δ : ℝ} {k K : ℕ} (hk : k ≤ K) (hX : 0 < X)
    (hlog : 16 * (2 : ℝ) ^ K ≤ Real.log X) (hlogK : 2 * (K : ℝ) ≤ Real.log X) (hδ0 : 0 < δ)
    (hδ : 1 ≤ δ * X * Real.log X ^ 3) :
    (Real.log (X / 2 ^ k))⁻¹ ^ 4 ≤ δ * (X / 2 ^ k) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hL : 0 < Real.log X := by
    have : (0 : ℝ) < 16 * 2 ^ K := by positivity
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos' (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlogY : Real.log X / 2 ≤ Real.log (X / 2 ^ k) := by
    rw [Real.log_div hX.ne' h2k.ne', Real.log_pow]
    have : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hk0 hlog2
    linarith
  have hLY : 0 < Real.log (X / 2 ^ k) := by linarith
  have h2kK : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hk
  rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hLY 4)]
  have hpow : (Real.log X / 2) ^ 4 ≤ Real.log (X / 2 ^ k) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlogY 4
  have hδX : 0 ≤ δ * (X / 2 ^ k) := by positivity
  have s1 : δ * (X / 2 ^ k) * (Real.log X / 2) ^ 4
      ≤ δ * (X / 2 ^ k) * Real.log (X / 2 ^ k) ^ 4 := mul_le_mul_of_nonneg_left hpow hδX
  have s2 : δ * (X / 2 ^ k) * (Real.log X / 2) ^ 4
      = (δ * X * Real.log X ^ 3) * (Real.log X / (16 * 2 ^ k)) := by
    ring
  have s3 : 1 ≤ Real.log X / (16 * 2 ^ k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have s4 : 1 * 1 ≤ (δ * X * Real.log X ^ 3) * (Real.log X / (16 * 2 ^ k)) :=
    mul_le_mul hδ s3 zero_le_one (by linarith)
  linarith

/-- The upper condition, for every `0 < Y ≤ X`: if `δ ≤ X^{-1/A₂} (log X)³` and
`(log X)³ ≤ X^c/4` with `c = θ - (1 - 1/A₂)`, then `2δY ≤ (Y/2)^θ` (`θ < 1`, `δ ≥ 0`). -/
theorem upper_cond {θ A₂ c X δ Y : ℝ} (hθ1 : θ < 1) (hc : c = θ - (1 - 1 / A₂))
    (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ X ^ (-(1 / A₂)) * Real.log X ^ 3) (hlog : Real.log X ^ 3 ≤ X ^ c / 4) :
    2 * (δ * Y) ≤ (Y / 2) ^ θ := by
  have hsplit : Y ^ θ * Y ^ (1 - θ) = Y := by
    rw [← Real.rpow_add hY, show θ + (1 - θ) = (1 : ℝ) by ring, Real.rpow_one]
  have hYθ : 0 ≤ Y ^ θ := Real.rpow_nonneg hY.le _
  have hmono : Y ^ (1 - θ) ≤ X ^ (1 - θ) := Real.rpow_le_rpow hY.le hYX (by linarith)
  have hexp : X ^ (-(1 / A₂)) * X ^ (1 - θ) = X ^ (-c) := by
    rw [← Real.rpow_add hX]
    congr 1
    rw [hc]
    ring
  have hcc : X ^ c * X ^ (-c) = 1 := by
    rw [← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero]
  have hXc0 : 0 ≤ X ^ (-c) := Real.rpow_nonneg hX.le _
  have a1 : δ * Y ^ (1 - θ) ≤ δ * X ^ (1 - θ) := mul_le_mul_of_nonneg_left hmono hδ0
  have a2 : δ * X ^ (1 - θ) ≤ X ^ (-(1 / A₂)) * Real.log X ^ 3 * X ^ (1 - θ) :=
    mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg hX.le _)
  have a3 : X ^ (-(1 / A₂)) * Real.log X ^ 3 * X ^ (1 - θ) = Real.log X ^ 3 * X ^ (-c) := by
    rw [← hexp]
    ring
  have a4 : Real.log X ^ 3 * X ^ (-c) ≤ X ^ c / 4 * X ^ (-c) :=
    mul_le_mul_of_nonneg_right hlog hXc0
  have a5 : X ^ c / 4 * X ^ (-c) = 1 / 4 := by
    rw [div_mul_eq_mul_div, hcc]
  have h1 : δ * Y ^ (1 - θ) ≤ 1 / 4 := by linarith
  have h2 : δ * Y = Y ^ θ * (δ * Y ^ (1 - θ)) := by
    calc δ * Y = δ * (Y ^ θ * Y ^ (1 - θ)) := by rw [hsplit]
      _ = Y ^ θ * (δ * Y ^ (1 - θ)) := by ring
  have h3 : Y ^ θ * (δ * Y ^ (1 - θ)) ≤ Y ^ θ * (1 / 4) := mul_le_mul_of_nonneg_left h1 hYθ
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hθ1.le
    rwa [Real.rpow_one] at h
  have h2θ0 : 0 < (2 : ℝ) ^ θ := by positivity
  have hδY : 0 ≤ δ * Y := mul_nonneg hδ0 hY.le
  rw [Real.div_rpow hY.le (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ h2θ0]
  have k1 : 2 * (δ * Y) * 2 ^ θ ≤ 2 * (δ * Y) * 2 := mul_le_mul_of_nonneg_left h2θ (by linarith)
  linarith

/-! ## Two `eventually` bounds for `(log X)³` -/

/-- `(log X)³ ≤ X^c / 4` for all large `X` (`c > 0`). -/
theorem eventually_log_cube_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X in atTop, Real.log X ^ 3 ≤ X ^ c / 4 := by
  filter_upwards [(isLittleO_log_rpow' (show (0 : ℝ) < c / 3 by linarith)).def
    (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hp : 0 ≤ X ^ (c / 3) := Real.rpow_nonneg hX0.le _
  simp only [Real.norm_eq_abs] at hX
  rw [abs_of_nonneg hL0, abs_of_nonneg hp] at hX
  have hcube : (X ^ (c / 3)) ^ 3 = X ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Nat.cast_ofNat,
      div_mul_cancel₀ c (by norm_num : (3 : ℝ) ≠ 0)]
  have h3 : Real.log X ^ 3 ≤ (1 / 2 * X ^ (c / 3)) ^ 3 := pow_le_pow_left₀ hL0 hX 3
  have e : (1 / 2 * X ^ (c / 3)) ^ 3 = 1 / 8 * X ^ c := by
    rw [mul_pow, hcube]
    norm_num
  have hXc : 0 ≤ X ^ c := Real.rpow_nonneg hX0.le _
  linarith

/-- `(log X)³ ≤ bX` for all large `X` (`b > 0`). -/
theorem eventually_log_cube_le_mul {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X in atTop, Real.log X ^ 3 ≤ b * X := by
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 3)).def hb,
    eventually_ge_atTop (1 : ℝ)] with X hX hX1
  simp only [Real.norm_eq_abs, id_eq] at hX
  rw [abs_of_nonneg (pow_nonneg (Real.log_nonneg hX1) 3),
    abs_of_nonneg (show (0 : ℝ) ≤ X by linarith)] at hX
  exact hX

/-! ## The assembly -/

/-- **`SVDyadicStatement` holds** (run 20): `BlockAsymp θ` gives `RelVarAsymp A₂` for
`0 < θ < 1`, `A₂ ≥ 1`, `1 - 1/A₂ < θ`. -/
theorem svDyadic_holds : SVDyadicStatement := by
  intro θ hθ0 hθ1 A₂ hA hθA hBA ε hε
  obtain ⟨hasym, C₀, Y₀u, hup⟩ := hBA
  have hA0 : 0 < A₂ := by linarith
  -- the constants, all fixed before `X₀`
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact le_max_right _ _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = θ - (1 - 1 / A₂) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 / (2 * A₂) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hadef]
    positivity
  have ha2 : 2 * A₂ * a = 1 := by
    rw [hadef, mul_one_div, div_self (by positivity)]
  have hD : 0 < 8 / 3 * A₂ * C + 1 / 2 := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / 3 / (8 / 3 * A₂ * C + 1 / 2) by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have hKD : (1 / 4 : ℝ) ^ K * (8 / 3 * A₂ * C + 1 / 2) ≤ ε / 3 := by
    have h1 := mul_lt_mul_of_pos_right hK hD
    rw [div_mul_cancel₀ (ε / 3) hD.ne'] at h1
    exact h1.le
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (8 * A₂) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    positivity
  have hε₁A : ε₁ * (8 * A₂) = ε := by
    rw [hε₁def]
    exact div_mul_cancel₀ ε (by positivity)
  obtain ⟨Y₀a, hY₀a⟩ := hasym ε₁ hε₁
  obtain ⟨Y₁, hY₁def⟩ : ∃ Y₁ : ℝ, Y₁ = max Y₀u 1 := ⟨_, rfl⟩
  have hY₁ : 1 ≤ Y₁ := by
    rw [hY₁def]
    exact le_max_right _ _
  have hY₁u : Y₀u ≤ Y₁ := by
    rw [hY₁def]
    exact le_max_left _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * Y₁ * (Chebyshev.psi (2 * (2 * Y₁)) + 2 * Y₁) ^ 2 :=
    ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMdef]
    positivity
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ε / (3 * (M + 1)) := ⟨_, rfl⟩
  have hb : 0 < b := by
    rw [hbdef]
    positivity
  have hbM : b * (3 * (M + 1)) = ε := by
    rw [hbdef]
    exact div_mul_cancel₀ ε (by positivity)
  -- all large `X`
  have E1 : ∀ᶠ X in atTop, (2 : ℝ) ^ K * max Y₀a Y₁ ≤ X := eventually_ge_atTop _
  have E2 : ∀ᶠ X in atTop,
      max (16 * (2 : ℝ) ^ K) (max (2 * (K : ℝ)) (2 * A₂)) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max (16 * (2 : ℝ) ^ K) (max (2 * (K : ℝ)) (2 * A₂))))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((E1.and E2).and ((eventually_log_cube_le hc).and
      ((eventually_log_cube_le ha).and (eventually_log_cube_le_mul hb))))
  refine ⟨max X₀ 1, fun X hX δ hδlo hδhi => ?_⟩
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨⟨hE1, hE2⟩, hE3, hE4, hE5⟩ := hX₀ X hXX₀
  have hL16 : 16 * (2 : ℝ) ^ K ≤ Real.log X := le_trans (le_max_left _ _) hE2
  have hL2K : 2 * (K : ℝ) ≤ Real.log X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hE2
  have hL2A : 2 * A₂ ≤ Real.log X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hE2
  have hlogX0 : 0 < Real.log X := by
    have : (0 : ℝ) < 16 * 2 ^ K := by positivity
    linarith
  -- `δ` on the range
  have hlow0 : 0 < X⁻¹ * (Real.log X)⁻¹ ^ 3 := by positivity
  have hδ0 : 0 < δ := lt_of_lt_of_le hlow0 hδlo
  have hδX : 1 ≤ δ * X * Real.log X ^ 3 := by
    have e : X⁻¹ * (Real.log X)⁻¹ ^ 3 * (X * Real.log X ^ 3) = 1 := by
      rw [inv_pow, mul_mul_mul_comm, inv_mul_cancel₀ hX0.ne',
        inv_mul_cancel₀ (pow_pos hlogX0 3).ne', one_mul]
    have h := mul_le_mul_of_nonneg_right hδlo (show 0 ≤ X * Real.log X ^ 3 by positivity)
    rw [e] at h
    linarith
  have hXa : X ^ (-(1 / A₂)) * X ^ a = X ^ (-a) := by
    rw [← Real.rpow_add hX0]
    congr 1
    rw [hadef]
    ring
  have hδa : δ ≤ X ^ (-a) := by
    have h1 : X ^ (-(1 / A₂)) * Real.log X ^ 3 ≤ X ^ (-(1 / A₂)) * X ^ a :=
      mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hX0.le a])
        (Real.rpow_nonneg hX0.le _)
    rw [hXa] at h1
    linarith
  have hδ1 : δ ≤ 1 := by
    have h1 : X ^ (-a) * X ^ a = 1 := by
      rw [← Real.rpow_add hX0, neg_add_cancel, Real.rpow_zero]
    have h2 : 1 ≤ X ^ a := Real.one_le_rpow hX1 ha.le
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hX0.le (-a))
    linarith
  -- `log(1/δ) ≥ a log X`, so `log X ≤ 2A₂ log(1/δ)` and `log(1/δ) ≥ 1`
  have hL1 : a * Real.log X ≤ Real.log (1 / δ) := by
    have h1 : 1 / X ^ (-a) ≤ 1 / δ := one_div_le_one_div_of_le hδ0 hδa
    have h2 : 1 / X ^ (-a) = X ^ a := by
      rw [Real.rpow_neg hX0.le, one_div, inv_inv]
    rw [h2] at h1
    have h3 := Real.log_le_log (Real.rpow_pos_of_pos hX0 a) h1
    rwa [Real.log_rpow hX0] at h3
  have hlogL : Real.log X ≤ 2 * A₂ * Real.log (1 / δ) := by
    have h := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 2 * A₂ by linarith)
    have e : 2 * A₂ * (a * Real.log X) = Real.log X := by
      rw [← mul_assoc, ha2, one_mul]
    linarith
  have hLg1 : 1 ≤ Real.log (1 / δ) := by
    have h := mul_le_mul_of_nonneg_left hL2A ha.le
    linarith
  have hLg0 : 0 < Real.log (1 / δ) := by linarith
  -- the cut-off `Z = X/2^K`
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hZpos : 0 < X / 2 ^ K := div_pos hX0 h2K
  have hZX : X / 2 ^ K ≤ X := div_le_self hX0.le (one_le_pow₀ (by norm_num))
  have hmaxK : 2 ^ K * Y₀a ≤ X ∧ 2 ^ K * Y₁ ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left Y₀a Y₁) h2K.le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right Y₀a Y₁) h2K.le
    constructor <;> linarith
  have hZa : Y₀a ≤ X / 2 ^ K := by
    rw [le_div_iff₀ h2K]
    linarith [hmaxK.1]
  have hZY : Y₁ ≤ X / 2 ^ K := by
    rw [le_div_iff₀ h2K]
    linarith [hmaxK.2]
  have hZ1 : 1 ≤ X / 2 ^ K := le_trans hY₁ hZY
  -- the blocks `k < K`
  have hblock : ∀ k ∈ Finset.range K,
      |svB (X / 2 ^ k) δ - 3 / 8 * δ * (X / 2 ^ k) ^ 2 * Real.log (1 / δ)|
        ≤ ε₁ * δ * (X / 2 ^ k) ^ 2 * Real.log X := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_range.mp hk).le
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h2kK : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
    have hYpos : 0 < X / 2 ^ k := div_pos hX0 h2k
    have hYle : X / 2 ^ k ≤ X := div_le_self hX0.le (one_le_pow₀ (by norm_num))
    have hKk : X / 2 ^ K ≤ X / 2 ^ k := div_le_div_of_nonneg_left hX0.le h2k h2kK
    have hlow := block_lower_cond hkK hX0 hL16 hL2K hδ0 hδX
    have hupc := upper_cond hθ1 hcdef hX0 hYpos hYle hδ0.le hδhi hE3
    have h := hY₀a (X / 2 ^ k) (le_trans hZa hKk) δ hlow hupc
    have hlogle : Real.log (X / 2 ^ k) ≤ Real.log X := Real.log_le_log hYpos hYle
    have hnn : 0 ≤ ε₁ * δ * (X / 2 ^ k) ^ 2 := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_left hlogle hnn)
  have hblocks : |∑ k ∈ Finset.range K, svB (X / 2 ^ k) δ
      - ∑ k ∈ Finset.range K, 3 / 8 * δ * (X / 2 ^ k) ^ 2 * Real.log (1 / δ)|
      ≤ ∑ k ∈ Finset.range K, ε₁ * δ * (X / 2 ^ k) ^ 2 * Real.log X := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hblock)
  have hmain : ∑ k ∈ Finset.range K, 3 / 8 * δ * (X / 2 ^ k) ^ 2 * Real.log (1 / δ)
      = 1 / 2 * δ * X ^ 2 * Real.log (1 / δ) * (1 - (1 / 4) ^ K) := by
    have e : ∀ k ∈ Finset.range K, 3 / 8 * δ * (X / 2 ^ k) ^ 2 * Real.log (1 / δ)
        = (3 / 8 * δ * X ^ 2 * Real.log (1 / δ)) * (1 / 4 : ℝ) ^ k := by
      intro k _
      rw [sq_div_two_pow]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_quarter_pow]
    ring
  have herr : ∑ k ∈ Finset.range K, ε₁ * δ * (X / 2 ^ k) ^ 2 * Real.log X
      = ε₁ * δ * X ^ 2 * Real.log X * (4 / 3 * (1 - (1 / 4) ^ K)) := by
    have e : ∀ k ∈ Finset.range K, ε₁ * δ * (X / 2 ^ k) ^ 2 * Real.log X
        = (ε₁ * δ * X ^ 2 * Real.log X) * (1 / 4 : ℝ) ^ k := by
      intro k _
      rw [sq_div_two_pow]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_quarter_pow]
  -- the rest
  have hBt : ∀ Y, Y₁ ≤ Y → Y ≤ X → svB Y δ ≤ C * δ * Y ^ 2 * Real.log Y := by
    intro Y hY1 hYX
    have hYpos : 0 < Y := by linarith
    have hupc := upper_cond hθ1 hcdef hX0 hYpos hYX hδ0.le hδhi hE3
    have h := hup Y (le_trans hY₁u hY1) δ hδ0.le hupc
    have hT : 0 ≤ δ * Y ^ 2 * Real.log Y := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ Y by linarith)
      positivity
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hT
    rw [← hCdef] at h2
    linarith
  have hR := relSq_integral_le_blocks hδ0.le hδ1 hC0 hY₁ hBt hZ1 hZX
  rw [← hMdef] at hR
  have hR0 : 0 ≤ ∫ y in (1 : ℝ)..(X / 2 ^ K), relSq δ y := relSq_integral_nonneg hZ1
  have hRle : C * δ * (X / 2 ^ K) ^ 2 * Real.log (X / 2 ^ K)
      ≤ C * δ * (X ^ 2 * (1 / 4) ^ K) * Real.log X := by
    rw [sq_div_two_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hZpos hZX) (by positivity)
  have hdecomp : relVar X δ = ∑ k ∈ Finset.range K, svB (X / 2 ^ k) δ
      + ∫ y in (1 : ℝ)..(X / 2 ^ K), relSq δ y := by
    rw [relVar_eq_relSq]
    exact relSq_integral_dyadic hδ0.le K hZ1
  -- `M ≤ (ε/3) δX² log(1/δ)`
  have f9 : M ≤ ε / 3 * (δ * X ^ 2 * Real.log (1 / δ)) := by
    have p1 : 3 * (M + 1) * 1 ≤ 3 * (M + 1) * (δ * X * Real.log X ^ 3) :=
      mul_le_mul_of_nonneg_left hδX (by positivity)
    have p2 : 3 * (M + 1) * (δ * X * Real.log X ^ 3) ≤ 3 * (M + 1) * (δ * X * (b * X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE5 (by positivity)) (by positivity)
    have e : 3 * (M + 1) * (δ * X * (b * X)) = ε * (δ * X ^ 2) := by
      rw [← hbM]
      ring
    have p3 : δ * X ^ 2 * 1 ≤ δ * X ^ 2 * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_left hLg1 (by positivity)
    have p4 : ε / 3 * (δ * X ^ 2 * 1) ≤ ε / 3 * (δ * X ^ 2 * Real.log (1 / δ)) :=
      mul_le_mul_of_nonneg_left p3 (by positivity)
    linarith
  -- the remaining products, for `linarith`
  have hq0 : (0 : ℝ) ≤ (1 / 4) ^ K := by positivity
  have hP0 : 0 ≤ δ * X ^ 2 * Real.log (1 / δ) := by positivity
  have hEq0 : 0 ≤ ε₁ * δ * X ^ 2 * Real.log X * (1 / 4) ^ K := by positivity
  have f3 : ε₁ * δ * X ^ 2 * Real.log X ≤ ε₁ * δ * X ^ 2 * (2 * A₂ * Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_left hlogL (by positivity)
  have f4 : ε₁ * δ * X ^ 2 * (2 * A₂ * Real.log (1 / δ))
      = ε / 4 * (δ * X ^ 2 * Real.log (1 / δ)) := by
    calc ε₁ * δ * X ^ 2 * (2 * A₂ * Real.log (1 / δ))
        = ε₁ * (8 * A₂) / 4 * (δ * X ^ 2 * Real.log (1 / δ)) := by ring
      _ = ε / 4 * (δ * X ^ 2 * Real.log (1 / δ)) := by rw [hε₁A]
  have f7 : C * δ * (X ^ 2 * (1 / 4) ^ K) * Real.log X
      ≤ C * δ * (X ^ 2 * (1 / 4) ^ K) * (2 * A₂ * Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_left hlogL (by positivity)
  have f8 : (1 / 4 : ℝ) ^ K * (8 / 3 * A₂ * C + 1 / 2) * (δ * X ^ 2 * Real.log (1 / δ))
      ≤ ε / 3 * (δ * X ^ 2 * Real.log (1 / δ)) := mul_le_mul_of_nonneg_right hKD hP0
  have hqP : 0 ≤ (1 / 4 : ℝ) ^ K * (δ * X ^ 2 * Real.log (1 / δ)) := by positivity
  have hqACP : 0 ≤ (1 / 4 : ℝ) ^ K * A₂ * C * (δ * X ^ 2 * Real.log (1 / δ)) := by positivity
  have hεP : 0 ≤ ε * (δ * X ^ 2 * Real.log (1 / δ)) := by positivity
  rw [abs_le] at hblocks ⊢
  obtain ⟨hb1, hb2⟩ := hblocks
  rw [hmain, herr] at hb1 hb2
  rw [hdecomp]
  constructor <;> linarith

/-- **The backbone with two Saffari–Vaughan steps left**: under RH (inside `FNearOne`), the open
hypothesis `AvgPairHyp η`, `SVAvgStatement`, `SVUnsmoothStatement` and `GMConverseStatement` give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_sv_two (h1 : SVAvgStatement) (h2 : SVUnsmoothStatement)
    (h4 : GMConverseStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_sv_split h1 h2 svDyadic_holds h4 hη0 hη1 hP

end MPCClean

#print axioms MPCClean.relSq_nonneg
#print axioms MPCClean.svB_eq_relSq
#print axioms MPCClean.relVar_eq_relSq
#print axioms MPCClean.measurable_relSq
#print axioms MPCClean.relSq_le
#print axioms MPCClean.relSq_le_two
#print axioms MPCClean.relSq_integrableOn
#print axioms MPCClean.relSq_intervalIntegrable
#print axioms MPCClean.relSq_integral_nonneg
#print axioms MPCClean.relSq_integral_split
#print axioms MPCClean.relSq_integral_dyadic
#print axioms MPCClean.relSq_integral_le_const
#print axioms MPCClean.relSq_integral_le_of_blocks
#print axioms MPCClean.relSq_integral_le_blocks
#print axioms MPCClean.sq_div_two_pow
#print axioms MPCClean.sum_quarter_pow
#print axioms MPCClean.block_lower_cond
#print axioms MPCClean.upper_cond
#print axioms MPCClean.eventually_log_cube_le
#print axioms MPCClean.eventually_log_cube_le_mul
#print axioms MPCClean.svDyadic_holds
#print axioms MPCClean.fNearOne_of_avgPair_sv_two
