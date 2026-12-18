import Mathlib
import MPCClean.G2Plancherel
import MPCClean.FejerPlancherel

/-!
# Angle 13 step 26 (run 37): G2c, weight removal on each window

G2 (`PrimesToFejerStatement`, `GMConverseSplit.lean`) is the one named input left in the backbone
`fNearOne_of_avgPair_g2` (`ZetaGrowth.lean`) besides RH and the open hypothesis `AvgPairHyp η`.
Run 34 split G2 on paper into steps G2a–G2e. G2b is `g2b_holds` (`G2Plancherel.lean`, run 35) and
G2a is `g2a_window_of_explicitFormula` (`G2Explicit.lean`, run 36, conditional on RH and
`ExplicitFormulaLemmaStatement`). This file does the window-by-window part of G2c, weight removal:
it replaces the weight `a(v/X)` inside the window by its value at the left end.

Notation. `Y = e^u`, `Y' = e^{2κ} Y`, `a(v) = min(v^{1/2}, v^{-3/2})`, so `a(v/X) = contWeight X v`,
`A = a(Y/X)`, `ψ` is Mathlib's `Chebyshev.psi`, `E(v) = ψ(v) - v` (`psiErr`),
`W_X(u) = ∑_{Y < n ≤ Y'} Λ(n) a(n/X) - ∫_Y^{Y'} a(v/X) dv` (`windowMass`, run 35) and
`Δ_κ(Y) = ψ(Y') - ψ(Y) - (Y' - Y)` (`windowDelta`). For `w : ℝ → ℝ` and `0 ≤ a ≤ b`,
`Φ(w; a, b) = ∑_{a < k ≤ b} Λ(k) w(k) - ∫_a^b w` (`abelPhi`).

The argument (all unconditional except the last item):

1. Abel summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul`) plus integration by parts for
   `∫_a^b g`: for `0 ≤ a ≤ b` and `g` with a two-sided derivative `g'(t)` at every `t ∈ [a, b]`,
   `g'` continuous on `[a, b]`,
   `Φ(g; a, b) = g(b)E(b) - g(a)E(a) - ∫_{(a,b]} g'(t)E(t) dt` (`abelPhi_eq`). If `g'` has one sign
   on `[a, b]` and `|E| ≤ M` there, `|Φ(g; a, b)| ≤ (|g(a)| + |g(b)| + |g(b) - g(a)|) M`
   (`abelPhi_bound`).
2. `W_X(u) = Φ(a(·/X); Y, Y')` (`windowMass_eq_abelPhi`), `∑_{Y < k ≤ Y'} Λ(k) = ψ(Y') - ψ(Y)`
   (`sum_Ioc_vonMangoldt`), so `W_X(u) - A Δ_κ(Y) = Φ(a(·/X) - A; Y, Y')` (`windowMass_sub_eq`).
3. On the window, `e^{-3κ} A ≤ a(v/X) ≤ e^κ A` (`contWeight_window_bounds`), so
   `|a(v/X) - A| ≤ 3κA` for `0 ≤ κ ≤ 1` (`contWeight_window_close`, with `e^κ - 1 ≤ 3κ`).
4. The kink of `a` at `v = X`: split the window at `X` when `Y < X < Y'` (`abelPhi_split`); on each
   piece `a(v/X)` is `X^{-1/2} √v` or `X^{3/2} v^{-3/2}`, monotone with a continuous derivative, so each
   piece costs at most `12κAM` (`piece_bound`). Hence, unconditionally, for `X > 0`, `0 ≤ κ ≤ 1`
   and `M ≥ sup_{[Y, Y']} |E|`:
   `|W_X(u) - A Δ_κ(Y)| ≤ 24 κ A M` (`windowMass_sub_le`).
5. Under RH and the stated (unproved) classical input `VonKochStatement`,
   `|E(v)| ≤ C₀ √v log²(v + 2)` for all `v ≥ 0` (`psiErr_bound_of_vonKoch`; `ψ(v) = 0` for `v < 2`,
   `psi_eq_zero_of_lt_two`), so
   `|W_X(u) - A Δ_κ(Y)| ≤ 24 κ A C₀ √Y' log²(Y' + 2)` (`windowMass_sub_le_of_vonKoch`).

`WeightRemovalStatement` states G2c itself, the `u`-integral: under RH, `u ↦ (W_X(u) - AΔ_κ(Y))²`
is integrable and its integral is at most `C₂ κ² X log⁴ X` for `X ≥ 2`, `0 < κ ≤ 1`. It is not
proved in this file; `weightRemoval_of_vonKoch` (`G2WeightIntegral.lean`, run 38) proves
`VonKochStatement → WeightRemovalStatement`, so G2c is conditional on RH and the unproved
`VonKochStatement`. Everything here is classical (Goldston's notes,
arXiv math/0412313, §9, the step to eq. 9.9; Goldston–Montgomery 1987), only formalized. Nothing here bears on whether
`AvgPairHyp η` (the core barrier) holds.
-/

open MeasureTheory Set Filter Topology
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Small helpers -/

theorem wr_abs_add (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, le_abs_self y, neg_abs_le x, neg_abs_le y]

theorem wr_abs_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, le_abs_self y, neg_abs_le x, neg_abs_le y]

theorem wr_div_le_div {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)

/-- `ψ ≥ 0`. -/
theorem wr_psi_nonneg (x : ℝ) : 0 ≤ Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- `ψ` is monotone. -/
theorem wr_psi_mono : Monotone Chebyshev.psi := by
  intro x y hxy
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  exact Finset.Icc_subset_Icc le_rfl hfl

/-- `ψ(v) = 0` for `0 ≤ v < 2`: no prime power is below `2`. -/
theorem psi_eq_zero_of_lt_two {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v < 2) : Chebyshev.psi v = 0 := by
  rw [Chebyshev.psi_eq_sum_Icc]
  refine Finset.sum_eq_zero (fun n hn => ?_)
  have hfl : ⌊v⌋₊ < 2 := (Nat.floor_lt hv0).mpr (by exact_mod_cast hv2)
  rw [Finset.mem_Icc] at hn
  have hn1 : n ≤ 1 := by omega
  interval_cases n
  · simp
  · simp

/-- `exp(2κ) = exp(κ)²`. -/
theorem exp_two_mul_eq_sq (κ : ℝ) : Real.exp (2 * κ) = Real.exp κ ^ 2 := by
  rw [sq, ← Real.exp_add, two_mul]

/-- `e^κ - 1 ≤ 3κ` for `0 ≤ κ ≤ 1`. -/
theorem exp_sub_one_le_three_mul {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : Real.exp κ - 1 ≤ 3 * κ := by
  have h := Real.add_one_le_exp (-κ)
  have he : Real.exp κ * Real.exp (-κ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hle : Real.exp κ ≤ 3 :=
    (Real.exp_le_exp.mpr h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hpos := Real.exp_pos κ
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le, mul_le_mul_of_nonneg_left hle h0]

/-! ## Abel summation against `E(v) = ψ(v) - v` -/

/-- `E(v) = ψ(v) - v`. -/
noncomputable def psiErr (v : ℝ) : ℝ := Chebyshev.psi v - v

/-- `Φ(w; a, b) = ∑_{a < k ≤ b} Λ(k) w(k) - ∫_a^b w` (for `a ≥ 0` the index set `⌊a⌋₊ < k ≤ ⌊b⌋₊`
is `a < k ≤ b`). -/
noncomputable def abelPhi (w : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * w k) - ∫ v in a..b, w v

/-- Integration by parts: `∫_a^b g = g(b) b - g(a) a - ∫_a^b g'(t) t dt`. -/
theorem integral_eq_boundary_sub {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    ∫ v in a..b, g v = g b * b - g a * a - ∫ t in a..b, g' t * t := by
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable (fun t => g' t * t) volume a b :=
    (hg'.mul continuousOn_id).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable g volume a b := hgc.intervalIntegrable_of_Icc hab
  have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun y => g y * y) (g' t * t + g t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have h := (hg t ht).mul (hasDerivAt_id' t)
    first
    | exact h.congr_deriv (by ring)
    | (convert h using 1; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hFTC
  linarith

/-- **Abel summation for `Λ` with the continuous part**: for `0 ≤ a ≤ b` and `g` with a (two-sided)
derivative `g'(t)` at every `t ∈ [a, b]`, `g'` continuous on `[a, b]`,
`Φ(g; a, b) = g(b)E(b) - g(a)E(a) - ∫_{(a,b]} g'(t)E(t) dt`. -/
theorem abelPhi_eq {g g' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b)) :
    abelPhi g a b = g b * psiErr b - g a * psiErr a - ∫ t in Ioc a b, g' t * psiErr t := by
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t := fun t ht => (hg t ht).differentiableAt
  have hderiv : EqOn (deriv g) g' (Icc a b) := fun t ht => (hg t ht).deriv
  have hg'int : IntegrableOn g' (Icc a b) := hg'.integrableOn_compact isCompact_Icc
  have hdint : IntegrableOn (deriv g) (Icc a b) := hg'int.congr_fun hderiv.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (c := fun k : ℕ => (Λ k : ℝ)) ha hab hdiff hdint
  have hψ : ∀ x : ℝ, ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Λ k : ℝ) = Chebyshev.psi x :=
    fun x => (Chebyshev.psi_eq_sum_Icc x).symm
  simp only [hψ] at habel
  have hI : ∫ t in Ioc a b, deriv g t * Chebyshev.psi t
      = ∫ t in Ioc a b, g' t * Chebyshev.psi t := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hderiv (Ioc_subset_Icc_self ht)]
  have hψint : IntegrableOn (fun t => g' t * Chebyshev.psi t) (Ioc a b) := by
    refine Integrable.mono'
      (IntegrableOn.mono_set ((Integrable.norm hg'int).mul_const (Chebyshev.psi b))
        Ioc_subset_Icc_self) ?_ ?_
    · exact ((hg'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        wr_psi_mono.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Real.norm_eq_abs (Chebyshev.psi t), abs_of_nonneg (wr_psi_nonneg t)]
      exact mul_le_mul_of_nonneg_left (wr_psi_mono ht.2) (norm_nonneg _)
  have hidint : IntegrableOn (fun t => g' t * t) (Ioc a b) :=
    IntegrableOn.mono_set ((hg'.mul continuousOn_id).integrableOn_compact isCompact_Icc)
      Ioc_subset_Icc_self
  have hsplit : ∫ t in Ioc a b, g' t * psiErr t
      = (∫ t in Ioc a b, g' t * Chebyshev.psi t) - ∫ t in Ioc a b, g' t * t := by
    rw [← integral_sub hψint hidint]
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    simp only [psiErr]
    ring
  have hcont := integral_eq_boundary_sub hab hg hg'
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * g k
      = ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g k * (Λ k : ℝ) :=
    Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  unfold abelPhi
  rw [hsplit, hsum, habel, hI, hcont, intervalIntegral.integral_of_le hab]
  simp only [psiErr]
  ring

/-- **The Abel bound**: if moreover `g'` has one sign on `[a, b]` and `|E| ≤ M` there, then
`|Φ(g; a, b)| ≤ (|g(a)| + |g(b)| + |g(b) - g(a)|) M`. -/
theorem abelPhi_bound {g g' : ℝ → ℝ} {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc a b))
    (hsign : (∀ t ∈ Icc a b, 0 ≤ g' t) ∨ (∀ t ∈ Icc a b, g' t ≤ 0))
    (hM : ∀ t ∈ Icc a b, |psiErr t| ≤ M) :
    |abelPhi g a b| ≤ (|g a| + |g b| + |g b - g a|) * M := by
  rw [abelPhi_eq ha hab hg hg']
  have hg'int : IntegrableOn g' (Icc a b) := hg'.integrableOn_compact isCompact_Icc
  have hFTC : ∫ t in a..b, g' t = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg t (by rwa [uIcc_of_le hab] at ht)) (hg'.intervalIntegrable_of_Icc hab)
  have habs : ∫ t in Ioc a b, |g' t| = |g b - g a| := by
    rcases hsign with h | h
    · have e : ∫ t in Ioc a b, |g' t| = ∫ t in Ioc a b, g' t := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact abs_of_nonneg (h t (Ioc_subset_Icc_self ht))
      have hpos : 0 ≤ ∫ t in a..b, g' t := intervalIntegral.integral_nonneg hab h
      rw [hFTC] at hpos
      rw [e, ← intervalIntegral.integral_of_le hab, hFTC, abs_of_nonneg hpos]
    · have e : ∫ t in Ioc a b, |g' t| = ∫ t in Ioc a b, -g' t := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact abs_of_nonpos (h t (Ioc_subset_Icc_self ht))
      have hneg : 0 ≤ ∫ t in a..b, -g' t :=
        intervalIntegral.integral_nonneg hab (fun t ht => neg_nonneg.mpr (h t ht))
      rw [intervalIntegral.integral_neg, hFTC] at hneg
      rw [e, integral_neg, ← intervalIntegral.integral_of_le hab, hFTC,
        abs_of_nonpos (show g b - g a ≤ 0 by linarith)]
  have hI : |∫ t in Ioc a b, g' t * psiErr t| ≤ |g b - g a| * M := by
    have hint : Integrable (fun t => |g' t| * M) (volume.restrict (Ioc a b)) :=
      (Integrable.abs (IntegrableOn.mono_set hg'int Ioc_subset_Icc_self)).mul_const M
    have h : ‖∫ t in Ioc a b, g' t * psiErr t‖ ≤ ∫ t in Ioc a b, |g' t| * M := by
      refine norm_integral_le_of_norm_le hint ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
    rw [Real.norm_eq_abs, integral_mul_const, habs] at h
    exact h
  have h1 : |g b * psiErr b| ≤ |g b| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM b ⟨hab, le_rfl⟩) (abs_nonneg _)
  have h2 : |g a * psiErr a| ≤ |g a| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM a ⟨le_rfl, hab⟩) (abs_nonneg _)
  have k1 := abs_le.mp h1
  have k2 := abs_le.mp h2
  have k3 := abs_le.mp hI
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

/-- `Φ` only sees `w` on `[a, b]`. -/
theorem abelPhi_congr {w₁ w₂ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : EqOn w₁ w₂ (Icc a b)) : abelPhi w₁ a b = abelPhi w₂ a b := by
  unfold abelPhi
  have hs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * w₁ k
      = ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * w₂ k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff (ha.trans hab)] at hk
    rw [h ⟨hk.1.le, hk.2⟩]
  have hi : ∫ v in a..b, w₁ v = ∫ v in a..b, w₂ v :=
    intervalIntegral.integral_congr (fun v hv => h (by rwa [uIcc_of_le hab] at hv))
  rw [hs, hi]

/-- `Φ` is additive over adjacent intervals. -/
theorem abelPhi_split {w : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : IntervalIntegrable w volume a c) (h2 : IntervalIntegrable w volume c b) :
    abelPhi w a b = abelPhi w a c + abelPhi w c b := by
  have hf1 : ⌊a⌋₊ ≤ ⌊c⌋₊ := Nat.floor_le_floor hac
  have hf2 : ⌊c⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hcb
  unfold abelPhi
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← Finset.sum_Ioc_consecutive _ hf1 hf2]
  ring

/-- Subtracting a constant from the weight. -/
theorem abelPhi_sub_const {w : ℝ → ℝ} {a b : ℝ} (hw : IntervalIntegrable w volume a b) (A : ℝ) :
    abelPhi (fun v => w v - A) a b
      = abelPhi w a b - A * ((∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ)) - (b - a)) := by
  have hc : IntervalIntegrable (fun _ : ℝ => A) volume a b := continuous_const.intervalIntegrable a b
  have h1 : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * (w k - A)
      = (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) * w k)
        - A * ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have h2 : ∫ v in a..b, (w v - A) = (∫ v in a..b, w v) - A * (b - a) := by
    rw [intervalIntegral.integral_sub hw hc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [abelPhi]
  rw [h1, h2]
  ring

/-- `∑_{a < k ≤ b} Λ(k) = ψ(b) - ψ(a)` for `0 ≤ a ≤ b` (Abel summation with `g = 1`). -/
theorem sum_Ioc_vonMangoldt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (Λ k : ℝ) = Chebyshev.psi b - Chebyshev.psi a := by
  have h := abelPhi_eq (g := fun _ => (1 : ℝ)) (g' := fun _ => (0 : ℝ)) ha hab
    (fun t _ => hasDerivAt_const t (1 : ℝ)) continuousOn_const
  simp only [abelPhi, mul_one, zero_mul, integral_zero, intervalIntegral.integral_const,
    smul_eq_mul, one_mul, sub_zero, psiErr] at h
  linarith

/-! ## The weight on a window -/

/-- On the window `Y ≤ v ≤ e^{2κ} Y`: `e^{-3κ} a(Y/X) ≤ a(v/X) ≤ e^κ a(Y/X)`. -/
theorem contWeight_window_bounds {X Y v κ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hκ : 0 ≤ κ)
    (hYv : Y ≤ v) (hvY : v ≤ Real.exp (2 * κ) * Y) :
    Real.exp (-(3 * κ)) * contWeight X Y ≤ contWeight X v ∧
      contWeight X v ≤ Real.exp κ * contWeight X Y := by
  have hv : 0 < v := hY.trans_le hYv
  have he1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ
  have he3 : Real.exp (-(3 * κ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have he3' : 0 ≤ Real.exp (-(3 * κ)) := (Real.exp_pos _).le
  have hs0 : 0 ≤ Real.sqrt (Y / X) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ (X / Y) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (div_nonneg hX.le hY.le) _
  have hs_up : Real.sqrt (v / X) ≤ Real.exp κ * Real.sqrt (Y / X) := by
    have e : Real.exp (2 * κ) * Y / X = Real.exp κ ^ 2 * (Y / X) := by
      rw [exp_two_mul_eq_sq, mul_div_assoc]
    calc Real.sqrt (v / X) ≤ Real.sqrt (Real.exp (2 * κ) * Y / X) :=
          Real.sqrt_le_sqrt (wr_div_le_div hvY hX.le)
      _ = Real.exp κ * Real.sqrt (Y / X) := by
          rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos κ).le]
  have hs_lo : Real.sqrt (Y / X) ≤ Real.sqrt (v / X) :=
    Real.sqrt_le_sqrt (wr_div_le_div hYv hX.le)
  have hq_up : (X / v) ^ ((3 : ℝ) / 2) ≤ (X / Y) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (div_nonneg hX.le hv.le) (div_le_div_of_nonneg_left hX.le hY hYv)
      (by norm_num)
  have hq_lo : Real.exp (-(3 * κ)) * (X / Y) ^ ((3 : ℝ) / 2) ≤ (X / v) ^ ((3 : ℝ) / 2) := by
    have h1 : Real.exp (-(2 * κ)) * (X / Y) ≤ X / v := by
      have e : Real.exp (-(2 * κ)) * (X / Y) = X / (Real.exp (2 * κ) * Y) := by
        rw [Real.exp_neg, inv_mul_eq_div, div_div, mul_comm Y]
      rw [e]
      exact div_le_div_of_nonneg_left hX.le hv hvY
    have h2 : Real.exp (-(3 * κ)) = Real.exp (-(2 * κ)) ^ ((3 : ℝ) / 2) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [h2, ← Real.mul_rpow (Real.exp_pos _).le (div_nonneg hX.le hY.le)]
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (div_nonneg hX.le hY.le)) h1
      (by norm_num)
  unfold contWeight
  constructor
  · rcases le_total (Real.sqrt (Y / X)) ((X / Y) ^ ((3 : ℝ) / 2)) with h | h
    · rw [min_eq_left h]
      refine le_min ?_ ?_
      · exact (mul_le_of_le_one_left hs0 he3).trans hs_lo
      · exact (mul_le_mul_of_nonneg_left h he3').trans hq_lo
    · rw [min_eq_right h]
      refine le_min ?_ hq_lo
      exact (mul_le_mul_of_nonneg_left h he3').trans ((mul_le_of_le_one_left hs0 he3).trans hs_lo)
  · rcases le_total (Real.sqrt (Y / X)) ((X / Y) ^ ((3 : ℝ) / 2)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hs_up
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (hq_up.trans (le_mul_of_one_le_left hq0 he1))

/-- `|a(v/X) - a(Y/X)| ≤ 3κ a(Y/X)` on the window, for `0 ≤ κ ≤ 1`. -/
theorem contWeight_window_close {X Y v κ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hYv : Y ≤ v) (hvY : v ≤ Real.exp (2 * κ) * Y) :
    |contWeight X v - contWeight X Y| ≤ 3 * κ * contWeight X Y := by
  obtain ⟨hlo, hhi⟩ := contWeight_window_bounds hX hY hκ0 hYv hvY
  have hA : 0 ≤ contWeight X Y := contWeight_nonneg hX.le hY.le
  have e1 := mul_le_mul_of_nonneg_right (exp_sub_one_le_three_mul hκ0 hκ1) hA
  have e2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(3 * κ))) hA
  rw [abs_le]
  constructor <;> nlinarith [e1, e2, hlo, hhi]

/-! ## The window in Abel form -/

/-- `Δ_κ(Y) = ψ(Y') - ψ(Y) - (Y' - Y)` with `Y = e^u`, `Y' = e^{2κ} Y`. -/
noncomputable def windowDelta (κ u : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp (2 * κ) * Real.exp u) - Chebyshev.psi (Real.exp u)
    - (Real.exp (2 * κ) * Real.exp u - Real.exp u)

theorem measurable_windowDelta (κ : ℝ) : Measurable (windowDelta κ) := by
  have hψ : Measurable Chebyshev.psi := wr_psi_mono.measurable
  have h1 : Measurable (fun u : ℝ => Real.exp (2 * κ) * Real.exp u) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (2 * κ) * Real.exp u)).measurable
  have h2 : Measurable (fun u : ℝ => Real.exp u) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp u)).measurable
  exact ((hψ.comp h1).sub (hψ.comp h2)).sub (h1.sub h2)

/-- The prime window sum as a finite sum over `⌊Y⌋₊ < k ≤ ⌊Y'⌋₊`. -/
theorem primeWindow_eq_sum (X κ u : ℝ) :
    primeWindow X κ u = ∑ k ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (2 * κ) * Real.exp u⌋₊,
      (Λ k : ℝ) * contWeight X k := by
  have hY : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have hY' : 0 ≤ Real.exp (2 * κ) * Real.exp u :=
    (mul_pos (Real.exp_pos _) (Real.exp_pos u)).le
  have hmem : ∀ n : ℕ, n ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (2 * κ) * Real.exp u⌋₊ ↔
      (Real.exp u < n ∧ (n : ℝ) ≤ Real.exp (2 * κ) * Real.exp u) := by
    intro n
    rw [Finset.mem_Ioc, Nat.floor_lt hY, Nat.le_floor_iff hY']
  have hzero : ∀ n ∉ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (2 * κ) * Real.exp u⌋₊,
      (Λ n : ℝ) * montWeight X n *
        (if Real.exp u < n ∧ (n : ℝ) ≤ Real.exp (2 * κ) * Real.exp u then 1 else 0) = 0 := by
    intro n hn
    rw [if_neg (fun h => hn ((hmem n).mpr h)), mul_zero]
  unfold primeWindow
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [if_pos ((hmem n).mp hn), mul_one, montWeight_eq_contWeight]

theorem intervalIntegrable_contWeight {X : ℝ} (hX : 0 < X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (contWeight X) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_contWeight hX).mono_set (fun _ hv => ha.trans hv.1))

/-- `W_X(u) = Φ(a(·/X); Y, Y')`. -/
theorem windowMass_eq_abelPhi {X : ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    windowMass X κ u = abelPhi (contWeight X) (Real.exp u) (Real.exp (2 * κ) * Real.exp u) := by
  have hYY' : Real.exp u ≤ Real.exp (2 * κ) * Real.exp u :=
    le_mul_of_one_le_left (Real.exp_pos u).le (Real.one_le_exp (by linarith))
  unfold windowMass abelPhi
  rw [primeWindow_eq_sum, intervalIntegral.integral_of_le hYY']

/-- **The window identity**: `W_X(u) - a(Y/X) Δ_κ(Y) = Φ(a(·/X) - a(Y/X); Y, Y')`. -/
theorem windowMass_sub_eq {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) :
    windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u
      = abelPhi (fun v => contWeight X v - contWeight X (Real.exp u))
          (Real.exp u) (Real.exp (2 * κ) * Real.exp u) := by
  have hY := Real.exp_pos u
  have hYY' : Real.exp u ≤ Real.exp (2 * κ) * Real.exp u :=
    le_mul_of_one_le_left hY.le (Real.one_le_exp (by linarith))
  rw [abelPhi_sub_const (intervalIntegrable_contWeight hX hY hYY'), windowMass_eq_abelPhi hκ u,
    sum_Ioc_vonMangoldt hY.le hYY']
  unfold windowDelta
  ring

/-! ## One piece of the window, on one side of the kink -/

/-- On a piece `[a, b]` of the window lying on one side of `X`, the weight is monotone with a
continuous derivative, so `|Φ(a(·/X) - A; a, b)| ≤ 12 κ A M`. -/
theorem piece_bound {X Y κ M a b : ℝ} (hX : 0 < X) (hY : 0 < Y) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hYa : Y ≤ a) (hab : a ≤ b) (hbY : b ≤ Real.exp (2 * κ) * Y) (hside : b ≤ X ∨ X ≤ a)
    (hM : ∀ t ∈ Icc a b, |psiErr t| ≤ M) :
    |abelPhi (fun v => contWeight X v - contWeight X Y) a b| ≤ 12 * κ * contWeight X Y * M := by
  have ha : 0 < a := hY.trans_le hYa
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hca := contWeight_window_close hX hY hκ0 hκ1 hYa (hab.trans hbY)
  have hcb := contWeight_window_close hX hY hκ0 hκ1 (hYa.trans hab) hbY
  have key : ∀ g : ℝ → ℝ, g a = contWeight X a - contWeight X Y →
      g b = contWeight X b - contWeight X Y →
      |abelPhi (fun v => contWeight X v - contWeight X Y) a b| ≤ (|g a| + |g b| + |g b - g a|) * M →
      |abelPhi (fun v => contWeight X v - contWeight X Y) a b| ≤ 12 * κ * contWeight X Y * M := by
    intro g hga hgb h
    refine h.trans ?_
    rw [hga, hgb]
    have hs := wr_abs_sub (contWeight X b - contWeight X Y) (contWeight X a - contWeight X Y)
    have hsum : |contWeight X a - contWeight X Y| + |contWeight X b - contWeight X Y|
        + |contWeight X b - contWeight X Y - (contWeight X a - contWeight X Y)|
        ≤ 12 * κ * contWeight X Y := by
      linarith
    calc (|contWeight X a - contWeight X Y| + |contWeight X b - contWeight X Y|
          + |contWeight X b - contWeight X Y - (contWeight X a - contWeight X Y)|) * M
        ≤ (12 * κ * contWeight X Y) * M := mul_le_mul_of_nonneg_right hsum hM0
      _ = 12 * κ * contWeight X Y * M := by ring
  rcases hside with hbX | hXa
  · -- `a(v/X) = X^{-1/2} √v` on `[a, b] ⊆ (0, X]`
    have heq : EqOn (fun v => contWeight X v - contWeight X Y)
        (fun v => 1 / Real.sqrt X * Real.sqrt v - contWeight X Y) (Icc a b) := by
      intro v hv
      have hv0 : 0 < v := ha.trans_le hv.1
      show contWeight X v - contWeight X Y = 1 / Real.sqrt X * Real.sqrt v - contWeight X Y
      rw [contWeight_of_le hX hv0 (hv.2.trans hbX), Real.sqrt_div hv0.le X]
      ring
    have hderiv : ∀ t ∈ Icc a b,
        HasDerivAt (fun v => 1 / Real.sqrt X * Real.sqrt v - contWeight X Y)
          (1 / Real.sqrt X * (1 / (2 * Real.sqrt t))) t := by
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      exact ((Real.hasDerivAt_sqrt ht0.ne').const_mul (1 / Real.sqrt X)).sub_const _
    have hcont : ContinuousOn (fun t => 1 / Real.sqrt X * (1 / (2 * Real.sqrt t))) (Icc a b) := by
      refine continuousOn_const.mul (continuousOn_const.div
        (continuousOn_const.mul Real.continuous_sqrt.continuousOn) (fun t ht => ?_))
      exact (mul_pos two_pos (Real.sqrt_pos.mpr (ha.trans_le ht.1))).ne'
    have hsign : (∀ t ∈ Icc a b, 0 ≤ 1 / Real.sqrt X * (1 / (2 * Real.sqrt t))) ∨
        (∀ t ∈ Icc a b, 1 / Real.sqrt X * (1 / (2 * Real.sqrt t)) ≤ 0) :=
      Or.inl (fun t _ => by positivity)
    have hb := abelPhi_bound ha.le hab hderiv hcont hsign hM
    have hΦ := abelPhi_congr ha.le hab heq
    refine key (fun v => 1 / Real.sqrt X * Real.sqrt v - contWeight X Y)
      (heq ⟨le_rfl, hab⟩).symm (heq ⟨hab, le_rfl⟩).symm ?_
    rw [hΦ]
    exact hb
  · -- `a(v/X) = X^{3/2} v^{-3/2}` on `[a, b] ⊆ [X, ∞)`
    have heq : EqOn (fun v => contWeight X v - contWeight X Y)
        (fun v => X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2)) - contWeight X Y) (Icc a b) := by
      intro v hv
      have hv0 : 0 < v := ha.trans_le hv.1
      show contWeight X v - contWeight X Y
        = X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2)) - contWeight X Y
      rw [contWeight_of_ge hX (hXa.trans hv.1), Real.div_rpow hX.le hv0.le,
        Real.rpow_neg hv0.le]
      ring
    have hderiv : ∀ t ∈ Icc a b,
        HasDerivAt (fun v => X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2)) - contWeight X Y)
          (X ^ ((3 : ℝ) / 2) * (-((3 : ℝ) / 2) * t ^ (-((3 : ℝ) / 2) - 1))) t := by
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      exact ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul (X ^ ((3 : ℝ) / 2))).sub_const _
    have hcont : ContinuousOn
        (fun t => X ^ ((3 : ℝ) / 2) * (-((3 : ℝ) / 2) * t ^ (-((3 : ℝ) / 2) - 1))) (Icc a b) :=
      continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ha.trans_le ht.1).ne')))
    have hsign : (∀ t ∈ Icc a b,
          0 ≤ X ^ ((3 : ℝ) / 2) * (-((3 : ℝ) / 2) * t ^ (-((3 : ℝ) / 2) - 1))) ∨
        (∀ t ∈ Icc a b, X ^ ((3 : ℝ) / 2) * (-((3 : ℝ) / 2) * t ^ (-((3 : ℝ) / 2) - 1)) ≤ 0) := by
      refine Or.inr (fun t ht => ?_)
      have h1 : 0 ≤ X ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hX.le _
      have h2 : 0 ≤ t ^ (-((3 : ℝ) / 2) - 1) := Real.rpow_nonneg (ha.trans_le ht.1).le _
      nlinarith [mul_nonneg h1 h2]
    have hb := abelPhi_bound ha.le hab hderiv hcont hsign hM
    have hΦ := abelPhi_congr ha.le hab heq
    refine key (fun v => X ^ ((3 : ℝ) / 2) * v ^ (-((3 : ℝ) / 2)) - contWeight X Y)
      (heq ⟨le_rfl, hab⟩).symm (heq ⟨hab, le_rfl⟩).symm ?_
    rw [hΦ]
    exact hb

/-! ## The window bound -/

/-- **Weight removal on one window (unconditional)**: for `X > 0`, `0 ≤ κ ≤ 1` and any `M` with
`|ψ(v) - v| ≤ M` on `[Y, Y']`, `|W_X(u) - a(Y/X) Δ_κ(Y)| ≤ 24 κ a(Y/X) M`. -/
theorem windowMass_sub_le {X : ℝ} (hX : 0 < X) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (u : ℝ)
    {M : ℝ} (hM : ∀ v ∈ Icc (Real.exp u) (Real.exp (2 * κ) * Real.exp u), |psiErr v| ≤ M) :
    |windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u|
      ≤ 24 * κ * contWeight X (Real.exp u) * M := by
  have hY := Real.exp_pos u
  have hYY' : Real.exp u ≤ Real.exp (2 * κ) * Real.exp u :=
    le_mul_of_one_le_left hY.le (Real.one_le_exp (by linarith))
  have hA : 0 ≤ contWeight X (Real.exp u) := contWeight_nonneg hX.le hY.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ ⟨le_rfl, hYY'⟩)
  have h12 : 12 * κ * contWeight X (Real.exp u) * M ≤ 24 * κ * contWeight X (Real.exp u) * M := by
    have : 0 ≤ κ * contWeight X (Real.exp u) * M := mul_nonneg (mul_nonneg hκ0 hA) hM0
    nlinarith
  rw [windowMass_sub_eq hX hκ0 u]
  rcases le_total (Real.exp (2 * κ) * Real.exp u) X with h1 | h1
  · exact (piece_bound hX hY hκ0 hκ1 le_rfl hYY' le_rfl (Or.inl h1) hM).trans h12
  rcases le_total X (Real.exp u) with h2 | h2
  · exact (piece_bound hX hY hκ0 hκ1 le_rfl hYY' le_rfl (Or.inr h2) hM).trans h12
  have hint : ∀ c d : ℝ, Real.exp u ≤ c → c ≤ d →
      IntervalIntegrable (fun v => contWeight X v - contWeight X (Real.exp u)) volume c d :=
    fun c d hc hcd => (intervalIntegrable_contWeight hX (hY.trans_le hc) hcd).sub
      (continuous_const.intervalIntegrable c d)
  rw [abelPhi_split h2 h1 (hint _ _ le_rfl h2) (hint _ _ h2 h1)]
  have p1 := piece_bound hX hY hκ0 hκ1 le_rfl h2 h1 (Or.inl le_rfl)
    (fun t ht => hM t ⟨ht.1, ht.2.trans h1⟩)
  have p2 := piece_bound hX hY hκ0 hκ1 h2 h1 le_rfl (Or.inr le_rfl)
    (fun t ht => hM t ⟨h2.trans ht.1, ht.2⟩)
  calc _ ≤ _ := wr_abs_add _ _
    _ ≤ 12 * κ * contWeight X (Real.exp u) * M + 12 * κ * contWeight X (Real.exp u) * M :=
        add_le_add p1 p2
    _ = 24 * κ * contWeight X (Real.exp u) * M := by ring

/-! ## Under RH and von Koch's bound -/

/-- From `VonKochStatement` (stated in `FejerPlancherel.lean`, not proved): under RH there is
`C₀ ≥ 0` with `|ψ(v) - v| ≤ C₀ √v log²(v + 2)` for all `v ≥ 0` (for `v < 2`, `ψ(v) = 0`). -/
theorem psiErr_bound_of_vonKoch (hVK : VonKochStatement) (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v : ℝ, 0 ≤ v →
      |psiErr v| ≤ C₀ * Real.sqrt v * Real.log (v + 2) ^ 2 := by
  obtain ⟨C, hC⟩ := hVK hRH
  refine ⟨max C 5, le_trans (by norm_num) (le_max_right _ _), fun v hv => ?_⟩
  have hC5 : (5 : ℝ) ≤ max C 5 := le_max_right _ _
  have hCC : C ≤ max C 5 := le_max_left _ _
  have hsq0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  rcases lt_or_ge v 2 with hv2 | hv2
  · have hE : |psiErr v| = v := by
      rw [psiErr, psi_eq_zero_of_lt_two hv hv2, zero_sub, abs_neg, abs_of_nonneg hv]
    rw [hE]
    have hlog2 := Real.log_two_gt_d9
    have hlv : Real.log 2 ≤ Real.log (v + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hL1 : (0.6931471803 : ℝ) < Real.log (v + 2) := by linarith
    have hL : (0.48 : ℝ) ≤ Real.log (v + 2) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hL1) (sub_pos.mpr hL1)]
    have hsq2 : Real.sqrt v ≤ 2 := by nlinarith [Real.sq_sqrt hv, hsq0]
    have hP : 0 ≤ Real.sqrt v * Real.log (v + 2) ^ 2 := mul_nonneg hsq0 (sq_nonneg _)
    calc v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv).symm
      _ ≤ Real.sqrt v * 2 := mul_le_mul_of_nonneg_left hsq2 hsq0
      _ ≤ 5 * Real.sqrt v * Real.log (v + 2) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hL hsq0]
      _ ≤ max C 5 * Real.sqrt v * Real.log (v + 2) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hC5) hP]
  · have h1 := hC v hv2
    have hlog : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
    have hlvv : Real.log v ≤ Real.log (v + 2) := Real.log_le_log (by linarith) (by linarith)
    have hsqlog : Real.log v ^ 2 ≤ Real.log (v + 2) ^ 2 := by
      nlinarith [mul_le_mul hlvv hlvv hlog (hlog.trans hlvv)]
    have hP : 0 ≤ Real.sqrt v * Real.log v ^ 2 := mul_nonneg hsq0 (sq_nonneg _)
    have hmax0 : 0 ≤ max C 5 * Real.sqrt v := mul_nonneg (by linarith) hsq0
    calc |psiErr v| = |Chebyshev.psi v - v| := rfl
      _ ≤ C * Real.sqrt v * Real.log v ^ 2 := h1
      _ ≤ max C 5 * Real.sqrt v * Real.log v ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hCC) hP]
      _ ≤ max C 5 * Real.sqrt v * Real.log (v + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqlog hmax0

/-- **Weight removal on one window, under RH and `VonKochStatement`**: there is `C₀ ≥ 0` with
`|W_X(u) - a(Y/X) Δ_κ(Y)| ≤ 24 κ a(Y/X) C₀ √Y' log²(Y' + 2)` for all `X > 0`, `0 ≤ κ ≤ 1` and `u`. -/
theorem windowMass_sub_le_of_vonKoch (hVK : VonKochStatement) (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℝ, 0 < X → ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ∀ u : ℝ,
      |windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u|
        ≤ 24 * κ * contWeight X (Real.exp u) * (C₀ * Real.sqrt (Real.exp (2 * κ) * Real.exp u)
            * Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 2) := by
  obtain ⟨C₀, hC₀, hE⟩ := psiErr_bound_of_vonKoch hVK hRH
  refine ⟨C₀, hC₀, fun X hX κ hκ0 hκ1 u => windowMass_sub_le hX hκ0 hκ1 u (fun v hv => ?_)⟩
  have hv0 : 0 ≤ v := (Real.exp_pos u).le.trans hv.1
  refine (hE v hv0).trans ?_
  have hs : Real.sqrt v ≤ Real.sqrt (Real.exp (2 * κ) * Real.exp u) := Real.sqrt_le_sqrt hv.2
  have hl0 : 0 ≤ Real.log (v + 2) := Real.log_nonneg (by linarith)
  have hl : Real.log (v + 2) ≤ Real.log (Real.exp (2 * κ) * Real.exp u + 2) :=
    Real.log_le_log (by linarith) (by linarith [hv.2])
  have hl2 : Real.log (v + 2) ^ 2 ≤ Real.log (Real.exp (2 * κ) * Real.exp u + 2) ^ 2 := by
    nlinarith [mul_le_mul hl hl hl0 (hl0.trans hl)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hC₀) hl2 (sq_nonneg _)
    (mul_nonneg hC₀ (Real.sqrt_nonneg _))

/-! ## G2c itself (statement only) -/

/-- STATEMENT of G2c, weight removal (run 34's chain for G2; Goldston's notes, arXiv math/0412313,
§9; Goldston–Montgomery 1987): under RH, with `Y = e^u`, the function
`u ↦ (W_X(u) - a(Y/X) Δ_κ(Y))²` is integrable on `ℝ` and its integral is at most
`C₂ κ² X log⁴ X` for `X ≥ 2` and `0 < κ ≤ 1` (at `X = 1` the right side is `0`, so `X ≥ 2` is
needed). The integrability clause keeps the bound from holding only because Lean's integral of a
non-integrable function is `0`. Not proved here: `weightRemoval_of_vonKoch` (`G2WeightIntegral.lean`,
run 38) proves `VonKochStatement → WeightRemovalStatement`. Goldston's notes (§9, after eq. 9.9)
quote an error `O(x log⁴ x / T^{3/2})` for this step, by Stieltjes integration and the RH form of the
prime number theorem; read as the error in the weighted variance of eq. 9.9 (the cross term, by
Cauchy–Schwarz), not in `∫ (W_X - AΔ_κ)²` itself, which this statement bounds by `κ² X log⁴ X`
(about `X log⁴ X / T²` for `κ ≍ 1/T`). -/
def WeightRemovalStatement : Prop :=
  RiemannHypothesis → ∃ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    Integrable (fun u => (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2) ∧
    ∫ u, (windowMass X κ u - contWeight X (Real.exp u) * windowDelta κ u) ^ 2
      ≤ C₂ * κ ^ 2 * X * Real.log X ^ 4

end MPCClean

#print axioms MPCClean.wr_abs_add
#print axioms MPCClean.wr_abs_sub
#print axioms MPCClean.wr_div_le_div
#print axioms MPCClean.wr_psi_nonneg
#print axioms MPCClean.wr_psi_mono
#print axioms MPCClean.psi_eq_zero_of_lt_two
#print axioms MPCClean.exp_two_mul_eq_sq
#print axioms MPCClean.exp_sub_one_le_three_mul
#print axioms MPCClean.integral_eq_boundary_sub
#print axioms MPCClean.abelPhi_eq
#print axioms MPCClean.abelPhi_bound
#print axioms MPCClean.abelPhi_congr
#print axioms MPCClean.abelPhi_split
#print axioms MPCClean.abelPhi_sub_const
#print axioms MPCClean.sum_Ioc_vonMangoldt
#print axioms MPCClean.contWeight_window_bounds
#print axioms MPCClean.contWeight_window_close
#print axioms MPCClean.measurable_windowDelta
#print axioms MPCClean.primeWindow_eq_sum
#print axioms MPCClean.intervalIntegrable_contWeight
#print axioms MPCClean.windowMass_eq_abelPhi
#print axioms MPCClean.windowMass_sub_eq
#print axioms MPCClean.piece_bound
#print axioms MPCClean.windowMass_sub_le
#print axioms MPCClean.psiErr_bound_of_vonKoch
#print axioms MPCClean.windowMass_sub_le_of_vonKoch
