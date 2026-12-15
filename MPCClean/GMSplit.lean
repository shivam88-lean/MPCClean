import MPCClean.SingSeriesAvgWeak

/-!
# Angle 13 step 7 (run 17): splitting the Goldston–Montgomery input

`GoldstonMontgomeryStatement` (`Backbone.lean`) is the one unproved named input left in the
backbone `fNearOne_of_avgPair_one` (`SingSeriesAvgWeak.lean`). This file splits it into three
named statements along Goldston's notes (arXiv math/0412313, §9, Theorem 7) and Lean-checks that
they compose to it.

The chain, for `0 < η' < η < 1`:

1. `DiscreteToContStatement` (elementary given the prime number theorem, which Mathlib has;
   proved in run 18, `discreteToCont_holds` in `DiscreteToCont.lean`): the discrete, integer-`H`,
   truncated variance asymptotic `VarianceAsymp η` gives the continuous fixed-`h` asymptotic
   `ContVarAsymp θ` for every `θ < η/(1+η)`:
   `J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy = hX log(X/h) + o(hX log X)`,
   uniformly for real `h` with `(log X)⁻⁴ ≤ h ≤ X^θ`.
2. `SaffariVaughanStatement` (a standard method; proved in run 23, `saffariVaughan_holds` in
   `SVAvgMain.lean`): the
   fixed-`h` to `δx` direction is Chan's Theorem 2.1 (arXiv math/0206292), under RH and with
   secondary terms for `X^ε ≤ h ≤ X^{1-ε}`, by "the method of Saffari and Vaughan employed in
   Goldston and Montgomery"; run 18 derived the leading-order form used here without RH, on paper:
   `ContVarAsymp θ`
   with `1 - 1/A₂ < θ < 1/2` gives `RelVarAsymp A₂`, Goldston's eq. (9.1)
   `I(X, δ) = ∫₁^X (ψ((1 + δ)y) - ψ(y) - δy)² dy ~ ½ δ X² log(1/δ)`, uniformly for
   `X⁻¹ (log X)⁻³ ≤ δ ≤ X^{-1/A₂} (log X)³`.
3. `GMConverseStatement` (known: Goldston–Montgomery 1987; Goldston's notes, Theorem 7, the
   converse direction with `A₁ = 1`; the notes give only a sketch): under RH, `RelVarAsymp A₂`
   gives `F(X, T) ~ (T/2π) log T` uniformly for `T ≤ X ≤ T^{A₂}`, i.e. `FNearOne 1 A₂`.

`goldstonMontgomery_of_split` proves `1 ∧ 2 ∧ 3 → GoldstonMontgomeryStatement` (taking
`A₂ = 1 + η'` and `θ` strictly between `η'/(1+η')` and `η/(1+η)`), and
`fNearOne_of_avgPair_split` gives the backbone with the three inputs in place of the one.

Proved here toward step 1 (exact identities, no hypotheses beyond those displayed):

* `contVar_natCast_eq`: for real `h ≥ 0` and natural `X`, with `H = ⌊h⌋` and `f = h - H`,
  `J(X, h) = ∑_{n<X} ((1 - f)(ψ(n + H) - ψ(n) - h)² + f(ψ(n + H + 1) - ψ(n) - h)²)`.
  `ψ` is a step function: on `(n, n + 1 - f)` the window `(y, y + h]` holds the integers
  `n+1, …, n+H`, and on `(n + 1 - f, n + 1)` also `n + H + 1`.
* `contVar_natCast_natCast`: for integer `H`, `J(X, H) = ∑_{n<X} (ψ(n + H) - ψ(n) - H)²`, the
  untruncated discrete variance (it differs from `primeVar X H` only in the `O(H)` edge windows).
* `contVar_interp`: `J(X, h) = (1 - f) J(X, H) + f J(X, H + 1) + ∑_{n<X} (2f(1 - f)(Λ(n+H+1) - 1)
  + f(1 - f))`, the interpolation from integer windows to real ones; the last sum is
  `2f(1-f)(ψ(X+H) - ψ(H) - X) + f(1-f)X = O(X)`.
* `contVar_small`: for `0 ≤ h < 1`, `J(X, h) = h ∑_{m≤X} Λ(m)² - 2h² ψ(X) + Xh²` (in range-sum form),
  the windows shorter than 1, where the prime number theorem alone gives `J ~ hX log X`.

Not proved here: step 3 (`GMConverseStatement`). Step 2 is proved in run 23
(`saffariVaughan_holds` in `SVAvgMain.lean`). Step 1 is finished in `ContVarSmall.lean` (windows shorter than 1)
and `DiscreteToCont.lean` (`discreteToCont_holds`).
The edge-window bound `|primeVar X H - J(X, H)| ≤ 3H (H (log(X + H) + 1))²` for `1 ≤ H ≤ X` is
proved in `EdgeWindows.lean` (`abs_primeVar_sub_contVar_le`). Nothing here is new mathematics,
and nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## `ψ` at integers -/

/-- `psiN k = ∑_{m=0}^{k} Λ(m) = ψ(k)`. -/
noncomputable def psiN (k : ℕ) : ℝ := ∑ m ∈ Icc 0 k, (Λ m : ℝ)

theorem psi_eq_psiN (y : ℝ) : Chebyshev.psi y = psiN ⌊y⌋₊ := by
  unfold psiN
  exact Chebyshev.psi_eq_sum_Icc y

theorem psiN_succ (k : ℕ) : psiN (k + 1) = psiN k + (Λ (k + 1) : ℝ) := by
  unfold psiN
  exact Finset.sum_Icc_succ_top (Nat.zero_le _) _

/-! ## The continuous variances -/

/-- The integrand `(ψ(y + h) - ψ(y) - h)²`. -/
noncomputable def winSq (h y : ℝ) : ℝ := (Chebyshev.psi (y + h) - Chebyshev.psi y - h) ^ 2

/-- The continuous fixed-`h` variance `J(X, h) = ∫₀^X (ψ(y + h) - ψ(y) - h)² dy`. -/
noncomputable def contVar (X h : ℝ) : ℝ := ∫ y in (0 : ℝ)..X, winSq h y

/-- Goldston's relative variance `I(X, δ) = ∫₁^X (ψ((1 + δ)y) - ψ(y) - δy)² dy` (notes, eq. 9.1). -/
noncomputable def relVar (X δ : ℝ) : ℝ :=
  ∫ y in (1 : ℝ)..X, (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2

/-- The contribution of the unit interval `[n, n + 1]` to `J(X, h)`. -/
noncomputable def unitTerm (h : ℝ) (n : ℕ) : ℝ :=
  (1 - (h - ⌊h⌋₊)) * (psiN (n + ⌊h⌋₊) - psiN n - h) ^ 2
    + (h - ⌊h⌋₊) * (psiN (n + ⌊h⌋₊ + 1) - psiN n - h) ^ 2

/-! ## Integrals of functions that are constant on an open interval -/

theorem integral_eq_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ y ∈ Set.Ioo a b, f y = c) : ∫ y in a..b, f y = (b - a) * c := by
  have hb : ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), y ≠ b := by
    rw [MeasureTheory.ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact MeasureTheory.measure_singleton b
  have h1 : ∫ y in a..b, f y = ∫ _ in a..b, c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb] with y hy hy'
    rw [Set.uIoc_of_le hab] at hy'
    exact hf y ⟨hy'.1, lt_of_le_of_ne hy'.2 hy⟩
  rw [h1, intervalIntegral.integral_const, smul_eq_mul]

theorem intervalIntegrable_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ y ∈ Set.Ioo a b, f y = c) : IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ioo a b) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp intervalIntegrable_const
  exact hc.congr_fun (fun y hy => (hf y hy).symm) measurableSet_Ioo

/-! ## The exact step-function identity -/

/-- On `[n, n + 1]` the integrand takes two values: `(ψ(n+H) - ψ(n) - h)²` on `(n, n + 1 - f)` and
`(ψ(n+H+1) - ψ(n) - h)²` on `(n + 1 - f, n + 1)`, with `H = ⌊h⌋` and `f = h - H`. -/
theorem unit_piece (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    IntervalIntegrable (winSq h) MeasureTheory.volume (n : ℝ) ((n : ℝ) + 1) ∧
      ∫ y in (n : ℝ)..((n : ℝ) + 1), winSq h y = unitTerm h n := by
  unfold unitTerm
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌊h⌋₊ := ⟨_, rfl⟩
  rw [← hH]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hH1 : (H : ℝ) ≤ h := by rw [hH]; exact Nat.floor_le hh
  have hH2 : h < (H : ℝ) + 1 := by rw [hH]; exact Nat.lt_floor_add_one h
  have hnm : (n : ℝ) ≤ (n : ℝ) + 1 - (h - H) := by linarith
  have hm1 : (n : ℝ) + 1 - (h - H) ≤ (n : ℝ) + 1 := by linarith
  have e1 : ∀ y ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1 - (h - H)),
      winSq h y = (psiN (n + H) - psiN n - h) ^ 2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy0 : 0 ≤ y := by linarith
    have f1 : ⌊y⌋₊ = n := by
      rw [Nat.floor_eq_iff hy0]
      constructor <;> linarith
    have f2 : ⌊y + h⌋₊ = n + H := by
      rw [Nat.floor_eq_iff (by linarith)]
      push_cast
      constructor <;> linarith
    unfold winSq
    rw [psi_eq_psiN, psi_eq_psiN, f1, f2]
  have e2 : ∀ y ∈ Set.Ioo ((n : ℝ) + 1 - (h - H)) ((n : ℝ) + 1),
      winSq h y = (psiN (n + H + 1) - psiN n - h) ^ 2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy0 : 0 ≤ y := by linarith
    have f1 : ⌊y⌋₊ = n := by
      rw [Nat.floor_eq_iff hy0]
      constructor <;> linarith
    have f2 : ⌊y + h⌋₊ = n + H + 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      push_cast
      constructor <;> linarith
    unfold winSq
    rw [psi_eq_psiN, psi_eq_psiN, f1, f2]
  have i1 := intervalIntegrable_of_eqOn_Ioo hnm e1
  have i2 := intervalIntegrable_of_eqOn_Ioo hm1 e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    integral_eq_of_eqOn_Ioo hnm e1, integral_eq_of_eqOn_Ioo hm1 e2]
  ring

theorem contVar_aux (h : ℝ) (hh : 0 ≤ h) : ∀ X : ℕ,
    IntervalIntegrable (winSq h) MeasureTheory.volume 0 (X : ℝ) ∧
      ∫ y in (0 : ℝ)..(X : ℝ), winSq h y = ∑ n ∈ range X, unitTerm h n
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero]
    · simp
  | X + 1 => by
    obtain ⟨hi, he⟩ := contVar_aux h hh X
    obtain ⟨ui, ue⟩ := unit_piece h hh X
    have hc : ((X + 1 : ℕ) : ℝ) = (X : ℝ) + 1 := Nat.cast_succ X
    rw [hc]
    refine ⟨hi.trans ui, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi ui, he, ue, Finset.sum_range_succ]

/-- **The exact identity for real `h ≥ 0`**: `J(X, h) = ∑_{n<X} unitTerm h n`. -/
theorem contVar_natCast_eq (h : ℝ) (hh : 0 ≤ h) (X : ℕ) :
    contVar X h = ∑ n ∈ range X, unitTerm h n :=
  (contVar_aux h hh X).2

theorem unitTerm_natCast (k n : ℕ) :
    unitTerm (k : ℝ) n = (psiN (n + k) - psiN n - k) ^ 2 := by
  unfold unitTerm
  rw [Nat.floor_natCast]
  ring

/-- **Integer windows**: `J(X, H) = ∑_{n<X} (ψ(n + H) - ψ(n) - H)²`. -/
theorem contVar_natCast_natCast (X H : ℕ) :
    contVar X H = ∑ n ∈ range X, (psiN (n + H) - psiN n - H) ^ 2 := by
  rw [contVar_natCast_eq _ (Nat.cast_nonneg H)]
  exact Finset.sum_congr rfl (fun n _ => unitTerm_natCast H n)

theorem unitTerm_interp (h : ℝ) (n : ℕ) :
    unitTerm h n = (1 - (h - ⌊h⌋₊)) * unitTerm (⌊h⌋₊ : ℝ) n
      + (h - ⌊h⌋₊) * unitTerm ((⌊h⌋₊ + 1 : ℕ) : ℝ) n
      + (2 * (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) * ((Λ (n + ⌊h⌋₊ + 1) : ℝ) - 1)
        + (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊))) := by
  rw [unitTerm_natCast, unitTerm_natCast]
  unfold unitTerm
  rw [show n + (⌊h⌋₊ + 1) = n + ⌊h⌋₊ + 1 by omega, psiN_succ]
  push_cast
  ring

/-- **Interpolation** between integer windows:
`J(X, h) = (1 - f) J(X, H) + f J(X, H + 1) + ∑_{n<X} (2f(1 - f)(Λ(n + H + 1) - 1) + f(1 - f))`. -/
theorem contVar_interp (h : ℝ) (hh : 0 ≤ h) (X : ℕ) :
    contVar X h = (1 - (h - ⌊h⌋₊)) * contVar X (⌊h⌋₊ : ℝ)
      + (h - ⌊h⌋₊) * contVar X ((⌊h⌋₊ + 1 : ℕ) : ℝ)
      + ∑ n ∈ range X, (2 * (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊)) * ((Λ (n + ⌊h⌋₊ + 1) : ℝ) - 1)
          + (h - ⌊h⌋₊) * (1 - (h - ⌊h⌋₊))) := by
  rw [contVar_natCast_eq h hh, contVar_natCast_eq (⌊h⌋₊ : ℝ) (Nat.cast_nonneg _),
    contVar_natCast_eq (((⌊h⌋₊ + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => unitTerm_interp h n)

/-- **Windows shorter than 1**: for `0 ≤ h < 1`,
`J(X, h) = h ∑_{n<X} Λ(n+1)² - 2h² ∑_{n<X} Λ(n+1) + Xh²`. -/
theorem contVar_small (h : ℝ) (hh : 0 ≤ h) (h1 : h < 1) (X : ℕ) :
    contVar X h = h * ∑ n ∈ range X, (Λ (n + 1) : ℝ) ^ 2
      - 2 * h ^ 2 * ∑ n ∈ range X, (Λ (n + 1) : ℝ) + X * h ^ 2 := by
  have hf : ⌊h⌋₊ = 0 := Nat.floor_eq_zero.mpr h1
  rw [contVar_natCast_eq h hh, Finset.mul_sum, Finset.mul_sum,
    show (X : ℝ) * h ^ 2 = ∑ n ∈ range X, h ^ 2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul],
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold unitTerm
  simp only [hf, Nat.add_zero, Nat.cast_zero, sub_zero]
  rw [psiN_succ]
  ring

/-! ## The three named inputs -/

/-- The continuous fixed-`h` variance asymptotic `J(X, h) = hX log(X/h) + o(hX log X)`, uniformly
for real `h` with `(log X)⁻⁴ ≤ h ≤ X^θ`. (For `h < 1` the true main term is `hX log X`; it agrees
with `hX log(X/h)` up to `hX log(1/h) ≤ 4hX log log X = o(hX log X)` on this range.) -/
def ContVarAsymp (θ : ℝ) : Prop :=
  ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ h : ℝ, (Real.log X)⁻¹ ^ 4 ≤ h → h ≤ X ^ θ →
    |contVar X h - h * X * Real.log (X / h)| ≤ ε * h * X * Real.log X

/-- Goldston's eq. (9.1) on the range of his Theorem 7 with `A₁ = 1`:
`I(X, δ) = ½ δ X² log(1/δ) + o(δ X² log(1/δ))`, uniformly for
`X⁻¹ (log X)⁻³ ≤ δ ≤ X^{-1/A₂} (log X)³`. -/
def RelVarAsymp (A₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ δ : ℝ, X⁻¹ * (Real.log X)⁻¹ ^ 3 ≤ δ →
    δ ≤ X ^ (-(1 / A₂)) * Real.log X ^ 3 →
    |relVar X δ - 1 / 2 * δ * X ^ 2 * Real.log (1 / δ)| ≤ ε * δ * X ^ 2 * Real.log (1 / δ)

/-- STATEMENT, elementary given the prime number theorem; proved in run 18
(`discreteToCont_holds` in `DiscreteToCont.lean`): the discrete
truncated integer-`H` asymptotic gives the continuous real-`h` one, for every `θ < η/(1+η)`.
Ingredients: `contVar_natCast_natCast` plus the edge-window bound `O(H³ log² X)` (integer `h`),
`contVar_interp` with `|ψ(X+H) - ψ(H) - X| = O(X)` and the bound
`(t + 1) log(t + 1) - t log t ≤ log(t + 1) + 1` (real `h ≥ 1`), `contVar_small` with
`∑ Λ² ~ X log X` (`h < 1`), and monotonicity of `J` in `X`. -/
def DiscreteToContStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → VarianceAsymp η →
    ∀ θ : ℝ, 0 < θ → θ < η / (1 + η) → ContVarAsymp θ

/-- STATEMENT of a standard step, proved in run 23 (`saffariVaughan_holds` in `SVAvgMain.lean`),
from `ContVarAsymp θ` alone and without RH. It is the
Saffari–Vaughan method run from fixed `h` to relative `δy`, as in Chan's Theorem 2.1
(arXiv math/0206292), which assumes RH and works with secondary terms for `X^ε ≤ h ≤ X^{1-ε}`.
Run 18 derived this leading-order form on paper without RH, and an independent review found no
error: average `δ` over `[0, Δ]` on dyadic blocks `[Y/2, Y]`, substitute `h = δy` and integrate
by parts against `J`, unsmooth in `δ` by Cauchy–Schwarz, and sum the blocks. Goldston's notes
(§9) cite Saffari–Vaughan 1977 for the opposite direction (eq. 9.1 to eq. 9.3). The bound
`θ < 1/2` is not needed by the argument; it only matches the range where
`DiscreteToContStatement` is used. -/
def SaffariVaughanStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∀ A₂ : ℝ, 1 ≤ A₂ → 1 - 1 / A₂ < θ →
    ContVarAsymp θ → RelVarAsymp A₂

/-- STATEMENT of a known theorem (Goldston–Montgomery 1987; Goldston's notes, arXiv math/0412313,
Theorem 7, converse direction, with `A₁ = 1`): under RH, eq. (9.1) uniformly for
`X⁻¹ (log X)⁻³ ≤ δ ≤ X^{-1/A₂} (log X)³` gives `F(X, T) ~ (T/2π) log T` uniformly for
`T ≤ X ≤ T^{A₂}`. `FNearOne` carries RH as its own hypothesis. Not proved here. Run 29 derives
it (`gmConverse_of_split`, `GMConverseSplit.lean`) from G1 (`TruncationStatement`), G2
(`PrimesToFejerStatement`), two classical facts about the full zero sum
(`ZeroSumConvergesStatement`, `ZeroSumBoundStatement`) and G3 (`fejerTauber_holds`). -/
def GMConverseStatement : Prop :=
  ∀ A₂ : ℝ, 1 ≤ A₂ → RelVarAsymp A₂ → FNearOne 1 A₂

/-! ## The composition -/

/-- **The split composes**: the three inputs give `GoldstonMontgomeryStatement`. -/
theorem goldstonMontgomery_of_split (h1 : DiscreteToContStatement)
    (h2 : SaffariVaughanStatement) (h3 : GMConverseStatement) :
    GoldstonMontgomeryStatement := by
  intro η hη0 hη1 hV η' hη'
  obtain ⟨hη'0, hη'η⟩ := hη'
  have hp : (0 : ℝ) < 1 + η' := by linarith
  have hq : (0 : ℝ) < 1 + η := by linarith
  have hA : (1 : ℝ) ≤ 1 + η' := by linarith
  have huv : 1 / (1 + η) < 1 / (1 + η') := one_div_lt_one_div_of_lt hp (by linarith)
  have hu1 : 1 / (1 + η') < 1 := (div_lt_one hp).mpr (by linarith)
  have hv2 : 1 / 2 < 1 / (1 + η) := one_div_lt_one_div_of_lt hq (by linarith)
  have e : η / (1 + η) = 1 - 1 / (1 + η) := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm η 1, div_self hq.ne']
  have hθ0 : 0 < 1 - (1 / (1 + η') + 1 / (1 + η)) / 2 := by linarith
  have hθ1 : 1 - (1 / (1 + η') + 1 / (1 + η)) / 2 < η / (1 + η) := by rw [e]; linarith
  have hθ2 : 1 - (1 / (1 + η') + 1 / (1 + η)) / 2 < 1 / 2 := by linarith
  have hθ3 : 1 - 1 / (1 + η') < 1 - (1 / (1 + η') + 1 / (1 + η)) / 2 := by linarith
  exact h3 (1 + η') hA (h2 _ hθ0 hθ2 (1 + η') hA hθ3 (h1 η hη0 hη1 hV _ hθ0 hθ1))

/-- **The backbone with the split inputs**: under RH, `AvgPairHyp η` and the three inputs give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_split (h1 : DiscreteToContStatement)
    (h2 : SaffariVaughanStatement) (h3 : GMConverseStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_one (goldstonMontgomery_of_split h1 h2 h3) hη0 hη1 hP

end MPCClean

#print axioms MPCClean.psi_eq_psiN
#print axioms MPCClean.psiN_succ
#print axioms MPCClean.integral_eq_of_eqOn_Ioo
#print axioms MPCClean.intervalIntegrable_of_eqOn_Ioo
#print axioms MPCClean.unit_piece
#print axioms MPCClean.contVar_natCast_eq
#print axioms MPCClean.unitTerm_natCast
#print axioms MPCClean.contVar_natCast_natCast
#print axioms MPCClean.unitTerm_interp
#print axioms MPCClean.contVar_interp
#print axioms MPCClean.contVar_small
#print axioms MPCClean.goldstonMontgomery_of_split
#print axioms MPCClean.fNearOne_of_avgPair_split
