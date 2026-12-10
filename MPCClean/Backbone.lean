import MPCClean.WindowIdentity
import MPCClean.PrimePairs

/-!
# Angle 13: a formal conditional backbone (run 11)

Run 1's chain L2–L7 reduces `F(α) = 1 + o(1)` on `[1, 1 + η]` to the averaged prime-pair
estimate L6 (`AvgPairHyp η`, `PrimePairs.lean`). This file Lean-checks the elementary part of
that reduction and isolates every classical analytic input as a `Prop`.

Proved here (no hypotheses beyond those displayed):

* `primeVar_eq` (exact L5): for `a_m = Λ(m) - 1` on `[1, x]` and `H ≥ 1`, the short-window
  variance `V(x, H) = ∑_{n=-H}^{x} (∑_{n<m≤n+H} a_m)²` equals
  `H · D(x) + 2 ∑_{1≤h<H} (H - h) ((𝔖(h) - 1)(x - h) + Ẽ(x, h))`,
  with `D(x) = ∑_{m≤x} (Λ(m) - 1)²` and `Ẽ` the centered pair error of `PrimePairs.lean`.
  This is an identity, not an estimate: the window identity L3 plus the definition of `Ẽ`
  (the `𝔖` terms cancel, so the identity carries no arithmetic content).
* `varianceAsymp_of_avgPair`: for `0 < η < 1`, the averaged prime-pair hypothesis plus three
  known inputs (`DiagonalStatement`, `SingSeriesAvgStatement`, `SingSeriesMeanStatement`) give
  `V(x, H) = H x log(x/H) + o(H x log x)` uniformly for `1 ≤ H ≤ x^{η/(1+η)}`.
* `fNearOne_of_avgPair`, `avgPairImpliesFNearOne_of_inputs`: adding the Goldston–Montgomery
  Tauberian step (`GoldstonMontgomeryStatement`) gives run 1's `AvgPairImpliesFNearOneStatement η`
  for every `0 < η < 1`.

So, modulo four named inputs (three classical; `GoldstonMontgomeryStatement` is classical in
substance but unverified in this exact form), `F ≈ 1` on `[1, 1 + η']` reduces in Lean to the one open
input `AvgPairHyp η`, the core barrier. Run 12 proved one of the four, `DiagonalStatement`, from
Mathlib's prime number theorem (`diagonalStatement_holds` in `Diagonal.lean`), and
`fNearOne_of_avgPair_three` there needs only the other three. Run 13 proved
`SingSeriesMeanStatement` (`singSeriesMeanStatement_holds` in `SingSeriesMean.lean`), and
`fNearOne_of_avgPair_two` there needs only `SingSeriesAvgStatement` and
`GoldstonMontgomeryStatement`. Run 16 proved the weak form of the former
(`singSeriesAvgWeak_holds`), and `fNearOne_of_avgPair_one` in `SingSeriesAvgWeak.lean` needs only
`GoldstonMontgomeryStatement` (unverified in this exact form). Nothing here is new mathematics, and nothing here says
anything about whether `AvgPairHyp η` holds. The deduction is classical: Goldston's notes
(arXiv math/0412313, §9) call the passage from the Hardy–Littlewood prime-pair conjecture with
error `x^{1/2+ε}` to the variance asymptotic for `h ≤ X^{1/2-ε}` a straightforward exercise
(Montgomery 1973 remarked on it; Bolanz 1987 carried it out).

The inputs, as stated below, and where they come from:

* `DiagonalStatement`: `∑_{m≤x} (Λ(m) - 1)² = x log x + o(x log x)`; follows from the prime number
  theorem (`∑ Λ² ~ x log x`, `ψ(x) ~ x`).
* `SingSeriesAvgStatement`: `2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) = -H log H + O(H)`; known
  (Montgomery 1971, unpublished, as cited in Montgomery–Soundararajan, arXiv math/0003234, which
  proves it with error `O(H^{1/2+ε})`; Goldston 1990, quoted as eq. (47) of
  Montgomery–Soundararajan 2004). It is true only if `twinConst` is the twin prime constant, that
  is, if the `tprod` defining it converges (see `TwinConst.lean`).
* `SingSeriesMeanStatement`: `∑_{1≤h<H} |𝔖(h)| = O(H)`; known (the singular series has mean 1).
  Proved in run 13 (`singSeriesMeanStatement_holds` in `SingSeriesMean.lean`).
* `GoldstonMontgomeryStatement`: under RH, the variance asymptotic in this discrete fixed-`H`
  form for `1 ≤ H ≤ x^{η/(1+η)}` gives `F ≈ 1` on `[1, 1 + η']` for every `η' < η`. Known in
  substance: Goldston–Montgomery 1987 (Goldston's notes, arXiv math/0412313, Thm 7, relative
  form `δx`) plus the passage between fixed `h` and `δx` (Saffari–Vaughan; notes eq. 9.3 state the
  full-range fixed-`h` form, as an integral over real `x`). The windows here are truncated at
  `x`; for `H ≤ x^{1/2-ε}` (the range used, since `η < 1`) the edge windows contribute
  `O(H³ log² x) = o(H x log x)`. Two further routine steps are needed: windows shorter than 1
  (`δX < 1`, diagonal terms only, so the prime number theorem suffices) and interpolation from
  integer `H` to real `h`. The exact restricted-range discrete form is not stated in that source
  and is unverified as written. Run 17 splits it into three named inputs and Lean-checks that they
  compose to it (`goldstonMontgomery_of_split` in `GMSplit.lean`). Run 18 proves the first,
  `DiscreteToContStatement` (`discreteToCont_holds` in `DiscreteToCont.lean`), which covers the
  edge windows, the windows shorter than 1 and the interpolation; `fNearOne_of_avgPair_two_split`
  there needs only `SaffariVaughanStatement` and `GMConverseStatement`. Run 23 proves the first
  (`saffariVaughan_holds` in `SVAvgMain.lean`), so `GoldstonMontgomeryStatement` follows from
  `GMConverseStatement` alone (`goldstonMontgomery_of_gmConverse`).
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The exact variance expansion (L5) -/

/-- `a_m = Λ(m) - 1` for `1 ≤ m ≤ x`, and `0` for other integers `m`. -/
noncomputable def primeDev (x : ℕ) (m : ℤ) : ℝ :=
  if 1 ≤ m ∧ m ≤ x then (Λ m.toNat : ℝ) - 1 else 0

/-- The short-window variance `V(x, H) = ∑_{n=-H}^{x} (∑_{n<m≤n+H} a_m)²`. -/
noncomputable def primeVar (x H : ℕ) : ℝ :=
  ∑ n ∈ Icc (-(H : ℤ)) x, (∑ m ∈ Ioc n (n + H), primeDev x m) ^ 2

/-- The diagonal `D(x) = ∑_{m=1}^{x} (Λ(m) - 1)²`. -/
noncomputable def diagSum (x : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 x, ((Λ m : ℝ) - 1) ^ 2

theorem primeDev_natCast (x n : ℕ) :
    primeDev x n = if 1 ≤ n ∧ n ≤ x then (Λ n : ℝ) - 1 else 0 := by
  unfold primeDev
  split_ifs with h1 h2 h2
  all_goals first
    | rfl
    | (exfalso; omega)

theorem primeDev_support (x : ℕ) : ∀ m, m ∉ Icc (1 : ℤ) x → primeDev x m = 0 := by
  intro m hm
  unfold primeDev
  exact if_neg (by simpa only [mem_Icc] using hm)

/-- Correlations of a finitely supported sequence are even in the shift. -/
theorem corr_neg (a : ℤ → ℝ) (X : ℕ) (ha : ∀ m, m ∉ Icc (1 : ℤ) X → a m = 0) (h : ℤ) :
    ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + -h) = ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + h) := by
  have h1 : ∑ m ∈ Icc (1 : ℤ) X, a m * a (m + -h)
      = ∑ k ∈ Icc (1 - h) ((X : ℤ) - h), a (k + h) * a k := by
    apply Finset.sum_nbij' (fun m : ℤ => m - h) (fun k : ℤ => k + h)
    · intro m hm
      simp only [mem_Icc] at hm ⊢
      omega
    · intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · intro m _
      simp
    · intro k _
      simp
    · intro m _
      show a m * a (m + -h) = a (m - h + h) * a (m - h)
      rw [show m - h + h = m by ring, show m + -h = m - h by ring]
  have hA : ∑ k ∈ Icc (1 - h) ((X : ℤ) - h) ∩ Icc (1 : ℤ) X, a (k + h) * a k
      = ∑ k ∈ Icc (1 - h) ((X : ℤ) - h), a (k + h) * a k := by
    apply Finset.sum_subset
    · intro k hk
      exact (Finset.mem_inter.mp hk).1
    · intro k hk hk'
      have hk2 : k ∉ Icc (1 : ℤ) X := fun hx => hk' (Finset.mem_inter.mpr ⟨hk, hx⟩)
      rw [ha k hk2, mul_zero]
  have hB : ∑ k ∈ Icc (1 - h) ((X : ℤ) - h) ∩ Icc (1 : ℤ) X, a (k + h) * a k
      = ∑ k ∈ Icc (1 : ℤ) X, a (k + h) * a k := by
    apply Finset.sum_subset
    · intro k hk
      exact (Finset.mem_inter.mp hk).2
    · intro k hk hk'
      have hk2 : k + h ∉ Icc (1 : ℤ) X := by
        intro hx
        apply hk'
        rw [Finset.mem_inter]
        refine ⟨?_, hk⟩
        simp only [mem_Icc] at hx ⊢
        omega
      rw [ha (k + h) hk2, zero_mul]
  rw [h1, ← hA, hB]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Splitting a sum over `-H < h < H` into `h = 0` and the pairs `±k`, `1 ≤ k < H`. -/
theorem sum_Ioo_symm (f : ℤ → ℝ) (H : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ Ioo (-(H : ℤ)) H, f h = f 0 + ∑ k ∈ Ico 1 H, (f k + f (-k)) := by
  induction H, hH using Nat.le_induction with
  | base =>
    have h1 : Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by
      ext h
      simp only [mem_Ioo, mem_singleton]
      omega
    rw [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ n hn ih =>
    have h1 : Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        = insert (-(n : ℤ)) (insert (n : ℤ) (Ioo (-(n : ℤ)) n)) := by
      ext h
      simp only [mem_Ioo, mem_insert]
      push_cast
      omega
    have h2 : (n : ℤ) ∉ Ioo (-(n : ℤ)) n := by
      simp only [mem_Ioo]
      omega
    have h3 : -(n : ℤ) ∉ insert (n : ℤ) (Ioo (-(n : ℤ)) n) := by
      simp only [mem_insert, mem_Ioo]
      omega
    rw [h1, Finset.sum_insert h3, Finset.sum_insert h2, ih, Finset.sum_Ico_succ_top hn]
    ring

/-- The correlation at shift `k ≥ 0`, written over `ℕ`:
`∑_{m=1}^{x} a_m a_{m+k} = ∑_{m=1}^{x-k} (Λ(m) - 1)(Λ(m+k) - 1)`. -/
theorem corr_nat (x k : ℕ) :
    ∑ m ∈ Icc (1 : ℤ) x, primeDev x m * primeDev x (m + k)
      = ∑ m ∈ Icc 1 (x - k), ((Λ m : ℝ) - 1) * ((Λ (m + k) : ℝ) - 1) := by
  have hsub : Icc (1 : ℤ) ((x : ℤ) - k) ⊆ Icc (1 : ℤ) x := by
    intro m hm
    simp only [mem_Icc] at hm ⊢
    omega
  have hz : ∀ m ∈ Icc (1 : ℤ) x, m ∉ Icc (1 : ℤ) ((x : ℤ) - k) →
      primeDev x m * primeDev x (m + k) = 0 := by
    intro m hm hm'
    simp only [mem_Icc] at hm hm'
    have hc : ¬ (1 ≤ m + (k : ℤ) ∧ m + (k : ℤ) ≤ (x : ℤ)) := by omega
    have h0 : primeDev x (m + k) = 0 := by
      unfold primeDev
      exact if_neg hc
    rw [h0, mul_zero]
  rw [← Finset.sum_subset hsub hz]
  symm
  apply Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun m : ℤ => m.toNat)
  · intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  · intro m hm
    simp only [mem_Icc] at hm ⊢
    have h0 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    omega
  · intro n _
    simp
  · intro m hm
    simp only [mem_Icc] at hm
    exact Int.toNat_of_nonneg (by omega)
  · intro n hn
    simp only [mem_Icc] at hn
    show ((Λ n : ℝ) - 1) * ((Λ (n + k) : ℝ) - 1)
      = primeDev x (n : ℤ) * primeDev x ((n + k : ℕ) : ℤ)
    rw [primeDev_natCast, primeDev_natCast,
      if_pos (show 1 ≤ n ∧ n ≤ x by omega), if_pos (show 1 ≤ n + k ∧ n + k ≤ x by omega)]

theorem corr_zero (x : ℕ) :
    ∑ m ∈ Icc (1 : ℤ) x, primeDev x m * primeDev x (m + 0) = diagSum x := by
  have h := corr_nat x 0
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at h
  simp only [add_zero]
  rw [h]
  unfold diagSum
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- **Exact L5.** For `H ≥ 1`,
`V(x, H) = H · D(x) + 2 ∑_{1≤h<H} (H - h) ((𝔖(h) - 1)(x - h) + Ẽ(x, h))`. -/
theorem primeVar_eq (x H : ℕ) (hH : 1 ≤ H) :
    primeVar x H = H * diagSum x
      + 2 * ∑ h ∈ Ico 1 H,
          ((H : ℝ) - h) * ((singSeries h - 1) * ((x : ℝ) - h) + centeredErr x h) := by
  have hw := window_identity (primeDev x) x H (primeDev_support x)
  have hs := sum_Ioo_symm (fun h : ℤ => ((H : ℝ) - |(h : ℝ)|) *
      ∑ m ∈ Icc (1 : ℤ) x, primeDev x m * primeDev x (m + h)) H hH
  have e1 : ∀ k : ℕ, |((k : ℤ) : ℝ)| = k := fun k => by simp
  have e2 : ∀ k : ℕ, |((-(k : ℤ) : ℤ) : ℝ)| = k := fun k => by simp
  unfold primeVar
  rw [hw, hs]
  simp only [e1, e2, Int.cast_zero, abs_zero, sub_zero]
  rw [corr_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [corr_neg (primeDev x) x (primeDev_support x), corr_nat x k]
  unfold centeredErr
  ring

/-! ## The classical inputs, as statements -/

/-- STATEMENT of a known consequence of the prime number theorem:
`∑_{m≤x} (Λ(m) - 1)² = x log x + o(x log x)`. Proved in run 12 from Mathlib's prime number theorem
(`diagonalStatement_holds` in `Diagonal.lean`). -/
def DiagonalStatement : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀, |diagSum x - x * Real.log x| ≤ ε * x * Real.log x

/-- STATEMENT of a known theorem (Montgomery 1971, unpublished, as cited in Montgomery–Soundararajan,
arXiv math/0003234, which proves it with error `O(H^{1/2+ε})`; Goldston 1990, quoted as eq. (47) of
Montgomery–Soundararajan 2004; not proved here; run 14 reduces it to `OddSqfreeMertensStatement`
along an unverified route, see `SingSeriesAvg.lean`):
`2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) = -H log H + O(H)`. True only if `twinConst` is the twin prime
constant, i.e. if its `tprod` converges (`TwinConst.lean`). -/
def SingSeriesAvgStatement : Prop :=
  ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H →
    |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H| ≤ C * H

/-- STATEMENT of a known fact (the singular series has mean value 1): `∑_{1≤h<H} |𝔖(h)| = O(H)`.
Proved in run 13 (`singSeriesMeanStatement_holds` in `SingSeriesMean.lean`). -/
def SingSeriesMeanStatement : Prop :=
  ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H → ∑ h ∈ Ico 1 H, |singSeries h| ≤ C * H

/-- The variance asymptotic `V(x, H) = H x log(x/H) + o(H x log x)`, uniformly for
`1 ≤ H ≤ x^{η/(1+η)}` (pointwise in `x`). -/
def VarianceAsymp (η : ℝ) : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ (η / (1 + η)) →
    |primeVar x H - H * x * Real.log (x / H)| ≤ ε * H * x * Real.log x

/-- STATEMENT of the Goldston–Montgomery Tauberian step in the discrete fixed-`H` form used
here (known in substance: Goldston–Montgomery 1987, Goldston's notes Thm 7 and eq. 9.3, with the
Saffari–Vaughan passage between `h` and `δx`; this exact form is unverified; not proved here).
`FNearOne` carries RH as its own hypothesis. -/
def GoldstonMontgomeryStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → VarianceAsymp η → ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η')

/-! ## The deduction -/

/-- The prime-pair hypothesis plus the three arithmetic inputs give the variance asymptotic. -/
theorem varianceAsymp_of_avgPair {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hD : DiagonalStatement) (hS : SingSeriesAvgStatement) (hM : SingSeriesMeanStatement)
    (hP : AvgPairHyp η) : VarianceAsymp η := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := hS
  obtain ⟨C₂, hC₂⟩ := hM
  obtain ⟨x₁, hx₁⟩ := hD (ε / 4) (by positivity)
  obtain ⟨x₂, hx₂⟩ := hP (ε / 8) (by positivity)
  have h1η : 0 < 1 + η := by linarith
  have h1η' : 1 + η ≠ 0 := h1η.ne'
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η / (1 + η) := ⟨_, rfl⟩
  rw [← hθdef] at hx₂ ⊢
  have hθη : θ * (1 + η) = η := by
    rw [hθdef]
    field_simp
  have hy : 0 < 1 - 2 * θ := by nlinarith
  have hK : 0 < |C₂| + 1 := by positivity
  have hK' : |C₂| + 1 ≠ 0 := hK.ne'
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ε / (8 * (|C₂| + 1)) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  have hcK : 2 * (|C₂| + 1) * c = ε / 4 := by
    rw [hcdef]
    field_simp
    ring
  have hlogA : ∀ᶠ x : ℕ in atTop, C₁ ≤ ε / 4 * Real.log x :=
    (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < ε / 4)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop C₁
  have hlogB : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hpow : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (-(1 - 2 * θ)) < c :=
    ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp ((hlogA.and hlogB).and hpow)
  refine ⟨max (max x₁ x₂) (max x₃ 1), ?_⟩
  intro x hx H hH hHx
  have hxx₁ : x ≥ x₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₂ : x ≥ x₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₃ : x ≥ x₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨⟨hA, hlog1⟩, hpowx⟩ := hx₃ x hxx₃
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ H := hHpos.le
  have hx0 : (0 : ℝ) ≤ x := hxpos.le
  -- the exact identity, regrouped
  have hsplit : ∑ h ∈ Ico 1 H,
        ((H : ℝ) - h) * ((singSeries h - 1) * ((x : ℝ) - h) + centeredErr x h)
      = (x : ℝ) * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1)
        - ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)
        + ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have hV : primeVar x H - H * x * Real.log (x / H)
      = H * (diagSum x - x * Real.log x)
        + x * (2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H)
        - 2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)
        + 2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h := by
    rw [primeVar_eq x H hH, hsplit, Real.log_div hxpos.ne' hHpos.ne']
    ring
  -- the diagonal
  have p1 : |(H : ℝ) * (diagSum x - x * Real.log x)| ≤ ε / 4 * H * x * Real.log x := by
    have hu1 : |diagSum x - x * Real.log x| ≤ ε / 4 * x * Real.log x := hx₁ x hxx₁
    calc |(H : ℝ) * (diagSum x - x * Real.log x)|
        = H * |diagSum x - x * Real.log x| := by rw [abs_mul, abs_of_nonneg hH0]
      _ ≤ H * (ε / 4 * x * Real.log x) := mul_le_mul_of_nonneg_left hu1 hH0
      _ = ε / 4 * H * x * Real.log x := by ring
  -- the singular-series main term
  have p2 : |(x : ℝ) * (2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H)|
      ≤ ε / 4 * H * x * Real.log x := by
    have hu2 : |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H|
        ≤ C₁ * H := hC₁ H hH
    calc |(x : ℝ) * (2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H)|
        = x * |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H| := by
          rw [abs_mul, abs_of_nonneg hx0]
      _ ≤ x * (C₁ * H) := mul_le_mul_of_nonneg_left hu2 hx0
      _ ≤ x * (ε / 4 * Real.log x * H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hH0) hx0
      _ = ε / 4 * H * x * Real.log x := by ring
  -- the h-weighted singular-series term: H² ≤ c x for H ≤ x^θ, θ < 1/2
  have hH2 : (H : ℝ) ^ 2 ≤ c * x := by
    have hθ0 : (0 : ℝ) ≤ (x : ℝ) ^ θ := Real.rpow_nonneg hx0 θ
    have e2 : (x : ℝ) * (x : ℝ) ^ (-(1 - 2 * θ)) = (x : ℝ) ^ (θ * ((2 : ℕ) : ℝ)) := by
      rw [show θ * ((2 : ℕ) : ℝ) = 1 + -(1 - 2 * θ) by push_cast; ring,
        Real.rpow_add hxpos, Real.rpow_one]
    have e1 : (x : ℝ) * (x : ℝ) ^ (-(1 - 2 * θ)) = ((x : ℝ) ^ θ) ^ 2 := by
      rw [e2, Real.rpow_mul hx0, Real.rpow_natCast]
    have hsq : (H : ℝ) ^ 2 ≤ ((x : ℝ) ^ θ) ^ 2 := by
      nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hHx), mul_nonneg hH0 (sub_nonneg.mpr hHx)]
    calc (H : ℝ) ^ 2 ≤ ((x : ℝ) ^ θ) ^ 2 := hsq
      _ = x * (x : ℝ) ^ (-(1 - 2 * θ)) := e1.symm
      _ ≤ x * c := mul_le_mul_of_nonneg_left hpowx.le hx0
      _ = c * x := by ring
  have hu3 : |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)|
      ≤ (|C₂| + 1) * (H : ℝ) ^ 3 := by
    have hcard : (((Ico 1 H).card : ℕ) : ℝ) ≤ H := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le H 1
    have hsum : ∑ h ∈ Ico 1 H, |singSeries h| ≤ C₂ * H := hC₂ H hH
    have hC2 : C₂ * (H : ℝ) ≤ |C₂| * H := mul_le_mul_of_nonneg_right (le_abs_self C₂) hH0
    calc |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)|
        ≤ ∑ h ∈ Ico 1 H, |((H : ℝ) - h) * h * (singSeries h - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Ico 1 H, (H : ℝ) ^ 2 * (|singSeries h| + 1) := by
          apply Finset.sum_le_sum
          intro h hh
          simp only [mem_Ico] at hh
          have hlt : (h : ℝ) < H := by exact_mod_cast hh.2
          have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          have hd0 : (0 : ℝ) ≤ (H : ℝ) - h := by linarith
          have hd1 : (H : ℝ) - h ≤ H := by linarith
          have h3 : |singSeries h - 1| ≤ |singSeries h| + 1 :=
            abs_le.mpr ⟨by linarith [neg_abs_le (singSeries h)],
              by linarith [le_abs_self (singSeries h)]⟩
          rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg hh0]
          calc ((H : ℝ) - h) * h * |singSeries h - 1|
              ≤ (H : ℝ) * H * (|singSeries h| + 1) :=
                mul_le_mul (mul_le_mul hd1 hlt.le hh0 hH0) h3 (abs_nonneg _) (by positivity)
            _ = (H : ℝ) ^ 2 * (|singSeries h| + 1) := by ring
      _ = (H : ℝ) ^ 2 * (∑ h ∈ Ico 1 H, |singSeries h| + (((Ico 1 H).card : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (H : ℝ) ^ 2 * ((|C₂| + 1) * H) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = (|C₂| + 1) * (H : ℝ) ^ 3 := by ring
  have p3 : |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)|
      ≤ ε / 4 * H * x * Real.log x := by
    have hpos : (0 : ℝ) ≤ ε / 4 * H * x := by positivity
    have hlogmul : ε / 4 * H * x * 1 ≤ ε / 4 * H * x * Real.log x :=
      mul_le_mul_of_nonneg_left hlog1 hpos
    calc |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)|
        = 2 * |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * h * (singSeries h - 1)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ((|C₂| + 1) * (H : ℝ) ^ 3) := by linarith
      _ = 2 * (|C₂| + 1) * H * (H : ℝ) ^ 2 := by ring
      _ ≤ 2 * (|C₂| + 1) * H * (c * x) :=
          mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = (2 * (|C₂| + 1) * c) * H * x := by ring
      _ = ε / 4 * H * x := by rw [hcK]
      _ ≤ ε / 4 * H * x * Real.log x := by linarith
  -- the prime-pair errors
  have p4 : |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h|
      ≤ ε / 4 * H * x * Real.log x := by
    have hu4 : |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h|
        ≤ ε / 8 * H * x * Real.log x := hx₂ x hxx₂ H hH hHx
    calc |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h|
        = 2 * |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (ε / 8 * H * x * Real.log x) := by linarith
      _ = ε / 4 * H * x * Real.log x := by ring
  rw [hV]
  have q1 := abs_le.mp p1
  have q2 := abs_le.mp p2
  have q3 := abs_le.mp p3
  have q4 := abs_le.mp p4
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- **The backbone.** Under the four named inputs, the averaged prime-pair hypothesis on
`[1, 1 + η]` gives `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' < η`
(RH being part of `FNearOne`). -/
theorem fNearOne_of_avgPair (hGM : GoldstonMontgomeryStatement) (hD : DiagonalStatement)
    (hS : SingSeriesAvgStatement) (hM : SingSeriesMeanStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  hGM η hη0 hη1 (varianceAsymp_of_avgPair hη0 hη1 hD hS hM hP)

/-- Run 1's `AvgPairImpliesFNearOneStatement η`, for `0 < η < 1`, from the four inputs. -/
theorem avgPairImpliesFNearOne_of_inputs (hGM : GoldstonMontgomeryStatement)
    (hD : DiagonalStatement) (hS : SingSeriesAvgStatement) (hM : SingSeriesMeanStatement)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : AvgPairImpliesFNearOneStatement η :=
  fun hP => fNearOne_of_avgPair hGM hD hS hM hη0 hη1 hP

end MPCClean

#print axioms MPCClean.primeDev_natCast
#print axioms MPCClean.primeDev_support
#print axioms MPCClean.corr_neg
#print axioms MPCClean.sum_Ioo_symm
#print axioms MPCClean.corr_nat
#print axioms MPCClean.corr_zero
#print axioms MPCClean.primeVar_eq
#print axioms MPCClean.varianceAsymp_of_avgPair
#print axioms MPCClean.fNearOne_of_avgPair
#print axioms MPCClean.avgPairImpliesFNearOne_of_inputs
