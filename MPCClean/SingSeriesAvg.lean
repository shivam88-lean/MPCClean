import MPCClean.SingSeriesMean
import MPCClean.TwinConst

/-!
# Toward the singular-series average (run 14, angle 13 step 4)

`SingSeriesAvgStatement` (`Backbone.lean`) was the last arithmetic input of the conditional
backbone (run 16 removes it: the weak form below is proved in `SingSeriesAvgWeak.lean`): `2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) = -H log H + O(H)`. This file does three things.

1. **A weaker input suffices.** `SingSeriesAvgWeakStatement` asks only for an error
   `ε H log H + C(ε) H` for every `ε > 0`, i.e. `o(H log H)`. It follows from
   `SingSeriesAvgStatement` (`singSeriesAvgWeak_of_strong`), and the backbone goes through with it
   (`varianceAsymp_of_avgPair_weak`, `fNearOne_of_avgPair_weak`), because the backbone only needs
   the singular-series term to be `o(H x log x)` after multiplying by `x`, and `H ≤ x`.
2. **The product identity.** `C₂ ∏_{p>2} (1 + 1/(p(p - 2))) = 1` (`twinConst_mul_twinDual`), since
   each factor `(1 - 1/(p - 1)²)(1 + 1/(p(p - 2)))` is exactly `1` (`twin_factor_mul`). The infinite
   sum `∑ g(d)/d` over odd squarefree `d`, with `g(d) = ∏_{p∣d} 1/(p - 2)`, equals the second
   product (the Euler-product identity, proved in run 15 as `tsum_ssgDiv` in `OddSqfree.lean`), so
   this identity is what makes
   the main term of the average exactly `H²/2`. It also gives `C₂ > 0` (`twinConst_pos`).
3. **The exact Fejér step.** For every `H`,
   `∑_{1≤h<H} (H - h) 𝔖(h) = 2 C₂ ∑_{t ⊆ Q_H} (∏_{p∈t} g(p)) (H K_t - d_t K_t (K_t + 1))`
   (`sum_weighted_singSeries_eq`), where `Q_H` is the set of odd primes below `H`,
   `d_t = ∏_{p∈t} p` and `K_t = ⌊(H - 1)/(2 d_t)⌋`. Here `H K - d K(K + 1)`
   `= H²/(4d) - H/2 + d φ(1 - φ)` with `φ = H/(2d) - K` (`fejer_closed_form`).

Run 15 (`OddSqfree.lean`) proves the Euler-product identity, the convolution identity
`d g(d) = (1 ⋆ k)(d)` with the values of `k`, `∑ k(e)/e = 1/(2 C₂)`, and the weak form of the
Mertens-type estimate (error `o(log y)`, `oddSqfreeMertensWeak_holds`). Run 16
(`SingSeriesAvgWeak.lean`) completes the assembly: `SingSeriesAvgWeakStatement` is proved
(`singSeriesAvgWeak_holds`), so the backbone no longer needs `SingSeriesAvgStatement`.

What is left here, stated as a `Prop` and not proved: the Mertens-type estimate
`∑_{d≤y, d odd squarefree} g(d) = log y/(2 C₂) + O(1)` (`OddSqfreeMertensStatement`), and the
derivation from it, the identities above and an `O(H)` bound for `∑_{d≤H/2} g(d) d` to
`SingSeriesAvgStatement` (`MertensToAvgStatement`). The estimate does not need Mertens' theorems
on primes: `d g(d)` is `1 ⋆ k` for a multiplicative `k` with `∑ |k(e)| e^{-σ} < ∞` for every
`σ > 1/2`, and only `∑_{m≤z} 1/m = log z + O(1)` is needed. All of this is classical: the `O(H)`
form is attributed to Montgomery (1971, unpublished) in Montgomery–Soundararajan, "Beyond pair
correlation" (arXiv math/0003234), which proves it with error `O(H^{1/2+ε})` through
`∑ g(d) d^{-s} = ζ(s+1)(1 - 2^{-s-1})U(s)`; Goldston (Glasgow Math. J. 32, 1990) is cited for it as
eq. (47) of Montgomery–Soundararajan 2004. Nothing here is new mathematics, and nothing here bears
on the open hypothesis `AvgPairHyp η`.
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## 1. The weak form of the singular-series input -/

/-- The singular-series average with error `o(H log H)`: for every `ε > 0` there is `C` with
`|2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) + H log H| ≤ ε H log H + C H` for all `H ≥ 1`. -/
def SingSeriesAvgWeakStatement : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H →
    |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H|
      ≤ ε * H * Real.log H + C * H

/-- The `O(H)` form implies the weak form. -/
theorem singSeriesAvgWeak_of_strong (hS : SingSeriesAvgStatement) :
    SingSeriesAvgWeakStatement := by
  intro ε hε
  obtain ⟨C, hC⟩ := hS
  refine ⟨C, fun H hH => ?_⟩
  have hlog : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have h0 : 0 ≤ ε * H * Real.log H :=
    mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg H)) hlog
  linarith [hC H hH]

/-- The weak form, in the shape the backbone uses: for `1 ≤ H ≤ x` and `x` large,
the singular-series term is at most `ε H log x`. -/
theorem singSeriesAvg_logx_of_weak (hW : SingSeriesAvgWeakStatement) :
    ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → H ≤ x →
      |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H|
        ≤ ε * H * Real.log x := by
  intro ε hε
  obtain ⟨C, hC⟩ := hW (ε / 2) (by positivity)
  have hlogA : ∀ᶠ x : ℕ in atTop, C ≤ ε / 2 * Real.log x :=
    (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < ε / 2)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop C
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hlogA
  refine ⟨x₀, fun x hx H hH hHx => ?_⟩
  have hA := hx₀ x hx
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHx' : (H : ℝ) ≤ x := by exact_mod_cast hHx
  have hlogle : Real.log H ≤ Real.log x := Real.log_le_log hHpos hHx'
  have h1 := hC H hH
  have h2 : ε / 2 * H * Real.log H ≤ ε / 2 * H * Real.log x :=
    mul_le_mul_of_nonneg_left hlogle (by positivity)
  have h3 : C * H ≤ ε / 2 * Real.log x * H := mul_le_mul_of_nonneg_right hA hHpos.le
  calc |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H|
      ≤ ε / 2 * H * Real.log H + C * H := h1
    _ ≤ ε / 2 * H * Real.log x + ε / 2 * Real.log x * H := add_le_add h2 h3
    _ = ε * H * Real.log x := by ring

/-- `varianceAsymp_of_avgPair` (`Backbone.lean`) with `SingSeriesAvgWeakStatement` in place of
`SingSeriesAvgStatement`. The proof is the same except for the singular-series term. -/
theorem varianceAsymp_of_avgPair_weak {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hD : DiagonalStatement) (hW : SingSeriesAvgWeakStatement) (hM : SingSeriesMeanStatement)
    (hP : AvgPairHyp η) : VarianceAsymp η := by
  intro ε hε
  obtain ⟨C₂, hC₂⟩ := hM
  obtain ⟨x₁, hx₁⟩ := hD (ε / 4) (by positivity)
  obtain ⟨x₂, hx₂⟩ := hP (ε / 8) (by positivity)
  obtain ⟨x₄, hx₄⟩ := singSeriesAvg_logx_of_weak hW (ε / 4) (by positivity)
  have h1η : 0 < 1 + η := by linarith
  have h1η' : 1 + η ≠ 0 := h1η.ne'
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η / (1 + η) := ⟨_, rfl⟩
  rw [← hθdef] at hx₂ ⊢
  have hθη : θ * (1 + η) = η := by
    rw [hθdef]
    field_simp
  have hy : 0 < 1 - 2 * θ := by nlinarith
  have hθ1 : θ ≤ 1 := by linarith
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
  have hlogB : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hpow : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (-(1 - 2 * θ)) < c :=
    ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp (hlogB.and hpow)
  refine ⟨max (max x₁ x₂) (max x₃ (max x₄ 1)), ?_⟩
  intro x hx H hH hHx
  have hmax := hx
  simp only [ge_iff_le, max_le_iff] at hmax
  obtain ⟨⟨hxx₁, hxx₂⟩, hxx₃, hxx₄, hx1⟩ := hmax
  obtain ⟨hlog1, hpowx⟩ := hx₃ x hxx₃
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ H := hHpos.le
  have hx0 : (0 : ℝ) ≤ x := hxpos.le
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  -- `H ≤ x`, since `H ≤ x^θ` and `θ ≤ 1`
  have hHxle : H ≤ x := by
    have h1 : (x : ℝ) ^ θ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1r hθ1
    rw [Real.rpow_one] at h1
    exact_mod_cast hHx.trans h1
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
  -- the singular-series main term, now from the weak input
  have p2 : |(x : ℝ) * (2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H)|
      ≤ ε / 4 * H * x * Real.log x := by
    have hu2 : |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H|
        ≤ ε / 4 * H * Real.log x := hx₄ x hxx₄ H hH hHxle
    calc |(x : ℝ) * (2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H)|
        = x * |2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * (singSeries h - 1) + H * Real.log H| := by
          rw [abs_mul, abs_of_nonneg hx0]
      _ ≤ x * (ε / 4 * H * Real.log x) := mul_le_mul_of_nonneg_left hu2 hx0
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

/-- **The backbone with the weak singular-series input.** For `0 < η < 1`, RH (inside
`FNearOne`), the open hypothesis `AvgPairHyp η`, `SingSeriesAvgWeakStatement` (error
`o(H log H)`) and `GoldstonMontgomeryStatement` give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']`
for every `η' ∈ (0, η)`. `DiagonalStatement` and `SingSeriesMeanStatement` are theorems
(runs 12 and 13). -/
theorem fNearOne_of_avgPair_weak (hGM : GoldstonMontgomeryStatement)
    (hW : SingSeriesAvgWeakStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hP : AvgPairHyp η) : ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  hGM η hη0 hη1 (varianceAsymp_of_avgPair_weak hη0 hη1 diagonalStatement_holds hW
    singSeriesMeanStatement_holds hP)

/-! ## 2. The product identity `C₂ ∏_{p>2} (1 + 1/(p(p - 2))) = 1` -/

/-- `∏_{p > 2} (1 + 1/(p(p - 2)))`. By the Euler product this is the sum of `g(d)/d` over odd
squarefree `d` (`tsum_ssgDiv`, `OddSqfree.lean`). -/
noncomputable def twinDual : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))

/-- Each Euler factor: `(1 - 1/(p - 1)²)(1 + 1/(p(p - 2))) = 1` for `p > 2`. -/
theorem twin_factor_mul {p : ℕ} (hp : 2 < p) :
    (1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) = 1 := by
  have h2 : (2 : ℝ) < p := by exact_mod_cast hp
  have ha : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hb : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hc : (p : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have hbc : (p : ℝ) * ((p : ℝ) - 2) ≠ 0 := mul_ne_zero hb hc
  have ha2 : ((p : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [one_sub_div ha2, one_add_div hbc, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero ha2 hbc)]
  ring

/-- `1/(p(p - 2)) ≤ 3/p²` for `p ≥ 3`, so these terms are summable over odd primes. -/
theorem summable_twinDualTerm :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))) := by
  have hs : Summable (fun n : ℕ => 3 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 3
  have hs' : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 3 * (1 / ((p.1 : ℝ)) ^ 2)) :=
    hs.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs'
  · show 0 ≤ 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))
    have h2 : (2 : ℝ) < p.1 := by exact_mod_cast p.2.2
    have hpos : (0 : ℝ) < (p.1 : ℝ) * ((p.1 : ℝ) - 2) := mul_pos (by linarith) (by linarith)
    exact (one_div_pos.mpr hpos).le
  · show 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)) ≤ 3 * (1 / ((p.1 : ℝ)) ^ 2)
    have e : 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)) = ssg p.1 / p.1 := by
      unfold ssg
      rw [div_div]
      congr 1
      ring
    rw [e]
    exact ssg_div_le p.2.2

theorem twinDual_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
  have hn : Summable
      (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ‖1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))‖) := by
    simpa only [Real.norm_eq_abs] using summable_twinDualTerm.abs
  exact multipliable_one_add_of_summable hn

/-- **The product identity**: `C₂ · ∏_{p>2} (1 + 1/(p(p - 2))) = 1`. -/
theorem twinConst_mul_twinDual : twinConst * twinDual = 1 := by
  unfold twinConst twinDual
  have hm : (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        ((1 - 1 / ((p.1 : ℝ) - 1) ^ 2) * (1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))))
      = (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.1 : ℝ) - 1) ^ 2))
        * ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))) := by
    exact twinConst_multipliable.tprod_mul twinDual_multipliable
  rw [← hm]
  have hc : ∀ p : {p : ℕ // p.Prime ∧ 2 < p},
      (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) * (1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))) = 1 :=
    fun p => twin_factor_mul p.2.2
  rw [tprod_congr hc]
  exact tprod_one

/-- `C₂ ≠ 0`, so `log y/(2 C₂)` in `OddSqfreeMertensStatement` makes sense. -/
theorem twinConst_ne_zero : twinConst ≠ 0 := by
  intro h
  have := twinConst_mul_twinDual
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- `∏_{p>2} (1 + 1/(p(p - 2))) > 0`, as the exponential of the convergent sum of the logarithms. -/
theorem twinDual_pos : 0 < twinDual := by
  unfold twinDual
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p},
      0 < 1 + 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)) := by
    intro p
    have h2 : (2 : ℝ) < p.1 := by exact_mod_cast p.2.2
    have h0 : (0 : ℝ) < 1 / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)) :=
      one_div_pos.mpr (mul_pos (by linarith) (by linarith))
    linarith
  rw [← Real.rexp_tsum_eq_tprod hpos
    (Real.summable_log_one_add_of_summable summable_twinDualTerm)]
  exact Real.exp_pos _

/-- `C₂ = 1/∏_{p>2} (1 + 1/(p(p - 2)))`. -/
theorem twinConst_eq_inv : twinConst = 1 / twinDual := by
  have h := twinConst_mul_twinDual
  have hD : twinDual ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  rw [eq_div_iff hD, h]

/-- `C₂ > 0`: the twin prime constant is positive. -/
theorem twinConst_pos : 0 < twinConst := by
  rw [twinConst_eq_inv]
  exact one_div_pos.mpr twinDual_pos

/-! ## 3. The exact Fejér step -/

/-- `d_t = ∏_{p∈t} p`. -/
def primeProd (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

theorem primeProd_pos {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) : 0 < primeProd t :=
  Finset.prod_pos (fun p hp => (ht p hp).1.pos)

/-- For a set `t` of odd primes and `h ≠ 0`: `h` is even with `t ⊆ P(h)` iff `2 d_t ∣ h`. -/
theorem even_and_subset_iff {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) {h : ℕ}
    (hh : h ≠ 0) : (2 ∣ h ∧ t ⊆ oddPrimeFactors h) ↔ 2 * primeProd t ∣ h := by
  have hcop : Nat.Coprime 2 (primeProd t) := by
    have hp2 : ∀ p ∈ t, Nat.Coprime 2 p := fun p hp =>
      (Nat.coprime_primes Nat.prime_two (ht p hp).1).mpr (by have := (ht p hp).2; omega)
    unfold primeProd
    exact Nat.Coprime.prod_right hp2
  constructor
  · rintro ⟨h2, hsub⟩
    have hd : primeProd t ∣ h := by
      unfold primeProd
      apply Finset.prod_primes_dvd
      · intro p hp
        exact (ht p hp).1.prime
      · intro p hp
        have hp' := hsub hp
        unfold oddPrimeFactors at hp'
        rw [Finset.mem_filter, Nat.mem_primeFactors] at hp'
        exact hp'.1.2.1
    exact hcop.mul_dvd_of_dvd_of_dvd h2 hd
  · intro hd
    refine ⟨Nat.dvd_trans (Nat.dvd_mul_right 2 _) hd, ?_⟩
    intro p hp
    unfold oddPrimeFactors
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨(ht p hp).1, ?_, hh⟩, (ht p hp).2⟩
    have hp1 : p ∣ primeProd t := by
      unfold primeProd
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    exact Nat.dvd_trans (Nat.dvd_trans hp1 (Nat.dvd_mul_left _ 2)) hd

/-- `2 ∑_{k=1}^{K} k = K(K + 1)`. -/
theorem two_mul_sum_Icc_id (K : ℕ) :
    2 * ∑ k ∈ Icc 1 K, (k : ℝ) = (K : ℝ) * ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    push_cast
    ring

/-- `∑_{1≤h<H, q∣h} (H - h) = H K - q K(K + 1)/2` with `K = ⌊(H - 1)/q⌋`. -/
theorem sum_Ico_dvd (H q : ℕ) (hq : 0 < q) :
    ∑ h ∈ Ico 1 H, (if q ∣ h then (H : ℝ) - h else 0)
      = (H : ℝ) * (((H - 1) / q : ℕ) : ℝ)
        - (q : ℝ) * ((((H - 1) / q : ℕ) : ℝ) * ((((H - 1) / q : ℕ) : ℝ) + 1)) / 2 := by
  set K := (H - 1) / q with hK
  rw [← Finset.sum_filter]
  have hbij : ∑ h ∈ (Ico 1 H).filter (fun h => q ∣ h), ((H : ℝ) - h)
      = ∑ k ∈ Icc 1 K, ((H : ℝ) - q * k) := by
    apply Finset.sum_nbij' (fun h => h / q) (fun k => q * k)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Ico] at hh
      simp only [Finset.mem_Icc]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hh
      have hpos : 0 < h / q := Nat.div_pos (Nat.le_of_dvd (by omega) h3) hq
      have hle : h / q ≤ (H - 1) / q := Nat.div_le_div_right (by omega)
      exact ⟨hpos, hle⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hqK : q * K ≤ H - 1 := Nat.mul_div_le (H - 1) q
      have hqk : q * k ≤ q * K := Nat.mul_le_mul_left q hk.2
      have hpos : 0 < q * k := Nat.mul_pos hq (by omega)
      exact ⟨⟨by omega, by omega⟩, Nat.dvd_mul_right q k⟩
    · intro h hh
      simp only [Finset.mem_filter] at hh
      exact Nat.mul_div_cancel' hh.2
    · intro k _
      exact Nat.mul_div_cancel_left k hq
    · intro h hh
      simp only [Finset.mem_filter] at hh
      have hm : q * (h / q) = h := Nat.mul_div_cancel' hh.2
      have hmR : (q : ℝ) * ((h / q : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hm
      show (H : ℝ) - (h : ℝ) = (H : ℝ) - (q : ℝ) * ((h / q : ℕ) : ℝ)
      rw [hmR]
  rw [hbij]
  have e1 : ∑ k ∈ Icc 1 K, ((H : ℝ) - q * k) = (K : ℝ) * H - q * ∑ k ∈ Icc 1 K, (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
  have e2 := two_mul_sum_Icc_id K
  have e3 : ∑ k ∈ Icc 1 K, (k : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by linarith
  rw [e1, e3]
  ring

/-- `K_t = ⌊(H - 1)/(2 d_t)⌋`, the number of multiples of `2 d_t` in `[1, H)`. -/
def fejerK (H : ℕ) (t : Finset ℕ) : ℕ := (H - 1) / (2 * primeProd t)

/-- For a set `t` of odd primes:
`∑_{1≤h<H, h even, t ⊆ P(h)} (H - h) = H K_t - d_t K_t (K_t + 1)`. -/
theorem inner_fejer (H : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    ∑ h ∈ Ico 1 H, (if (2 ∣ h ∧ t ⊆ oddPrimeFactors h) then (H : ℝ) - h else 0)
      = (H : ℝ) * (fejerK H t : ℝ)
        - (primeProd t : ℝ) * ((fejerK H t : ℝ) * ((fejerK H t : ℝ) + 1)) := by
  have hd : 0 < primeProd t := primeProd_pos ht
  have hq : 0 < 2 * primeProd t := by omega
  have hcongr : ∑ h ∈ Ico 1 H, (if (2 ∣ h ∧ t ⊆ oddPrimeFactors h) then (H : ℝ) - h else 0)
      = ∑ h ∈ Ico 1 H, (if 2 * primeProd t ∣ h then (H : ℝ) - h else 0) := by
    apply Finset.sum_congr rfl
    intro h hh
    have hh0 : h ≠ 0 := by
      rw [Finset.mem_Ico] at hh
      omega
    have hiff := even_and_subset_iff ht hh0
    by_cases hc : 2 * primeProd t ∣ h
    · rw [if_pos hc, if_pos (hiff.mpr hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.mp h'))]
  rw [hcongr, sum_Ico_dvd H (2 * primeProd t) hq]
  unfold fejerK
  push_cast
  ring

/-- For even `h ∈ [1, H)`, `𝔖(h) = 2 C₂ ∑_{t ⊆ Q_H, t ⊆ P(h)} ∏_{p∈t} g(p)`. -/
theorem singSeries_even_eq {h H : ℕ} (hh : h ∈ Ico 1 H) (he : 2 ∣ h) :
    singSeries h = 2 * twinConst * ∑ t ∈ (oddPrimesBelow H).powerset,
      (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0) := by
  have h1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
  have hodd : ¬ (h = 0 ∨ h % 2 = 1) := by omega
  unfold singSeries
  rw [if_neg hodd]
  have he' : ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      = ∏ p ∈ oddPrimeFactors h, (1 + ssg p) :=
    Finset.prod_congr rfl (fun p hp => oddFactor_eq (Finset.mem_filter.mp hp).2)
  rw [he', prod_one_add_powerset]
  congr 1
  exact sum_powerset_oddPrimeFactors hh _

/-- **The exact Fejér step.** For every `H`,
`∑_{1≤h<H} (H - h) 𝔖(h) = 2 C₂ ∑_{t ⊆ Q_H} (∏_{p∈t} g(p)) (H K_t - d_t K_t (K_t + 1))`,
with `Q_H` the odd primes below `H`, `g(p) = 1/(p - 2)`, `d_t = ∏_{p∈t} p` and
`K_t = ⌊(H - 1)/(2 d_t)⌋`. Terms with `2 d_t ≥ H` vanish (`K_t = 0`). -/
theorem sum_weighted_singSeries_eq (H : ℕ) :
    ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * singSeries h
      = 2 * twinConst * ∑ t ∈ (oddPrimesBelow H).powerset, (∏ p ∈ t, ssg p) *
          ((H : ℝ) * (fejerK H t : ℝ)
            - (primeProd t : ℝ) * ((fejerK H t : ℝ) * ((fejerK H t : ℝ) + 1))) := by
  have hQ : ∀ t ∈ (oddPrimesBelow H).powerset, ∀ p ∈ t, p.Prime ∧ 2 < p := by
    intro t ht p hp
    rw [Finset.mem_powerset] at ht
    have hp' := ht hp
    unfold oddPrimesBelow at hp'
    rw [Finset.mem_filter] at hp'
    exact hp'.2
  have step1 : ∀ h ∈ Ico 1 H, ((H : ℝ) - h) * singSeries h
      = 2 * twinConst * ∑ t ∈ (oddPrimesBelow H).powerset, (∏ p ∈ t, ssg p) *
          (if (2 ∣ h ∧ t ⊆ oddPrimeFactors h) then (H : ℝ) - h else 0) := by
    intro h hh
    by_cases he : 2 ∣ h
    · rw [singSeries_even_eq hh he]
      have hsum : ∑ t ∈ (oddPrimesBelow H).powerset, (∏ p ∈ t, ssg p) *
            (if (2 ∣ h ∧ t ⊆ oddPrimeFactors h) then (H : ℝ) - h else 0)
          = ((H : ℝ) - h) * ∑ t ∈ (oddPrimesBelow H).powerset,
            (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        by_cases hs : t ⊆ oddPrimeFactors h
        · rw [if_pos hs, if_pos ⟨he, hs⟩]
          ring
        · rw [if_neg hs, if_neg (fun hc => hs hc.2)]
          ring
      rw [hsum]
      ring
    · have hodd : singSeries h = 0 := singSeries_odd (Nat.odd_iff.mpr (by omega))
      have hsum : ∑ t ∈ (oddPrimesBelow H).powerset, (∏ p ∈ t, ssg p) *
            (if (2 ∣ h ∧ t ⊆ oddPrimeFactors h) then (H : ℝ) - h else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        rw [if_neg (fun hc => he hc.1), mul_zero]
      rw [hodd, hsum]
      ring
  rw [Finset.sum_congr rfl step1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum, inner_fejer H t (hQ t ht)]

/-- The closed form: `H K - d K(K + 1) = H²/(4d) - H/2 + d φ(1 - φ)` with `φ = H/(2d) - K`, an
identity in arbitrary reals with `d ≠ 0`. Not formalized here: for integers `H ≥ 1`, `d ≥ 1` and
`K = ⌊(H - 1)/(2d)⌋` one has `0 < φ ≤ 1`, so the last term lies in `[0, d/4]`. -/
theorem fejer_closed_form (H d K : ℝ) (hd : d ≠ 0) :
    H * K - d * (K * (K + 1))
      = H ^ 2 / (4 * d) - H / 2 + d * ((H / (2 * d) - K) * (1 - (H / (2 * d) - K))) := by
  field_simp
  ring

/-! ## 4. What is left, as statements -/

open Classical in
/-- `g(d) = ∏_{p∣d} 1/(p - 2)` for odd squarefree `d`, and `0` otherwise. -/
noncomputable def ssgD (d : ℕ) : ℝ :=
  if Squarefree d ∧ ¬ 2 ∣ d then ∏ p ∈ d.primeFactors, ssg p else 0

/-- STATEMENT of a Mertens-type estimate (classical; not proved here):
`∑_{d≤y, d odd squarefree} g(d) = log y/(2 C₂) + O(1)`. Numerically the difference tends to
`(γ + log 2)/(2 C₂) ≈ 0.9621`. It follows from `d g(d) = (1 ⋆ k)(d)` for a multiplicative `k`
with `∑ |k(e)| e^{-σ} < ∞` for `σ > 1/2` and `∑_e k(e)/e = 1/(2 C₂)`, plus
`∑_{m≤z} 1/m = log z + O(1)`; it does not need Mertens' theorems on primes. The weaker form with
error `o(log y)` is proved in `OddSqfree.lean` (`oddSqfreeMertensWeak_holds`); this `O(1)` form is
not. -/
def OddSqfreeMertensStatement : Prop :=
  ∃ C : ℝ, ∀ y : ℕ, 1 ≤ y →
    |∑ d ∈ Icc 1 y, ssgD d - Real.log y / (2 * twinConst)| ≤ C

/-- STATEMENT of the remaining derivation (run 14, unverified in Lean): from the Mertens-type
estimate one gets `SingSeriesAvgStatement`, using `sum_weighted_singSeries_eq`, the reindexing of
`t ⊆ Q_H` with `d_t ≤ (H - 1)/2` as odd squarefree `d ≤ (H - 1)/2` (terms with larger `d_t`
vanish), `fejer_closed_form`, the Euler-product identity `∑_d g(d)/d = ∏_{p>2}(1 + 1/(p(p - 2)))`
(proved in run 15, `tsum_ssgDiv`) with `twinConst_mul_twinDual`, the tail `∑_{d>D} g(d)/d = 1/(2 C₂ D) + O(1/D)` by partial summation,
and `∑_{d≤D} g(d) d = O(D)`. Caveat: both sides are true, so as a `Prop` this follows from
`SingSeriesAvgStatement` alone; it records the intended route, and only a proof through these
steps means anything. -/
def MertensToAvgStatement : Prop :=
  OddSqfreeMertensStatement → SingSeriesAvgStatement

end MPCClean

#print axioms MPCClean.singSeriesAvgWeak_of_strong
#print axioms MPCClean.singSeriesAvg_logx_of_weak
#print axioms MPCClean.varianceAsymp_of_avgPair_weak
#print axioms MPCClean.fNearOne_of_avgPair_weak
#print axioms MPCClean.twin_factor_mul
#print axioms MPCClean.summable_twinDualTerm
#print axioms MPCClean.twinDual_multipliable
#print axioms MPCClean.twinConst_mul_twinDual
#print axioms MPCClean.twinConst_ne_zero
#print axioms MPCClean.twinDual_pos
#print axioms MPCClean.twinConst_eq_inv
#print axioms MPCClean.twinConst_pos
#print axioms MPCClean.even_and_subset_iff
#print axioms MPCClean.two_mul_sum_Icc_id
#print axioms MPCClean.sum_Ico_dvd
#print axioms MPCClean.inner_fejer
#print axioms MPCClean.singSeries_even_eq
#print axioms MPCClean.sum_weighted_singSeries_eq
#print axioms MPCClean.fejer_closed_form
