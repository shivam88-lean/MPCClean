import Mathlib
import MPCClean.HLError

/-!
# Angle 16 (run 64): the converse of the backbone, step 1

The backbone (`fNearOne_of_avgPairHyp`, `SVAssembly.lean`) proves, for `0 < η < 1`,
`AvgPairHyp η → FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`, with RH inside `FNearOne`. Its first
link is elementary: `AvgPairHyp η → VarianceAsymp η` (`varianceAsymp_of_avgPair_weak`,
`SingSeriesAvg.lean`), by the exact L5 identity `primeVar_eq`, the diagonal
`∑_{m≤x} (Λ(m) - 1)² ~ x log x`, the singular-series average
`2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) = -H log H + o(H log H)` and `∑_{h<H} |𝔖(h)| = O(H)`.

* `avgPairHyp_of_varianceAsymp`: the same identity read the other way. For `0 < η < 1`, with no
  hypothesis about `ζ`, `VarianceAsymp η → AvgPairHyp η`. The three arithmetic inputs are
  theorems (`diagonalStatement_holds`, `singSeriesAvgWeak_holds`,
  `singSeriesMeanStatement_holds`), so nothing is assumed.
* `varianceAsymp_iff_avgPairHyp`: so `VarianceAsymp η ↔ AvgPairHyp η` for `0 < η < 1`. Pointwise in
  `x`, the short-interval variance asymptotic for all `1 ≤ H ≤ x^(η/(1+η))` and the averaged
  prime-pair bound are the same statement.
* `GMDirectStatement` (a STATEMENT, not proved): the direct direction of Goldston–Montgomery
  (1987) in the discrete fixed-`H` form used here: under RH, `F ≈ 1` on `[1, 1 + η]` gives
  `VarianceAsymp η'` for every `η' ∈ (0, η)`. Plausibly true (run 64 review), along this route:
  Goldston's notes (arXiv math/0412313), Theorem 7 part 1 with `B₂ = 1` and `B₁ = 1/(1 + η'')`,
  `η' < η'' < η` (`F ≈ 1` for `X^(B₁)(log X)^(-3) ≤ T ≤ X(log X)³` gives eq. (9.1) for
  `X^(-1) ≤ δ ≤ X^(-B₁)`); Montgomery's theorem for `α` slightly below `1`, for the end
  `X ≤ T ≤ X(log X)³` that `FNearOne 1 (1 + η)` does not cover (a theorem under RH, stated here only
  as `MontgomerySmallAlphaStatement`); a restricted-range Saffari–Vaughan step from relative to
  fixed intervals, eq. (9.1) to eq. (9.3) (Goldston states it only for the full range
  `1 ≤ h ≤ X^(1-ε)`, so this form is not in the source); and a continuous-to-discrete step. The
  proved `DiscreteToContStatement` and `SaffariVaughanStatement` go the other way and cannot be
  reused. If the statement were false, the two theorems below that take it would be vacuous.
* `avgPairHyp_of_fNearOne` and `exists_avgPairHyp_iff_exists_fNearOne`: GIVEN `GMDirectStatement`,
  under RH, `FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`, so `AvgPairHyp η`
  holds for some `η ∈ (0, 1)` exactly when SPC holds on some `[1, 1 + η]`, `η ∈ (0, 1)`, in the
  uniform-limit form `FNearOne`. For a fixed `η` there is a loss each way: `AvgPairHyp η` gives
  `F ≈ 1` on `[1, 1 + η']`, which gives `AvgPairHyp η''`, with `η'' < η' < η`. Goldston–Montgomery
  relate `F` to the short-interval variance of primes; the passage to prime pairs is the elementary
  L5 identity.

Everything here is classical: the variance–pair identity goes back to Montgomery (1973), Bolanz
(1987) and Goldston–Montgomery (1987), and is used by Montgomery–Soundararajan (2004); the direct
direction is Goldston–Montgomery's, with Montgomery's `α < 1` theorem as an input. It is formalized,
not new, and it says nothing on whether either side holds.
-/

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- **The variance asymptotic gives the averaged prime-pair bound.** For `0 < η < 1`, with no
hypothesis about `ζ`, `VarianceAsymp η → AvgPairHyp η`: the identity of
`varianceAsymp_of_avgPair_weak` read the other way. -/
theorem avgPairHyp_of_varianceAsymp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hVar : VarianceAsymp η) : AvgPairHyp η := by
  have hD := diagonalStatement_holds
  have hW := singSeriesAvgWeak_holds
  have hM := singSeriesMeanStatement_holds
  intro ε hε
  obtain ⟨C₂, hC₂⟩ := hM
  obtain ⟨x₁, hx₁⟩ := hD (ε / 4) (by positivity)
  obtain ⟨x₂, hx₂⟩ := hVar (ε / 4) (by positivity)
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
  -- the variance asymptotic
  have p4 : |primeVar x H - H * x * Real.log (x / H)| ≤ ε / 4 * H * x * Real.log x :=
    hx₂ x hxx₂ H hH hHx
  have q1 := abs_le.mp p1
  have q2 := abs_le.mp p2
  have q3 := abs_le.mp p3
  have q4 := abs_le.mp p4
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hnn : 0 ≤ ε * H * x * Real.log x :=
    mul_nonneg (mul_nonneg (mul_nonneg hε.le hH0) hx0) hlogx0
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, hV, hnn]

/-- For `0 < η < 1`, with no hypothesis about `ζ`, the short-interval variance asymptotic and the
averaged prime-pair bound are equivalent: `VarianceAsymp η ↔ AvgPairHyp η`. -/
theorem varianceAsymp_iff_avgPairHyp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    VarianceAsymp η ↔ AvgPairHyp η :=
  ⟨avgPairHyp_of_varianceAsymp hη0 hη1,
    varianceAsymp_of_avgPair_weak hη0 hη1 diagonalStatement_holds singSeriesAvgWeak_holds
      singSeriesMeanStatement_holds⟩

/-- STATEMENT of the direct direction of Goldston–Montgomery (1987) in the discrete fixed-`H` form
used here: for `0 < η < 1`, under RH, `F ≈ 1` on `[1, 1 + η]` gives `VarianceAsymp η'` for every
`η' ∈ (0, η)`. Plausibly true, through Goldston's notes (arXiv math/0412313), Theorem 7 part 1
with `B₂ = 1`, Montgomery's theorem for `α` slightly below `1`, a restricted-range
relative-to-fixed Saffari–Vaughan step (eq. (9.1) to eq. (9.3); not in the source, which states
only the full range) and a continuous-to-discrete step. Not proved here; run 69 derives it from
`GMThm7DirectStatement` and `MontgomerySmallAlphaStatement` (`gmDirect_of_known`,
`SVWindow.lean`). -/
def GMDirectStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → RiemannHypothesis → FNearOne 1 (1 + η) →
    ∀ η' ∈ Set.Ioo 0 η, VarianceAsymp η'

/-- **The converse of the backbone, from `GMDirectStatement`**: for `0 < η < 1`, under RH,
`FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne (hGD : GMDirectStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' := by
  intro η' hη'
  exact avgPairHyp_of_varianceAsymp hη'.1 (lt_trans hη'.2 hη1) (hGD η hη0 hη1 hRH hF η' hη')

/-- **The reduction is tight, given `GMDirectStatement`** (unproved): under RH, `AvgPairHyp η` holds
for some `η ∈ (0, 1)` if and only if `F ≈ 1` holds on `[1, 1 + η]` for some `η ∈ (0, 1)`. The
forward direction is the proved backbone `fNearOne_of_avgPairHyp`; only the backward direction uses
`GMDirectStatement`. For a fixed `η` there is a loss each way. -/
theorem exists_avgPairHyp_iff_exists_fNearOne (hGD : GMDirectStatement)
    (hRH : RiemannHypothesis) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, AvgPairHyp η) ↔ (∃ η ∈ Set.Ioo (0 : ℝ) 1, FNearOne 1 (1 + η)) := by
  constructor
  · rintro ⟨η, ⟨h0, h1⟩, hP⟩
    exact ⟨η / 2, ⟨by linarith, by linarith⟩,
      fNearOne_of_avgPairHyp h0 h1 hP (η / 2) ⟨by linarith, by linarith⟩⟩
  · rintro ⟨η, ⟨h0, h1⟩, hF⟩
    exact ⟨η / 2, ⟨by linarith, by linarith⟩,
      avgPairHyp_of_fNearOne hGD h0 h1 hRH hF (η / 2) ⟨by linarith, by linarith⟩⟩

end MPCClean

#print axioms MPCClean.avgPairHyp_of_varianceAsymp
#print axioms MPCClean.varianceAsymp_iff_avgPairHyp
#print axioms MPCClean.avgPairHyp_of_fNearOne
#print axioms MPCClean.exists_avgPairHyp_iff_exists_fNearOne
