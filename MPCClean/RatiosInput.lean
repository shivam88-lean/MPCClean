import Mathlib
import MPCClean.MontgomeryLink
import MPCClean.AtomTarget

/-!
# The L-functions ratios conjecture as a conditional input (run 76, angle 17)

Angle 17 asks which ratios statement would give `F ≈ 1` past `α = 1`, and how strong it is.

## The source statement

Conrey–Snaith, "Applications of the L-functions ratios conjectures" (Proc. LMS 2007,
arXiv math/0509480), Theorem 2.5 (eq. 2.12), derive from the Conrey–Farmer–Zirnbauer ratios
conjecture (their Conjecture 2.1) the formula, with `s = 1/2 + it`,

`∫₀ᵀ (ζ'/ζ)(s + α) (ζ'/ζ)(1 − s + β) dt = ∫₀ᵀ ((ζ'/ζ)'(1 + α + β)
   + (t/2π)^(−α−β) ζ(1 + α + β) ζ(1 − α − β) A(α + β) − Σ_p (log p / (p^(1+α+β) − 1))²) dt
   + O(T^(1/2+ε))`,

`A(z) = ∏_p (1 − p^(−1−z))(1 − 2/p + p^(−1−z)) / (1 − 1/p)²`, for `1/log T ≪ Re α, Re β < 1/4`;
the condition `Im α, Im β ≪ T^(1−ε)` is not in Theorem 2.5 itself but inherited from the shift
conditions (2.11) of Conjecture 2.1. Conrey–Snaith assume RH throughout. Their §4 (Theorem 4.1)
derives the pair correlation of the zeros with all lower-order terms (Bogomolny–Keating's
formula) for fixed test functions holomorphic in `|Im z| < 2`, placing the contours at
`1/2 + 1/log T < a` (eq. 4.2). The formula was read through a text extraction of the PDF, garbled
in places; check it against the paper before relying on a constant.

`RatiosLogDerivStatement` is that formula under RH, in a form no stronger than Conrey–Snaith's:
real parts in `[c₀/log T, 1/4 − ε]`, imaginary parts at most `T^(1−ε)`, error `C T^(1/2+ε)`.

That the ratios conjecture gives pair correlation is known: Farmer (IMRN 1995, arXiv
math/9412220) conjectured the 2/2 ratio at shifts `≍ 1/log T` with error `o(T)` and showed that it
gives Montgomery's conjecture in the integral form (his "GUE2") through the Goldston–Gonek formula;
Conrey–Snaith credit Farmer with the leading-order terms, and Conrey–Keating (arXiv 1604.06124)
describe Conrey–Snaith's §4 as a rigorous derivation of a precise form of pair correlation from a
uniform ratios conjecture. Goldston–Gonek–Montgomery (Crelle 537, 2001) connect the mean square of
`ζ'/ζ` on `Re s = 1/2 + a/log T` to pair correlation and primes in short intervals.

## A sufficient sup-norm form

`RatiosScaleStatement` keeps what Montgomery's route to the pointwise `F(α)` uses: both real parts
equal to `c/log T`, imaginary parts at most `(log T)^A`, and a sup error `o(T log T)`. It is
quantified over all `c > 0` and all `A` for convenience; the sketch below uses one `c` and one
`A > 1`. It follows from `RatiosLogDerivStatement` (`ratiosScale_of_logDeriv`, Lean-checked here).
It is sufficient, not the least input: what the sketch needs is only that the error, integrated
against the kernel below, is `o(T log T)`, and that integral is `F(α) T log T` itself; for the
integral form of PCC much less suffices (Farmer's real shifts with error `o(T log² T)` at the
`ζ'/ζ` level).

Sketch (paper, not formalized): with `x = T^α`, `F(α) T log T` is, up to `O(log³ T)`,
`∫₀ᵀ |A(t)|² dt` with `A(t) = Σ_γ x^(iγ) 2/(1 + (t − γ)²)`. By the residue theorem on the strip
`|Re z − 1/2| ≤ c/log T` and the functional equation, `A = R + L + D`: `R` and `L` are
vertical-line integrals of `ζ'/ζ(1/2 + u + it) x^u k(u)` and of `ζ'/ζ(1/2 + u − it) x^(−u) k(u)`
on `Re u = c/log T`, with `k(u) = 2/(1 − u²)` an `L¹` kernel, and `D` collects the digamma terms
(about `x^(−1) log(t/2π)`) and the pole of `ζ` at `1`. In `|A|²`, `|R|²` and `|L|²` are ratio
integrals in the box; `R L̄` is a same-sign average `∫₀ᵀ ζ'/ζ(1/2 + u₁ + it) ζ'/ζ(1/2 + u₂ + it) dt`,
small under RH by a shift to `Re z = 2` (the Dirichlet series has no constant term; the poles at
`z = 1 − u_j` leave residues `−ζ'/ζ(1 ± (u₂ − u₁))`, of size about `1/|Im(u₁ − u₂)|`, integrable
against `k ⊗ k`; the horizontal edges are bounded by `|ζ'/ζ| ≪ log² T` at distance `≥ c/log T`
from the line); `R D̄`, `L D̄` and `|D|²` need first moments of `ζ'/ζ` and are harmless. The weights
`x^(u₁+ū₂) k(u₁) k̄(u₂)` have `L¹` norm at most `e^(2cα)‖k‖₁²`, so a sup error `o(T log T)` over the
box gives `F(α)` to `o(1)`, uniformly for bounded `α`. The main term has to be evaluated, and the
tail `|Im u| > (log T)^A` needs a mean-square bound for `ζ'/ζ` near the line. That derivation is
`RatiosScaleToFNearOneStatement`; the pointwise form with this precision is not in the sources
read, and it is not proved here.

## What the file proves (all elementary)

* `ratiosScale_of_logDeriv`: Conrey–Snaith's form implies the scale form.
* `csArith_factor_eq`: each Euler factor is `1 − (p^(−1−z) − p^(−1))² / (1 − p^(−1))²`, so the factor
  is `1` at `z = 0` (`csArith_factor_zero`, `csArith_zero`) and differs from `1` by
  `O(p^(−2 + 2 max(0, −Re z)))`: a check that `csArith` is typed as in the paper.
* `spc_of_ratiosScale`, `avgPairHyp_of_ratiosScale`, `avgPairHyp_of_ratios`,
  `atomTargetHolds_of_ratios`: with the stated derivation, the ratios input gives SPC, hence
  `AvgPairHyp η` for every `η ∈ (0, 1)` (through `avgPairHyp_of_fNearOne_full`, which also needs
  `MontgomeryFullStatement`) and angle 9's atom target, which the Alternative Hypothesis fails.
  `RatiosScaleToFNearOneStatement` is an implication between open statements (it holds if SPC
  holds or if the scale form fails), so these compositions are modus ponens on it.

## Strength (paper, run 76 notes)

The scale form is itself a pair-correlation statement for the zeros: with `a = c/log T`,
`∫₀ᵀ (ζ'/ζ)(1/2 + a + iv + it)(ζ'/ζ)(1/2 + a + iw − it) dt` is, up to the mean terms,
`2π Σ_{γ,γ'} 1/(2a + i(v + w) − i(γ − γ'))` over ordinates `γ, γ'` of both signs, about
`T log² T · ∫₀^∞ F(α) e^(−(2c + iξ)α) dα` with `ξ = (v + w) log T`. SPC gives it only to
`o(T log² T)`; the scale form pins it to `o(T log T)`, lower-order (Bogomolny–Keating-level)
information, over pair distances up to `(log T)^A`. So it is PCC strengthened, not weakened, and
Conrey–Snaith's form is stronger still (a power saving). It gives no route past the core barrier:
it assumes on the zeros side more than `AvgPairHyp η` asks on the prime side.
-/

open Filter

namespace MPCClean

/-- `∫₀ᵀ (ζ'/ζ)(1/2 + a + it) · (ζ'/ζ)(1/2 + b − it) dt`, the averaged product of logarithmic
derivatives in Conrey–Snaith's Theorem 2.5 (with `s = 1/2 + it`). -/
noncomputable def ratioLogDerivAvg (T : ℝ) (a b : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T,
    logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)

/-- Conrey–Snaith's arithmetic factor in Theorem 2.5, as a function of `z = α + β`:
`A(z) = ∏_p (1 − p^(−1−z))(1 − 2/p + p^(−1−z)) / (1 − 1/p)²`. Each factor is
`1 + O(p^(−2+2 max(0, −Re z)))`, so the product converges absolutely for `Re z > −1/2`. -/
noncomputable def csArith (z : ℂ) : ℂ :=
  ∏' p : Nat.Primes,
    ((1 - ((p : ℕ) : ℂ) ^ (-(1 + z))) * (1 - 2 / ((p : ℕ) : ℂ) + ((p : ℕ) : ℂ) ^ (-(1 + z)))
      / (1 - 1 / ((p : ℕ) : ℂ)) ^ 2)

/-- The prime sum in Conrey–Snaith's Theorem 2.5: `Σ_p (log p)² / (p^(1+z) − 1)²`. It is
`(ζ'/ζ)'(1 + z) − Σ_n Λ(n)² n^(−1−z)`, the part of `(ζ'/ζ)'` that the diagonal does not see. -/
noncomputable def csPrimeSum (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, ((Real.log (p : ℕ) : ℝ) : ℂ) ^ 2 / (((p : ℕ) : ℂ) ^ (1 + z) - 1) ^ 2

/-- The integrand of Conrey–Snaith's main term in Theorem 2.5, at height `t`:
`(ζ'/ζ)'(1 + a + b) + (t/2π)^(−a−b) ζ(1 + a + b) ζ(1 − a − b) A(a + b) − Σ_p (log p/(p^(1+a+b) − 1))²`. -/
noncomputable def csDensity (a b : ℂ) (t : ℝ) : ℂ :=
  deriv (logDeriv riemannZeta) (1 + a + b)
    + ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (-(a + b)) * riemannZeta (1 + a + b) *
        riemannZeta (1 - a - b) * csArith (a + b)
    - csPrimeSum (a + b)

/-- STATEMENT of a consequence of the ratios conjecture (Conrey–Snaith 2007, Theorem 2.5, from
Conrey–Farmer–Zirnbauer's Conjecture 2.1): under RH, for every `c₀ > 0` and `ε > 0`, uniformly for
`c₀/log T ≤ Re a, Re b ≤ 1/4 − ε` and `|Im a|, |Im b| ≤ T^(1−ε)`, the averaged product of
logarithmic derivatives equals Conrey–Snaith's main term up to `C T^(1/2+ε)`. Open: the ratios
conjecture is not proved. This form is no stronger than Conrey–Snaith's (it fixes the constant in
`Im ≪ T^(1−ε)`, a condition inherited from their (2.11), at `1`, and keeps the real parts `ε` below
`1/4`). RH is a hypothesis, as in Conrey–Snaith; it also keeps `logDeriv` away from junk values
at zeros off the line. -/
def RatiosLogDerivStatement : Prop :=
  RiemannHypothesis →
    ∀ c₀ > 0, ∀ ε > 0, ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ a b : ℂ,
      c₀ / Real.log T ≤ a.re → a.re ≤ 1 / 4 - ε →
      c₀ / Real.log T ≤ b.re → b.re ≤ 1 / 4 - ε →
      |a.im| ≤ T ^ (1 - ε) → |b.im| ≤ T ^ (1 - ε) →
        ‖ratioLogDerivAvg T a b - ∫ t in (0 : ℝ)..T, csDensity a b t‖ ≤ C * T ^ (1 / 2 + ε)

/-- The shift `c/log T + iv` at the mean-spacing scale. -/
noncomputable def scaleShift (c T v : ℝ) : ℂ :=
  ((c / Real.log T : ℝ) : ℂ) + (v : ℂ) * Complex.I

theorem scaleShift_re (c T v : ℝ) : (scaleShift c T v).re = c / Real.log T := by
  unfold scaleShift
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem scaleShift_im (c T v : ℝ) : (scaleShift c T v).im = v := by
  unfold scaleShift
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- A sufficient sup-norm form of the ratios input for Montgomery's route to the pointwise `F(α)`
(run 76; not the least input, see the file header): under RH, for every `c > 0`, `A` and `ε > 0`,
for large `T`, at the shifts `c/log T + iv`, `c/log T + iw` with `|v|, |w| ≤ (log T)^A`, the
averaged product of logarithmic derivatives equals Conrey–Snaith's main term up to `ε T log T`.
Open; stronger than SPC at face value (file header, Strength). -/
def RatiosScaleStatement : Prop :=
  RiemannHypothesis →
    ∀ c > 0, ∀ A : ℝ, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ v w : ℝ,
      |v| ≤ Real.log T ^ A → |w| ≤ Real.log T ^ A →
        ‖ratioLogDerivAvg T (scaleShift c T v) (scaleShift c T w)
            - ∫ t in (0 : ℝ)..T, csDensity (scaleShift c T v) (scaleShift c T w) t‖
          ≤ ε * T * Real.log T

/-- For large `T`: `c/log T ≤ 1/4 − 1/8`, `(log T)^A ≤ T^(1 − 1/8)` and
`C T^(1/2 + 1/8) ≤ ε T log T`. -/
theorem eventually_ratio_scale (c A C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, c / Real.log T ≤ 1 / 4 - 1 / 8 ∧ Real.log T ^ A ≤ T ^ (1 - 1 / 8 : ℝ) ∧
      C * T ^ (1 / 2 + 1 / 8 : ℝ) ≤ ε * T * Real.log T := by
  have h1 : Tendsto (fun T : ℝ => c / Real.log T) atTop (nhds 0) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (nhds c)).div_atTop
      Real.tendsto_log_atTop
  have h1' := h1.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 4 - 1 / 8 by norm_num))
  have h2 := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 - 1 / 8 by norm_num)).bound
    one_pos
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).eventually_ge_atTop (|C| / ε)
  filter_upwards [h1', h2, h3, eventually_ge_atTop (Real.exp 1)] with T hT1 hT2 hT3 hTe
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hl1 : 1 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 1) hTe
    rwa [Real.log_exp] at h
  have hl0 : 0 ≤ Real.log T := by linarith
  refine ⟨hT1, ?_, ?_⟩
  · simp only [Real.norm_eq_abs, one_mul] at hT2
    rw [abs_of_nonneg (Real.rpow_nonneg hl0 A), abs_of_nonneg (Real.rpow_nonneg hT0.le _)] at hT2
    exact hT2
  · have hsplit : T ^ (1 / 2 + 1 / 8 : ℝ) * T ^ (3 / 8 : ℝ) = T := by
      rw [← Real.rpow_add hT0, show (1 / 2 + 1 / 8 + 3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hp : 0 ≤ T ^ (1 / 2 + 1 / 8 : ℝ) := Real.rpow_nonneg hT0.le _
    have hC : |C| ≤ T ^ (3 / 8 : ℝ) * ε := (div_le_iff₀ hε).mp hT3
    calc C * T ^ (1 / 2 + 1 / 8 : ℝ) ≤ |C| * T ^ (1 / 2 + 1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hp
      _ ≤ (T ^ (3 / 8 : ℝ) * ε) * T ^ (1 / 2 + 1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hC hp
      _ = ε * (T ^ (1 / 2 + 1 / 8 : ℝ) * T ^ (3 / 8 : ℝ)) := by ring
      _ = ε * T := by rw [hsplit]
      _ ≤ ε * T * Real.log T := le_mul_of_one_le_right (mul_nonneg hε.le hT0.le) hl1

/-- **Conrey–Snaith's form gives the scale form**: `RatiosLogDerivStatement → RatiosScaleStatement`
(take `ε = 1/8` in the source statement; `T^(5/8) = o(T log T)` and `(log T)^A ≤ T^(7/8)`). -/
theorem ratiosScale_of_logDeriv (hR : RatiosLogDerivStatement) : RatiosScaleStatement := by
  intro hRH c hc A ε hε
  obtain ⟨C, T₀, hCT⟩ := hR hRH c hc (1 / 8) (by norm_num)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (eventually_ratio_scale c A C hε)
  refine ⟨max T₀ T₁, fun T hT v w hv hw => ?_⟩
  obtain ⟨hre, him, herr⟩ := hT₁ T (le_trans (le_max_right _ _) hT)
  have h := hCT T (le_trans (le_max_left _ _) hT) (scaleShift c T v) (scaleShift c T w)
    (le_of_eq (scaleShift_re c T v).symm) (by rw [scaleShift_re]; exact hre)
    (le_of_eq (scaleShift_re c T w).symm) (by rw [scaleShift_re]; exact hre)
    (by rw [scaleShift_im]; exact le_trans hv him) (by rw [scaleShift_im]; exact le_trans hw him)
  exact le_trans h herr

/-- **Each Euler factor of `csArith`** is `1 − (p^(−1−z) − p^(−1))² / (1 − p^(−1))²`. -/
theorem csArith_factor_eq (p : Nat.Primes) (z : ℂ) :
    (1 - ((p : ℕ) : ℂ) ^ (-(1 + z))) * (1 - 2 / ((p : ℕ) : ℂ) + ((p : ℕ) : ℂ) ^ (-(1 + z)))
        / (1 - 1 / ((p : ℕ) : ℂ)) ^ 2
      = 1 - (((p : ℕ) : ℂ) ^ (-(1 + z)) - 1 / ((p : ℕ) : ℂ)) ^ 2 / (1 - 1 / ((p : ℕ) : ℂ)) ^ 2 := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hp1 : ((p : ℕ) : ℂ) ≠ 1 := Nat.cast_ne_one.mpr p.prop.one_lt.ne'
  have hy : (1 - 1 / ((p : ℕ) : ℂ)) ≠ 0 := by
    intro h
    apply hp1
    have h2 : (1 : ℂ) / ((p : ℕ) : ℂ) = 1 := by linear_combination -h
    exact ((div_eq_one_iff_eq hp0).mp h2).symm
  rw [one_sub_div (pow_ne_zero 2 hy)]
  congr 1
  ring

/-- One Euler factor of `csArith` at `z = 0` is `1`. -/
theorem csArith_factor_zero (p : Nat.Primes) :
    (1 - ((p : ℕ) : ℂ) ^ (-(1 + (0 : ℂ)))) *
        (1 - 2 / ((p : ℕ) : ℂ) + ((p : ℕ) : ℂ) ^ (-(1 + (0 : ℂ))))
      / (1 - 1 / ((p : ℕ) : ℂ)) ^ 2 = 1 := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hp1 : ((p : ℕ) : ℂ) ≠ 1 := Nat.cast_ne_one.mpr p.prop.one_lt.ne'
  have hy : (1 - 1 / ((p : ℕ) : ℂ)) ≠ 0 := by
    intro h
    apply hp1
    have h2 : (1 : ℂ) / ((p : ℕ) : ℂ) = 1 := by linear_combination -h
    exact ((div_eq_one_iff_eq hp0).mp h2).symm
  have hpow : ((p : ℕ) : ℂ) ^ (-(1 + (0 : ℂ))) = 1 / ((p : ℕ) : ℂ) := by
    rw [add_zero, Complex.cpow_neg_one, one_div]
  have hmid : (1 - 2 / ((p : ℕ) : ℂ) + 1 / ((p : ℕ) : ℂ)) = 1 - 1 / ((p : ℕ) : ℂ) := by ring
  rw [hpow, hmid, sq]
  exact div_self (mul_ne_zero hy hy)

/-- **The Euler factor is normalised**: `A(0) = 1`, as Conrey–Snaith note for their
`A(α, β, α, β)`. -/
theorem csArith_zero : csArith 0 = 1 := by
  simp only [csArith, csArith_factor_zero, tprod_one]

/-- STATEMENT of a derivation (run 76, paper sketch in this file's header; not proved here): the
scale form of the ratios formula gives `F ≈ 1` on every `[1, M]`, with RH inside `FNearOne`.
Known in other forms: Farmer (1995) derives the integral form of Montgomery's conjecture from his
ratio conjecture, and Conrey–Snaith's §4 the pair correlation for fixed test functions; the
pointwise form with this precision is not in the sources read. An implication between open
statements: it holds if SPC holds or if the scale form fails. -/
def RatiosScaleToFNearOneStatement : Prop :=
  RatiosScaleStatement → ∀ M : ℝ, FNearOne 1 M

/-- With the stated derivation, the scale form gives SPC. -/
theorem spc_of_ratiosScale (hD : RatiosScaleToFNearOneStatement) (hS : RatiosScaleStatement) :
    SPC :=
  ⟨zeroDataExists, hD hS⟩

/-- With the stated derivation, Conrey–Snaith's form gives SPC. -/
theorem spc_of_ratios (hD : RatiosScaleToFNearOneStatement) (hR : RatiosLogDerivStatement) :
    SPC :=
  spc_of_ratiosScale hD (ratiosScale_of_logDeriv hR)

/-- **The ratios input on the prime side**: given `MontgomeryFullStatement` and the stated
derivation, under RH the scale form gives `AvgPairHyp η` for every `η ∈ (0, 1)` (through
`F ≈ 1` on `[1, 1 + (1 + η)/2]` and `avgPairHyp_of_fNearOne_full`). -/
theorem avgPairHyp_of_ratiosScale (hM : MontgomeryFullStatement)
    (hD : RatiosScaleToFNearOneStatement) (hS : RatiosScaleStatement) (hRH : RiemannHypothesis) :
    ∀ η ∈ Set.Ioo (0 : ℝ) 1, AvgPairHyp η := by
  intro η hη
  have h0 : 0 < (1 + η) / 2 := by linarith [hη.1]
  have h1 : (1 + η) / 2 < 1 := by linarith [hη.2]
  exact avgPairHyp_of_fNearOne_full hM h0 h1 hRH (hD hS (1 + (1 + η) / 2)) η
    ⟨hη.1, by linarith [hη.2]⟩

/-- The same from Conrey–Snaith's form. -/
theorem avgPairHyp_of_ratios (hM : MontgomeryFullStatement)
    (hD : RatiosScaleToFNearOneStatement) (hR : RatiosLogDerivStatement)
    (hRH : RiemannHypothesis) : ∀ η ∈ Set.Ioo (0 : ℝ) 1, AvgPairHyp η :=
  avgPairHyp_of_ratiosScale hM hD (ratiosScale_of_logDeriv hR) hRH

/-- With the stated derivation, the ratios input gives angle 9's atom target, which the
Alternative Hypothesis fails (it puts mass `1` at `α = 2`). -/
theorem atomTargetHolds_of_ratios (hD : RatiosScaleToFNearOneStatement)
    (hR : RatiosLogDerivStatement) : AtomTargetHolds :=
  spc_implies_AtomTargetHolds (spc_of_ratios hD hR)

end MPCClean

#print axioms MPCClean.scaleShift_re
#print axioms MPCClean.scaleShift_im
#print axioms MPCClean.eventually_ratio_scale
#print axioms MPCClean.ratiosScale_of_logDeriv
#print axioms MPCClean.csArith_factor_eq
#print axioms MPCClean.csArith_factor_zero
#print axioms MPCClean.csArith_zero
#print axioms MPCClean.spc_of_ratiosScale
#print axioms MPCClean.spc_of_ratios
#print axioms MPCClean.avgPairHyp_of_ratiosScale
#print axioms MPCClean.avgPairHyp_of_ratios
#print axioms MPCClean.atomTargetHolds_of_ratios
