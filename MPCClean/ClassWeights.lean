import Mathlib
import MPCClean.CircleMethod
import MPCClean.PrimePairs

/-!
# Major arcs at one denominator, finite Parseval, and class-weighted pair averages (run 10)

Angle 12 asks whether Alternative-Hypothesis (AH) spacing of the zeros of `ζ` forces a
Siegel-type character bias. Run 10's prime-side analysis (derived, see the checkpoint doc) turns
on one finite Fourier fact and one asymptotic for singular-series averages. This file proves the
finite facts and states the asymptotic.

Proved here (no hypotheses beyond those written; `e(t) = exp(2πit)` is `eC`):

* orthogonality of `q`-th roots of unity: `∑_{a<q} e(ka/q) = q` if `q ∣ k`
  (`sum_range_eC_of_dvd`) and `= 0` otherwise (`sum_range_eC_of_not_dvd`);
* `sum_fejerC_eq`: for any finite set `s` of numerators,
  `∑_{a∈s} |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) ∑_{a∈s} e(ha/q)`; with `s` the reduced residues this
  is run 9's identity `∑*_a |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) c_q(h)` (`sum_coprime_fejerC`, with
  the Ramanujan sum `c_q` defined as the exponential sum), and with `s = [0, q)` it is
  `sum_fejerC_roots`;
* `sum_normSq_finFourier` (Parseval on `ℤ/q`): with `ŵ(b) = ∑_{a<q} w(a) e(ab/q)`,
  `∑_{b<q} |ŵ(b)|² = q ∑_{a<q} w(a)²`, and `sum_normSq_finFourier_sub_zero`:
  `∑_{b<q} |ŵ(b)|² - |ŵ(0)|² = q ∑ w² - (∑ w)²`.

For class weights `w` (with `w 0 = 0` and mean `1` over the `q - 1` reduced classes), substituting
`∑ w = q - 1` into the last identity gives the nonzero-frequency mass
`∑_{b≠0} |ŵ(b)|²/(q-1)²  = q m₂/(q-1) - 1`, where `m₂ = (1/(q-1)) ∑ w²` (this substitution is not a
separate theorem here). In run 10's derivation this is the factor by which class weights enlarge
the major arcs at denominators divisible by `q`.

Stated, not proved (`ClassWeightedAverageStatement`): for an odd prime `q` and nonnegative
class weights `w` of mean `1`, the class-weighted pair density
`R_w(k) = 𝔖(k) / (local factor of 𝔖 at q) · W_w(k)`, `W_w(k) = q/(q-1)² ∑_a w(a) w(a+k)`, satisfies
`∑_{0<|k|<H} (H - |k|)(R_w(k) - 1) = -m₂(w) H log H + O_{q,w}(H)`. Run 10 derived this from the
Ramanujan expansion of `𝔖` and checked it numerically (fitted coefficient of `-H log H` equal to
`m₂` within `0.002` for 20 pairs `(q, w)`, `10⁴ ≤ H ≤ 4·10⁶`). Run 10's reviewer showed it follows
from Lemke Oliver–Soundararajan (arXiv 1603.03720, Prop. 2.1: only the class `h ≡ 0 mod q` of the
singular-series average carries a `log H` term) together with Montgomery–Soundararajan; that
deduction is not formalized here. For `w ≡ 1` it is the classical Montgomery–Soundararajan
average. Nothing here is about `ζ` or its zeros.
-/

open Finset

namespace MPCClean

/-! ## Roots of unity -/

/-- `e(ka/q) = e(k/q)^a`. -/
theorem eC_natDiv_eq_pow (q : ℕ) (k : ℤ) (a : ℕ) :
    eC k ((a : ℝ) / q) = (eC k (1 / (q : ℝ))) ^ a := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `e(k) = 1` for an integer `k`. -/
theorem eC_one (k : ℤ) : eC k 1 = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by rw [Complex.ofReal_one]; ring⟩

/-- If `q ∣ k` then `e(k/q) = 1`. -/
theorem eC_one_div_eq_one_of_dvd (q : ℕ) (hq : 0 < q) (k : ℤ) (hk : (q : ℤ) ∣ k) :
    eC k (1 / (q : ℝ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : ((1 / (q : ℝ) : ℝ) : ℂ) * (q : ℂ) = 1 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    exact one_div_mul_cancel hq'
  have hm : ((((q : ℤ) * m : ℤ)) : ℂ) = (q : ℂ) * (m : ℂ) := by
    push_cast; ring
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by
    linear_combination (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * hc
      + (2 * (Real.pi : ℂ) * Complex.I * ((1 / (q : ℝ) : ℝ) : ℂ)) * hm⟩

/-- If `e(k/q) = 1` then `q ∣ k`. -/
theorem dvd_of_eC_one_div_eq_one (q : ℕ) (hq : 0 < q) (k : ℤ)
    (h : eC k (1 / (q : ℝ)) = 1) : (q : ℤ) ∣ k := by
  unfold eC at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at hn
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero h2) Complex.I_ne_zero
  have hinv : (1 / (q : ℂ)) * (q : ℂ) = 1 := one_div_mul_cancel hq'
  have key : (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) - (n : ℂ) * (q : ℂ)) = 0 := by
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) - (n : ℂ) * (q : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / (q : ℂ)) * (q : ℂ))
            - (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by rw [hinv]; ring
      _ = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (1 / (q : ℂ))
            - (n : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ) := by ring
      _ = 0 := by rw [hn, sub_self, zero_mul]
  have hk : (k : ℂ) - (n : ℂ) * (q : ℂ) = 0 := (mul_eq_zero.mp key).resolve_left h2pi
  have hk' : (k : ℂ) = ((n * (q : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination hk
  have hk'' : k = n * (q : ℤ) := Int.cast_injective hk'
  exact ⟨n, by rw [hk'']; ring⟩

/-- Orthogonality, divisible case: `∑_{a<q} e(ka/q) = q` when `q ∣ k`. -/
theorem sum_range_eC_of_dvd (q : ℕ) (hq : 0 < q) (k : ℤ) (hk : (q : ℤ) ∣ k) :
    ∑ a ∈ range q, eC k ((a : ℝ) / q) = q := by
  rw [Finset.sum_congr rfl (fun a _ => eC_natDiv_eq_pow q k a),
    eC_one_div_eq_one_of_dvd q hq k hk]
  simp

/-- Orthogonality, other case: `∑_{a<q} e(ka/q) = 0` when `q ∤ k`. -/
theorem sum_range_eC_of_not_dvd (q : ℕ) (hq : 0 < q) (k : ℤ) (hk : ¬ (q : ℤ) ∣ k) :
    ∑ a ∈ range q, eC k ((a : ℝ) / q) = 0 := by
  have hz : eC k (1 / (q : ℝ)) ≠ 1 := fun h => hk (dvd_of_eC_one_div_eq_one q hq k h)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hzq : (eC k (1 / (q : ℝ))) ^ q = 1 := by
    rw [← eC_natDiv_eq_pow, div_self hq0, eC_one]
  rw [Finset.sum_congr rfl (fun a _ => eC_natDiv_eq_pow q k a), geom_sum_eq hz q, hzq,
    sub_self, zero_div]

/-! ## Fejér sums over the points `a/q` -/

/-- `sum_sum_sub_eq` (WindowIdentity) for complex-valued `f`. -/
theorem sum_sum_sub_eq_complex (f : ℤ → ℂ) (H : ℕ) :
    ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, f (j - i)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, (((H : ℝ) - |(h : ℝ)| : ℝ) : ℂ) * f h := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul]
    exact sum_sum_sub_eq (fun h => (f h).re) H
  · simp only [Complex.im_sum, Complex.im_ofReal_mul]
    exact sum_sum_sub_eq (fun h => (f h).im) H

/-- For any finite set `s` of numerators:
`∑_{a∈s} |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) ∑_{a∈s} e(ha/q)` (`|D_H|²` is `fejerC`). -/
theorem sum_fejerC_eq (s : Finset ℕ) (q H : ℕ) :
    ∑ a ∈ s, fejerC H ((a : ℝ) / q)
      = ∑ h ∈ Ioo (-(H : ℤ)) H,
          (((H : ℝ) - |(h : ℝ)| : ℝ) : ℂ) * ∑ a ∈ s, eC h ((a : ℝ) / q) := by
  calc ∑ a ∈ s, fejerC H ((a : ℝ) / q)
      = ∑ a ∈ s, ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, eC (j - i) ((a : ℝ) / q) :=
        Finset.sum_congr rfl (fun a _ => fejerC_eq H _)
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, ∑ a ∈ s, eC (j - i) ((a : ℝ) / q) := by
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ h ∈ Ioo (-(H : ℤ)) H,
          (((H : ℝ) - |(h : ℝ)| : ℝ) : ℂ) * ∑ a ∈ s, eC h ((a : ℝ) / q) :=
        sum_sum_sub_eq_complex (fun h => ∑ a ∈ s, eC h ((a : ℝ) / q)) H

/-- `∑_{a<q} e(ka/q)`; equal to `q` or `0` by `sum_range_eC_of_dvd`, `sum_range_eC_of_not_dvd`. -/
noncomputable def rootSum (q : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ range q, eC k ((a : ℝ) / q)

/-- The Ramanujan sum `c_q(k) = ∑_{a<q, (a,q)=1} e(ka/q)`, as an exponential sum. -/
noncomputable def ramanujanSum (q : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), eC k ((a : ℝ) / q)

/-- `∑_{a<q} |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) ∑_{a<q} e(ha/q)`; the inner sum is `q` when
`q ∣ h` and `0` otherwise. -/
theorem sum_fejerC_roots (q H : ℕ) :
    ∑ a ∈ range q, fejerC H ((a : ℝ) / q)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, (((H : ℝ) - |(h : ℝ)| : ℝ) : ℂ) * rootSum q h :=
  sum_fejerC_eq (range q) q H

/-- Run 9's major-arc identity: `∑*_{a mod q} |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) c_q(h)`. -/
theorem sum_coprime_fejerC (q H : ℕ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), fejerC H ((a : ℝ) / q)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, (((H : ℝ) - |(h : ℝ)| : ℝ) : ℂ) * ramanujanSum q h :=
  sum_fejerC_eq _ q H

/-! ## Parseval on `ℤ/q` -/

/-- `ŵ(b) = ∑_{a<q} w(a) e(ab/q)`. -/
noncomputable def finFourier (q : ℕ) (w : ℕ → ℝ) (b : ℕ) : ℂ :=
  ∑ a ∈ range q, (w a : ℂ) * eC b ((a : ℝ) / q)

theorem eC_mul_conj_eC (q a a' b : ℕ) :
    eC b ((a : ℝ) / q) * (starRingEnd ℂ) (eC b ((a' : ℝ) / q))
      = eC ((a : ℤ) - a') ((b : ℝ) / q) := by
  rw [eC_conj]
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `|ŵ(b)|² = ∑_{a, a' < q} w(a) w(a') e((a - a')b/q)`. -/
theorem normSq_finFourier (q : ℕ) (w : ℕ → ℝ) (b : ℕ) :
    ((Complex.normSq (finFourier q w b) : ℝ) : ℂ)
      = ∑ a ∈ range q, ∑ a' ∈ range q,
          ((w a : ℂ) * (w a' : ℂ)) * eC ((a : ℤ) - a') ((b : ℝ) / q) := by
  rw [ofReal_normSq_eq]
  unfold finFourier
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  rw [map_mul, Complex.conj_ofReal, ← eC_mul_conj_eC]
  ring

/-- For `a, a' < q`: `∑_{b<q} e((a - a')b/q) = q [a = a']`. -/
theorem sum_range_eC_sub (q : ℕ) (hq : 0 < q) {a a' : ℕ} (ha : a < q) (ha' : a' < q) :
    ∑ b ∈ range q, eC ((a : ℤ) - a') ((b : ℝ) / q) = if a = a' then (q : ℂ) else 0 := by
  split_ifs with h
  · subst h
    exact sum_range_eC_of_dvd q hq _ (by simp)
  · apply sum_range_eC_of_not_dvd q hq
    intro hd
    apply h
    have h0 : (a : ℤ) - a' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]
      constructor <;> omega
    omega

/-- Parseval on `ℤ/q`: `∑_{b<q} |ŵ(b)|² = q ∑_{a<q} w(a)²`. -/
theorem sum_normSq_finFourier (q : ℕ) (hq : 0 < q) (w : ℕ → ℝ) :
    ∑ b ∈ range q, Complex.normSq (finFourier q w b) = (q : ℝ) * ∑ a ∈ range q, (w a) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc ∑ b ∈ range q, ((Complex.normSq (finFourier q w b) : ℝ) : ℂ)
      = ∑ b ∈ range q, ∑ a ∈ range q, ∑ a' ∈ range q,
          ((w a : ℂ) * (w a' : ℂ)) * eC ((a : ℤ) - a') ((b : ℝ) / q) :=
        Finset.sum_congr rfl (fun b _ => normSq_finFourier q w b)
    _ = ∑ a ∈ range q, ∑ a' ∈ range q, ((w a : ℂ) * (w a' : ℂ)) *
          ∑ b ∈ range q, eC ((a : ℤ) - a') ((b : ℝ) / q) := by
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ a ∈ range q, ∑ a' ∈ range q,
          ((w a : ℂ) * (w a' : ℂ)) * (if a = a' then (q : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun a' ha' => ?_))
        rw [sum_range_eC_sub q hq (Finset.mem_range.mp ha) (Finset.mem_range.mp ha')]
    _ = ∑ a ∈ range q, ((w a : ℂ) * (w a : ℂ)) * (q : ℂ) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, if_pos ha]
    _ = (((q : ℝ) * ∑ a ∈ range q, (w a) ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring

/-- `ŵ(0) = ∑_{a<q} w(a)`. -/
theorem finFourier_zero (q : ℕ) (w : ℕ → ℝ) :
    finFourier q w 0 = ((∑ a ∈ range q, w a : ℝ) : ℂ) := by
  simp [finFourier, eC]

/-- The nonzero frequencies carry `∑_{b<q} |ŵ(b)|² - |ŵ(0)|² = q ∑ w² - (∑ w)²`. -/
theorem sum_normSq_finFourier_sub_zero (q : ℕ) (hq : 0 < q) (w : ℕ → ℝ) :
    ∑ b ∈ range q, Complex.normSq (finFourier q w b) - Complex.normSq (finFourier q w 0)
      = (q : ℝ) * ∑ a ∈ range q, (w a) ^ 2 - (∑ a ∈ range q, w a) ^ 2 := by
  rw [sum_normSq_finFourier q hq w, finFourier_zero, Complex.normSq_ofReal, sq]

/-! ## The class-weighted pair average (statement only) -/

/-- The local factor of `𝔖(k)` at the odd prime `q`: `q/(q-1)` if `q ∣ k`, else
`q(q-2)/(q-1)²`. -/
noncomputable def localFactorAt (q k : ℕ) : ℝ :=
  if q ∣ k then (q : ℝ) / ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1) ^ 2

/-- `W_w(k) = q/(q-1)² ∑_{a<q} w(a) w((a+k) mod q)`: the factor class weights `w` put on the
density of pairs `(n, n+k)` in a class-restricted Hardy–Littlewood model. -/
noncomputable def classPairWeight (q : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (q : ℝ) / ((q : ℝ) - 1) ^ 2 * ∑ a ∈ range q, w a * w ((a + k) % q)

/-- `R_w(k) = 𝔖(k) / (local factor at q) · W_w(k)`. -/
noncomputable def classSingSeries (q : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  singSeries k / localFactorAt q k * classPairWeight q w k

/-- `m₂(w) = (1/(q-1)) ∑_{a<q} w(a)²`. -/
noncomputable def classM2 (q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ a ∈ range q, (w a) ^ 2) / ((q : ℝ) - 1)

/-- STATEMENT (run 10; known in substance from Lemke Oliver–Soundararajan, Prop. 2.1, plus
Montgomery–Soundararajan; checked numerically; not proved here): for an odd prime `q` and nonnegative class weights `w` with `w 0 = 0` and `∑_{a<q} w a = q - 1`,
`∑_{0<|k|<H} (H - |k|)(R_w(k) - 1) = -m₂(w) H log H + O(H)`, written with the symmetry
`R_w(-k) = R_w(k)` as twice the sum over `1 ≤ k < H`. -/
def ClassWeightedAverageStatement : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → ∀ w : ℕ → ℝ, (∀ a, 0 ≤ w a) → w 0 = 0 →
    ∑ a ∈ range q, w a = (q : ℝ) - 1 →
    ∃ C : ℝ, ∀ H : ℕ, 2 ≤ H →
      |2 * ∑ k ∈ Ico 1 H, ((H : ℝ) - k) * (classSingSeries q w k - 1)
          + classM2 q w * H * Real.log H| ≤ C * H

end MPCClean

#print axioms MPCClean.eC_natDiv_eq_pow
#print axioms MPCClean.eC_one
#print axioms MPCClean.eC_one_div_eq_one_of_dvd
#print axioms MPCClean.dvd_of_eC_one_div_eq_one
#print axioms MPCClean.sum_range_eC_of_dvd
#print axioms MPCClean.sum_range_eC_of_not_dvd
#print axioms MPCClean.sum_sum_sub_eq_complex
#print axioms MPCClean.sum_fejerC_eq
#print axioms MPCClean.sum_fejerC_roots
#print axioms MPCClean.sum_coprime_fejerC
#print axioms MPCClean.eC_mul_conj_eC
#print axioms MPCClean.normSq_finFourier
#print axioms MPCClean.sum_range_eC_sub
#print axioms MPCClean.sum_normSq_finFourier
#print axioms MPCClean.finFourier_zero
#print axioms MPCClean.sum_normSq_finFourier_sub_zero
