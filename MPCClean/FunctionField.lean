import Mathlib

/-!
# The function-field comparison (run 77, angle 18)

Angle 18 asks which statement over `𝔽_q[T]` is the analogue of `AvgPairHyp η`, in which limit it
is proved, and which input has no counterpart over `ℚ`. This file states the analogue and proves
its elementary links. Nothing here transfers to `ℚ`.

## The dictionary

Write `q = #F`, `M_n` for the monic polynomials of degree `n` and `|f| = q^(deg f)`.

* `x ↔ q^n`, `log x ↔ n` (times `log q`), `H ↔ q^(h+1)`.
* Short interval: `I(A; h) = {f : deg (f − A) ≤ h}` for `A ∈ M_n` and `h < n`, of size
  `q^(h+1)` (Keating–Rudnick, IMRN 2014, arXiv 1204.0708, §2.1). In `𝔽_q[T]` the intervals are
  cosets of the subgroup of polynomials of degree `≤ h`, so a pair `f, f + u` with `deg u ≤ h`
  lies in exactly `q^(h+1)` of the intervals `I(A; h)`, `A ∈ M_n`: the weight `H − h` of the
  window identity over `ℚ` becomes the flat weight `q^(h+1)` (`coset_sq_sum`).
* `Λ ↔ ffVonMangoldt`: `Λ(c P^k) = deg P` for `P` monic irreducible, `k ≥ 1`, `c ∈ F^×`.
* `𝔖(h) ↔ S_q(u) = C₂ ∏_{P ∣ u} (|P| − 1)/(|P| − 2)`, `C₂ = ∏_P (1 − (|P| − 1)^(−2))`
  (Sawin–Shusterman, Annals 2022, arXiv 1808.04001, eq. (6.10)); `ffSingSeries`.
* `ψ(x) ~ x ↔` the prime polynomial theorem `∑_{f ∈ M_n} Λ(f) = q^n`, exact for `n ≥ 1`
  (Gauss); stated here as `FFPrimePolynomialStatement`, not proved.
* RH for `ζ ↔` Weil's theorem for the L-functions of Dirichlet characters of `𝔽_q[T]`, proved;
  no RH hypothesis appears below.
* `AvgPairHyp η ↔ FFAvgPairHyp S θ` with `θ = η/(1 + η)`: the sum of the Hardy–Littlewood errors
  `E_n(u) = ∑_{f ∈ M_n} Λ(f)Λ(f + u) − S(u) q^n` over `0 ≠ u`, `deg u ≤ h`, is `o(n q^n)`
  uniformly for `q^(h+1) ≤ (q^n)^θ`.
* Chan's TPC `↔ FFUniformHL S ω`: `|E_n(u)| ≤ C q^((1−ω)n)` for every `0 ≠ u` with
  `deg u < n`. This is known over `𝔽_q[T]` for fixed large `q`: Gou–Wang–Xu (arXiv 2611.18825,
  v1 13 Nov 2026, Theorem 1.6, unrefereed) give `ω = 1/24` for every nonzero shift of degree
  `< n` and odd `q > 10^200`, with the singular series of their eq. (1.7), which is
  Sawin–Shusterman's (6.10). Sawin–Shusterman (Theorem 6.3) give some `ω > 0` for
  `q > 685090 p²`, `p` odd, for monic shifts only; the scaling `f ↦ c^(−n) f(cT)` reaches a
  shift with leading coefficient `b` only when `b` is an `(ℓ − n)`-th power, so the all-shift
  form rests on Gou–Wang–Xu, whose function-field proof itself uses Sawin–Shusterman §6 and
  Sawin's level of distribution.
* `F(α) ↔` the form factor of the family of even primitive Dirichlet characters modulo
  `T^(n−h)`, at `α = n/N` with `N = n − h − 2` (Keating–Rudnick, Lemma 4.2 and Theorem 4.1).
  `ζ_{𝔽_q[T]}` has no zeros, so the zeros side is a family average, not one L-function. As
  `q → ∞` with `n` fixed, Katz's equidistribution theorem (IMRN 2013) gives the random-matrix
  value for every `α`, so the variance is `~ q^(h+1)(n − h − 2)` (Keating–Rudnick, Theorem 2.1).
  Keating–Rudnick's Theorem 4.1 carries an error `O(n²/q)`, so this translation is for `q → ∞`;
  at fixed `q` the variance averages over all even characters modulo `T^(n−h)`, imprimitive ones
  included, and the fixed-`q` zeros side is not treated here.

## What is proved here

No hypothesis about primes enters the first four items.

1. `coset_sq_sum`, `coset_sum`, `coset_l1`: for a finite additive group `V`, a subgroup `W`
   and any `w : V → ℝ`, `∑_A (∑_{u ∈ W} w(A + u))² = #W ∑_{u ∈ W} ∑_f w(f) w(f + u)`, the
   first moment, and the resulting `ℓ¹` bound.
2. `ffMonic_iff`: `v ↦ X^n + v` parametrises `M_n` by the polynomials of degree `< n`
   (`Polynomial.degreeLT F n`), and `card_degreeLT`, `card_lowDeg` count `q^n` and `q^(h+1)`.
3. `ffVonMangoldt_prime_pow`, `ffVonMangoldt_one`: the definition gives `Λ(P^k) = deg P` and
   `Λ(1) = 0`.
4. `ff_secondMoment_eq`: the exact second-moment identity for the interval counts.
5. `ffAvgPairHyp_of_uniformHL`: `FFUniformHL S ω → FFAvgPairHyp S ω`, the function-field
   analogue of `avgPairHyp_of_chanTPC`; it needs no RH because there is no `ψ(x) − x` term.
6. `ffVariance_eq`, `ffVariance_asymp`: with the prime polynomial theorem, `FFAvgPairHyp S θ`
   gives `Var = q^(h+1)(∑ Λ²/q^n + ∑_{0≠u} S(u) − q^(h+1)) + o(n q^(h+1))` for
   `h + 1 ≤ θ n`, the analogue of the short-interval variance asymptotic.
7. `ffVariance_asymp_of_uniformHL`: the composition.

On paper (not in Lean; checked numerically for `q = 3, 5, 7`): `∑_{f ∈ M_n} Λ(f)² = n q^n +
O(n² q^(n/2))` (Keating–Rudnick, Lemma 3.1) and `∑_{0≠u, deg u ≤ h} S_q(u) = q^(h+1) − (h + 1)
− q/(q − 1) + e_q(h)` with `e_q(h) → 0` as `h → ∞` (about `q^(−h/2)`; `e₃(0) ≈ 0.29`). So under
`FFUniformHL S_q ω`, `Var/q^(h+1) = n − h − 2 − 1/(q − 1) + e_q(h) + O(q^(h+1−ωn)) +
O(n² q^(−n/2))`; the `O(q^(h+1−ωn))` term is bounded, not small, at `h + 1 = ω n`. This tends to
Keating–Rudnick's `n − h − 2` as `q → ∞`. The analogous calculation for progressions, with the
same `−1/(q − 1)` singular-series term, is Keating–Rudnick's Appendix A (eq. (A.28)), which calls
the fixed-`q`, `n → ∞` problem "completely open" (2012).

## The input with no counterpart over ℚ

`FFUniformHL` is proved over `𝔽_q[T]` by geometry: Sawin–Shusterman turn `μ(r + s^p)` into a
quadratic character in `s` (Pellet's formula; `d/ds s^p = 0` in characteristic `p`), which breaks
the parity barrier, and bound the resulting short character sums by Deligne's theorem with
vanishing-cycle control of the Betti numbers; Gou–Wang–Xu add to Sawin–Shusterman's Type I/II
decomposition and Sawin's level of distribution a cohomology-vanishing argument for an affine
family, Betti-number bounds (Wan–Zhang) and the Lefschetz trace formula.
Over `ℚ` there is no Frobenius, no `p`-th power map and no trace formula, and TPC is open.
A preprint of Roberts (Zenodo, 28 Dec 2026, DOI 10.5281/zenodo.25672247; declared AI-generated,
unrefereed) states the same fixed-`q` consequence on the zeros side, a plateau of the form factor
for `1 < α < 1/(1 − ω)`, with the non-monic-shift caveat for Sawin–Shusterman; it was read only
through an index page. So items 5–7 are not new: they are the routine `ℓ¹` step, formalized.
-/

open Finset Polynomial UniqueFactorizationMonoid

namespace MPCClean

/-! ## The ultrametric window identity -/

section Window

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- The window identity for cosets: for a finite additive group `V`, a subgroup `W` and any
weight `w`, `∑_A (∑_{u ∈ W} w(A + u))² = #W · ∑_{u ∈ W} ∑_f w(f) w(f + u)`. Over `𝔽_q[T]` the
short intervals are the cosets of the polynomials of degree `≤ h`, so every pair at distance
`u ∈ W` is counted with the same weight `#W`. -/
theorem coset_sq_sum (W : AddSubgroup V) [Fintype W] (w : V → ℝ) :
    ∑ A : V, (∑ u : W, w (A + u)) ^ 2
      = (Fintype.card W : ℝ) * ∑ u : W, ∑ f : V, w f * w (f + u) := by
  have step1 : ∀ A : V, (∑ u : W, w (A + u)) ^ 2
      = ∑ u : W, ∑ v : W, w (A + u) * w (A + u + v) := by
    intro A
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact (Fintype.sum_equiv (Equiv.addLeft u) (fun v => w (A + u) * w (A + u + v))
      (fun v => w (A + u) * w (A + v)) (fun v => by simp [add_assoc])).symm
  calc ∑ A : V, (∑ u : W, w (A + u)) ^ 2
      = ∑ A : V, ∑ u : W, ∑ v : W, w (A + u) * w (A + u + v) :=
        Finset.sum_congr rfl (fun A _ => step1 A)
    _ = ∑ u : W, ∑ A : V, ∑ v : W, w (A + u) * w (A + u + v) := Finset.sum_comm
    _ = ∑ u : W, ∑ v : W, ∑ A : V, w (A + u) * w (A + u + v) :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ u : W, ∑ v : W, ∑ f : V, w f * w (f + v) := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        exact Fintype.sum_equiv (Equiv.addRight (u : V)) _ _ (fun A => by simp)
    _ = (Fintype.card W : ℝ) * ∑ v : W, ∑ f : V, w f * w (f + v) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The first moment: `∑_A ∑_{u ∈ W} w(A + u) = #W · ∑_f w(f)`. -/
theorem coset_sum (W : AddSubgroup V) [Fintype W] (w : V → ℝ) :
    ∑ A : V, ∑ u : W, w (A + u) = (Fintype.card W : ℝ) * ∑ f : V, w f := by
  rw [Finset.sum_comm]
  calc ∑ u : W, ∑ A : V, w (A + u) = ∑ _u : W, ∑ f : V, w f :=
        Finset.sum_congr rfl
          (fun u _ => Fintype.sum_equiv (Equiv.addRight (u : V)) _ _ (fun A => by simp))
    _ = (Fintype.card W : ℝ) * ∑ f : V, w f := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The `ℓ¹` form of the window identity: for any main terms `M u`, the second moment differs
from `#W ∑_u M u` by at most `#W ∑_u |∑_f w(f) w(f + u) − M u|`. -/
theorem coset_l1 (W : AddSubgroup V) [Fintype W] (w : V → ℝ) (M : W → ℝ) :
    |∑ A : V, (∑ u : W, w (A + u)) ^ 2 - (Fintype.card W : ℝ) * ∑ u : W, M u|
      ≤ (Fintype.card W : ℝ) * ∑ u : W, |∑ f : V, w f * w (f + u) - M u| := by
  rw [coset_sq_sum W w, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

end Window

/-! ## Monic polynomials, short intervals and the von Mangoldt function over `F[X]` -/

section FunctionField

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The polynomials of degree `< n` form a finite set, through `degreeLTEquiv` with `Fin n → F`. -/
noncomputable instance instFintypeDegreeLT (n : ℕ) : Fintype (degreeLT F n) :=
  Fintype.ofEquiv (Fin n → F) (degreeLTEquiv F n).toEquiv.symm

/-- Decidable equality on `degreeLT F n`, through `degreeLTEquiv`. -/
noncomputable instance instDecidableEqDegreeLT (n : ℕ) : DecidableEq (degreeLT F n) :=
  (degreeLTEquiv F n).toEquiv.decidableEq

/-- `#{deg < n} = q^n`. -/
theorem card_degreeLT (n : ℕ) : Fintype.card (degreeLT F n) = Fintype.card F ^ n := by
  rw [Fintype.card_congr (degreeLTEquiv F n).toEquiv, Fintype.card_fun, Fintype.card_fin]

/-- `v ↦ X^n + v` parametrises the monic polynomials of degree `n` by the polynomials of
degree `< n`: this is the set `M_n` over which all sums below run. -/
theorem ffMonic_iff (n : ℕ) (p : F[X]) :
    (p.Monic ∧ p.natDegree = n) ↔ ∃ v : degreeLT F n, p = X ^ n + (v : F[X]) := by
  constructor
  · rintro ⟨hm, hd⟩
    have hlt : degree (p - X ^ n) < degree p :=
      degree_sub_lt_left (by rw [degree_eq_natDegree hm.ne_zero, hd, degree_X_pow])
        hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
    rw [degree_eq_natDegree hm.ne_zero, hd] at hlt
    exact ⟨⟨p - X ^ n, mem_degreeLT.mpr hlt⟩, by show p = X ^ n + (p - X ^ n); ring⟩
  · rintro ⟨v, rfl⟩
    have hv : degree (v : F[X]) < n := mem_degreeLT.mp v.2
    refine ⟨monic_X_pow_add hv, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hv), natDegree_X_pow]

/-- The shifts of degree `≤ h` (degree `< h + 1`) inside the polynomials of degree `< n`. The
short interval `I(X^n + A; h)` is the coset `A + lowDeg F n h`. -/
noncomputable def lowDeg (n h : ℕ) : AddSubgroup (degreeLT F n) :=
  (degreeLT F (h + 1)).toAddSubgroup.comap (degreeLT F n).subtype.toAddMonoidHom

/-- Membership in `lowDeg F n h` is `deg v < h + 1` (by `Polynomial.mem_degreeLT`). -/
theorem mem_lowDeg {n h : ℕ} (v : degreeLT F n) :
    v ∈ lowDeg F n h ↔ (v : F[X]) ∈ degreeLT F (h + 1) :=
  Iff.rfl

noncomputable instance instFintypeLowDeg (n h : ℕ) : Fintype (lowDeg F n h) :=
  Fintype.ofFinite _

/-- `#{deg ≤ h} = q^(h+1)` for `h + 1 ≤ n`. -/
theorem card_lowDeg {n h : ℕ} (hh : h + 1 ≤ n) :
    Fintype.card (lowDeg F n h) = Fintype.card F ^ (h + 1) := by
  let e : lowDeg F n h ≃ degreeLT F (h + 1) :=
    { toFun := fun u => ⟨((u : degreeLT F n) : F[X]), (mem_lowDeg F (u : degreeLT F n)).mp u.2⟩
      invFun := fun p => ⟨⟨(p : F[X]), degreeLT_mono hh p.2⟩,
        (mem_lowDeg F ⟨(p : F[X]), degreeLT_mono hh p.2⟩).mpr p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_degreeLT]

open Classical in
/-- The von Mangoldt function on `F[X]`: `Λ(f) = deg P` if the normalized (monic) prime factors
of `f` are all equal to one `P`, i.e. `f = c P^k` with `k ≥ 1`, and `0` otherwise (units and `0`
included). For such `f`, `deg f / #(factors with multiplicity) = k deg P / k = deg P`. Only the
monic case is proved below (`ffVonMangoldt_prime_pow`); the sums below run over monic `f`. -/
noncomputable def ffVonMangoldt (f : F[X]) : ℝ :=
  if (normalizedFactors f).toFinset.card = 1 then
    ((f.natDegree / Multiset.card (normalizedFactors f) : ℕ) : ℝ)
  else 0

/-- Check of the definition: `Λ(P^k) = deg P` for `P` monic irreducible and `k ≥ 1`. -/
theorem ffVonMangoldt_prime_pow {P : F[X]} (hm : P.Monic) (hP : Irreducible P) {k : ℕ}
    (hk : k ≠ 0) : ffVonMangoldt F (P ^ k) = P.natDegree := by
  classical
  have h2 : normalizedFactors P = {P} := by
    rw [normalizedFactors_irreducible hP, hm.normalize_eq_self]
  have h3 : (normalizedFactors (P ^ k)).toFinset.card = 1 := by
    rw [normalizedFactors_pow, h2, Multiset.toFinset_nsmul _ k hk, Multiset.toFinset_singleton,
      Finset.card_singleton]
  have h4 : Multiset.card (normalizedFactors (P ^ k)) = k := by
    rw [normalizedFactors_pow, h2, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
  unfold ffVonMangoldt
  split_ifs with h
  · rw [h4, hm.natDegree_pow, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
  · exact (h (by convert h3)).elim

/-- Check of the definition: `Λ(1) = 0`. -/
theorem ffVonMangoldt_one : ffVonMangoldt F 1 = 0 := by
  simp [ffVonMangoldt]

/-- `Λ` on `M_n`, through the parametrisation `v ↦ X^n + v`. -/
noncomputable def ffLam (n : ℕ) (v : degreeLT F n) : ℝ :=
  ffVonMangoldt F (X ^ n + (v : F[X]))

/-- `ν(A; h) = ∑_{f ∈ I(A; h)} Λ(f)` for the interval around `X^n + A`. -/
noncomputable def ffIntervalMass (n h : ℕ) (A : degreeLT F n) : ℝ :=
  ∑ u : lowDeg F n h, ffLam F n (A + u)

/-- `∑_{f ∈ M_n} Λ(f) Λ(f + u)` for `deg u < n`. -/
noncomputable def ffPairSum (n : ℕ) (u : degreeLT F n) : ℝ :=
  ∑ f : degreeLT F n, ffLam F n f * ffLam F n (f + u)

/-- The Hardy–Littlewood error `E_n(u) = ∑_{f ∈ M_n} Λ(f)Λ(f + u) − S(u) q^n` for a main-term
function `S` (the singular series `ffSingSeries` in the literature). -/
noncomputable def ffHLErr (S : F[X] → ℝ) (n : ℕ) (u : degreeLT F n) : ℝ :=
  ffPairSum F n u - S (u : F[X]) * (Fintype.card F : ℝ) ^ n

open Classical in
/-- The singular series `S_q(u) = C₂ ∏_{P ∣ u} (|P| − 1)/(|P| − 2)`, the product over the monic
irreducible factors `P` of `u`, with the constant `C₂` as a parameter; in the literature
`C₂ = ∏_P (1 − (|P| − 1)^(−2))` (Sawin–Shusterman eq. (6.10)). Meant for odd `q`: for `q = 2`
the factor at `|P| = 2` divides by `0` (Lean's junk value `0`) and the true `C₂` is `0`. Not used
in the proofs. -/
noncomputable def ffSingSeries (C₂ : ℝ) (u : F[X]) : ℝ :=
  C₂ * ∏ P ∈ (normalizedFactors u).toFinset,
    (((Fintype.card F : ℝ) ^ P.natDegree - 1) / ((Fintype.card F : ℝ) ^ P.natDegree - 2))

/-- STATEMENT (Gauss; known, not proved here): the prime polynomial theorem
`∑_{f ∈ M_n} Λ(f) = q^n` for `n ≥ 1`, the exact analogue of `ψ(x) ~ x`. -/
def FFPrimePolynomialStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ f : degreeLT F n, ffLam F n f = (Fintype.card F : ℝ) ^ n

/-- The analogue of Chan's TPC over `𝔽_q[T]`: Hardy–Littlewood with a power saving `q^(−ωn)`,
uniform in every nonzero shift of degree `< n`. For `S = ffSingSeries F C₂` with the true `C₂`
this is Gou–Wang–Xu's Theorem 1.6 with `ω = 1/24` for odd `q > 10^200` (arXiv 2611.18825,
unrefereed); Sawin–Shusterman's Theorem 6.3 gives it with some `ω > 0` for `q > 685090 p²` for
monic shifts only, which is weaker. Stated, not proved here. -/
def FFUniformHL (S : F[X] → ℝ) (ω : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ u : degreeLT F n, u ≠ 0 →
    |ffHLErr F S n u| ≤ C * (Fintype.card F : ℝ) ^ ((1 - ω) * n)

/-- The analogue of `AvgPairHyp η` over `𝔽_q[T]`, with `θ = η/(1 + η)`: uniformly for
`q^(h+1) ≤ (q^n)^θ`, the Hardy–Littlewood errors over the nonzero shifts of degree `≤ h` sum to
`o(n q^n)` (the flat weight `q^(h+1)` is divided out on both sides). Vacuous for `θ ≤ 0`. -/
def FFAvgPairHyp (S : F[X] → ℝ) (θ : ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : ℕ, h + 1 ≤ n → ((h + 1 : ℕ) : ℝ) ≤ θ * n →
    |∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u|
      ≤ ε * (Fintype.card F : ℝ) ^ n * n

/-- The exact second moment of the interval counts:
`∑_A ν(A; h)² = q^(h+1) ∑_{deg u ≤ h} ∑_{f ∈ M_n} Λ(f)Λ(f + u)` for `h + 1 ≤ n`. -/
theorem ff_secondMoment_eq {n h : ℕ} (hh : h + 1 ≤ n) :
    ∑ A : degreeLT F n, ffIntervalMass F n h A ^ 2
      = (Fintype.card F : ℝ) ^ (h + 1) * ∑ u : lowDeg F n h, ffPairSum F n u := by
  have hsq := coset_sq_sum (lowDeg F n h) (ffLam F n)
  rw [card_lowDeg F hh, Nat.cast_pow] at hsq
  simp only [ffIntervalMass, ffPairSum]
  exact hsq

/-- The function-field analogue of `avgPairHyp_of_chanTPC`: a Hardy–Littlewood power saving
`q^(−ωn)` uniform in the shift gives `FFAvgPairHyp S ω`. The `ℓ¹` mass over the `q^(h+1) − 1`
nonzero shifts is at most `q^(h+1) C q^((1−ω)n) ≤ C q^n` when `h + 1 ≤ ω n`. -/
theorem ffAvgPairHyp_of_uniformHL {S : F[X] → ℝ} {ω : ℝ} (hHL : FFUniformHL F S ω) :
    FFAvgPairHyp F S ω := by
  obtain ⟨C, hC, hb⟩ := hHL
  intro ε hε
  refine ⟨⌈C / ε⌉₊, fun n hn h hh hθ => ?_⟩
  have hq1 : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by linarith
  have hterm : ∀ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0,
      |ffHLErr F S n u| ≤ C * (Fintype.card F : ℝ) ^ ((1 - ω) * n) := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    exact hb n u (fun h0 => hu0 (Subtype.ext h0))
  have hcard : (((Finset.univ : Finset (lowDeg F n h)).erase 0).card : ℝ)
      ≤ (Fintype.card F : ℝ) ^ (h + 1) := by
    have h1 : ((Finset.univ : Finset (lowDeg F n h)).erase 0).card
        ≤ Fintype.card F ^ (h + 1) := by
      rw [← card_lowDeg F hh]
      exact Finset.card_erase_le.trans Finset.card_univ.le
    exact_mod_cast h1
  have hpow : (Fintype.card F : ℝ) ^ (h + 1) * (Fintype.card F : ℝ) ^ ((1 - ω) * n)
      ≤ (Fintype.card F : ℝ) ^ n := by
    have e1 : (Fintype.card F : ℝ) ^ (h + 1) = (Fintype.card F : ℝ) ^ (((h + 1 : ℕ) : ℝ)) :=
      (Real.rpow_natCast _ _).symm
    have e2 : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ ((n : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    have hexp : ((h + 1 : ℕ) : ℝ) + (1 - ω) * n ≤ n := by
      have e3 : (1 - ω) * (n : ℝ) = n - ω * n := by ring
      rw [e3]
      linarith
    rw [e1, e2, ← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  have hCn : C ≤ ε * n := by
    have hn' : C / ε ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    rw [div_le_iff₀ hε] at hn'
    rw [mul_comm]
    exact hn'
  calc |∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u|
      ≤ ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, |ffHLErr F S n u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((Finset.univ : Finset (lowDeg F n h)).erase 0).card
          • (C * (Fintype.card F : ℝ) ^ ((1 - ω) * n)) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (((Finset.univ : Finset (lowDeg F n h)).erase 0).card : ℝ)
          * (C * (Fintype.card F : ℝ) ^ ((1 - ω) * n)) := nsmul_eq_mul _ _
    _ ≤ (Fintype.card F : ℝ) ^ (h + 1) * (C * (Fintype.card F : ℝ) ^ ((1 - ω) * n)) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg hC (Real.rpow_nonneg hq.le _))
    _ = C * ((Fintype.card F : ℝ) ^ (h + 1) * (Fintype.card F : ℝ) ^ ((1 - ω) * n)) := by ring
    _ ≤ C * (Fintype.card F : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ ε * n * (Fintype.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hCn (pow_pos hq n).le
    _ = ε * (Fintype.card F : ℝ) ^ n * n := by ring

/-- `∑_i (m_i − c)² = ∑ m_i² − 2c ∑ m_i + #ι c²`. -/
theorem sum_sub_sq_eq {ι : Type*} [Fintype ι] (m : ι → ℝ) (c : ℝ) :
    ∑ i, (m i - c) ^ 2 = ∑ i, m i ^ 2 - 2 * c * ∑ i, m i + (Fintype.card ι : ℝ) * c ^ 2 := by
  calc ∑ i, (m i - c) ^ 2 = ∑ i, (m i ^ 2 - 2 * c * m i + c ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, m i ^ 2 - 2 * c * ∑ i, m i + (Fintype.card ι : ℝ) * c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]

/-- The variance of the interval counts about `q^(h+1)`, their exact mean under the prime
polynomial theorem: `Var(n, h) = q^(−n) ∑_{A} (ν(A; h) − q^(h+1))²`, averaged over `A ∈ M_n`.
Keating–Rudnick's `ν` (their eq. (2.6)) also requires `f(0) ≠ 0`; that drops only `f = T^n` and
changes the variance by at most `2n q^(2(h+1)−n) + q^(h+1−n)`. -/
noncomputable def ffVariance (n h : ℕ) : ℝ :=
  ((Fintype.card F : ℝ) ^ n)⁻¹
    * ∑ A : degreeLT F n, (ffIntervalMass F n h A - (Fintype.card F : ℝ) ^ (h + 1)) ^ 2

/-- With the prime polynomial theorem the mean of `ν(·; h)` is `q^(h+1)` and
`Var(n, h) = q^(h+1)/q^n · ∑_{deg u ≤ h} ∑_{f ∈ M_n} Λ(f)Λ(f + u) − q^(2(h+1))`. -/
theorem ffVariance_eq (hPPT : FFPrimePolynomialStatement F) {n h : ℕ} (hn : 1 ≤ n)
    (hh : h + 1 ≤ n) :
    ffVariance F n h = (Fintype.card F : ℝ) ^ (h + 1) / (Fintype.card F : ℝ) ^ n
        * ∑ u : lowDeg F n h, ffPairSum F n u - ((Fintype.card F : ℝ) ^ (h + 1)) ^ 2 := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : (Fintype.card F : ℝ) ^ n ≠ 0 := (pow_pos hq n).ne'
  have hsq := ff_secondMoment_eq F hh
  have hsum := coset_sum (lowDeg F n h) (ffLam F n)
  rw [card_lowDeg F hh, Nat.cast_pow, hPPT n hn] at hsum
  have hsum' : ∑ A : degreeLT F n, ffIntervalMass F n h A
      = (Fintype.card F : ℝ) ^ (h + 1) * (Fintype.card F : ℝ) ^ n := by
    simp only [ffIntervalMass]
    exact hsum
  have hQQ : ((Fintype.card F : ℝ) ^ n)⁻¹ * (Fintype.card F : ℝ) ^ n = 1 := inv_mul_cancel₀ hQ
  unfold ffVariance
  rw [sum_sub_sq_eq, card_degreeLT, Nat.cast_pow, hsq, hsum']
  linear_combination (-((Fintype.card F : ℝ) ^ (h + 1)) ^ 2) * hQQ

/-- The analogue of the short-interval variance asymptotic: with the prime polynomial theorem,
`FFAvgPairHyp S θ` gives, uniformly for `h + 1 ≤ θ n`,
`Var(n, h) = q^(h+1)(∑_{f ∈ M_n} Λ(f)²/q^n + ∑_{0≠u, deg u ≤ h} S(u) − q^(h+1)) + o(n q^(h+1))`.
The difference is exactly `q^(h+1)/q^n` times the error sum in `FFAvgPairHyp`. -/
theorem ffVariance_asymp {S : F[X] → ℝ} {θ : ℝ} (hPPT : FFPrimePolynomialStatement F)
    (hA : FFAvgPairHyp F S θ) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : ℕ, h + 1 ≤ n → ((h + 1 : ℕ) : ℝ) ≤ θ * n →
      |ffVariance F n h - (Fintype.card F : ℝ) ^ (h + 1)
          * (ffPairSum F n 0 / (Fintype.card F : ℝ) ^ n
            + ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, S ((u : degreeLT F n) : F[X])
            - (Fintype.card F : ℝ) ^ (h + 1))|
        ≤ ε * (Fintype.card F : ℝ) ^ (h + 1) * n := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hA ε hε
  refine ⟨max n₀ 1, fun n hn h hh hθ => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hE := hn₀ n (le_trans (le_max_left _ _) hn) h hh hθ
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hq n
  have hc : (0 : ℝ) < (Fintype.card F : ℝ) ^ (h + 1) := pow_pos hq (h + 1)
  have hpair : ∑ u : lowDeg F n h, ffPairSum F n u
      = ffPairSum F n 0
        + (∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u
          + (Fintype.card F : ℝ) ^ n
            * ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0,
                S ((u : degreeLT F n) : F[X])) := by
    have h0 : ffPairSum F n ((0 : lowDeg F n h) : degreeLT F n) = ffPairSum F n 0 := rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : lowDeg F n h)), h0, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold ffHLErr
    ring
  have hQQ : ((Fintype.card F : ℝ) ^ n)⁻¹ * (Fintype.card F : ℝ) ^ n = 1 :=
    inv_mul_cancel₀ hQ.ne'
  rw [ffVariance_eq F hPPT hn1 hh, hpair]
  have key : (Fintype.card F : ℝ) ^ (h + 1) / (Fintype.card F : ℝ) ^ n
        * (ffPairSum F n 0
          + (∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u
            + (Fintype.card F : ℝ) ^ n
              * ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0,
                  S ((u : degreeLT F n) : F[X])))
        - ((Fintype.card F : ℝ) ^ (h + 1)) ^ 2
        - (Fintype.card F : ℝ) ^ (h + 1)
          * (ffPairSum F n 0 / (Fintype.card F : ℝ) ^ n
            + ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, S ((u : degreeLT F n) : F[X])
            - (Fintype.card F : ℝ) ^ (h + 1))
      = (Fintype.card F : ℝ) ^ (h + 1) / (Fintype.card F : ℝ) ^ n
        * ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u := by
    linear_combination ((Fintype.card F : ℝ) ^ (h + 1)
      * ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, S ((u : degreeLT F n) : F[X])) * hQQ
  rw [key, abs_mul, abs_of_pos (div_pos hc hQ)]
  calc (Fintype.card F : ℝ) ^ (h + 1) / (Fintype.card F : ℝ) ^ n
        * |∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, ffHLErr F S n u|
      ≤ (Fintype.card F : ℝ) ^ (h + 1) / (Fintype.card F : ℝ) ^ n
        * (ε * (Fintype.card F : ℝ) ^ n * n) :=
        mul_le_mul_of_nonneg_left hE (div_pos hc hQ).le
    _ = ε * (Fintype.card F : ℝ) ^ (h + 1) * n := by
        linear_combination (ε * (Fintype.card F : ℝ) ^ (h + 1) * n) * hQQ

/-- The composition: with the prime polynomial theorem, a uniform Hardy–Littlewood power
saving `q^(−ωn)` gives the variance asymptotic of `ffVariance_asymp` for `h + 1 ≤ ω n`. Over
`𝔽_q[T]` both inputs are known for fixed large `q` (Gauss; Gou–Wang–Xu or Sawin–Shusterman);
over `ℚ` the second is TPC, open. -/
theorem ffVariance_asymp_of_uniformHL {S : F[X] → ℝ} {ω : ℝ}
    (hPPT : FFPrimePolynomialStatement F) (hHL : FFUniformHL F S ω) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : ℕ, h + 1 ≤ n → ((h + 1 : ℕ) : ℝ) ≤ ω * n →
      |ffVariance F n h - (Fintype.card F : ℝ) ^ (h + 1)
          * (ffPairSum F n 0 / (Fintype.card F : ℝ) ^ n
            + ∑ u ∈ (Finset.univ : Finset (lowDeg F n h)).erase 0, S ((u : degreeLT F n) : F[X])
            - (Fintype.card F : ℝ) ^ (h + 1))|
        ≤ ε * (Fintype.card F : ℝ) ^ (h + 1) * n :=
  ffVariance_asymp F hPPT (ffAvgPairHyp_of_uniformHL F hHL)

end FunctionField

end MPCClean

#print axioms MPCClean.coset_sq_sum
#print axioms MPCClean.coset_sum
#print axioms MPCClean.coset_l1
#print axioms MPCClean.card_degreeLT
#print axioms MPCClean.ffMonic_iff
#print axioms MPCClean.mem_lowDeg
#print axioms MPCClean.card_lowDeg
#print axioms MPCClean.ffVonMangoldt_prime_pow
#print axioms MPCClean.ffVonMangoldt_one
#print axioms MPCClean.ff_secondMoment_eq
#print axioms MPCClean.ffAvgPairHyp_of_uniformHL
#print axioms MPCClean.sum_sub_sq_eq
#print axioms MPCClean.ffVariance_eq
#print axioms MPCClean.ffVariance_asymp
#print axioms MPCClean.ffVariance_asymp_of_uniformHL
