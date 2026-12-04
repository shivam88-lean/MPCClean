import Mathlib
import MPCClean.WindowIdentity

/-!
# The finite circle-method identity (angle 11, run 9)

For `a : ℤ → ℝ` vanishing outside a finite set `s` and `H : ℕ`, put

* `e(kα) = exp(2πi k α)` (`eC k α`),
* `S(α) = ∑_{m ∈ s} a m · e(mα)` (`expSum a s α`),
* `D_H(α) = ∑_{h=1}^{H} e(hα)` (`dirichletH H α`).

This file proves, with no hypothesis beyond `a` vanishing off `s`:

* `integral_eC`: `∫₀¹ e(kα) dα = 1` if `k = 0` and `0` otherwise;
* `integral_eC_mul_fejerC`: `∫₀¹ e(kα) |D_H(α)|² dα = ∑_{|h|<H} (H - |h|) [k + h = 0]`,
  which is `(H - |k|)₊` (`fejerCoeff`);
* `integral_normSq_expSum_dirichletH`:
  `∫₀¹ |S(α)|² |D_H(α)|² dα = ∑_{|h|<H} (H - |h|) ∑_{m ∈ s} a m · a (m + h)`;
* `circle_method_window`: for `a` supported on `[1, X]`, combining the last line with the window
  identity L3 (`WindowIdentity.lean`),
  `∑_{n=-H}^{X} (∑_{n<m≤n+H} a m)² = ∫₀¹ |S(α)|² |D_H(α)|² dα`,
  and `window_sum_eq_zero`: every window with `n ∉ [-H, X]` is empty, so the left side is the
  full sum over `n ∈ ℤ`.

With `a m = Λ(m) - 1` on `(x, 2x]` this writes the short-interval prime variance as the
circle-method integral `∫₀¹ |S(α)|² |D_H(α)|² dα`. Here `|z|²` is `Complex.normSq z`.
The identity is Parseval's and is classical (Saffari–Vaughan; Goldston–Montgomery 1987); this
file only formalizes it. Nothing about primes or `ζ` is used or claimed.
-/

open Finset

namespace MPCClean

/-- `e(kα) = exp(2πi k α)`. -/
noncomputable def eC (k : ℤ) (α : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))

/-- `S(α) = ∑_{m ∈ s} a m · e(mα)`. -/
noncomputable def expSum (a : ℤ → ℝ) (s : Finset ℤ) (α : ℝ) : ℂ :=
  ∑ m ∈ s, (a m : ℂ) * eC m α

/-- `D_H(α) = ∑_{h=1}^{H} e(hα)`. -/
noncomputable def dirichletH (H : ℕ) (α : ℝ) : ℂ :=
  ∑ h ∈ Icc (1 : ℤ) H, eC h α

/-- `|D_H(α)|²`, written as `conj(D_H(α)) · D_H(α)`. -/
noncomputable def fejerC (H : ℕ) (α : ℝ) : ℂ :=
  (starRingEnd ℂ) (dirichletH H α) * dirichletH H α

/-- `∑_{|h|<H} (H - |h|) [k + h = 0]`, that is `(H - |k|)₊`. -/
noncomputable def fejerCoeff (H : ℕ) (k : ℤ) : ℝ :=
  ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * (if k + h = 0 then (1 : ℝ) else 0)

theorem continuous_eC (k : ℤ) : Continuous (fun α : ℝ => eC k α) := by
  unfold eC
  fun_prop

theorem eC_add (k l : ℤ) (α : ℝ) : eC k α * eC l α = eC (k + l) α := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eC_conj (k : ℤ) (α : ℝ) : (starRingEnd ℂ) (eC k α) = eC (-k) α := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

/-- Orthogonality: `∫₀¹ e(kα) dα = [k = 0]`. -/
theorem integral_eC (k : ℤ) :
    ∫ α in (0 : ℝ)..1, eC k α = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [eC]
  · have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      have h1 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h3 : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) Complex.I_ne_zero) h1
    unfold eC
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by ring⟩
    rw [h1, sub_self, zero_div]

/-- A finite sum of continuous functions `ℝ → ℂ` is continuous. -/
theorem continuous_finsum_aux (s : Finset ℤ) (f : ℤ → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact continuous_const
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem continuous_dirichletH (H : ℕ) : Continuous (fun α : ℝ => dirichletH H α) := by
  unfold dirichletH
  exact continuous_finsum_aux _ (fun h α => eC h α) (fun h => continuous_eC h)

theorem continuous_fejerC (H : ℕ) : Continuous (fun α : ℝ => fejerC H α) := by
  unfold fejerC
  first
    | exact (Complex.continuous_conj.comp (continuous_dirichletH H)).mul (continuous_dirichletH H)
    | fun_prop

/-- `|z|² = z · conj z`, with `|z|²` written as `Complex.normSq z`. -/
theorem ofReal_normSq_eq (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  first
    | exact (Complex.mul_conj z).symm
    | exact (Complex.mul_conj' z).symm
    | (apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring)

/-- `conj(D_H(α)) · D_H(α) = ∑_{i, j ∈ [1, H]} e((j - i)α)`. -/
theorem fejerC_eq (H : ℕ) (α : ℝ) :
    fejerC H α = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, eC (j - i) α := by
  unfold fejerC dirichletH
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [eC_conj, eC_add, neg_add_eq_sub]

/-- `S(α) · conj(S(α)) = ∑_{m, m' ∈ s} a m a m' e((m - m')α)`. -/
theorem expSum_mul_conj (a : ℤ → ℝ) (s : Finset ℤ) (α : ℝ) :
    expSum a s α * (starRingEnd ℂ) (expSum a s α)
      = ∑ m ∈ s, ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * eC (m - m') α := by
  unfold expSum
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
  rw [map_mul, Complex.conj_ofReal, eC_conj, mul_mul_mul_comm, eC_add, ← sub_eq_add_neg]

/-- Interval integrals commute with finite sums of continuous complex functions. -/
theorem integral_finset_sum_cont (s : Finset ℤ) (f : ℤ → ℝ → ℂ) (hf : ∀ i, Continuous (f i))
    (a b : ℝ) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i).intervalIntegrable a b)
      ((continuous_finsum_aux s f hf).intervalIntegrable a b), ih]

/-- `∫₀¹ e(kα) |D_H(α)|² dα = ∑_{|h|<H} (H - |h|) [k + h = 0]`. -/
theorem integral_eC_mul_fejerC (H : ℕ) (k : ℤ) :
    ∫ α in (0 : ℝ)..1, eC k α * fejerC H α = (fejerCoeff H k : ℂ) := by
  have hreal : fejerCoeff H k
      = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, (if k + (j - i) = 0 then (1 : ℝ) else 0) :=
    (sum_sum_sub_eq (fun h => if k + h = 0 then (1 : ℝ) else 0) H).symm
  calc ∫ α in (0 : ℝ)..1, eC k α * fejerC H α
      = ∫ α in (0 : ℝ)..1, ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, eC (k + (j - i)) α := by
        refine intervalIntegral.integral_congr (fun α _ => ?_)
        simp only [fejerC_eq, Finset.mul_sum, eC_add]
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∫ α in (0 : ℝ)..1,
          ∑ j ∈ Icc (1 : ℤ) H, eC (k + (j - i)) α :=
        integral_finset_sum_cont (Icc (1 : ℤ) H)
          (fun i α => ∑ j ∈ Icc (1 : ℤ) H, eC (k + (j - i)) α)
          (fun i => continuous_finsum_aux _ (fun j α => eC (k + (j - i)) α)
            (fun j => continuous_eC (k + (j - i)))) 0 1
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H, ∫ α in (0 : ℝ)..1, eC (k + (j - i)) α :=
        Finset.sum_congr rfl (fun i _ =>
          integral_finset_sum_cont (Icc (1 : ℤ) H) (fun j α => eC (k + (j - i)) α)
            (fun j => continuous_eC (k + (j - i))) 0 1)
    _ = ∑ i ∈ Icc (1 : ℤ) H, ∑ j ∈ Icc (1 : ℤ) H,
          (((if k + (j - i) = 0 then (1 : ℝ) else 0 : ℝ)) : ℂ) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [integral_eC]
        split_ifs <;> simp
    _ = (fejerCoeff H k : ℂ) := by
        rw [hreal]
        simp only [Complex.ofReal_sum]

/-- The pair-sum side: `∑_{m, m' ∈ s} a m a m' (H - |m - m'|)₊ = ∑_{|h|<H} (H - |h|) ∑_m a m a (m+h)`. -/
theorem fejer_pair_sum (a : ℤ → ℝ) (s : Finset ℤ) (ha : ∀ m, m ∉ s → a m = 0) (H : ℕ) :
    ∑ m ∈ s, ∑ m' ∈ s, a m * a m' * fejerCoeff H (m - m')
      = ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * ∑ m ∈ s, a m * a (m + h) := by
  have hinner : ∀ m h : ℤ,
      ∑ m' ∈ s, a m' * (if m - m' + h = 0 then (1 : ℝ) else 0) = a (m + h) := by
    intro m h
    have h1 : ∀ m' : ℤ, a m' * (if m - m' + h = 0 then (1 : ℝ) else 0)
        = if m + h = m' then a m' else 0 := by
      intro m'
      by_cases hm : m + h = m'
      · rw [if_pos hm, if_pos (show m - m' + h = 0 by omega), mul_one]
      · rw [if_neg hm, if_neg (show ¬(m - m' + h = 0) by omega), mul_zero]
    simp only [h1]
    rw [Finset.sum_ite_eq]
    by_cases hs : m + h ∈ s
    · rw [if_pos hs]
    · rw [if_neg hs, ha _ hs]
  calc ∑ m ∈ s, ∑ m' ∈ s, a m * a m' * fejerCoeff H (m - m')
      = ∑ m ∈ s, ∑ m' ∈ s, ∑ h ∈ Ioo (-(H : ℤ)) H,
          ((H : ℝ) - |(h : ℝ)|) * (a m * (a m' * (if m - m' + h = 0 then (1 : ℝ) else 0))) := by
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
        unfold fejerCoeff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        ring
    _ = ∑ m ∈ s, ∑ h ∈ Ioo (-(H : ℤ)) H, ∑ m' ∈ s,
          ((H : ℝ) - |(h : ℝ)|) * (a m * (a m' * (if m - m' + h = 0 then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    _ = ∑ h ∈ Ioo (-(H : ℤ)) H, ∑ m ∈ s, ∑ m' ∈ s,
          ((H : ℝ) - |(h : ℝ)|) * (a m * (a m' * (if m - m' + h = 0 then (1 : ℝ) else 0))) :=
        Finset.sum_comm
    _ = ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * ∑ m ∈ s, a m * a (m + h) := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.mul_sum, ← Finset.mul_sum, hinner m h]

/-- The circle-method identity: `∫₀¹ |S(α)|² |D_H(α)|² dα = ∑_{|h|<H} (H - |h|) ∑_{m ∈ s} a m a (m+h)`,
for any `a` vanishing outside the finite set `s`. -/
theorem integral_normSq_expSum_dirichletH (a : ℤ → ℝ) (s : Finset ℤ)
    (ha : ∀ m, m ∉ s → a m = 0) (H : ℕ) :
    ∫ α in (0 : ℝ)..1, Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α)
      = ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * ∑ m ∈ s, a m * a (m + h) := by
  have hterm : ∀ m m' : ℤ, Continuous (fun α : ℝ =>
      ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α)) :=
    fun m m' => continuous_const.mul ((continuous_eC (m - m')).mul (continuous_fejerC H))
  have hpt : ∀ α : ℝ,
      ((Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α) : ℝ) : ℂ)
        = ∑ m ∈ s, ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α) := by
    intro α
    rw [Complex.ofReal_mul, ofReal_normSq_eq, ofReal_normSq_eq, expSum_mul_conj,
      mul_comm (dirichletH H α), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m' _ => ?_)
    unfold fejerC
    ring
  have hC : ((∫ α in (0 : ℝ)..1,
        Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α) : ℝ) : ℂ)
      = ((∑ m ∈ s, ∑ m' ∈ s, a m * a m' * fejerCoeff H (m - m') : ℝ) : ℂ) := by
    calc ((∫ α in (0 : ℝ)..1,
          Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α) : ℝ) : ℂ)
        = ∫ α in (0 : ℝ)..1,
            ((Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α) : ℝ) : ℂ) :=
          intervalIntegral.integral_ofReal.symm
      _ = ∫ α in (0 : ℝ)..1,
            ∑ m ∈ s, ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α) :=
          intervalIntegral.integral_congr (fun α _ => hpt α)
      _ = ∑ m ∈ s, ∫ α in (0 : ℝ)..1,
            ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α) :=
          integral_finset_sum_cont s
            (fun m α => ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α))
            (fun m => continuous_finsum_aux s
              (fun m' α => ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α))
              (fun m' => hterm m m')) 0 1
      _ = ∑ m ∈ s, ∑ m' ∈ s, ∫ α in (0 : ℝ)..1,
            ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α) :=
          Finset.sum_congr rfl (fun m _ =>
            integral_finset_sum_cont s
              (fun m' α => ((a m : ℂ) * (a m' : ℂ)) * (eC (m - m') α * fejerC H α))
              (fun m' => hterm m m') 0 1)
      _ = ∑ m ∈ s, ∑ m' ∈ s, ((a m : ℂ) * (a m' : ℂ)) * (fejerCoeff H (m - m') : ℂ) := by
          refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
          rw [intervalIntegral.integral_const_mul, integral_eC_mul_fejerC]
      _ = ((∑ m ∈ s, ∑ m' ∈ s, a m * a m' * fejerCoeff H (m - m') : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hR : (∫ α in (0 : ℝ)..1,
        Complex.normSq (expSum a s α) * Complex.normSq (dirichletH H α))
      = ∑ m ∈ s, ∑ m' ∈ s, a m * a m' * fejerCoeff H (m - m') :=
    Complex.ofReal_injective hC
  rw [hR, fejer_pair_sum a s ha H]

/-- Windows starting outside `[-H, X]` miss the support `[1, X]`. -/
theorem window_sum_eq_zero (a : ℤ → ℝ) (X H : ℕ) (ha : ∀ m, m ∉ Icc (1 : ℤ) X → a m = 0)
    (n : ℤ) (hn : n ∉ Icc (-(H : ℤ)) X) : ∑ m ∈ Ioc n (n + H), a m = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  apply ha
  simp only [mem_Ioc, mem_Icc] at hm hn ⊢
  omega

/-- The finite circle-method identity for windows: for `a` supported on `[1, X]`,
`∑_{n=-H}^{X} (∑_{n<m≤n+H} a m)² = ∫₀¹ |S(α)|² |D_H(α)|² dα` (all other windows vanish by
`window_sum_eq_zero`). -/
theorem circle_method_window (a : ℤ → ℝ) (X H : ℕ) (ha : ∀ m, m ∉ Icc (1 : ℤ) X → a m = 0) :
    ∑ n ∈ Icc (-(H : ℤ)) X, (∑ m ∈ Ioc n (n + H), a m) ^ 2
      = ∫ α in (0 : ℝ)..1,
          Complex.normSq (expSum a (Icc (1 : ℤ) X) α) * Complex.normSq (dirichletH H α) := by
  rw [window_identity a X H ha, integral_normSq_expSum_dirichletH a _ ha H]

end MPCClean

#print axioms MPCClean.integral_eC
#print axioms MPCClean.fejerC_eq
#print axioms MPCClean.integral_eC_mul_fejerC
#print axioms MPCClean.fejer_pair_sum
#print axioms MPCClean.integral_normSq_expSum_dirichletH
#print axioms MPCClean.window_sum_eq_zero
#print axioms MPCClean.circle_method_window
