import MPCClean.MontgomeryInputs

/-!
# Montgomery–Vaughan's mean value theorem from Hilbert's inequality (run 13, angle 13 step 3)

`MontgomeryVaughanStatement` (`MontgomeryInputs.lean`, eq. 4.6 of Goldston's notes) says that for a
finite set `s` of positive integers, `a : ℕ → ℂ` and `T ≥ 0`,
`|∫₀ᵀ |∑_{n∈s} a(n) n^{-it}|² dt - T ∑ |a(n)|²| ≤ C ∑ n |a(n)|²` for an absolute constant `C`.

This file proves, with no unproved inputs, the exact identity behind it for every finite set `s`
of positive integers (`integral_normSq_dirichlet`; positivity is needed, since Mathlib's
`0^{-it}` is `0` for `t ≠ 0`):
`∫₀ᵀ |∑ a(n) n^{-it}|² dt = ∑_{m,n∈s} a(m) conj(a(n)) K(log n - log m, T)`,
where `K(c, T) = ∫₀ᵀ e^{ict} dt`, i.e. `K(0, T) = T` and `K(c, T) = (e^{icT} - 1)/(ic)` for `c ≠ 0`
(`expKernel`, `integral_exp_ofReal_mul_I`).

It then states the Montgomery–Vaughan form of Hilbert's inequality (`HilbertMVStatement`; known:
Montgomery–Vaughan, "Hilbert's inequality", J. London Math. Soc. (2) 8 (1974), 73–82, the
weighted form with constant `3π/2`, as quoted in arXiv 2203.14950, eq. (1.3)): for distinct
reals `λ_n` and `δ_n ≤ min_{m ≠ n} |λ_m - λ_n|`, `δ_n > 0`,
`|∑_{m ≠ n} b(m) conj(b(n))/(λ_m - λ_n)| ≤ (3π/2) ∑ |b(n)|²/δ_n`.
It is not proved here.

`mv_bound_of_hilbert` proves, from `HilbertMVStatement`, the bound with `C = 6π` for every real
`T`, and `montgomeryVaughan_of_hilbert` packages it as `HilbertMVStatement →
MontgomeryVaughanStatement`. The diagonal gives `T ∑ |a(n)|²`; the off-diagonal is
`i·H(b) - i·H(a)` with `b(n) = a(n) n^{-iT}` and `H(c) = ∑_{m≠n} c(m) conj(c(n))/(log m - log n)`;
each is at most `(3π/2) ∑ |a(n)|²/δ_n`, and `δ_n = 1/(2n)` is admissible since
`|log m - log n| ≥ 1/(2n)` for positive integers `m ≠ n` (`log_gap`).

Nothing here is new mathematics. It reduces `MontgomeryVaughanStatement` to Hilbert's inequality.
It does not change the conditional backbone (`Backbone.lean` never uses
`MontgomeryVaughanStatement`); on the `α ≤ 1` side, `MontgomeryAssemblyStatement` still takes
`MontgomeryVaughanStatement` as a premise, so one named input is traded for another, more basic one.
-/

open Finset

namespace MPCClean

/-- `K(c, T) = ∫₀ᵀ e^{ict} dt`: `T` if `c = 0`, else `(e^{icT} - 1)/(ic)`. -/
noncomputable def expKernel (c T : ℝ) : ℂ :=
  if c = 0 then (T : ℂ)
  else (Complex.exp (((c * T : ℝ) : ℂ) * Complex.I) - 1) / ((c : ℂ) * Complex.I)

theorem integral_exp_ofReal_mul_I (c T : ℝ) :
    ∫ t in (0 : ℝ)..T, Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) = expKernel c T := by
  unfold expKernel
  split_ifs with hc
  · subst hc
    first
      | (simp; done)
      | (simp [Complex.real_smul]; done)
      | norm_num [intervalIntegral.integral_const]
  · have hcI : (c : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) Complex.I_ne_zero
    have hf : (fun t : ℝ => Complex.exp (((c * t : ℝ) : ℂ) * Complex.I))
        = fun t : ℝ => Complex.exp (((c : ℂ) * Complex.I) * (t : ℂ)) := by
      funext t
      congr 1
      push_cast
      ring
    rw [hf, integral_exp_mul_complex hcI]
    have e1 : ((c : ℂ) * Complex.I) * ((T : ℝ) : ℂ) = (((c * T : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    have e0 : ((c : ℂ) * Complex.I) * (((0 : ℝ)) : ℂ) = 0 := by simp
    rw [e1, e0, Complex.exp_zero]

/-- `n^{-it} = e^{-i t log n}` for `n > 0`. -/
theorem natCast_cpow_neg_mul_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I))
      = Complex.exp (((-(Real.log n * t) : ℝ) : ℂ) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    first
      | exact (Complex.natCast_log).symm
      | (rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)])
      | simp [Complex.ofReal_log]
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  congr 1
  push_cast
  ring

/-- `x e^{-iut} · conj(y e^{-ivt}) = x conj(y) e^{i(v - u)t}`. -/
theorem mul_conj_exp (x y : ℂ) (u v t : ℝ) :
    x * Complex.exp (((-(u * t) : ℝ) : ℂ) * Complex.I)
      * (starRingEnd ℂ) (y * Complex.exp (((-(v * t) : ℝ) : ℂ) * Complex.I))
      = x * (starRingEnd ℂ) y * Complex.exp ((((v - u) * t : ℝ) : ℂ) * Complex.I) := by
  rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `|∑ a(n) e^{-iλ_n t}|² = ∑_{m,n} a(m) conj(a(n)) e^{i(λ_n - λ_m)t}`. -/
theorem normSq_sum_exp_eq (s : Finset ℕ) (a : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) :
    ((Complex.normSq (∑ n ∈ s, a n * Complex.exp (((-(lam n * t) : ℝ) : ℂ) * Complex.I)) : ℝ) : ℂ)
      = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n)
          * Complex.exp ((((lam n - lam m) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.mul_conj, map_sum]
  first
    | rw [Finset.sum_mul_sum]
    | (rw [Finset.sum_mul]; simp_rw [Finset.mul_sum])
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  exact mul_conj_exp (a m) (a n) (lam m) (lam n) t

/-- A finite sum of continuous functions `ℝ → ℂ` is continuous (by induction on `s`). -/
theorem continuous_sum_of_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact continuous_const
  · intro i s hi ih hf
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- `∫ₐᵇ ∑_{i∈s} f_i = ∑_{i∈s} ∫ₐᵇ f_i` for continuous `f_i` (by induction on `s`, from
`intervalIntegral.integral_add`). -/
theorem integral_finset_sum_of_continuous {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hfi.intervalIntegrable a b)
      ((continuous_sum_of_mem s f hfs).intervalIntegrable a b), ih hfs]

/-- **The exact mean value identity**: for a finite set `s` of positive integers,
`∫₀ᵀ |∑_{n∈s} a(n) n^{-it}|² dt = ∑_{m,n∈s} a(m) conj(a(n)) K(log n - log m, T)`. -/
theorem integral_normSq_dirichlet (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (a : ℕ → ℂ) (T : ℝ) :
    (((∫ t in (0 : ℝ)..T,
        Complex.normSq (∑ n ∈ s, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))) : ℝ) : ℂ)
      = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n)
          * expKernel (Real.log n - Real.log m) T := by
  have h1 : (fun t : ℝ => Complex.normSq (∑ n ∈ s, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))))
      = fun t : ℝ => Complex.normSq (∑ n ∈ s, a n
          * Complex.exp (((-(Real.log n * t) : ℝ) : ℂ) * Complex.I)) := by
    funext t
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [natCast_cpow_neg_mul_I (hs n hn)]
  rw [h1, ← intervalIntegral.integral_ofReal]
  have h2 : (fun t : ℝ => ((Complex.normSq (∑ n ∈ s, a n
          * Complex.exp (((-(Real.log n * t) : ℝ) : ℂ) * Complex.I)) : ℝ) : ℂ))
      = fun t : ℝ => ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n)
          * Complex.exp ((((Real.log n - Real.log m) * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    exact normSq_sum_exp_eq s a (fun n => Real.log n) t
  rw [h2, integral_finset_sum_of_continuous]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_finset_sum_of_continuous]
    · apply Finset.sum_congr rfl
      intro n _
      rw [intervalIntegral.integral_const_mul, integral_exp_ofReal_mul_I]
    · intro n _
      try beta_reduce
      first | fun_prop | continuity
  · intro m _
    try beta_reduce
    exact continuous_sum_of_mem _ _ (fun n _ => by try beta_reduce; first | fun_prop | continuity)

/-- `x (E - 1)/(i(v - u)) = i·x E/(u - v) - i·x/(u - v)` (no hypotheses: both sides are `0` when
`u = v`, by Lean's convention `0⁻¹ = 0`). -/
theorem kernel_term_eq (x E : ℂ) (u v : ℝ) :
    x * ((E - 1) / (((v - u : ℝ) : ℂ) * Complex.I))
      = Complex.I * (x * E / ((u - v : ℝ) : ℂ)) - Complex.I * (x / ((u - v : ℝ) : ℂ)) := by
  have h : ((u - v : ℝ) : ℂ) = -((v - u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  simp only [div_eq_mul_inv, mul_inv, Complex.inv_I, inv_neg]
  ring

/-- `|log m - log n| ≥ 1/(2n)` for positive integers `m ≠ n`. -/
theorem log_gap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    1 / (2 * (n : ℝ)) ≤ |Real.log m - Real.log n| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn'
  have h2n : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn' (by linarith)
  have h2n' : 0 < 1 / (2 * (n : ℝ)) := by positivity
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · -- `m < n`: `log n - log m ≥ 1 - m/n ≥ 1/n`.
    have h1 : Real.log ((m : ℝ) / n) ≤ (m : ℝ) / n - 1 := by
      first
        | exact Real.log_le_sub_one_of_pos (div_pos hm' hn')
        | exact Real.log_le_sub_one_of_nonneg (div_pos hm' hn').le
    rw [Real.log_div hm'.ne' hn'.ne'] at h1
    have h2 : (m : ℝ) + 1 ≤ n := by
      have : m + 1 ≤ n := hlt
      exact_mod_cast this
    have h3 : (m : ℝ) / n ≤ 1 - 1 / n := by
      rw [div_le_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne', one_mul]
      linarith
    have hpos : 0 < Real.log n - Real.log m := by linarith
    rw [abs_sub_comm, abs_of_pos hpos]
    linarith
  · -- `m > n`: `log m - log n ≥ 1 - n/m ≥ 1/(2n)`.
    have h1 : Real.log ((n : ℝ) / m) ≤ (n : ℝ) / m - 1 := by
      first
        | exact Real.log_le_sub_one_of_pos (div_pos hn' hm')
        | exact Real.log_le_sub_one_of_nonneg (div_pos hn' hm').le
    rw [Real.log_div hn'.ne' hm'.ne'] at h1
    have h2 : (n : ℝ) + 1 ≤ m := by
      have : n + 1 ≤ m := hgt
      exact_mod_cast this
    have h2n0 : (0 : ℝ) < 2 * n := by positivity
    have h3 : (m : ℝ) / (2 * n) ≤ m - n := by
      rw [div_le_iff₀ h2n0]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - n - 1) (by linarith : (0 : ℝ) ≤ 2 * n - 1)]
    have h4 : (n : ℝ) / m ≤ 1 - 1 / (2 * n) := by
      rw [div_le_iff₀ hm', sub_mul, one_mul, one_div_mul_eq_div]
      linarith
    have hpos : 0 < Real.log m - Real.log n := by linarith
    rw [abs_of_pos hpos]
    linarith

/-- `|e^{ix}|² = 1` for real `x`. -/
theorem normSq_exp_ofReal_mul_I' (x : ℝ) :
    Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  first
    | exact Complex.normSq_exp_ofReal_mul_I x
    | (rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.normSq_add_mul_I]
       exact Real.cos_sq_add_sin_sq x)

/-- STATEMENT of a known theorem (Montgomery–Vaughan, "Hilbert's inequality", J. London Math. Soc.
(2) 8 (1974), 73–82, the weighted generalized Hilbert inequality, constant `3π/2`; not proved
here). For a finite index set `s`, reals `λ_n`, and
`δ_n > 0` with `δ_n ≤ |λ_m - λ_n|` for all `m ≠ n` in `s` (so the `λ_n` are distinct and `δ_n` is
at most the true gap), and any `b : ℕ → ℂ`,
`|∑_{m ≠ n} b(m) conj(b(n))/(λ_m - λ_n)| ≤ (3π/2) ∑ |b(n)|²/δ_n`. -/
def HilbertMVStatement : Prop :=
  ∀ (s : Finset ℕ) (lam δ : ℕ → ℝ) (b : ℕ → ℂ),
    (∀ n ∈ s, 0 < δ n) →
    (∀ m ∈ s, ∀ n ∈ s, m ≠ n → δ n ≤ |lam m - lam n|) →
    ‖∑ m ∈ s, ∑ n ∈ s.erase m, b m * (starRingEnd ℂ) (b n) / ((lam m - lam n : ℝ) : ℂ)‖
      ≤ 3 * Real.pi / 2 * ∑ n ∈ s, Complex.normSq (b n) / δ n

/-- **Montgomery–Vaughan's mean value theorem from Hilbert's inequality**, explicit form: for a
finite set `s` of positive integers, any `a : ℕ → ℂ` and any real `T`,
`|∫₀ᵀ |∑ a(n) n^{-it}|² dt - T ∑ |a(n)|²| ≤ 6π ∑ n |a(n)|²`. -/
theorem mv_bound_of_hilbert (hH : HilbertMVStatement) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0 : ℝ)..T,
        Complex.normSq (∑ n ∈ s, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))))
        - T * ∑ n ∈ s, Complex.normSq (a n)|
      ≤ 6 * Real.pi * ∑ n ∈ s, (n : ℝ) * Complex.normSq (a n) := by
  have hδpos : ∀ n ∈ s, 0 < 1 / (2 * (n : ℝ)) := by
    intro n hn
    have h : (0 : ℝ) < n := by exact_mod_cast hs n hn
    positivity
  have hgap : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → 1 / (2 * (n : ℝ)) ≤ |Real.log m - Real.log n| :=
    fun m hm n hn hmn => log_gap (hs m hm) (hs n hn) hmn
  have hA : ‖∑ m ∈ s, ∑ n ∈ s.erase m,
        a m * (starRingEnd ℂ) (a n) / ((Real.log m - Real.log n : ℝ) : ℂ)‖
      ≤ 3 * Real.pi / 2 * ∑ n ∈ s, Complex.normSq (a n) / (1 / (2 * (n : ℝ))) :=
    hH s (fun n => Real.log n) (fun n => 1 / (2 * (n : ℝ))) a hδpos hgap
  have hB : ‖∑ m ∈ s, ∑ n ∈ s.erase m,
        a m * Complex.exp (((-(Real.log m * T) : ℝ) : ℂ) * Complex.I)
          * (starRingEnd ℂ) (a n * Complex.exp (((-(Real.log n * T) : ℝ) : ℂ) * Complex.I))
          / ((Real.log m - Real.log n : ℝ) : ℂ)‖
      ≤ 3 * Real.pi / 2 * ∑ n ∈ s,
          Complex.normSq (a n * Complex.exp (((-(Real.log n * T) : ℝ) : ℂ) * Complex.I))
            / (1 / (2 * (n : ℝ))) :=
    hH s (fun n => Real.log n) (fun n => 1 / (2 * (n : ℝ)))
      (fun k => a k * Complex.exp (((-(Real.log k * T) : ℝ) : ℂ) * Complex.I)) hδpos hgap
  have hdiag : ∀ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n)
        * expKernel (Real.log n - Real.log m) T
      = (T : ℂ) * ((Complex.normSq (a m) : ℝ) : ℂ)
        + (Complex.I * ∑ n ∈ s.erase m,
            a m * Complex.exp (((-(Real.log m * T) : ℝ) : ℂ) * Complex.I)
              * (starRingEnd ℂ) (a n * Complex.exp (((-(Real.log n * T) : ℝ) : ℂ) * Complex.I))
              / ((Real.log m - Real.log n : ℝ) : ℂ)
          - Complex.I * ∑ n ∈ s.erase m,
              a m * (starRingEnd ℂ) (a n) / ((Real.log m - Real.log n : ℝ) : ℂ)) := by
    intro m hm
    rw [← Finset.add_sum_erase s _ hm]
    congr 1
    · unfold expKernel
      rw [if_pos (sub_self _), Complex.mul_conj]
      ring
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hnm : n ≠ m := Finset.ne_of_mem_erase hn
      have hns : n ∈ s := Finset.mem_of_mem_erase hn
      have hne : Real.log n - Real.log m ≠ 0 := by
        have hg := hgap n hns m hm hnm
        have hp := hδpos m hm
        exact abs_pos.mp (lt_of_lt_of_le hp hg)
      unfold expKernel
      rw [if_neg hne, mul_conj_exp]
      exact kernel_term_eq _ _ _ _
  have hkey : ((((∫ t in (0 : ℝ)..T,
        Complex.normSq (∑ n ∈ s, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))))
        - T * ∑ n ∈ s, Complex.normSq (a n)) : ℝ) : ℂ)
      = Complex.I * ∑ m ∈ s, ∑ n ∈ s.erase m,
            a m * Complex.exp (((-(Real.log m * T) : ℝ) : ℂ) * Complex.I)
              * (starRingEnd ℂ) (a n * Complex.exp (((-(Real.log n * T) : ℝ) : ℂ) * Complex.I))
              / ((Real.log m - Real.log n : ℝ) : ℂ)
        - Complex.I * ∑ m ∈ s, ∑ n ∈ s.erase m,
            a m * (starRingEnd ℂ) (a n) / ((Real.log m - Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, integral_normSq_dirichlet s hs a T, Finset.sum_congr rfl hdiag]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Complex.ofReal_mul, Complex.ofReal_sum]
    ring
  have hbn : ∀ n ∈ s,
      Complex.normSq (a n * Complex.exp (((-(Real.log n * T) : ℝ) : ℂ) * Complex.I))
        / (1 / (2 * (n : ℝ))) = 2 * ((n : ℝ) * Complex.normSq (a n)) := by
    intro n _
    rw [Complex.normSq_mul, normSq_exp_ofReal_mul_I', mul_one, div_div_eq_mul_div, div_one]
    ring
  have han : ∀ n ∈ s, Complex.normSq (a n) / (1 / (2 * (n : ℝ)))
      = 2 * ((n : ℝ) * Complex.normSq (a n)) := by
    intro n _
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hkey]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  refine (add_le_add hB hA).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl hbn, Finset.sum_congr rfl han, ← Finset.mul_sum]
  ring

/-- `HilbertMVStatement → MontgomeryVaughanStatement`, with `C = 6π` (`mv_bound_of_hilbert`). -/
theorem montgomeryVaughan_of_hilbert (hH : HilbertMVStatement) : MontgomeryVaughanStatement :=
  ⟨6 * Real.pi, fun s hs a T _ => mv_bound_of_hilbert hH s hs a T⟩

end MPCClean

#print axioms MPCClean.integral_exp_ofReal_mul_I
#print axioms MPCClean.natCast_cpow_neg_mul_I
#print axioms MPCClean.mul_conj_exp
#print axioms MPCClean.normSq_sum_exp_eq
#print axioms MPCClean.continuous_sum_of_mem
#print axioms MPCClean.integral_finset_sum_of_continuous
#print axioms MPCClean.integral_normSq_dirichlet
#print axioms MPCClean.kernel_term_eq
#print axioms MPCClean.log_gap
#print axioms MPCClean.normSq_exp_ofReal_mul_I'
#print axioms MPCClean.mv_bound_of_hilbert
#print axioms MPCClean.montgomeryVaughan_of_hilbert
