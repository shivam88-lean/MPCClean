import MPCClean.PrimePairs

/-!
# The product defining `twinConst` converges (run 11)

`PrimePairs.lean` defines the twin prime constant as a `tprod`,
`C₂ = ∏'_{p > 2 prime} (1 - 1/(p-1)²)`. In Mathlib a `tprod` of a family that is not
multipliable is `1` by convention, so until this file the repository never showed that
`twinConst` is the twin prime constant rather than that junk value. `twinConst_multipliable`
proves the family is multipliable, so `twinConst` is the value of the convergent product.
This matters for `SingSeriesAvgStatement` in `Backbone.lean`, which is true only for the
correct constant.
-/

namespace MPCClean

/-- `∑_n 1/(n-1)²` converges (the terms at `n = 0, 1` are `1` and `1/0 = 0`). -/
theorem summable_one_div_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h' : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 2) :=
    (summable_nat_add_iff 1).mpr h
  refine h'.congr (fun n => ?_)
  first
    | (push_cast; ring)
    | (push_cast; ring_nf)
    | (simp; ring_nf)
    | norm_num

/-- The terms `1/(p-1)²` over odd primes are summable. -/
theorem summable_twinTerm :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 / ((p.1 : ℝ) - 1) ^ 2) :=
  summable_one_div_sub_one_sq.comp_injective Subtype.val_injective

/-- The family `1 - 1/(p-1)²` over odd primes is multipliable, so `twinConst` is the value of
the convergent product. -/
theorem twinConst_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)) := by
  have hs := summable_twinTerm
  have hn : Summable
      (fun p : {p : ℕ // p.Prime ∧ 2 < p} => ‖-(1 / ((p.1 : ℝ) - 1) ^ 2)‖) := by
    simpa only [norm_neg, Real.norm_eq_abs] using hs.abs
  have key : Multipliable
      (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 + -(1 / ((p.1 : ℝ) - 1) ^ 2)) := by
    first
      | exact multipliable_one_add_of_summable hn
      | exact Real.multipliable_one_add_of_summable hs.neg
      | exact multipliable_one_add_of_summable
          (f := fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p.1 : ℝ) - 1) ^ 2)) hn
  simpa only [← sub_eq_add_neg] using key

end MPCClean

#print axioms MPCClean.summable_one_div_sub_one_sq
#print axioms MPCClean.summable_twinTerm
#print axioms MPCClean.twinConst_multipliable
