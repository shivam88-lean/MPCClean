import Mathlib

/-! Temporary (run 13): print whether some Mathlib names exist, and their types. Never fails.
Removed once the run's files compile. -/

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`Finset.prod_one_add, `Finset.prod_add, `Finset.sum_powerset_insert,
      `Finset.prod_primes_dvd, `Nat.Ioc_filter_dvd_card_eq_div, `integral_exp_mul_complex,
      `Complex.normSq_exp_ofReal_mul_I, `Complex.inv_I, `Complex.norm_real,
      `Real.log_le_sub_one_of_pos, `div_le_iff₀, `one_div_mul_eq_div, `sum_le_tsum,
      `Summable.sum_le_tsum, `Finset.sum_mul_sum, `Complex.mul_conj,
      `intervalIntegral.integral_ofReal, `intervalIntegral.integral_finset_sum, `Real.exp_sum,
      `one_add_div, `inv_neg, `div_div_eq_mul_div, `Complex.ofReal_log, `Complex.natCast_log,
      `Complex.cpow_def_of_ne_zero, `Nat.card_Ioc, `Nat.div_le_div_right, `Nat.div_pos,
      `Finset.add_sum_erase, `Real.summable_one_div_nat_pow, `Finset.card_image_le,
      `Nat.cast_div_le, `Real.add_one_le_exp, `Finset.prod_div_distrib,
      `intervalIntegral.integral_const_mul, `mul_mul_mul_comm, `Complex.exp_conj,
      `Complex.conj_ofReal, `Complex.conj_I, `Finset.induction_on] do
    match env.find? n with
    | some ci => logInfo m!"PROBE {n} : {ci.type}"
    | none => logInfo m!"PROBE MISSING {n}"
