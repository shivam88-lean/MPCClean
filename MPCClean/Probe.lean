import Mathlib

/-! Temporary (run 14): print whether some Mathlib names exist, and their types, and list the
constants whose names mention Mertens or harmonic sums. Never fails. Removed once the run's
files compile. -/

open Lean in
run_cmd do
  let env ← getEnv
  for n in [`Multipliable.tprod_mul, `tprod_mul, `tprod_congr, `tprod_one,
      `Nat.Coprime.prod_right, `Nat.coprime_prod_right_iff, `Nat.coprime_primes,
      `Nat.Coprime.mul_dvd_of_dvd_of_dvd, `Finset.dvd_prod_of_mem, `Finset.sum_Icc_succ_top,
      `Finset.Icc_eq_empty, `Nat.card_Icc, `Nat.mul_div_le, `Nat.div_mul_le_self,
      `Nat.mul_div_cancel', `Nat.mul_div_cancel_left, `Real.rpow_le_rpow_of_exponent_le,
      `Real.log_le_log, `one_sub_div, `one_add_div, `div_mul_div_comm, `div_eq_one_iff_eq,
      `Summable.of_nonneg_of_le, `multipliable_one_add_of_summable, `eq_div_iff,
      `Real.rexp_tsum_eq_tprod, `Real.summable_log_one_add_of_summable, `harmonic,
      `harmonic_le_one_add_log, `log_add_one_le_harmonic, `log_le_harmonic,
      `ArithmeticFunction.IsMultiplicative, `EulerProduct.eulerProduct_tprod,
      `ArithmeticFunction.IsMultiplicative.eulerProduct_tprod, `Finset.sum_range_by_parts,
      `sum_mul_eq_sub_sub_integral_mul, `Nat.sum_divisors_eq_sum_properDivisors_add_self,
      `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq, `Nat.Squarefree.ext_iff,
      `Nat.squarefree_mul_iff, `Nat.divisors_filter_squarefree, `HasProd,
      `Multipliable.hasProd, `ge_of_tendsto', `Real.tendsto_sum_range_one_div_nat_succ_atTop,
      `Nat.Primes.summable_rpow, `Finset.prod_pos] do
    match env.find? n with
    | some ci => logInfo m!"PROBE {n} : {ci.type}"
    | none => logInfo m!"PROBE MISSING {n}"
  let hits := env.constants.fold (fun (acc : Array Name) n _ =>
    let s := n.toString
    if n.isInternalDetail || (s.splitOn "_private").length > 1 then acc
    else if (s.splitOn "ertens").length > 1 || (s.splitOn "ulerMascheroni").length > 1
        || (s.splitOn "harmonic_").length > 1 || (s.splitOn "Chebyshev.").length > 1
        || (s.splitOn "sum_inv_prime").length > 1 || (s.splitOn "one_div_prime").length > 1
      then acc.push n else acc) #[]
  logInfo m!"PROBE SEARCH {hits.size}: {hits.toList}"
