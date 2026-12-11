import Mathlib

/-!
# Temporary name probe (run 25)

Lists Mathlib declarations whose names contain the given fragments, so that the K1, L3 and crude
bound proofs (`FejerKernel`, `FejerRepr`, `FejerCrude`) can be fixed against the right names.
No theorems. To be removed.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let keys := ["integral_Ioi_of_hasDerivAt", "integrableOn_Ioi_deriv", "tendsto_pow_mul_exp_neg",
    "hasDerivAt_arctan", "integrable_prod_iff", "integral_prod_left", "continuous_parametric",
    "setIntegral_union", "integral_union", "setIntegral_congr", "Integrable.congr",
    "squeeze_zero_norm", "mul_le_of_le_one_right", "abs_exp", "atTop_div_const",
    "const_mul_atTop", "intervalIntegrable_iff_integrableOn_Ioc", "intervalIntegral.integral_div",
    "intervalIntegral.integral_mul_const", "tendsto_pow_log_div_mul_add", "ofPred_eq_eq_singleton",
    "setOf_eq_eq_singleton", "integral_comp_mul_left_Ioi", "Ioc_union_Ioi", "intervalIntegrable_const"]
  let mut hits : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    let s := n.toString
    if keys.any (fun k => (s.splitOn k).length > 1) && !n.isInternal then
      hits := hits.push n
  logInfo m!"PROBE {hits.size} hits: {hits}"
