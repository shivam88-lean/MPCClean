import Mathlib

/-!
# Temporary name probe (run 24)

Lists Mathlib declarations whose names contain the given fragments, so the next steps of G3
(the kernel integral `∫_{t>0} (sin κt/t)² dt = πκ/2`, Jordan's inequality, improper integrals of
`t^a` and of derivatives on `(a, ∞)`) can use the right names. No theorems. To be removed.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let keys := ["sinc", "integral_sin", "mul_le_sin", "sin_le", "rpow_of_lt", "log_le_rpow",
    "integral_Ioi_of_hasDerivAt", "integrableOn_Ioi_deriv", "fejer", "Fejer", "dirichlet",
    "Dirichlet_integral", "sin_div", "pow_log_div", "Ioc_union_Ioi", "integral_comp_mul_left_Ioi",
    "setIntegral_mono", "integral_mul_deriv_eq"]
  let mut hits : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    let s := n.toString
    if keys.any (fun k => (s.splitOn k).length > 1) && !n.isInternal then
      hits := hits.push n
  logInfo m!"PROBE {hits.size} hits: {hits}"
