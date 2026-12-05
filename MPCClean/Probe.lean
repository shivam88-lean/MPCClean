import Mathlib

/-! Temporary probe (run 12): lists Mathlib names relevant to the next steps. Removed after use. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let pats : List String := ["Chebyshev.psi", "Chebyshev.theta", "chebyshev", "PrimeNumberTheorem",
    "primeNumberTheorem", "primeCounting_", "vonMangoldt_sum", "vonMangoldt_le", "sum_vonMangoldt",
    "integral_of_hasDerivAt_of_tendsto", "tendsto_arctan", "inv_one_add_sq", "tendsto_inv_atBot_zero",
    "ContinuousAt.inv₀", "HasDerivAt.arctan", "integrable_zero", "IsEquivalent", "psi_asymp",
    "tendsto_psi", "theta_asymp", "Brun", "selberg"]
  let out : Array String := env.constants.fold (fun acc n _ =>
    let s := n.toString
    if n.isInternal || s.startsWith "Polynomial." then acc
    else if pats.any (fun p => (s.splitOn p).length > 1) then acc.push s else acc) #[]
  logInfo m!"PROBE {out.size} names: {String.intercalate " ; " out.toList}"
