import Mathlib

/-!
# Probe (run 43): Mathlib v4.36.0 inventory 2, by name search over the environment

Scratch file on the branch `probe/run43` only; `main` never imports it. The command
`#mpc_inventory` prints every non-internal constant whose name contains one of the patterns below
(run 42's guessed `#check` names missed some). The `#check` lines after it test the exact names
`PsiOnePerron.lean` relies on; a failed `#check` is a finding, not a bug.
-/

open Lean Elab Command

elab "#mpc_inventory" : command => do
  let env ← getEnv
  let pats : List String := ["mellin", "Mellin", "perron", "Perron", "esidue",
    "VerticalIntegrable", "verticalIntegral", "_rect", "Rect", "ectangle", "fourier_inversion",
    "fourierInv", "integral_tsum", "tsum_integral", "LSeries_vonMangoldt", "LSeriesSummable_vonMangoldt",
    "integral_cpow", "inv_one_add_sq", "cpow_neg", "div_cpow", "inv_cpow", "mul_cpow_ofReal"]
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let names := env.constants.fold (fun (acc : Array String) n _ =>
    let s := n.toString
    if !n.isInternal && pats.any (fun p => (s.splitOn p).length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then acc.push s else acc) #[]
  let sorted := names.qsort (fun a b => a < b)
  logInfo m!"MPC_INVENTORY {sorted.size} names:\n{String.intercalate "\n" sorted.toList}"

#mpc_inventory

open scoped ArithmeticFunction.vonMangoldt

#check @mellin_inversion
#check @mellinInv
#check @VerticalIntegrable
#check @MellinConvergent
#check @HasMellin
#check @hasMellin_one_Ioc
#check @hasMellin_cpow_Ioc
#check @mellin_cpow_Ioc
#check @MeasureTheory.integral_tsum_of_summable_integral_norm
#check @MeasureTheory.integral_tsum
#check @integrable_inv_one_add_sq
#check @integral_inv_one_add_sq
#check @Complex.norm_cpow_eq_rpow_re_of_pos
#check @Complex.norm_natCast_cpow_of_pos
#check @ArithmeticFunction.LSeriesSummable_vonMangoldt
#check @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
#check @LSeries
#check @LSeries.term
#check @LSeries.term_def
#check @LSeries.norm_term_le
#check @LSeriesSummable
#check @Complex.mul_cpow_ofReal_nonneg
#check @Complex.cpow_neg
#check @Complex.ofReal_cpow
#check @Complex.cpow_add
#check @Complex.cpow_natCast
#check @Complex.cpow_one
#check @Real.fourierIntegral
#check @Continuous.fourier_inversion
#check @MeasureTheory.Integrable.fourier_inversion
