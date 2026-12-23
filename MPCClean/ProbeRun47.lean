import Mathlib

/-!
# Probe (run 47): names for the digamma function, the left edge and the tangent

Scratch file on the branch `probe/run47` only; `main` never imports it. `#mpc_inventory47`
prints every non-internal constant whose name contains `digamma` with its type, and the names of
constants matching the other patterns. A failed `#check` is a finding, not a bug.
-/

open Lean Elab Command

elab "#mpc_digamma47" : command => do
  let env ← getEnv
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let mut out : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if !n.isInternal && ((s.splitOn "igamma").length > 1 || (s.splitOn "logGamma").length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then
      out := out.push m!"{n} : {ci.type}"
  logInfo m!"MPC_DIGAMMA47 {out.size} names:\n{MessageData.joinSep out.toList "\n"}"

#mpc_digamma47

elab "#mpc_inventory47" : command => do
  let env ← getEnv
  let pats : List String := ["Complex.Gamma", "GammaSeq", "eulerMascheroni", "add_mul_I",
    "tan_eq", "one_add_norm", "summable_nat_rpow", "summable_one_div_nat", "logDeriv_apply",
    "intCast_re", "Complex.norm_def", "sq_norm", "norm_mul_self", "mul_self_norm",
    "cot_eq", "Complex.cot", "tanh", "harmonic", "norm_tsum_le", "tsum_le_tsum",
    "integrable_of_norm_le", "Integrable.mono", "sqrt_mul_self", "mul_self_sqrt"]
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let names := env.constants.fold (fun (acc : Array String) n _ =>
    let s := n.toString
    if !n.isInternal && pats.any (fun p => (s.splitOn p).length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then acc.push s else acc) #[]
  let sorted := names.qsort (fun a b => a < b)
  logInfo m!"MPC_INVENTORY47 {sorted.size} names:\n{String.intercalate "\n" sorted.toList}"

#mpc_inventory47

#print Complex.digamma
#check @Complex.tan_eq_sin_div_cos
#check @Complex.sin_add_mul_I
#check @Complex.cos_add_mul_I
#check @Complex.ofReal_sin
#check @Complex.ofReal_cos
#check @Complex.ofReal_sinh
#check @Complex.ofReal_cosh
#check @Complex.norm_add_mul_I
#check @Complex.normSq_add_mul_I
#check @Complex.sq_norm
#check @Complex.intCast_re
#check @logDeriv_apply
#check @Real.sin_pi_div_four
#check @Real.cos_pi_div_four
#check @div_self_le_one
#check @Real.mul_self_sqrt
#check @Real.norm_of_nonneg
#check @Complex.norm_real
#check @Complex.norm_cpow_eq_rpow_re_of_pos
#check @ArithmeticFunction.LSeriesSummable_vonMangoldt
#check @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
#check @riemannZeta_eq_zero_iff_of_re_nonpos
#check @logDeriv_riemannZeta_one_sub
#check @Complex.Gamma_mul_Gamma_one_sub
#check @Complex.Gamma_add_one
#check @Complex.Gamma_ne_zero
#check @Complex.differentiableAt_Gamma
#check @Complex.GammaSeq_tendsto_Gamma
#check @integrable_one_add_norm
#check @integrable_inv_one_add_sq
#check @Real.summable_nat_rpow_inv
#check @Real.summable_one_div_nat_rpow
#check @Real.summable_nat_pow_inv
#check @norm_tsum_le_tsum_norm
#check @intervalIntegral.norm_integral_le_of_norm_le
#check @MeasureTheory.Integrable.mono'
#check @MeasureTheory.norm_integral_le_of_norm_le
#check @MeasureTheory.integral_mono
#check @intervalIntegral.norm_integral_le_integral_norm
#check @MeasureTheory.setIntegral_le_integral
#check @Complex.continuous_ofReal
#check @Real.log_le_sub_one_of_pos
#check @Real.add_pow_le_pow_mul_pow_of_sq_le_sq
#check @Real.log_le_rpow_div
#check @Real.rpow_sub_natCast
#check @div_le_div_iff₀
#check @intervalIntegral.norm_integral_le_integral_norm_Ioc
#check @Real.rpow_le_one_of_one_le_of_nonpos
#check @Real.one_le_rpow
#check @Module.finrank_self
#check @MeasureTheory.setIntegral_le_integral
#check @MeasureTheory.integral_const_mul
#check @Real.rpow_le_rpow_of_exponent_le
#check @Real.mul_rpow
#check @Complex.re_ofReal_mul
