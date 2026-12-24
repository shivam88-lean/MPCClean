import Mathlib

/-!
# Probe (run 49): names for Landau's lemma and the horizontal edges

Scratch file on the branch `probe/run49` only; `main` never imports it. `#mpc_inventory49` prints
every non-internal constant whose name contains one of the patterns below, with its type. A failed
`#check` is a finding, not a bug.
-/

open Lean Elab Command

elab "#mpc_inventory49" : command => do
  let env ← getEnv
  let pats : List String := ["orelCarath", "BorelCarath", "isExactOn", "IsExactOn",
    "xists_primitive", "asPrimitive", "laschke", "chwarz", "deriv_le_of_forall_mem_sphere",
    "logDeriv_prod", "logDeriv_mul", "exists_eq_pow_mul", "riemannZetaZeros",
    "logDeriv_riemannZeta", "eqOn_closedBall_of_isMaxOn", "norm_le_of_forall_mem_frontier",
    "self_le_sinh", "cosh_sq", "norm_integral_le_of_norm_le_const"]
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let mut out : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if !n.isInternal && pats.any (fun p => (s.splitOn p).length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then
      out := out.push m!"{n} : {ci.type}"
  logInfo m!"MPC_INVENTORY49 {out.size} names:\n{MessageData.joinSep out.toList "\n"}"

#mpc_inventory49

#check @Complex.borelCaratheodory
#check @Complex.borelCaratheodory_zero
#check @logDeriv_riemannZeta_one_sub
#check @Complex.digamma_apply_add_one
#check @mem_riemannZetaZeros
#check @IsCompact.inter_riemannZetaZeros_finite
#print RiemannHypothesis
#check @Real.self_le_sinh_iff
#check @Real.cosh_sq
#check @Real.sin_sq_add_cos_sq
#check @Real.sin_sq_le_one
#check @Real.sinh_neg
#check @Complex.norm_add_mul_I
#check @Complex.sin_add_mul_I
#check @Complex.tan_eq_sin_div_cos
#check @intervalIntegral.norm_integral_le_of_norm_le_const
#check @Set.uIoc_of_le
#check @div_le_div_of_nonneg_right
#check @div_le_div_of_nonneg_left
#check @Complex.norm_natCast
#check @Real.rpow_two
#check @Real.rpow_le_rpow_of_exponent_le
#check @Real.rpow_pos_of_pos
#check @hasSum_le
#check @Summable.of_nonneg_of_le
#check @abs_sub_abs_le_abs_sub
#check @Metric.sphere_subset_closedBall
#check @Metric.closedBall_subset_closedBall
#check @Set.Finite.mem_toFinset
#check @one_div_div
#check @Real.log_div
#check @Real.log_pow
#check @pow_le_pow_left₀
#check @Complex.norm_cpow_eq_rpow_re_of_pos
#check @Complex.re_add_im
#check @abs_choice
#check @Complex.intCast_im
#check @Complex.norm_I
#check @le_mul_of_one_le_right
#check @Complex.abs_im_le_norm
#check @norm_sum_le
#check @Finset.sum_div
#check @Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
#check @Complex.eqOn_closedBall_of_isMaxOn_norm
#check @AnalyticAt.exists_eq_pow_mul
#check @Complex.exp_log
#check @DifferentiableOn.isExactOn_ball
