import Mathlib

/-!
# Probe (run 48): names for the digamma series and its bound

Scratch file on the branch `probe/run48` only; `main` never imports it. `#mpc_inventory48` prints
every non-internal constant whose name contains one of the patterns below, with its type. A failed
`#check` is a finding, not a bug.
-/

open Lean Elab Command

elab "#mpc_inventory48" : command => do
  let env ← getEnv
  let pats : List String := ["monotoneOn_deriv", "deriv_le_slope", "slope_le_deriv",
    "convexOn_log_Gamma", "tsum_le_tsum", "tsum_mono", "differentiableOn_tsum",
    "eqOn_of_preconnected_of_frequently", "ofReal_tsum", "summable_ofReal", "comp_ofReal",
    "requently.of_forall", "frequently_of_forall", "harmonic_le", "differentiableAt_Gamma",
    "Gamma_ofReal", "DifferentiableOn.deriv", "AnalyticOnNhd.deriv", "Gamma_pos_of_pos",
    "inv_sub_inv", "Tendsto.frequently", "tendsto_nhdsWithin_iff", "ofReal_ratCast"]
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let mut out : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if !n.isInternal && pats.any (fun p => (s.splitOn p).length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then
      out := out.push m!"{n} : {ci.type}"
  logInfo m!"MPC_INVENTORY48 {out.size} names:\n{MessageData.joinSep out.toList "\n"}"

#mpc_inventory48

#check @Real.convexOn_log_Gamma
#check @Real.differentiableAt_Gamma
#check @Real.Gamma_pos_of_pos
#check @HasDerivAt.log
#check @Complex.Gamma_ofReal
#check @HasDerivAt.comp_ofReal
#check @HasDerivAt.ofReal_comp
#check @HasDerivAt.unique
#check @ConvexOn.monotoneOn_deriv
#check @ConvexOn.deriv_le_slope
#check @ConvexOn.slope_le_deriv
#check @DifferentiableOn.deriv
#check @AnalyticOnNhd.deriv
#check @DifferentiableOn.analyticOnNhd
#check @AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
#check @differentiableOn_tsum_of_summable_norm
#check @convex_halfSpace_re_gt
#check @Convex.isPreconnected
#check @tendsto_nhdsWithin_iff
#check @Filter.Tendsto.frequently
#check @Filter.Frequently.of_forall
#check @Filter.Eventually.of_forall
#check @summable_nat_add_iff
#check @inv_sub_inv
#check @Complex.norm_le_abs_re_add_abs_im
#check @Complex.abs_im_le_norm
#check @Complex.abs_re_le_norm
#check @Complex.summable_ofReal
#check @Complex.ofReal_tsum
#check @Complex.ofReal_ratCast
#check @harmonic_le_one_add_log
#check @hasSum_le
#check @Summable.tsum_le_tsum
#check @tsum_le_tsum
#check @tsum_mul_left
#check @Summable.of_nonneg_of_le
#check @Summable.of_norm
#check @Summable.mul_left
#check @Nat.le_ceil
#check @Nat.ceil_lt_add_one
#check @div_le_div_of_nonneg_left
#check @div_le_div_iff₀
#check @mul_div_assoc'
#check @HasSum.tendsto_sum_nat
#check @tendsto_add_atTop_nat
#check @tendsto_iff_norm_sub_tendsto_zero
#check @squeeze_zero
#check @tendsto_nhds_unique
#check @tendsto_one_div_add_atTop_nhds_zero_nat
#check @Complex.digamma_apply_add_nat
#check @Complex.digamma_nat_add_one
#check @Complex.digamma_one
#check @Complex.Gamma_ne_zero_of_re_pos
#check @DifferentiableOn.div
#check @DifferentiableOn.inv
#check @Real.eulerMascheroniConstant_lt_two_thirds
#check @Real.one_half_lt_eulerMascheroniConstant
#check @logDeriv_apply
#check @Complex.digamma_def
#check @Complex.ofReal_div
#check @Complex.ofReal_inv
