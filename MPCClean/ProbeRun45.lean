import Mathlib

/-!
# Probe (run 45): names for removable singularities, the pole of ζ, analytic orders

Scratch file on the branch `probe/run45` only; `main` never imports it. `#mpc_inventory45` prints
every non-internal constant whose name contains one of the patterns below. The `#check` lines test
the exact names `PsiOneResidues.lean` relies on; a failed `#check` is a finding, not a bug.
-/

open Lean Elab Command

elab "#mpc_inventory45" : command => do
  let env ← getEnv
  let pats : List String := ["limUnder", "emovable", "riemannZeta", "analyticOrder",
    "compl_singleton_and_continuousAt", "update_same", "update_self", "update_of_ne",
    "update_noteq", "tendsto_norm_sub_self", "tendsto_inv_nhdsGT", "tendsto_inv_zero_atTop",
    "isLittleO_one_left", "rank_real_complex", "isConnected_compl_singleton",
    "isPreconnected_compl_singleton", "HasDerivAt.zpow", "hasDerivAt_zpow", "const_cpow",
    "isBigO_sub", "Tendsto.isBigO_one", "isBigO_const_one", "eqOn_zero_of_preconnected",
    "ContinuousAt.eventually_ne", "eventually_analyticAt", "logDeriv_mul", "logDeriv_fun_pow",
    "logDeriv_zpow", "starRingEnd_riemannZeta", "conj_riemannZeta", "riemannZeta_conj"]
  let skip : List String := [".match_", ".eq_", ".proof_", "._", ".brecOn", ".below", ".rec"]
  let names := env.constants.fold (fun (acc : Array String) n _ =>
    let s := n.toString
    if !n.isInternal && pats.any (fun p => (s.splitOn p).length > 1)
        && !skip.any (fun p => (s.splitOn p).length > 1) then acc.push s else acc) #[]
  let sorted := names.qsort (fun a b => a < b)
  logInfo m!"MPC_INVENTORY45 {sorted.size} names:\n{String.intercalate "\n" sorted.toList}"

#mpc_inventory45

open Filter Topology Asymptotics

#check @Complex.differentiableOn_update_limUnder_of_isLittleO
#check @Complex.differentiableOn_update_limUnder_of_bddAbove
#check @Complex.differentiableOn_compl_singleton_and_continuousAt_iff
#check @continuousAt_update_same
#check @riemannZeta_residue_one
#check @riemannZeta_zero
#check @differentiableAt_riemannZeta
#check @riemannZeta_two
#check @riemannZeta_ne_zero_of_one_lt_re
#check @analyticOrderAt_eq_natCast
#check @analyticOrderAt_eq_top
#check @Nat.cast_analyticOrderNatAt
#check @ENat.coe_toNat
#check @AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
#check @isConnected_compl_singleton_of_one_lt_rank
#check @Complex.rank_real_complex
#check @DifferentiableOn.analyticAt
#check @Differentiable.analyticAt
#check @AnalyticAt.deriv
#check @AnalyticAt.eventually_analyticAt
#check @ContinuousAt.eventually_ne
#check @HasDerivAt.zpow
#check @hasDerivAt_zpow
#check @zpow_sub_one₀
#check @zpow_neg_one
#check @zpow_natCast
#check @zpow_ne_zero
#check @inv_mul_cancel_left₀
#check @eventually_eventually_nhdsWithin
#check @nhdsWithin_of_mem_nhds
#check @eventually_nhdsWithin_of_eventually_nhds
#check @Filter.EventuallyEq.deriv_eq
#check @Filter.EventuallyEq.eq_of_nhds
#check @Asymptotics.isLittleO_one_left_iff
#check @tendsto_norm_sub_self_nhdsNE
#check @tendsto_inv_nhdsGT_zero
#check @Filter.Tendsto.isBigO_one
#check @Asymptotics.isBigO_const_one
#check @Asymptotics.IsBigO.trans_isLittleO
#check @Asymptotics.IsBigO.congr'
#check @Asymptotics.IsBigO.congr_left
#check @Asymptotics.IsBigO.const_mul_left
#check @Asymptotics.isBigO_refl
#check @HasDerivAt.isBigO_sub
#check @DifferentiableAt.const_cpow
#check @DifferentiableAt.congr_of_eventuallyEq
#check @DifferentiableOn.differentiableAt
#check @Finset.add_sum_erase
#check @Set.Icc_subset_uIcc
#check @Set.Finite.isClosed
#check @Filter.Eventually.filter_mono
#check @Function.update_of_ne
#check @Function.update_self

example : 1 < Module.rank ℝ ℂ := by simp
example : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected

#check @AnalyticAt.analyticOrderAt_eq_natCast
#check @IsOpen.nhdsWithin_eq
#check @eventually_nhdsWithin_iff
#check @Filter.Eventually.eventually_nhds
#check @HasDerivAt.comp
