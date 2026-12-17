import Mathlib

/-! Scratch probe (run 37): names for G2WeightRemoval. Never merged into main. -/

open Lean Meta Elab Command

def probeIsSubstr (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | s@(_ :: t) => p.isPrefixOf s || probeIsSubstr p t

def probeMatches (pats : List String) (n : String) : Bool :=
  pats.all (fun p => probeIsSubstr p.toList n.toList)

elab "#probe_names " s:str : command => do
  let env ← getEnv
  let pats := s.getString.splitOn "&"
  let out := env.constants.fold (init := (#[] : Array String)) fun acc n _ =>
    if n.isInternal then acc
    else
      let ns := n.toString
      if probeMatches pats ns then acc.push ns else acc
  let out := out.qsort (· < ·)
  logInfo m!"PROBE [{s.getString}] {out.size} names:\n{String.intercalate "\n" out.toList}"

elab "#probe_types " s:str : command => do
  let env ← getEnv
  let pats := s.getString.splitOn "&"
  let out := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if n.isInternal then acc
    else if probeMatches pats n.toString then acc.push n else acc
  let out := (out.qsort (fun a b => a.toString < b.toString)).toList.take 40
  liftTermElabM do
    let mut msgs : Array MessageData := #[]
    for n in out do
      match env.find? n with
      | some ci => msgs := msgs.push m!"{n} : {← ppExpr ci.type}"
      | none => pure ()
#probe_types "sum_mul_eq_sub_sub_integral_mul"
#probe_types "integrableOn_mul_sum_Icc"
#probe_types "Chebyshev.psi_eq_sum_Icc"
#probe_types "Chebyshev.psi_mono"
#probe_types "Chebyshev.psi_nonneg"
#probe_types "Nat.floor_le_floor"
#probe_types "Finset.sum_Ioc_consecutive"
#probe_types "Real.hasDerivAt_sqrt"
#probe_types "Real.hasDerivAt_rpow_const"
#probe_types "ContinuousOn.rpow_const"
#probe_types "ContinuousOn.integrableOn_compact"
#probe_types "IntegrableOn.congr_fun"
#probe_types "intervalIntegral.integral_nonneg"
#probe_types "vonMangoldt_apply_one"
#probe_types "integral&exp&Iic"
#probe_types "integral&exp&Ioi"
#probe_types "integral_comp_exp"
#probe_types "easurable&tsum"
