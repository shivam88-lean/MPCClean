import Mathlib

/-! Scratch probe (run 33): names for ZetaGrowth. Never merged into main. -/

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
    logInfo m!"PROBE TYPES [{s.getString}] {out.length}:\n{MessageData.joinSep msgs.toList "\n\n"}"

#probe_types "LSeries_one_eq_riemannZeta"
#probe_types "LSeriesSummable_one_iff"
#probe_types "integrableOn_Ioi_cpow_of_lt"
#probe_types "integral_Ioi_cpow_of_lt"
#probe_types "norm_cpow_eq_rpow_re_of_pos"
#probe_names "measurable_fract"
#probe_names "convex_halfSpace_"
#probe_types "Convex.isPreconnected"
#probe_types "norm_le_abs_re_add_abs_im"
#probe_types "Int.floor_toNat"
#probe_types "Int.floor_nonneg"
#probe_types "analyticOnNhd_const"
#probe_types "Complex.cpow_add"
#probe_types "Asymptotics.isBigO_zero"
#probe_types "Asymptotics.IsBigO.of_bound"
#probe_types "Asymptotics.IsBigO.congr'"
#probe_types "Complex.ofReal_natCast"
#probe_types "Complex.norm_natCast"
#probe_types "Real.norm_natCast"
#probe_types "DifferentiableAt.sub_const"
#probe_types "mellin.eq_1"
#probe_types "Complex.one_cpow"
#probe_types "lt_abs"
#probe_types "Measure.integrableOn_of_bounded"
#probe_types "mem_nhdsWithin_of_mem_nhds"
#probe_types "Int.self_sub_fract"
#probe_types "DifferentiableOn.analyticOnNhd"
#probe_types "integral_sub"
