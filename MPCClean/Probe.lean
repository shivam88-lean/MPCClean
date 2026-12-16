import Mathlib

/-! Scratch probe (run 32, for run 33): APIs for a growth bound of ζ in strips. Never merged into main. -/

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

#probe_types "LSeries_eq_mul_integral"
#probe_names "LSeries&integral"
#probe_names "AbelSummation"
#probe_types "sum_mul_eq_sub_sub_integral_mul"
#probe_types "mellin_differentiableAt_of_isBigO_rpow"
#probe_names "mellin&ifferentiable"
#probe_types "integral_Ioi_rpow"
#probe_types "eqOn_of_preconnected_of_eventuallyEq"
#probe_types "riemannZeta₀.eq_1"
#probe_types "riemannZeta₁.eq_1"
#probe_names "zeta&ntegral"
#probe_names "Zeta&ntegral"
#probe_names "riemannZeta&norm"
#probe_names "HurwitzZeta&norm"
#probe_names "hurwitzZeta&bound"
#probe_types "hasDerivAt_integral_of_dominated_loc_of_deriv_le"
#probe_names "differentiableOn_integral"
#probe_types "Int.fract_nonneg"
#probe_types "Int.fract_lt_one"
#probe_names "IsPreconnected&re"
#probe_types "isPreconnected_halfSpace"
