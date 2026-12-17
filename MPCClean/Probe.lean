import Mathlib

/-! Scratch probe (run 35): names for G2Plancherel. Never merged into main. -/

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

#probe_types "MeasureTheory.continuous_of_dominated"
#probe_types "MeasureTheory.norm_integral_le_of_norm_le"
#probe_types "sq_le_sq'"
