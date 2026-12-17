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

#probe_names "Embedding&inl"
#probe_names "Embedding&Sum"
#probe_names "Embedding&sum"
#probe_names "inl_image"
#probe_types "measurable_inl"
#probe_names "measurableSet_inl"
#probe_types "MeasureTheory.hasSum_integral_measure"
#probe_types "MeasureTheory.integral_dirac"
#probe_types "MeasureTheory.integral_countable"
#probe_types "MeasureTheory.count_real_singleton"
#print MeasureTheory.Measure.count
#probe_types "MeasureTheory.integral_map"
#probe_types "MeasureTheory.integrable_map_measure"
#probe_types "MeasureTheory.Measure.le_add_right"
