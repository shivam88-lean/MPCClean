import Mathlib

/-! Scratch probe (run 32): which Mathlib v4.36 declarations exist. Never merged into main. -/

open Lean Meta Elab Command

def probeIsSubstr (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | s@(_ :: t) => p.isPrefixOf s || probeIsSubstr p t

def probeMatches (pats : List String) (n : String) : Bool :=
  pats.all (fun p => probeIsSubstr p.toList n.toList)

/-- `#probe_names "a&b"`: every non-internal constant whose name contains `a` and `b`. -/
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

/-- `#probe_types "a&b"`: the same, with types (at most 80). -/
elab "#probe_types " s:str : command => do
  let env ← getEnv
  let pats := s.getString.splitOn "&"
  let out := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if n.isInternal then acc
    else if probeMatches pats n.toString then acc.push n else acc
  let out := (out.qsort (fun a b => a.toString < b.toString)).toList.take 80
  liftTermElabM do
    let mut msgs : Array MessageData := #[]
    for n in out do
      match env.find? n with
      | some ci => msgs := msgs.push m!"{n} : {← ppExpr ci.type}"
      | none => pure ()
    logInfo m!"PROBE TYPES [{s.getString}] {out.length}:\n{MessageData.joinSep msgs.toList "\n\n"}"

#probe_types "Jensen"
#probe_types "circleAverage_log_norm"
#probe_names "circleAverage"
#probe_types "circleAverage_mono"
#probe_types "circleAverage_const"
#probe_types "circleAverage_le"
#probe_names "divisor"
#probe_types "MeromorphicOn.divisor_apply"
#probe_types "divisor_nonneg"
#probe_types "divisor_def"
#probe_names "meromorphicOrderAt"
#probe_types "AnalyticAt.meromorphicOrderAt_eq"
#probe_types "analyticOrderAt&meromorphicOrderAt"
#probe_names "analyticOrderNatAt"
#probe_names "meromorphicTrailingCoeffAt"
#probe_types "meromorphicTrailingCoeffAt_of_ne_zero"
#probe_types "AnalyticAt.meromorphicTrailingCoeffAt"
#probe_names "ValueDistribution"
#probe_names "logCounting"
#probe_names "Blaschke"
#probe_names "extract_zeros"
#probe_types "extract_zeros"
#probe_names "of_forall_mem_frontier"
#probe_names "riemannZeta"
#probe_types "zeta_eq_tsum"
#probe_names "zeta&bound"
#probe_names "zeta&Bound"
#probe_names "zeta&_le"
#probe_names "Zeta&_le"
#probe_names "ZetaUpper"
#probe_names "hasSum_zeta"
#probe_types "hasSum_zeta_two"
#probe_names "circleIntegral&norm"
#probe_names "Complex.norm_le_of"
#probe_names "logCounting"
#probe_names "finsum&mono"
#probe_types "finsum_le_finsum"
#probe_types "finsum_mem_le"
#probe_names "riemannZeta_residue"
#probe_types "riemannZeta_residue_one"
#probe_names "tsum&norm&sub"
#probe_types "norm_tsum_le_tsum_norm"
