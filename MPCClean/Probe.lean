import Mathlib

/-! Scratch probe (run 34): names for FejerPlancherel. Never merged into main. -/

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

#probe_types "MeasureTheory.integral_prod_mul"
#probe_types "MeasureTheory.Integrable.mul_prod"
#probe_types "MeasureTheory.AEStronglyMeasurable.fst"
#probe_types "MeasureTheory.AEStronglyMeasurable.snd"
#probe_types "MeasureTheory.integrable_prod_iff"
#probe_types "MeasureTheory.integral_integral_swap"
#probe_types "MeasureTheory.setIntegral_const"
#probe_types "Real.volume_real_Ico"
#probe_types "ENNReal.toReal_ofReal'"
#probe_types "MeasureTheory.integral_indicator"
#probe_types "MeasureTheory.integrable_indicator_iff"
#probe_types "Real.lt_log_iff_exp_lt"
#probe_types "Real.log_le_iff_le_exp"
#probe_types "Complex.normSq_add_mul_I"
#probe_types "Complex.ofReal_sum"
#probe_types "MeasureTheory.integrable_finset_sum"
#probe_types "MeasureTheory.integral_finset_sum"
#probe_types "Set.indicator_apply"
#probe_types "Finset.sum_mul_sum"
#probe_types "Complex.exp_ofReal_mul_I_re"
#probe_types "Measurable.ite"
#probe_types "MeasureTheory.Integrable.mono'"
#probe_types "AEStronglyMeasurable&comp_fst"
#probe_types "AEStronglyMeasurable&comp_snd"
#probe_types "Measure.quasiMeasurePreserving_fst"
#probe_names "le_or_gt"
#probe_names "integral_finset"
#probe_names "integrable_finset"
#probe_types "MeasureTheory.integral_zero"
#probe_types "MeasureTheory.integrable_zero"
