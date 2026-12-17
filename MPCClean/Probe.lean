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

#probe_types "MeasureTheory.integral_prod_mul"

#probe_types "MeasureTheory.integrable_count_iff"
#probe_names "integral&count"
#probe_names "integrable&count"
#probe_types "MeasureTheory.integral_countable'"
#probe_types "MeasureTheory.Measure.count_singleton"
#probe_names "count_real_singleton"
#probe_types "MeasurableEmbedding.inl"
#probe_types "MeasurableEmbedding.inr"
#probe_names "measurableEmbedding_inl"
#probe_types "MeasurableEmbedding.integral_map"
#probe_types "MeasurableEmbedding.integrable_map_iff"
#probe_types "MeasureTheory.Integrable.add_measure"
#probe_types "MeasureTheory.Integrable.left_of_add_measure"
#probe_types "MeasureTheory.integral_add_measure"
#probe_types "Measurable.sumElim"
#probe_types "measurable_from_nat"
#probe_types "Real.summable_nat_rpow"
#probe_types "Real.log_le_rpow_div"
#probe_types "ArithmeticFunction.vonMangoldt_nonneg"
#probe_types "ArithmeticFunction.vonMangoldt_le_log"
#probe_types "Complex.hasSum_ofReal"
#probe_types "Complex.summable_ofReal"
#probe_types "MeasureTheory.integral_ofReal"
#probe_types "MeasureTheory.Integrable.ofReal"
#probe_types "integral_cpow"
#probe_names "integral_cpow"
#probe_types "intervalIntegral.intervalIntegrable_cpow'"
#probe_types "integrableOn_Ioi_cpow_of_lt"
#probe_types "integral_Ioi_cpow_of_lt"
#probe_types "Complex.ofReal_cpow"
#probe_types "Complex.cpow_neg"
#probe_types "Complex.zero_cpow"
#probe_types "MeasureTheory.IntegrableOn.congr_fun"
#probe_types "Real.sqrt_div"
#probe_types "Real.sqrt_eq_rpow"
#probe_types "Real.sqrt_le_sqrt"
#probe_types "Real.one_le_rpow"
#probe_types "Real.rpow_le_one"
#probe_types "MeasureTheory.integral_mul_const"
#probe_types "MeasureTheory.setIntegral_union"
#probe_types "Set.Ioc_union_Ioi_eq_Ioi"
#probe_types "MeasureTheory.setIntegral_indicator"
#probe_names "instSFinite"
#check (inferInstance : MeasureTheory.SFinite (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))
