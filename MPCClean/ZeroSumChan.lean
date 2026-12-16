import MPCClean.GMConverseSplit

/-!
# Run 29, per review: the two zero-sum inputs from Chan's Lemma 3.7

Run 29's review of `GMConverseSplit.lean` asked for the two zero-sum inputs,
`ZeroSumConvergesStatement` and `ZeroSumBoundStatement`, to be replaced by one input that is
implied by the source unconditionally and equivalent to it under RH: Chan's Lemma 3.7 (arXiv
math/0206292; Davenport, p. 98), `∑_γ 1/(1 + (t - γ)²) ≪ log(t + 2)` for `t ≥ 0`, the sum over the
ordinates of all nontrivial zeros. On the truncations it
reads `cauchyMaj (Γ T) t = ∑_{γ∈Γ T} (1/(1 + (t - γ)²) + 1/(1 + (t + γ)²)) ≤ C log(t + 2)`
(`ChanLemma37Statement`), since `Γ T` lists the ordinates in `(0, T]` and the full sum runs over
`±γ`.

Proved here, with no hypotheses beyond those displayed:

* `zeroData_mono`: `Γ T ≤ Γ T'` as multisets for `T ≤ T'`, so the truncations are nested.
* `norm_zeroCauchySum_le`: `‖zeroCauchySum s x t‖ ≤ cauchyMaj s t`, since `|x^{iγ}| = 1`.
* `norm_zeroCauchySum_sub_le`: `‖Z_{T'} - Z_T‖ ≤ cauchyMaj (Γ T') t - cauchyMaj (Γ T) t`.
* `cauchyMaj_neg`: the majorant is even in `t`, so the bound for `t ≥ 0` covers all `t`.
* `zeroSumConverges_of_chan`: the majorant is monotone and bounded in `T`, so the truncations are
  Cauchy and converge (`ℂ` is complete). So `ZeroSumConvergesStatement` follows.
* `zeroSumBound_of_chan`: `‖Z(x, t)‖ ≤ C log(t + 2)`, so `|Z(x, t)|² ≤ C² log²(t + 2)`. So
  `ZeroSumBoundStatement` follows, with `C₀ = C²` independent of `x`.
* `gmConverse_of_chan`, `fNearOne_of_avgPair_chan`: `GMConverseStatement` and the backbone from
  `TruncationStatement` (G1), `ChanLemma37Statement` and `PrimesToFejerStatement` (G2).

Classical and only formalized here; nothing here bears on `AvgPairHyp η`.
-/

open Filter Topology

namespace MPCClean

/-- The real majorant of the truncation:
`cauchyMaj s t = ∑_{γ∈s} (1/(1 + (t - γ)²) + 1/(1 + (t + γ)²))`. -/
noncomputable def cauchyMaj (s : Multiset ℝ) (t : ℝ) : ℝ :=
  (s.map (fun γ => 1 / (1 + (t - γ) ^ 2) + 1 / (1 + (t + γ) ^ 2))).sum

/-- STATEMENT of Chan's Lemma 3.7 (arXiv math/0206292, Lemma 3.7, citing Davenport p. 98) on the
truncations: there is `C` with `∑_{γ∈Γ T} (1/(1 + (t - γ)²) + 1/(1 + (t + γ)²)) ≤ C log(t + 2)`
for all `T` and `t ≥ 0`. The source sums over the ordinates `γ` of all nontrivial zeros (both signs); the truncated sum is
part of it. It needs only `N(t + 1) - N(t) ≪ log(t + 2)`, so RH is a hypothesis here only to match
the other inputs. Not proved in this file; `chanLemma37_of_localCount` (`ZeroCounting.lean`) derives
it from `LocalZeroCountStatement`, which follows from `ZetaStripGrowthStatement` (`LocalCount.lean`);
both are theorems since run 33 (`chanLemma37_holds`, `ZetaGrowth.lean`). -/
def ChanLemma37Statement : Prop :=
  RiemannHypothesis → ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∃ C : ℝ, ∀ T : ℝ, ∀ t : ℝ, 0 ≤ t → cauchyMaj (Γ T) t ≤ C * Real.log (t + 2)

/-! ## The truncations are nested -/

theorem critOrder_mono {T T' : ℝ} (h : T ≤ T') (γ : ℝ) : critOrder T γ ≤ critOrder T' γ := by
  unfold critOrder
  by_cases h1 : 0 < γ ∧ γ ≤ T
  · rw [if_pos h1, if_pos ⟨h1.1, le_trans h1.2 h⟩]
  · rw [if_neg h1]
    exact Nat.zero_le _

/-- **The zero data are nested**: `Γ T ≤ Γ T'` for `T ≤ T'`. -/
theorem zeroData_mono {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {T T' : ℝ}
    (h : T ≤ T') : Γ T ≤ Γ T' := by
  rw [Multiset.le_iff_count]
  intro γ
  rw [hΓ T γ, hΓ T' γ]
  exact critOrder_mono h γ

theorem zeroData_split {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {T T' : ℝ}
    (h : T ≤ T') : ∃ D : Multiset ℝ, Γ T' = Γ T + D := by
  have hle : Γ T ≤ Γ T' := zeroData_mono hΓ h
  exact Multiset.le_iff_exists_add.mp hle

/-! ## The majorant -/

theorem cauchyMaj_add (s s' : Multiset ℝ) (t : ℝ) :
    cauchyMaj (s + s') t = cauchyMaj s t + cauchyMaj s' t := by
  unfold cauchyMaj
  rw [Multiset.map_add, Multiset.sum_add]

theorem zeroCauchySum_add (s s' : Multiset ℝ) (x t : ℝ) :
    zeroCauchySum (s + s') x t = zeroCauchySum s x t + zeroCauchySum s' x t := by
  unfold zeroCauchySum
  rw [Multiset.map_add, Multiset.sum_add]

theorem cauchyMaj_nonneg (s : Multiset ℝ) (t : ℝ) : 0 ≤ cauchyMaj s t := by
  unfold cauchyMaj
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 : 0 ≤ 1 / (1 + (t - a) ^ 2) + 1 / (1 + (t + a) ^ 2) := by positivity
    linarith

/-- The majorant is even in `t`. -/
theorem cauchyMaj_neg (s : Multiset ℝ) (t : ℝ) : cauchyMaj s (-t) = cauchyMaj s t := by
  unfold cauchyMaj
  congr 1
  refine Multiset.map_congr rfl (fun γ _ => ?_)
  have e1 : (-t - γ) ^ 2 = (t + γ) ^ 2 := by ring
  have e2 : (-t + γ) ^ 2 = (t - γ) ^ 2 := by ring
  rw [e1, e2, add_comm]

theorem norm_xPowI (x γ : ℝ) : ‖xPowI x γ‖ = 1 := by
  unfold xPowI
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖((r : ℝ) : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem norm_cauchyTerm_le (x γ t : ℝ) :
    ‖xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ) + xPowI x (-γ) / (((1 + (t + γ) ^ 2 : ℝ)) : ℂ)‖
      ≤ 1 / (1 + (t - γ) ^ 2) + 1 / (1 + (t + γ) ^ 2) := by
  have h1 : (0 : ℝ) ≤ 1 + (t - γ) ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 + (t + γ) ^ 2 := by positivity
  calc _ ≤ ‖xPowI x γ / (((1 + (t - γ) ^ 2 : ℝ)) : ℂ)‖
        + ‖xPowI x (-γ) / (((1 + (t + γ) ^ 2 : ℝ)) : ℂ)‖ := norm_add_le _ _
    _ = 1 / (1 + (t - γ) ^ 2) + 1 / (1 + (t + γ) ^ 2) := by
        rw [norm_div, norm_div, norm_xPowI, norm_xPowI, norm_ofReal_of_nonneg h1,
          norm_ofReal_of_nonneg h2]

/-- `‖zeroCauchySum s x t‖ ≤ cauchyMaj s t`. -/
theorem norm_zeroCauchySum_le (s : Multiset ℝ) (x t : ℝ) :
    ‖zeroCauchySum s x t‖ ≤ cauchyMaj s t := by
  unfold zeroCauchySum cauchyMaj
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (norm_cauchyTerm_le x a t) ih)

theorem cauchyMaj_mono {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T)) {T T' : ℝ}
    (h : T ≤ T') (t : ℝ) : cauchyMaj (Γ T) t ≤ cauchyMaj (Γ T') t := by
  obtain ⟨D, hD⟩ := zeroData_split hΓ h
  rw [hD, cauchyMaj_add]
  linarith [cauchyMaj_nonneg D t]

/-- `‖Z_{T'}(x, t) - Z_T(x, t)‖ ≤ cauchyMaj (Γ T') t - cauchyMaj (Γ T) t` for `T ≤ T'`. -/
theorem norm_zeroCauchySum_sub_le {Γ : ℝ → Multiset ℝ} (hΓ : ∀ T, IsCriticalOrdinates T (Γ T))
    {T T' : ℝ} (h : T ≤ T') (x t : ℝ) :
    ‖zeroCauchySum (Γ T') x t - zeroCauchySum (Γ T) x t‖
      ≤ cauchyMaj (Γ T') t - cauchyMaj (Γ T) t := by
  obtain ⟨D, hD⟩ := zeroData_split hΓ h
  rw [hD, zeroCauchySum_add, cauchyMaj_add]
  have e1 : zeroCauchySum (Γ T) x t + zeroCauchySum D x t - zeroCauchySum (Γ T) x t
      = zeroCauchySum D x t := by ring
  have e2 : cauchyMaj (Γ T) t + cauchyMaj D t - cauchyMaj (Γ T) t = cauchyMaj D t := by ring
  rw [e1, e2]
  exact norm_zeroCauchySum_le D x t

/-- Chan's bound for `t ≥ 0` covers every `t`, with `|t|`. -/
theorem cauchyMaj_le_abs {Γ : ℝ → Multiset ℝ} {C : ℝ}
    (hC : ∀ T : ℝ, ∀ t : ℝ, 0 ≤ t → cauchyMaj (Γ T) t ≤ C * Real.log (t + 2)) (t T : ℝ) :
    cauchyMaj (Γ T) t ≤ C * Real.log (|t| + 2) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
    exact hC T t h
  · rw [abs_of_neg h, ← cauchyMaj_neg]
    exact hC T (-t) (by linarith)

/-! ## The two zero-sum inputs -/

/-- **`ZeroSumConvergesStatement` from Chan's Lemma 3.7**: the majorant is monotone and bounded in
`T`, so the truncations are Cauchy. -/
theorem zeroSumConverges_of_chan (h : ChanLemma37Statement) : ZeroSumConvergesStatement := by
  intro hRH Γ hΓ x _
  obtain ⟨C, hC⟩ := h hRH Γ hΓ
  have hpt : ∀ t : ℝ, ∃ z : ℂ, Tendsto (fun T : ℝ => zeroCauchySum (Γ T) x t) atTop (𝓝 z) := by
    intro t
    have hb : ∀ T : ℝ, cauchyMaj (Γ T) t ≤ C * Real.log (|t| + 2) := fun T =>
      cauchyMaj_le_abs hC t T
    have hmono : Monotone (fun T : ℝ => cauchyMaj (Γ T) t) := fun T T' hTT' =>
      cauchyMaj_mono hΓ hTT' t
    have hbdd : BddAbove (Set.range (fun T : ℝ => cauchyMaj (Γ T) t)) := by
      refine ⟨C * Real.log (|t| + 2), ?_⟩
      rintro _ ⟨T, rfl⟩
      exact hb T
    have hlim := tendsto_atTop_ciSup hmono hbdd
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds
      (show (⨆ T : ℝ, cauchyMaj (Γ T) t) - ε < ⨆ T : ℝ, cauchyMaj (Γ T) t by linarith)))
    refine ⟨N, fun T hT => ?_⟩
    rw [dist_eq_norm]
    show ‖zeroCauchySum (Γ T) x t - zeroCauchySum (Γ N) x t‖ < ε
    have h1 := norm_zeroCauchySum_sub_le hΓ hT x t
    have h2 : cauchyMaj (Γ T) t ≤ ⨆ T : ℝ, cauchyMaj (Γ T) t := le_ciSup hbdd T
    have h3 : (⨆ T : ℝ, cauchyMaj (Γ T) t) - ε < cauchyMaj (Γ N) t := hN N le_rfl
    linarith
  choose Z hZ using hpt
  exact ⟨Z, hZ⟩

/-- **`ZeroSumBoundStatement` from Chan's Lemma 3.7**: `‖Z(x, t)‖ ≤ C log(t + 2)` in the limit, so
`|Z(x, t)|² ≤ C² log²(t + 2)` with `C²` independent of `x`. -/
theorem zeroSumBound_of_chan (h : ChanLemma37Statement) : ZeroSumBoundStatement := by
  intro hRH Γ hΓ
  obtain ⟨C, hC⟩ := h hRH Γ hΓ
  refine ⟨C ^ 2, sq_nonneg C, fun x _ Z hZ t ht => ?_⟩
  have hn : ‖Z t‖ ≤ C * Real.log (t + 2) := by
    refine le_of_tendsto (hZ t).norm (Filter.Eventually.of_forall (fun T => ?_))
    exact (norm_zeroCauchySum_le (Γ T) x t).trans (hC T t ht)
  have h0 : 0 ≤ ‖Z t‖ := norm_nonneg _
  rw [Complex.normSq_eq_norm_sq]
  calc ‖Z t‖ ^ 2 ≤ (C * Real.log (t + 2)) ^ 2 := pow_le_pow_left₀ h0 hn 2
    _ = C ^ 2 * Real.log (t + 2) ^ 2 := by ring

/-! ## The composition with one zero-sum input -/

/-- **`GMConverseStatement` from G1, Chan's Lemma 3.7, G2 and G3.** -/
theorem gmConverse_of_chan (hTr : TruncationStatement) (hCh : ChanLemma37Statement)
    (hG2 : PrimesToFejerStatement) : GMConverseStatement :=
  gmConverse_of_split hTr (zeroSumConverges_of_chan hCh) (zeroSumBound_of_chan hCh) hG2

/-- **The backbone with three named inputs**: under RH (inside `FNearOne`), the open hypothesis
`AvgPairHyp η`, `TruncationStatement` (G1), `ChanLemma37Statement` and `PrimesToFejerStatement`
(G2) give `F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_chan (hTr : TruncationStatement) (hCh : ChanLemma37Statement)
    (hG2 : PrimesToFejerStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_gmc (gmConverse_of_chan hTr hCh hG2) hη0 hη1 hP

end MPCClean

#print axioms MPCClean.critOrder_mono
#print axioms MPCClean.zeroData_mono
#print axioms MPCClean.cauchyMaj_neg
#print axioms MPCClean.norm_zeroCauchySum_le
#print axioms MPCClean.norm_zeroCauchySum_sub_le
#print axioms MPCClean.cauchyMaj_le_abs
#print axioms MPCClean.zeroSumConverges_of_chan
#print axioms MPCClean.zeroSumBound_of_chan
#print axioms MPCClean.gmConverse_of_chan
#print axioms MPCClean.fNearOne_of_avgPair_chan
