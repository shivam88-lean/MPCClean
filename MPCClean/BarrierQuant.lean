import Mathlib
import MPCClean.SVAssembly

/-!
# Angle 15 (run 63): a quantitative form of the core barrier

Since run 62 the backbone `fNearOne_of_avgPairHyp` needs only `AvgPairHyp η`: for `0 < η < 1` it
gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`, with RH inside `FNearOne`. `AvgPairHyp η`
asks for

  `|S(x, H)| ≤ ε H x log x`,  `S(x, H) = ∑_{1 ≤ h < H} (H - h) Ẽ(x, h)`,  `1 ≤ H ≤ x^(η/(1+η))`,

with `Ẽ = centeredErr` the centred Hardy–Littlewood pair error. This file states, for a general
error function `E : ℕ → ℕ → ℝ`, which `ℓ¹` bounds on `h ↦ E x h` reach that precision.

* **Q1** (`abs_weightedSum_le`, `abs_weightedPairSum_le`, `abs_weightedSum_le_top`):
  `|S(x, H)| ≤ H ∑_{1≤h<H} |E x h| ≤ H ∑_{1≤h≤x^β} |E x h|` for `H ≤ x^β`.
* **Q2, the `ℓ¹` criterion at the top scale** (`avgPairBound_of_topL1Small`,
  `avgPairHyp_of_topL1Small`, `fNearOne_of_topL1Small`, `topL1Small_of_topPowerSaving`,
  `fNearOne_of_topPowerSaving`). `TopL1Small E β` says that for every `ε > 0`, eventually
  `∑_{1≤h≤x^β} |E x h| ≤ ε x log x`. By Q1 this gives `|S(x, H)| ≤ ε H x log x` for every
  `1 ≤ H ≤ x^(η/(1+η))` once `η/(1+η) ≤ β`. A top-scale power saving `TopPowerSaving E β κ`
  (`∑_{1≤h≤x^β} |E x h| ≤ C x^(1+β-κ)`, an average error of at most `C x^(1-κ)` per shift) gives
  `TopL1Small E β` when `β ≤ κ`. Through the backbone, `RH → TopL1Small centeredErr β` gives
  `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)` whenever `0 < η < 1` and `η/(1+η) ≤ β`.
  `TopL1Small` is an average over the shifts `h ≤ x^β` only: the bound `|Ẽ(x, h)| ≤ ε x log x` it
  gives for one shift is weaker than the Selberg-sieve bound `|Ẽ(x, h)| ≪ x log log x`. It does
  carry a quasi-RH, though: the odd shifts give `Ẽ(x, h) = -2(ψ(x) - x) + O(h log x + log³ x)`, so
  `TopL1Small centeredErr β` gives `ψ(x) - x ≪ x^(1-β) log x` (run 63 review 2); hence the RH
  inside the hypothesis of `fNearOne_of_topL1Small`. `TopPowerSaving` is strictly stronger and has
  pointwise strength again: one term of the sum is at most the sum, so for `β < κ` it gives
  `|Ẽ(x, 2)| = o(x)`, the twin prime conjecture, and for `β = κ` it gives `|Ẽ(x, h)| ≤ C x`, which
  makes every even `h` with `𝔖(h) > C` a difference of infinitely many prime pairs; it also gives
  `ψ(x) - x ≪ x^(1-κ) + x^β log x`, so it is false for `0 < β < 1/2 ≤ κ` by Littlewood.
* **Q2′, an earlier and much stronger form** (`AbsPowerSaving`, `avgPairBound_of_absPowerSaving`
  and its corollaries; `SqPowerSaving`, `absPowerSaving_of_sq`). `AbsPowerSaving E θ κ` asks for
  `∑_{1≤h<H} |E x h| ≤ C H x^(1-κ)` for EVERY `1 ≤ H ≤ x^θ`, small `H` included. The implication is
  correct, but the hypothesis has pointwise strength (run 63 review). At `H = 3` it gives
  `|Ẽ(x, 2)| ≤ 3C x^(1-κ)`, the twin-prime asymptotic with a power saving. At `H = 2`, since
  `Ẽ(x, 1) = -2(ψ(x) - x) + Λ(x) - 2 + O(log³ x)`, it gives `ψ(x) - x = O(x^(1-κ))`, so by
  Littlewood's `ψ(x) - x = Ω±(x^(1/2) log log log x)` it is false for every `κ ≥ 1/2`. For `θ > 1`
  it is false for `centeredErr` because of the values `(𝔖(h) - 1)(h - x)` at `h > x`. For
  `0 < κ < 1/2` and `0 < θ ≤ 1` it is open, and it implies the twin prime conjecture.
* **Q3, a log saving does not suffice** (`absLogSaving_logModel`, `mrtShape_logModel`,
  `not_avgPairBound_logModel`, `not_forall_absLogSaving_imp_avgPairBound`,
  `not_forall_mrtShape_imp_avgPairBound`, `not_topL1Small_logModel`). The constant model
  `e(x, h) = x (log x)^(-A)` has an `ℓ¹` log saving for every `H` (`AbsLogSaving`, with `C = 1`) and
  has the shape of Matomäki–Radziwiłł–Tao's theorem for that `A` in every range of `H`, with no
  exceptional shifts (`MRTShape`). But its weighted sum is exactly `x (log x)^(-A) H(H - 1)/2`
  (`sum_Ico_one_weight`), which exceeds `H x log x` at `H = ⌊x^(η/(1+η))⌋` for all large `x`, since
  `(log x)^(A+1) = o(x^(η/(1+η)))`.
* **Q3 for every `A` at once, and the sharpness of `κ ≥ η/(1+η)`** (`mrtShape_powModel`,
  `not_avgPairBound_powModel`, `not_forall_mrtShapeAll_imp_avgPairBound`). MRT's theorem holds for
  every `A`, which no single `logModel A` matches. The power model `e(x, h) = x · x^(-δ)` with
  `0 < δ` has `MRTShape` for every `A` (no exceptional shifts once `(log x)^A ≤ x^δ`), yet for
  `δ < η/(1+η)` it fails the `AvgPairHyp`-type bound. So even a per-shift power saving `x^(-δ)` is
  not enough without cancellation unless `δ ≥ η/(1+η)`, the condition `κ ≥ η/(1+η)` of Q2 and Q2′.

What this does and does not say. `TopL1Small centeredErr β` is open for `0 < β < 1/2` as far as
known, even under RH: under RH it would give, through the proved backbone, `F ≈ 1` on some
`[1, 1 + η']`, which is open. So `TopPowerSaving centeredErr β κ`, which is stronger, is open too for
`0 < β ≤ κ < 1/2`. The Hardy–Littlewood conjecture with error `O(x^(1/2+ε))` uniformly in
`h ≤ x^β`, with RH for the `ψ` terms inside `Ẽ`, would give `TopPowerSaving` for every `κ < 1/2`.
The best averaged theorem for `Λ(n)Λ(n + h)`, Matomäki–Radziwiłł–Tao (arXiv 1707.01315,
Theorem 1.3(i)), gives `∑_{X<n≤2X} Λ(n)Λ(n+h) = 𝔖(h)X + O(X log^(-A) X)` for all but
`O(H log^(-A) X)` shifts `|h - h₀| ≤ H`, when `X^(8/33+ε) ≤ H ≤ X^(1-ε)` and `0 ≤ h₀ ≤ X^(1-ε)`.
That is a log saving: MRT say they cannot obtain power savings for correlations of `Λ`, and their
`Λ` constants are ineffective through Siegel's theorem (their Remark 1.5). The models satisfy
every such shape, so Q3 applies to it a fortiori. Q3 is about the abstract implication
only. It does not say that `AvgPairHyp η` is false, nor that MRT-type bounds cannot be combined
with other information about `centeredErr` (sign cancellation in `h`, or the positivity of
short-interval variances). On range: `AvgPairHyp η` needs every `H ≤ x^(η/(1+η))`, while MRT
covers `X^(8/33+ε) ≤ H ≤ X^(1-ε)` only. For bounds proportional to `H`, as MRT's are, the part
`H < X^(8/33+ε)` is never covered, and for `η ≤ 8/25` nothing is. An `ℓ¹` bound at one top scale
covers every smaller `H` (Q1), so for the `ℓ¹` route the range is not a separate obstacle. All of this is elementary and is the standard reading of the barrier (Montgomery 1973;
Goldston–Montgomery 1987); it is formalized here, not new.
-/

open Finset Filter

namespace MPCClean

/-! ## The weighted sum for a general error function -/

/-- The weighted pair sum `S(x, H) = ∑_{1 ≤ h < H} (H - h) E(x, h)` for an error function `E`. -/
noncomputable def weightedSum (E : ℕ → ℕ → ℝ) (x H : ℕ) : ℝ :=
  ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * E x h

/-- The sum inside `AvgPairHyp`: `weightedSum` for the centred pair error `Ẽ = centeredErr`. -/
noncomputable def weightedPairSum (x H : ℕ) : ℝ :=
  weightedSum centeredErr x H

/-- `AvgPairHyp` for a general error function `E`: for every `ε > 0`, eventually in `x`,
`|S(x, H)| ≤ ε H x log x` for all `1 ≤ H ≤ x^(η/(1+η))`. -/
def AvgPairBound (E : ℕ → ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ (η / (1 + η)) →
    |weightedSum E x H| ≤ ε * H * x * Real.log x

/-- For `E = centeredErr`, `AvgPairBound` is `AvgPairHyp` (by definition). -/
theorem avgPairBound_centeredErr_iff (η : ℝ) : AvgPairBound centeredErr η ↔ AvgPairHyp η :=
  Iff.rfl

/-! ## Q1: the weighted sum is at most `H` times the `ℓ¹` norm -/

/-- **Q1**: `|∑_{1≤h<H} (H - h) E(x, h)| ≤ H ∑_{1≤h<H} |E(x, h)|`, since `0 ≤ H - h ≤ H`. -/
theorem abs_weightedSum_le (E : ℕ → ℕ → ℝ) (x H : ℕ) :
    |weightedSum E x H| ≤ (H : ℝ) * ∑ h ∈ Ico 1 H, |E x h| := by
  unfold weightedSum
  calc |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * E x h|
      ≤ ∑ h ∈ Ico 1 H, |((H : ℝ) - h) * E x h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Ico 1 H, (H : ℝ) * |E x h| := by
        apply Finset.sum_le_sum
        intro h hh
        rw [abs_mul]
        have h2 : h < H := (Finset.mem_Ico.mp hh).2
        have hle : (h : ℝ) ≤ H := by exact_mod_cast h2.le
        have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        have habs : |(H : ℝ) - h| ≤ H := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ = (H : ℝ) * ∑ h ∈ Ico 1 H, |E x h| := by rw [Finset.mul_sum]

/-- **Q1** for the sum inside `AvgPairHyp`. -/
theorem abs_weightedPairSum_le (x H : ℕ) :
    |weightedPairSum x H| ≤ (H : ℝ) * ∑ h ∈ Ico 1 H, |centeredErr x h| :=
  abs_weightedSum_le centeredErr x H

/-- **Q1** at the top scale: for `H ≤ x^β`, `|S(x, H)| ≤ H ∑_{1≤h≤x^β} |E(x, h)|` (the sum runs
over `h ∈ [1, ⌊x^β⌋ + 1)`), since the `ℓ¹` sums grow with `H`. -/
theorem abs_weightedSum_le_top (E : ℕ → ℕ → ℝ) {β : ℝ} {x H : ℕ} (hH : (H : ℝ) ≤ (x : ℝ) ^ β) :
    |weightedSum E x H| ≤ (H : ℝ) * ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| := by
  have hfl : H ≤ ⌊(x : ℝ) ^ β⌋₊ := Nat.le_floor hH
  have hsub : Ico 1 H ⊆ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1) := Finset.Ico_subset_Ico_right (by omega)
  have hmono : ∑ h ∈ Ico 1 H, |E x h| ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  exact le_trans (abs_weightedSum_le E x H) (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg H))

/-! ## Q2: the `ℓ¹` criterion at the top scale -/

/-- The `ℓ¹` mass of `E(x, ·)` over the shifts `1 ≤ h ≤ x^β` is `o(x log x)`: for every `ε > 0`,
eventually `∑_{1≤h≤x^β} |E(x, h)| ≤ ε x log x` (the sum runs over `h ∈ [1, ⌊x^β⌋ + 1)`). An average
over the shifts only: it says nothing about any single `h`. -/
def TopL1Small (E : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀,
    ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| ≤ ε * x * Real.log x

/-- A power saving at the top scale: there are `C ≥ 0` and `x₀` with
`∑_{1≤h≤x^β} |E(x, h)| ≤ C x^(1+β-κ)` for `x ≥ x₀`, an average error of at most `C x^(1-κ)` per
shift. Strictly stronger than `TopL1Small` when `β ≤ κ`, with pointwise strength for
`E = centeredErr` (see the module docstring: twin primes for `β < κ`, false for
`0 < β < 1/2 ≤ κ`). Open for `E = centeredErr` and `0 < β ≤ κ < 1/2` as far as known. -/
def TopPowerSaving (E : ℕ → ℕ → ℝ) (β κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
    ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| ≤ C * (x : ℝ) ^ (1 + β - κ)

/-- **Q2**: if `η/(1+η) ≤ β`, then `TopL1Small E β` gives `AvgPairBound E η`. -/
theorem avgPairBound_of_topL1Small {E : ℕ → ℕ → ℝ} {β η : ℝ} (hβ : η / (1 + η) ≤ β)
    (hE : TopL1Small E β) : AvgPairBound E η := by
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hE ε hε
  refine ⟨max x₀ 1, fun x hx H _ hHx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hHβ : (H : ℝ) ≤ (x : ℝ) ^ β := le_trans hHx (Real.rpow_le_rpow_of_exponent_le hx1 hβ)
  calc |weightedSum E x H| ≤ (H : ℝ) * ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| :=
        abs_weightedSum_le_top E hHβ
    _ ≤ (H : ℝ) * (ε * x * Real.log x) :=
        mul_le_mul_of_nonneg_left (hx₀ x hxx₀) (Nat.cast_nonneg H)
    _ = ε * H * x * Real.log x := by ring

/-- **Q2** for the centred pair error: `TopL1Small centeredErr β` gives `AvgPairHyp η` whenever
`η/(1+η) ≤ β`. -/
theorem avgPairHyp_of_topL1Small {β η : ℝ} (hβ : η / (1 + η) ≤ β)
    (hE : TopL1Small centeredErr β) : AvgPairHyp η :=
  (avgPairBound_centeredErr_iff η).mp (avgPairBound_of_topL1Small hβ hE)

/-- **Q2** through the backbone, with RH available to the input: for `0 < η < 1` with
`η/(1+η) ≤ β`, `RH → TopL1Small centeredErr β` gives `FNearOne 1 (1 + η')` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_topL1Small {β η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hβ : η / (1 + η) ≤ β)
    (hE : RiemannHypothesis → TopL1Small centeredErr β) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') := by
  intro η' hη' hRH
  exact fNearOne_of_avgPairHyp hη0 hη1 (avgPairHyp_of_topL1Small hβ (hE hRH)) η' hη' hRH

/-- A top-scale power saving with `β ≤ κ` gives `TopL1Small`: `C x^(1+β-κ) ≤ C x ≤ ε x log x`
once `log x ≥ C/ε`. -/
theorem topL1Small_of_topPowerSaving {E : ℕ → ℕ → ℝ} {β κ : ℝ} (hβκ : β ≤ κ)
    (hE : TopPowerSaving E β κ) : TopL1Small E β := by
  obtain ⟨C, hC, x₀, hx₀⟩ := hE
  intro ε hε
  have hev : ∀ᶠ x : ℕ in atTop, C / ε ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / ε)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max x₀ x₁) 1, fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hlog : C / ε ≤ Real.log x := hx₁ x hxx₁
  have hC' : C ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hlog
    linarith
  have hpow : (x : ℝ) ^ (1 + β - κ) ≤ x := by
    calc (x : ℝ) ^ (1 + β - κ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one _
  calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h| ≤ C * (x : ℝ) ^ (1 + β - κ) := hx₀ x hxx₀
    _ ≤ C * x := mul_le_mul_of_nonneg_left hpow hC
    _ = x * C := by ring
    _ ≤ x * (ε * Real.log x) := mul_le_mul_of_nonneg_left hC' (by linarith)
    _ = ε * x * Real.log x := by ring

/-- **Q2** with a top-scale power saving, through the backbone: for `0 < η < 1` with
`η/(1+η) ≤ β ≤ κ`, `RH → TopPowerSaving centeredErr β κ` gives `FNearOne 1 (1 + η')` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_topPowerSaving {β κ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hβ : η / (1 + η) ≤ β) (hβκ : β ≤ κ)
    (hE : RiemannHypothesis → TopPowerSaving centeredErr β κ) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_topL1Small hη0 hη1 hβ (fun hRH => topL1Small_of_topPowerSaving hβκ (hE hRH))

/-! ## Q2′: the same with a bound at every scale (a much stronger hypothesis) -/

/-- A power saving in `ℓ¹` at every scale: there are `C ≥ 0` and `x₀` with
`∑_{1≤h<H} |E(x, h)| ≤ C H x^(1-κ)` for all `x ≥ x₀` and EVERY `1 ≤ H ≤ x^θ`. For
`E = centeredErr` and `θ > 0` this has pointwise strength (run 63 review): `H = 3` gives the
twin-prime asymptotic with a power saving, and `H = 2` gives `ψ(x) - x = O(x^(1-κ))`, so it is false
for `κ ≥ 1/2` by Littlewood's theorem; it is also false for `θ > 1` and `κ > 0` (the values at
`h > x`). For `0 < κ < 1/2`, `0 < θ ≤ 1` it is open. (For `θ ≤ 0` only `H = 1` is allowed and it
holds trivially.) Use `TopL1Small` for the averaged criterion. -/
def AbsPowerSaving (E : ℕ → ℕ → ℝ) (θ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ θ →
    ∑ h ∈ Ico 1 H, |E x h| ≤ C * H * (x : ℝ) ^ (1 - κ)

/-- A power saving in `ℓ²` at every scale: there are `C ≥ 0` and `x₀` with
`∑_{1≤h<H} E(x, h)² ≤ C H (x^(1-κ))²` for all `x ≥ x₀` and every `1 ≤ H ≤ x^θ`. Mikawa's and
Matomäki–Radziwiłł–Tao's results (stated as exceptional-set bounds, from which `ℓ²` and `ℓ¹` forms
follow with sieve bounds) save only a power of `log x` and hold only for `H ≥ x^(1/3+ε)` (resp.
`x^(8/33+ε)`); a log saving falls under Q3, not here. -/
def SqPowerSaving (E : ℕ → ℕ → ℝ) (θ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ θ →
    ∑ h ∈ Ico 1 H, E x h ^ 2 ≤ C * H * ((x : ℝ) ^ (1 - κ)) ^ 2

/-- The `ℓ²` power saving implies the `ℓ¹` one with constant `√C`, by Cauchy–Schwarz:
`(∑_{1≤h<H} |E|)² ≤ (H - 1) ∑ E² ≤ C H² (x^(1-κ))²`. -/
theorem absPowerSaving_of_sq {E : ℕ → ℕ → ℝ} {θ κ : ℝ} (hE : SqPowerSaving E θ κ) :
    AbsPowerSaving E θ κ := by
  obtain ⟨C, hC, x₀, hx₀⟩ := hE
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, x₀, fun x hx H hH1 hHx => ?_⟩
  have hS := hx₀ x hx H hH1 hHx
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ico 1 H) (f := fun h => |E x h|)
  simp only [sq_abs, Nat.card_Ico] at hcs
  have hcard : ((H - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr (Nat.sub_le H 1)
  have hsum_nonneg : 0 ≤ ∑ h ∈ Ico 1 H, E x h ^ 2 :=
    Finset.sum_nonneg (fun h _ => sq_nonneg _)
  have hX : 0 ≤ (x : ℝ) ^ (1 - κ) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hrhs : 0 ≤ Real.sqrt C * H * (x : ℝ) ^ (1 - κ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (Nat.cast_nonneg H)) hX
  refine le_of_sq_le_sq ?_ hrhs
  calc (∑ h ∈ Ico 1 H, |E x h|) ^ 2 ≤ ((H - 1 : ℕ) : ℝ) * ∑ h ∈ Ico 1 H, E x h ^ 2 := hcs
    _ ≤ (H : ℝ) * (C * H * ((x : ℝ) ^ (1 - κ)) ^ 2) :=
        mul_le_mul hcard hS hsum_nonneg (Nat.cast_nonneg H)
    _ = (Real.sqrt C * H * (x : ℝ) ^ (1 - κ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC]
        ring

/-- **Q2′**: an `ℓ¹` power saving at every scale gives the `AvgPairHyp`-type bound. If
`η/(1+η) ≤ θ` and `η/(1+η) ≤ κ`, then `AbsPowerSaving E θ κ` gives `AvgPairBound E η`:
`|S| ≤ H ∑|E| ≤ C H² x^(1-κ) ≤ C H x^κ x^(1-κ) = C H x ≤ ε H x log x` once `log x ≥ C/ε`. -/
theorem avgPairBound_of_absPowerSaving {E : ℕ → ℕ → ℝ} {θ κ η : ℝ}
    (hθ : η / (1 + η) ≤ θ) (hκ : η / (1 + η) ≤ κ) (hE : AbsPowerSaving E θ κ) :
    AvgPairBound E η := by
  obtain ⟨C, hC, x₀, hx₀⟩ := hE
  intro ε hε
  have hev : ∀ᶠ x : ℕ in atTop, C / ε ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / ε)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max x₀ x₁) 1, fun x hx H hH1 hHx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hHθ : (H : ℝ) ≤ (x : ℝ) ^ θ := le_trans hHx (Real.rpow_le_rpow_of_exponent_le hx1 hθ)
  have hHκ : (H : ℝ) ≤ (x : ℝ) ^ κ := le_trans hHx (Real.rpow_le_rpow_of_exponent_le hx1 hκ)
  have hS := hx₀ x hxx₀ H hH1 hHθ
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hlog : C / ε ≤ Real.log x := hx₁ x hxx₁
  have hC' : C ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hlog
    linarith
  have hexp : κ + (1 - κ) = 1 := by ring
  have hpow : (x : ℝ) ^ κ * (x : ℝ) ^ (1 - κ) = x := by
    rw [← Real.rpow_add hx0, hexp, Real.rpow_one]
  have hX : 0 ≤ (x : ℝ) ^ (1 - κ) := Real.rpow_nonneg hx0.le _
  have hCH : 0 ≤ C * H := mul_nonneg hC hH0
  have hHx0 : 0 ≤ (H : ℝ) * x := mul_nonneg hH0 hx0.le
  calc |weightedSum E x H| ≤ (H : ℝ) * ∑ h ∈ Ico 1 H, |E x h| := abs_weightedSum_le E x H
    _ ≤ (H : ℝ) * (C * H * (x : ℝ) ^ (1 - κ)) := mul_le_mul_of_nonneg_left hS hH0
    _ = C * H * (H * (x : ℝ) ^ (1 - κ)) := by ring
    _ ≤ C * H * ((x : ℝ) ^ κ * (x : ℝ) ^ (1 - κ)) := by
        apply mul_le_mul_of_nonneg_left _ hCH
        exact mul_le_mul_of_nonneg_right hHκ hX
    _ = (H * x) * C := by rw [hpow]; ring
    _ ≤ (H * x) * (ε * Real.log x) := mul_le_mul_of_nonneg_left hC' hHx0
    _ = ε * H * x * Real.log x := by ring

/-- **Q2′** for the centred pair error: `AbsPowerSaving centeredErr θ κ` gives `AvgPairHyp η`
whenever `η/(1+η) ≤ θ, κ`. -/
theorem avgPairHyp_of_absPowerSaving {θ κ η : ℝ} (hθ : η / (1 + η) ≤ θ)
    (hκ : η / (1 + η) ≤ κ) (hE : AbsPowerSaving centeredErr θ κ) : AvgPairHyp η :=
  (avgPairBound_centeredErr_iff η).mp (avgPairBound_of_absPowerSaving hθ hκ hE)

/-- **Q2′** through the backbone: for `0 < η < 1` with `η/(1+η) ≤ θ, κ`,
`AbsPowerSaving centeredErr θ κ` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)` (RH is the
hypothesis inside `FNearOne`). The hypothesis is false for `κ ≥ 1/2`; see `AbsPowerSaving`. -/
theorem fNearOne_of_absPowerSaving {θ κ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hθ : η / (1 + η) ≤ θ) (hκ : η / (1 + η) ≤ κ) (hE : AbsPowerSaving centeredErr θ κ) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPairHyp hη0 hη1 (avgPairHyp_of_absPowerSaving hθ hκ hE)

/-- **Q2′**, existence form: `AbsPowerSaving centeredErr θ κ` with `θ, κ > 0` gives `F ≈ 1` on
some interval `[1, 1 + η']` with `η' > 0` (under RH, inside `FNearOne`), with `η = min(θ, κ, 1/2)`
and `η' = η/2`. Vacuous for `κ ≥ 1/2`, where the hypothesis is false (see `AbsPowerSaving`). -/
theorem exists_fNearOne_of_absPowerSaving {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hE : AbsPowerSaving centeredErr θ κ) : ∃ η' > 0, FNearOne 1 (1 + η') := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (min θ κ) (1 / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min (lt_min hθ hκ) (by norm_num)
  have hη1 : η < 1 := by rw [hηdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηθ : η ≤ θ := by rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hηκ : η ≤ κ := by rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hdiv : η / (1 + η) ≤ η := div_le_self hη0.le (by linarith)
  exact ⟨η / 2, half_pos hη0,
    fNearOne_of_absPowerSaving hη0 hη1 (hdiv.trans hηθ) (hdiv.trans hηκ) hE _
      ⟨half_pos hη0, half_lt_self hη0⟩⟩

/-! ## Q3: a log saving in `ℓ¹` does not suffice -/

/-- A log saving in `ℓ¹` at every scale: there are `C ≥ 0` and `x₀` with
`∑_{1≤h<H} |E(x, h)| ≤ C H x (log x)^(-A)` for all `x ≥ x₀` and every `1 ≤ H ≤ x^θ`. For
`centeredErr`, `A > 0` and `θ > 0` this is stronger than anything known (at `H = 3` it is the
twin-prime asymptotic with a log saving); `MRTShape` is the shape of the known theorem. -/
def AbsLogSaving (E : ℕ → ℕ → ℝ) (θ A : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ θ →
    ∑ h ∈ Ico 1 H, |E x h| ≤ C * H * x * Real.log x ^ (-A)

/-- The constant model `e(x, h) = x (log x)^(-A)`: a log saving in every term, no sign
cancellation in `h`. -/
noncomputable def logModel (A : ℝ) (x _h : ℕ) : ℝ :=
  (x : ℝ) * Real.log x ^ (-A)

/-- `∑_{1 ≤ h < n+1} h = n(n + 1)/2`. -/
theorem sum_Ico_one_natCast (n : ℕ) :
    ∑ h ∈ Ico 1 (n + 1), (h : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- The Fejér weights sum to `∑_{1 ≤ h < H} (H - h) = H(H - 1)/2`. -/
theorem sum_Ico_one_weight (H : ℕ) :
    ∑ h ∈ Ico 1 H, ((H : ℝ) - h) = (H : ℝ) * ((H : ℝ) - 1) / 2 := by
  cases H with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (by norm_num)]
    simp
  | succ n =>
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel,
      sum_Ico_one_natCast, nsmul_eq_mul]
    push_cast
    ring

/-- The model has the log saving for every `θ`, with `C = 1`: the sum is `(H - 1) x (log x)^(-A)`. -/
theorem absLogSaving_logModel (θ A : ℝ) : AbsLogSaving (logModel A) θ A := by
  refine ⟨1, zero_le_one, 0, fun x _ H _ _ => ?_⟩
  unfold logModel
  have hc : (0 : ℝ) ≤ (x : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (Nat.cast_nonneg x) (Real.rpow_nonneg (Real.log_natCast_nonneg x) _)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, abs_of_nonneg hc]
  have hH : ((H - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr (Nat.sub_le H 1)
  calc ((H - 1 : ℕ) : ℝ) * ((x : ℝ) * Real.log x ^ (-A))
      ≤ (H : ℝ) * ((x : ℝ) * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hH hc
    _ = 1 * H * x * Real.log x ^ (-A) := by ring

/-- The model's weighted sum: `S(x, H) = x (log x)^(-A) · H(H - 1)/2`. -/
theorem weightedSum_logModel (A : ℝ) (x H : ℕ) :
    weightedSum (logModel A) x H = (x : ℝ) * Real.log x ^ (-A) * ((H : ℝ) * ((H : ℝ) - 1) / 2) := by
  unfold weightedSum logModel
  rw [← Finset.sum_mul, sum_Ico_one_weight]
  ring

/-- **Q3**: for every `A` and `η > 0`, the model violates the `AvgPairHyp`-type bound already at
`ε = 1`: at `H = ⌊x^(η/(1+η))⌋` its weighted sum exceeds `H x log x` for all large `x`, because
`2(log x)^(A+1) < H - 1` there (`(log x)^(A+1) = o(x^(η/(1+η)))`). -/
theorem not_avgPairBound_logModel (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ AvgPairBound (logModel A) η := by
  intro hP
  have hθ : 0 < η / (1 + η) := div_pos hη (by linarith)
  obtain ⟨x₀, hx₀⟩ := hP 1 one_pos
  have h1 := (isLittleO_log_rpow_rpow_atTop (A + 1) hθ).def (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : ∀ᶠ y : ℝ in atTop, (4 : ℝ) ≤ y ^ (η / (1 + η)) :=
    (tendsto_rpow_atTop hθ).eventually_ge_atTop 4
  have h3 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y := eventually_ge_atTop 3
  have hR : ∀ᶠ y : ℝ in atTop, Real.log y ^ (A + 1) ≤ 1 / 4 * y ^ (η / (1 + η)) ∧
      (4 : ℝ) ≤ y ^ (η / (1 + η)) ∧ (3 : ℝ) ≤ y := by
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    refine ⟨?_, hy2, hy3⟩
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hy1' : ‖Real.log y ^ (A + 1)‖ ≤ 1 / 4 * ‖y ^ (η / (1 + η))‖ := hy1
    have e1 : ‖Real.log y ^ (A + 1)‖ = |Real.log y ^ (A + 1)| := Real.norm_eq_abs _
    have e2 : ‖y ^ (η / (1 + η))‖ = y ^ (η / (1 + η)) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0 _)]
    rw [e1, e2] at hy1'
    exact le_trans (le_abs_self _) hy1'
  have hN : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ (A + 1) ≤ 1 / 4 * (n : ℝ) ^ (η / (1 + η)) ∧
      (4 : ℝ) ≤ (n : ℝ) ^ (η / (1 + η)) ∧ (3 : ℝ) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hR
  obtain ⟨x, ⟨hxa, hxb, hxc⟩, hxx₀⟩ := (hN.and (eventually_ge_atTop x₀)).exists
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊(x : ℝ) ^ (η / (1 + η))⌋₊ := ⟨_, rfl⟩
  have hHx : (H : ℝ) ≤ (x : ℝ) ^ (η / (1 + η)) := by
    rw [hHdef]; exact Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hHlt : (x : ℝ) ^ (η / (1 + η)) < H + 1 := by
    rw [hHdef]; exact Nat.lt_floor_add_one _
  have hH1 : 1 ≤ H := by
    rw [hHdef]; exact (Nat.one_le_floor_iff _).mpr (by linarith)
  have hH1r : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hbound := hx₀ x hxx₀ H hH1 hHx
  rw [weightedSum_logModel] at hbound
  have hLA : 0 < Real.log (x : ℝ) ^ (-A) := Real.rpow_pos_of_pos hL _
  have hexp : -A + (A + 1) = 1 := by ring
  have hmul : Real.log (x : ℝ) ^ (-A) * Real.log (x : ℝ) ^ (A + 1) = Real.log x := by
    rw [← Real.rpow_add hL, hexp, Real.rpow_one]
  have hP2 : 2 * Real.log (x : ℝ) ^ (A + 1) < (H : ℝ) - 1 := by linarith
  have hk : 2 * Real.log (x : ℝ) < Real.log (x : ℝ) ^ (-A) * ((H : ℝ) - 1) := by
    calc 2 * Real.log (x : ℝ)
        = 2 * (Real.log (x : ℝ) ^ (-A) * Real.log (x : ℝ) ^ (A + 1)) := by rw [hmul]
      _ = Real.log (x : ℝ) ^ (-A) * (2 * Real.log (x : ℝ) ^ (A + 1)) := by ring
      _ < Real.log (x : ℝ) ^ (-A) * ((H : ℝ) - 1) := mul_lt_mul_of_pos_left hP2 hLA
  have hxH : 0 < (x : ℝ) * H := mul_pos hx0 (by linarith)
  have hk2 := mul_lt_mul_of_pos_left hk hxH
  have hgt : 1 * (H : ℝ) * x * Real.log x <
      (x : ℝ) * Real.log x ^ (-A) * ((H : ℝ) * ((H : ℝ) - 1) / 2) := by
    linarith
  have hHm1 : (0 : ℝ) ≤ (H : ℝ) - 1 := by linarith
  have hpos : 0 ≤ (x : ℝ) * Real.log x ^ (-A) * ((H : ℝ) * ((H : ℝ) - 1) / 2) :=
    mul_nonneg (mul_nonneg hx0.le hLA.le)
      (div_nonneg (mul_nonneg (by linarith) hHm1) (by norm_num))
  rw [abs_of_nonneg hpos] at hbound
  linarith

/-- **Q3**, the no-go form: for every `θ`, `A` and `η > 0`, it is false that every error function
with an `ℓ¹` log saving `AbsLogSaving E θ A` satisfies `AvgPairBound E η`. So a proof of
`AvgPairHyp η` cannot rest on such a bound for `centeredErr` alone; it needs more, such as the
top-scale smallness of Q2 or sign cancellation in `h`. -/
theorem not_forall_absLogSaving_imp_avgPairBound (θ A : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ ∀ E : ℕ → ℕ → ℝ, AbsLogSaving E θ A → AvgPairBound E η := fun h =>
  not_avgPairBound_logModel A hη (h _ (absLogSaving_logModel θ A))

/-- The shape of Matomäki–Radziwiłł–Tao's Theorem 1.3(i) (arXiv 1707.01315), for an error
function `E` and shifts `1 ≤ h < H`: there are `C ≥ 0` and `x₀` such that for all `x ≥ x₀` and
`x^θ₀ ≤ H ≤ x^θ`, at most `C H (log x)^(-A)` shifts `1 ≤ h < H` have `|E(x, h)| > C x (log x)^(-A)`.
MRT prove this shape for the raw dyadic error `∑_{X<n≤2X} Λ(n)Λ(n+h) - 𝔖(h)X` with
`θ₀ = 8/33 + ε`, `θ = 1 - ε` (and shifts around any `h₀ ≤ X^(1-ε)`), not for `centeredErr`. -/
def MRTShape (E : ℕ → ℕ → ℝ) (θ₀ θ A : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, (x : ℝ) ^ θ₀ ≤ H → (H : ℝ) ≤ (x : ℝ) ^ θ →
    ((((Ico 1 H).filter (fun h => C * x * Real.log x ^ (-A) < |E x h|)).card : ℕ) : ℝ) ≤
      C * H * Real.log x ^ (-A)

/-- The model has the MRT shape in every range, with `C = 1` and no exceptional shifts. -/
theorem mrtShape_logModel (θ₀ θ A : ℝ) : MRTShape (logModel A) θ₀ θ A := by
  refine ⟨1, zero_le_one, 0, fun x _ H _ _ => ?_⟩
  have hc : (0 : ℝ) ≤ (x : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (Nat.cast_nonneg x) (Real.rpow_nonneg (Real.log_natCast_nonneg x) _)
  have hempty : (Ico 1 H).filter
      (fun h => 1 * (x : ℝ) * Real.log x ^ (-A) < |logModel A x h|) = ∅ := by
    apply Finset.filter_false_of_mem
    intro h _
    unfold logModel
    rw [abs_of_nonneg hc, one_mul]
    exact lt_irrefl _
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg (mul_nonneg zero_le_one (Nat.cast_nonneg H))
    (Real.rpow_nonneg (Real.log_natCast_nonneg x) _)

/-- **Q3** against the MRT shape: for every range `θ₀, θ`, every `A` and every `η > 0`, it is false
that every error function with `MRTShape E θ₀ θ A` satisfies `AvgPairBound E η`. -/
theorem not_forall_mrtShape_imp_avgPairBound (θ₀ θ A : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ ∀ E : ℕ → ℕ → ℝ, MRTShape E θ₀ θ A → AvgPairBound E η := fun h =>
  not_avgPairBound_logModel A hη (h _ (mrtShape_logModel θ₀ θ A))

/-- The model fails the top-scale criterion of Q2 for every `β > 0`: its top-scale `ℓ¹` mass is
`⌊x^β⌋ x (log x)^(-A)`, not `o(x log x)`. (By Q2 with `η = β`, `β/(1+β) ≤ β`.) -/
theorem not_topL1Small_logModel (A : ℝ) {β : ℝ} (hβ : 0 < β) : ¬ TopL1Small (logModel A) β :=
  fun h => not_avgPairBound_logModel A hβ
    (avgPairBound_of_topL1Small (div_le_self hβ.le (by linarith)) h)

/-! ## Q3 for every `A` at once: the power model -/

/-- The power model `e(x, h) = x · x^(-δ)`: a power saving `x^(-δ)` in every term, no sign
cancellation in `h`. -/
noncomputable def powModel (δ : ℝ) (x _h : ℕ) : ℝ :=
  (x : ℝ) * (x : ℝ) ^ (-δ)

/-- The power model's weighted sum: `S(x, H) = x · x^(-δ) · H(H - 1)/2`. -/
theorem weightedSum_powModel (δ : ℝ) (x H : ℕ) :
    weightedSum (powModel δ) x H = (x : ℝ) * (x : ℝ) ^ (-δ) * ((H : ℝ) * ((H : ℝ) - 1) / 2) := by
  unfold weightedSum powModel
  rw [← Finset.sum_mul, sum_Ico_one_weight]
  ring

/-- For `δ > 0` the power model has `MRTShape` for every `A`, with `C = 1` and no exceptional
shifts once `(log x)^A ≤ x^δ`. -/
theorem mrtShape_powModel (θ₀ θ A : ℝ) {δ : ℝ} (hδ : 0 < δ) : MRTShape (powModel δ) θ₀ θ A := by
  have h1 := (isLittleO_log_rpow_rpow_atTop A hδ).def (by norm_num : (0 : ℝ) < 1)
  have h3 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y := eventually_ge_atTop 3
  have hR : ∀ᶠ y : ℝ in atTop, Real.log y ^ A ≤ y ^ δ ∧ (3 : ℝ) ≤ y := by
    filter_upwards [h1, h3] with y hy1 hy3
    refine ⟨?_, hy3⟩
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hy1' : ‖Real.log y ^ A‖ ≤ 1 * ‖y ^ δ‖ := hy1
    have e1 : ‖Real.log y ^ A‖ = |Real.log y ^ A| := Real.norm_eq_abs _
    have e2 : ‖y ^ δ‖ = y ^ δ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0 _)]
    rw [e1, e2, one_mul] at hy1'
    exact le_trans (le_abs_self _) hy1'
  have hN : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ A ≤ (n : ℝ) ^ δ ∧ (3 : ℝ) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hR
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hN
  refine ⟨1, zero_le_one, x₀, fun x hx H _ _ => ?_⟩
  obtain ⟨hxa, hxb⟩ := hx₀ x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hPA : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hL _
  have hQ : (x : ℝ) ^ (-δ) ≤ Real.log (x : ℝ) ^ (-A) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hL.le]
    exact inv_anti₀ hPA hxa
  have hc : (0 : ℝ) ≤ (x : ℝ) * (x : ℝ) ^ (-δ) :=
    mul_nonneg hx0.le (Real.rpow_nonneg hx0.le _)
  have hempty : (Ico 1 H).filter
      (fun h => 1 * (x : ℝ) * Real.log x ^ (-A) < |powModel δ x h|) = ∅ := by
    apply Finset.filter_false_of_mem
    intro h _
    unfold powModel
    rw [abs_of_nonneg hc, one_mul, not_lt]
    exact mul_le_mul_of_nonneg_left hQ hx0.le
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg (mul_nonneg zero_le_one (Nat.cast_nonneg H)) (Real.rpow_nonneg hL.le _)

/-- For `δ < η/(1+η)` the power model violates the `AvgPairHyp`-type bound already at `ε = 1`:
at `H = ⌊x^(η/(1+η))⌋` its weighted sum exceeds `H x log x` for all large `x`, because
`2 x^δ log x < H - 1` there (`log x = o(x^(η/(1+η) - δ))`). -/
theorem not_avgPairBound_powModel {δ η : ℝ} (hη : 0 < η) (hδ : δ < η / (1 + η)) :
    ¬ AvgPairBound (powModel δ) η := by
  intro hP
  have hθ : 0 < η / (1 + η) := div_pos hη (by linarith)
  have hθδ : 0 < η / (1 + η) - δ := by linarith
  obtain ⟨x₀, hx₀⟩ := hP 1 one_pos
  have h1 := (isLittleO_log_rpow_atTop hθδ).def (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : ∀ᶠ y : ℝ in atTop, (4 : ℝ) ≤ y ^ (η / (1 + η)) :=
    (tendsto_rpow_atTop hθ).eventually_ge_atTop 4
  have h3 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y := eventually_ge_atTop 3
  have hR : ∀ᶠ y : ℝ in atTop, Real.log y ≤ 1 / 4 * y ^ (η / (1 + η) - δ) ∧
      (4 : ℝ) ≤ y ^ (η / (1 + η)) ∧ (3 : ℝ) ≤ y := by
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    refine ⟨?_, hy2, hy3⟩
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hy1' : ‖Real.log y‖ ≤ 1 / 4 * ‖y ^ (η / (1 + η) - δ)‖ := hy1
    have e1 : ‖Real.log y‖ = |Real.log y| := Real.norm_eq_abs _
    have e2 : ‖y ^ (η / (1 + η) - δ)‖ = y ^ (η / (1 + η) - δ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0 _)]
    rw [e1, e2] at hy1'
    exact le_trans (le_abs_self _) hy1'
  have hN : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ 1 / 4 * (n : ℝ) ^ (η / (1 + η) - δ) ∧
      (4 : ℝ) ≤ (n : ℝ) ^ (η / (1 + η)) ∧ (3 : ℝ) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hR
  obtain ⟨x, ⟨hxa, hxb, hxc⟩, hxx₀⟩ := (hN.and (eventually_ge_atTop x₀)).exists
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊(x : ℝ) ^ (η / (1 + η))⌋₊ := ⟨_, rfl⟩
  have hHx : (H : ℝ) ≤ (x : ℝ) ^ (η / (1 + η)) := by
    rw [hHdef]; exact Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hHlt : (x : ℝ) ^ (η / (1 + η)) < H + 1 := by
    rw [hHdef]; exact Nat.lt_floor_add_one _
  have hH1 : 1 ≤ H := by
    rw [hHdef]; exact (Nat.one_le_floor_iff _).mpr (by linarith)
  have hH1r : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hbound := hx₀ x hxx₀ H hH1 hHx
  rw [weightedSum_powModel] at hbound
  have hxδ : 0 < (x : ℝ) ^ δ := Real.rpow_pos_of_pos hx0 _
  have hxnδ : 0 < (x : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hx0 _
  have hexp1 : -δ + δ = 0 := by ring
  have hδmul : (x : ℝ) ^ (-δ) * (x : ℝ) ^ δ = 1 := by
    rw [← Real.rpow_add hx0, hexp1, Real.rpow_zero]
  have hexp2 : δ + (η / (1 + η) - δ) = η / (1 + η) := by ring
  have hsplit : (x : ℝ) ^ δ * (x : ℝ) ^ (η / (1 + η) - δ) = (x : ℝ) ^ (η / (1 + η)) := by
    rw [← Real.rpow_add hx0, hexp2]
  have hm : (x : ℝ) ^ δ * Real.log x ≤ (x : ℝ) ^ δ * (1 / 4 * (x : ℝ) ^ (η / (1 + η) - δ)) :=
    mul_le_mul_of_nonneg_left hxa hxδ.le
  have hP2 : 2 * ((x : ℝ) ^ δ * Real.log x) < (H : ℝ) - 1 := by linarith
  have hk : 2 * Real.log (x : ℝ) < (x : ℝ) ^ (-δ) * ((H : ℝ) - 1) := by
    calc 2 * Real.log (x : ℝ)
        = ((x : ℝ) ^ (-δ) * (x : ℝ) ^ δ) * (2 * Real.log (x : ℝ)) := by rw [hδmul, one_mul]
      _ = (x : ℝ) ^ (-δ) * (2 * ((x : ℝ) ^ δ * Real.log x)) := by ring
      _ < (x : ℝ) ^ (-δ) * ((H : ℝ) - 1) := mul_lt_mul_of_pos_left hP2 hxnδ
  have hxH : 0 < (x : ℝ) * H := mul_pos hx0 (by linarith)
  have hk2 := mul_lt_mul_of_pos_left hk hxH
  have hgt : 1 * (H : ℝ) * x * Real.log x <
      (x : ℝ) * (x : ℝ) ^ (-δ) * ((H : ℝ) * ((H : ℝ) - 1) / 2) := by
    linarith
  have hHm1 : (0 : ℝ) ≤ (H : ℝ) - 1 := by linarith
  have hpos : 0 ≤ (x : ℝ) * (x : ℝ) ^ (-δ) * ((H : ℝ) * ((H : ℝ) - 1) / 2) :=
    mul_nonneg (mul_nonneg hx0.le hxnδ.le)
      (div_nonneg (mul_nonneg (by linarith) hHm1) (by norm_num))
  rw [abs_of_nonneg hpos] at hbound
  linarith

/-- **Q3** against the MRT shape for every `A` at once: for every range `θ₀, θ` and every
`η > 0`, it is false that every error function with `MRTShape E θ₀ θ A` for all `A` satisfies
`AvgPairBound E η`. The witness is `powModel δ` with `δ = (η/(1+η))/2`. -/
theorem not_forall_mrtShapeAll_imp_avgPairBound (θ₀ θ : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ ∀ E : ℕ → ℕ → ℝ, (∀ A : ℝ, MRTShape E θ₀ θ A) → AvgPairBound E η := fun h =>
  not_avgPairBound_powModel hη (half_lt_self (div_pos hη (by linarith)))
    (h _ (fun A => mrtShape_powModel θ₀ θ A (half_pos (div_pos hη (by linarith)))))

end MPCClean

#print axioms MPCClean.avgPairBound_centeredErr_iff
#print axioms MPCClean.abs_weightedSum_le
#print axioms MPCClean.abs_weightedPairSum_le
#print axioms MPCClean.absPowerSaving_of_sq
#print axioms MPCClean.avgPairBound_of_absPowerSaving
#print axioms MPCClean.avgPairHyp_of_absPowerSaving
#print axioms MPCClean.fNearOne_of_absPowerSaving
#print axioms MPCClean.exists_fNearOne_of_absPowerSaving
#print axioms MPCClean.sum_Ico_one_natCast
#print axioms MPCClean.sum_Ico_one_weight
#print axioms MPCClean.absLogSaving_logModel
#print axioms MPCClean.weightedSum_logModel
#print axioms MPCClean.not_avgPairBound_logModel
#print axioms MPCClean.not_forall_absLogSaving_imp_avgPairBound
#print axioms MPCClean.abs_weightedSum_le_top
#print axioms MPCClean.avgPairBound_of_topL1Small
#print axioms MPCClean.avgPairHyp_of_topL1Small
#print axioms MPCClean.fNearOne_of_topL1Small
#print axioms MPCClean.topL1Small_of_topPowerSaving
#print axioms MPCClean.fNearOne_of_topPowerSaving
#print axioms MPCClean.mrtShape_logModel
#print axioms MPCClean.not_forall_mrtShape_imp_avgPairBound
#print axioms MPCClean.not_topL1Small_logModel
#print axioms MPCClean.weightedSum_powModel
#print axioms MPCClean.mrtShape_powModel
#print axioms MPCClean.not_avgPairBound_powModel
#print axioms MPCClean.not_forall_mrtShapeAll_imp_avgPairBound
