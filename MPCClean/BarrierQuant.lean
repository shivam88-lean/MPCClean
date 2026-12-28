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

* **Q1** (`abs_weightedSum_le`, `abs_weightedPairSum_le`): `|S(x, H)| ≤ H ∑_{1≤h<H} |E x h|`.
* **Q2, a power saving suffices** (`avgPairBound_of_absPowerSaving`, `avgPairHyp_of_absPowerSaving`,
  `fNearOne_of_absPowerSaving`, `exists_fNearOne_of_absPowerSaving`). `AbsPowerSaving E θ κ` says
  `∑_{1≤h<H} |E x h| ≤ C H x^(1-κ)` for all large `x` and `1 ≤ H ≤ x^θ`. If `η > 0` and
  `η/(1+η) ≤ θ, κ`, then `|S| ≤ C H² x^(1-κ) ≤ C H x ≤ ε H x log x` once `log x ≥ C/ε`. Through
  the backbone, `AbsPowerSaving centeredErr θ κ` for any `θ, κ > 0` gives `FNearOne 1 (1 + η')`
  for some `η' > 0`. The `ℓ²` form (`SqPowerSaving`, the shape of Mikawa's variance bounds over
  `h`) implies the `ℓ¹` form by Cauchy–Schwarz (`absPowerSaving_of_sq`).
* **Q3, a log saving does not** (`absLogSaving_logModel`, `not_avgPairBound_logModel`,
  `not_forall_absLogSaving_imp_avgPairBound`). `AbsLogSaving E θ A` says
  `∑_{1≤h<H} |E x h| ≤ C H x (log x)^(-A)` for all large `x` and `1 ≤ H ≤ x^θ`. The constant model
  `e(x, h) = x (log x)^(-A)` has this for every `θ` (with `C = 1`), but its weighted sum is exactly
  `x (log x)^(-A) H(H - 1)/2` (`sum_Ico_one_weight`), which exceeds `H x log x` at
  `H = ⌊x^(η/(1+η))⌋` for all large `x`, since `(log x)^(A+1) = o(x^(η/(1+η)))`. So no argument
  that uses only an `ℓ¹` bound with a log saving can prove an `AvgPairHyp`-type bound for any
  `η > 0`, whatever `θ` and `A`.

What this does and does not say. `AbsPowerSaving centeredErr θ κ` is open for every `θ, κ > 0` as
far as known; it is not known to be false, and the Hardy–Littlewood conjecture with error
`O(x^(1/2+ε))` uniformly in `h ≤ x^θ` would give it for `κ < 1/2` (together with RH for the `ψ`
terms inside `Ẽ`). The best averaged theorem for `Λ(n)Λ(n + h)`, Matomäki–Radziwiłł–Tao
(arXiv 1707.01315, Theorem 1.3(i)), gives `∑_{X<n≤2X} Λ(n)Λ(n+h) = 𝔖(h)X + O(X log^(-A) X)` for
all but `O(H log^(-A) X)` shifts `|h - h₀| ≤ H`, when `X^(8/33+ε) ≤ H ≤ X^(1-ε)`: a log saving,
the shape Q3 rules out as a sole input. Q3 is about the abstract implication only: it does not say
that `AvgPairHyp η` is false, nor that MRT-type bounds cannot be combined with other information
about `centeredErr` (for example sign cancellation in `h`). All of this is elementary and is the
standard reading of the barrier; it is formalized here, not new.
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

/-! ## Q2: an averaged power saving suffices -/

/-- An averaged power saving in `ℓ¹`: there are `C ≥ 0` and `x₀` with
`∑_{1≤h<H} |E(x, h)| ≤ C H x^(1-κ)` for all `x ≥ x₀` and `1 ≤ H ≤ x^θ`. -/
def AbsPowerSaving (E : ℕ → ℕ → ℝ) (θ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ θ →
    ∑ h ∈ Ico 1 H, |E x h| ≤ C * H * (x : ℝ) ^ (1 - κ)

/-- An averaged power saving in `ℓ²` (the shape of Mikawa-type variance bounds over `h`): there
are `C ≥ 0` and `x₀` with `∑_{1≤h<H} E(x, h)² ≤ C H (x^(1-κ))²` for all `x ≥ x₀` and
`1 ≤ H ≤ x^θ`. -/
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

/-- **Q2**: an averaged `ℓ¹` power saving gives the `AvgPairHyp`-type bound. If `η > 0` and
`η/(1+η) ≤ θ` and `η/(1+η) ≤ κ`, then `AbsPowerSaving E θ κ` gives `AvgPairBound E η`:
`|S| ≤ H ∑|E| ≤ C H² x^(1-κ) ≤ C H x^κ x^(1-κ) = C H x ≤ ε H x log x` once `log x ≥ C/ε`. -/
theorem avgPairBound_of_absPowerSaving {E : ℕ → ℕ → ℝ} {θ κ η : ℝ} (hη : 0 < η)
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

/-- **Q2** for the centred pair error: `AbsPowerSaving centeredErr θ κ` gives `AvgPairHyp η`
whenever `η > 0` and `η/(1+η) ≤ θ, κ`. -/
theorem avgPairHyp_of_absPowerSaving {θ κ η : ℝ} (hη : 0 < η) (hθ : η / (1 + η) ≤ θ)
    (hκ : η / (1 + η) ≤ κ) (hE : AbsPowerSaving centeredErr θ κ) : AvgPairHyp η :=
  (avgPairBound_centeredErr_iff η).mp (avgPairBound_of_absPowerSaving hη hθ hκ hE)

/-- **Q2** through the backbone: for `0 < η < 1` with `η/(1+η) ≤ θ, κ`,
`AbsPowerSaving centeredErr θ κ` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)` (RH is the
hypothesis inside `FNearOne`). -/
theorem fNearOne_of_absPowerSaving {θ κ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hθ : η / (1 + η) ≤ θ) (hκ : η / (1 + η) ≤ κ) (hE : AbsPowerSaving centeredErr θ κ) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPairHyp hη0 hη1 (avgPairHyp_of_absPowerSaving hη0 hθ hκ hE)

/-- **Q2**, existence form: any averaged `ℓ¹` power saving for `centeredErr`, however small
`θ > 0` and `κ > 0`, gives `F ≈ 1` on some interval `[1, 1 + η']` with `η' > 0` (under RH, inside
`FNearOne`). Here `η = min(θ, κ, 1/2)` and `η' = η/2`. -/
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

/-- An averaged log saving in `ℓ¹` (the shape of Matomäki–Radziwiłł–Tao's bound): there are
`C ≥ 0` and `x₀` with `∑_{1≤h<H} |E(x, h)| ≤ C H x (log x)^(-A)` for all `x ≥ x₀` and
`1 ≤ H ≤ x^θ`. -/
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
`AvgPairHyp η` cannot rest on such a bound for `centeredErr` alone; it needs a power saving
(Q2) or sign cancellation in `h`. -/
theorem not_forall_absLogSaving_imp_avgPairBound (θ A : ℝ) {η : ℝ} (hη : 0 < η) :
    ¬ ∀ E : ℕ → ℕ → ℝ, AbsLogSaving E θ A → AvgPairBound E η := fun h =>
  not_avgPairBound_logModel A hη (h _ (absLogSaving_logModel θ A))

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
