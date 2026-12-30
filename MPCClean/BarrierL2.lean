import Mathlib
import MPCClean.HLError

/-!
# Angle 15, Q5 (run 68): the `ℓ²` form of the core barrier

Runs 63–64 (`BarrierQuant.lean`, `HLError.lean`) put the core barrier in `ℓ¹` form: under RH,
`TopL1Small hlErr β` with `η/(1+η) ≤ β < 1/2` gives `F ≈ 1` on `[1, 1 + η']` for every
`η' ∈ (0, η)`. Circle-method and large-sieve inputs come in `ℓ²` form, as mean squares over the
shift `h`. This file says which `ℓ²` bounds reach the criterion.

* **Q5a, the `ℓ²` criterion at the top scale** (`TopL2Small`, `topL1Small_of_topL2Small`,
  `avgPairBound_of_topL2Small`, `avgPairHyp_of_topL2Small`, `fNearOne_of_topL2Small`,
  `avgPairHyp_of_topL2Small_hl`, `fNearOne_of_topL2Small_hl`). `TopL2Small E β` says that for
  every `ε > 0`, eventually `∑_{1≤h≤x^β} E(x, h)² ≤ ε² x^(2-β) log² x`: a root-mean-square error of
  `o(x^(1-β) log x)` per shift over the `x^β` shifts. By Cauchy–Schwarz over those at most `x^β`
  shifts it gives `TopL1Small E β`, with no hypothesis. Hence, under RH and for
  `η/(1+η) ≤ β < 1/2`, `TopL2Small hlErr β` gives `AvgPairHyp η`, and `RH → TopL2Small hlErr β`
  gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`.
* **Q5a′, a standard conjecture meets it** (`topL2Small_hl_of_hlPairUniform`,
  `topL2Small_hl_of_chanTPC`). A uniform Hardy–Littlewood error `C N^κ` (`HLPairUniform κ`) with
  `0 ≤ κ`, `β < 1`, `β + κ ≤ 1` gives `TopL2Small hlErr β`, so Chan's TPC (open) gives it for every
  `β < 1/2`, with no RH; with RH it gives `AvgPairHyp η` for every `0 < η < 1`, as in the `ℓ¹`
  case.
* **Q5c, a mean square over ALL shifts has a sharp threshold** (`AllShiftL2`,
  `topL2Small_of_allShiftL2`, `avgPairBound_of_allShiftL2`, `l2Model`, `sum_sq_l2Model`,
  `allShiftL2_l2Model`, `weightedSum_congr`, `not_avgPairBound_l2Model`,
  `not_forall_allShiftL2_imp_avgPairBound`). `AllShiftL2 E γ` says
  `∑_{1≤h≤x} E(x, h)² ≤ C x^(2-γ)` for large `x`: a mean square over every shift up to `x`, the form
  Bessel's inequality (Parseval restricted to those `h`) gives for a minor-arc piece. For `η > 0`: if `η/(1+η) ≤ γ`, it gives
  `AvgPairBound E η`; if `γ < η/(1+η)`, it does not. The witness `l2Model`, equal to `x^(1-δ)` on
  `h ≤ x^(η/(1+η))` and `0` beyond, with `δ = (γ + η/(1+η))/2`, satisfies `AllShiftL2 _ γ` and agrees
  with `powModel δ` on the shifts the weighted sum sees, so it fails `AvgPairBound _ η`. On the power
  scale the threshold is exactly `γ = η/(1+η)`: an all-shift mean square must sit a factor
  `x^(η/(1+η)) = H` below `x²`, the square-root-cancellation level, when nothing is known about where
  in `h` the mass lies. `γ` may be negative: a bound `C x² log^k x` is `AllShiftL2 E (-ε)` for every
  `ε > 0` (with another constant), and the no-go covers it. For `E = hlErr` the positive side never
  applies (paper, below): `AllShiftL2 hlErr γ` is false for every `γ ≥ 0`, unconditionally.

The minor-arc route (paper, run 68; reviewed, not formalized). With `S(α) = ∑_{n≤x} Λ(n) e(nα)`,
`∑_{1≤m≤x-h} Λ(m)Λ(m + h) = ∫₀¹ |S(α)|² e(-hα) dα` exactly for `0 ≤ h ≤ x`. For minor arcs `𝔪`
put `R_𝔪(h) = ∫_𝔪 |S|² e(-hα) dα`. Parseval gives `∑_{h∈ℤ} |R_𝔪(h)|² = ∫_𝔪 |S|⁴`, whose `h = 0`
term alone is `(∫_𝔪 |S|²)²`; with major arcs `q ≤ Q ≤ x^(1/2)` the minor arcs carry, heuristically,
at least `(1/2 - o(1)) x log x` of `∫₀¹ |S|² ~ x log x`. So a bound for `∫_𝔪 |S|⁴` itself (such as
`sup_𝔪 |S|² ∫₀¹ |S|²`, with Vaughan's or a GRH sup bound) cannot go below `≍ x² log² x`, and
heuristically `∫_𝔪 |S|⁴ ≳ x³/Q²` from the singular-series tail `(𝔖 - 𝔖_Q)(h)(x - h)`. The
localised bound used by Mikawa and by Matomäki–Radziwiłł–Tao (arXiv 1707.01315, Prop. 3.1),
`∑_{|h-h₀|≤H} |R_𝔪(h)|² ≪ H ∫_𝔪 |S(α)|² ∫_{𝔪∩[α±1/(2H)]} |S(β)|² dβ dα`, has the same floor: cutting
the circle into arcs of length `1/(2H)` and applying Cauchy–Schwarz shows its right side is at least
`(1/2)(∫_𝔪 |S|²)²`. The target `TopL2Small` level at `H = x^β` is `ε² x² log² x / H`, so every such
absolute-value bound falls short, heuristically, by a factor `≫ H/ε²` (the target is the right level
for `R_𝔪` only if the major arcs give `𝔖(h)(x - h)` to the same accuracy). What is missing is cancellation in
the off-diagonal form `∫∫ f(α) f(α′) ŵ_H(α - α′)` with `f = 1_𝔪 |S|²`, that is, phase information,
not only localisation in `h`. For `hlErr` itself, over all shifts, the failure is unconditional: the pair sums
over all `h ≤ x` add up to `(ψ(x)² - ∑_{n≤x} Λ(n)²)/2`, so with the singular-series average
(`singSeriesAvgWeak_holds`) and the prime number theorem,
`∑_{1≤h≤x} hlErr x h = x(ψ(x) - x) + (ψ(x) - x)²/2 + o(x log x)`; Littlewood's
`ψ(x) - x = Ω₊(x^(1/2) log log log x)` and Cauchy–Schwarz then give
`∑_{1≤h≤x} hlErr(x, h)² = Ω(x² (log log log x)²)`, and `AllShiftL2 hlErr γ` for some `γ > -1` would
give `ψ(x) - x ≪ x^((1-γ)/2)`, non-trivial for `-1 < γ < 0`; `γ` close to `0⁻` would give RH. Known minor-arc input: Li–Liu (arXiv 2610.26756, Theorem 1), under a
quasi-GRH `Re ρ ≤ Θ` with `1/2 ≤ Θ < 11/12`, bound the fourth moment of a smoothed prime sum over
`𝔪(X^κ)`, `κ = κ(Θ) ∈ (4/9, 9/20)`, by `X^(5/2)(log X)^100`: on the `AllShiftL2` scale, every
`γ < -1/2` for that minor-arc piece.

What this does and does not say. Everything in Lean here is elementary: Cauchy–Schwarz, monotonicity
of sums and a model. The minor-arc paragraph is the standard reason the circle method gives
exceptional-set results for binary problems and no power saving over a short range of shifts; the
floor computations are elementary and were checked by hand and by one reviewer. `TopL2Small hlErr β`
is open for `0 < β < 1/2`; it is stronger than `TopL1Small hlErr β`, which is open. Nothing here
bears on whether `AvgPairHyp η` holds.
-/

open Finset Filter

namespace MPCClean

/-! ## Q5a: the `ℓ²` criterion at the top scale -/

/-- The `ℓ²` mass of `E(x, ·)` over the shifts `1 ≤ h ≤ x^β` is `o(x^(2-β) log² x)`: for every
`ε > 0`, eventually `∑_{1≤h≤x^β} E(x, h)² ≤ ε² x^(2-β) log² x` (the sum runs over
`h ∈ [1, ⌊x^β⌋ + 1)`). The root-mean-square error per shift is then `o(x^(1-β) log x)`, the `ℓ²`
analogue of `TopL1Small`'s average. -/
def TopL2Small (E : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀,
    ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), E x h ^ 2 ≤ ε ^ 2 * (x : ℝ) ^ (2 - β) * Real.log x ^ 2

/-- **Q5a**: `TopL2Small E β → TopL1Small E β`, with no hypothesis, by Cauchy–Schwarz over the
`⌊x^β⌋ ≤ x^β` shifts: `(∑ |E|)² ≤ x^β ∑ E² ≤ ε² x² log² x`. -/
theorem topL1Small_of_topL2Small {E : ℕ → ℕ → ℝ} {β : ℝ} (hE : TopL2Small E β) :
    TopL1Small E β := by
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hE ε hε
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hS := hx₀ x hxx₀
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1)) (f := fun h => |E x h|)
  simp only [sq_abs] at hcs
  have hcard : ((Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1)).card : ℝ) ≤ (x : ℝ) ^ β := by
    rw [Nat.card_Ico, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hsum_nonneg : 0 ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), E x h ^ 2 :=
    Finset.sum_nonneg (fun h _ => sq_nonneg _)
  have hrhs : 0 ≤ ε * x * Real.log x :=
    mul_nonneg (mul_nonneg hε.le hx0.le) (Real.log_nonneg hx1)
  have hpow : (x : ℝ) ^ β * (x : ℝ) ^ (2 - β) = (x : ℝ) ^ 2 := by
    rw [← Real.rpow_add hx0, show β + (2 - β) = (2 : ℝ) by ring, Real.rpow_two]
  refine le_of_sq_le_sq ?_ hrhs
  calc (∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), |E x h|) ^ 2
      ≤ ((Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1)).card : ℝ) * ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), E x h ^ 2 :=
        hcs
    _ ≤ (x : ℝ) ^ β * (ε ^ 2 * (x : ℝ) ^ (2 - β) * Real.log x ^ 2) :=
        mul_le_mul hcard hS hsum_nonneg (Real.rpow_nonneg hx0.le _)
    _ = ε ^ 2 * ((x : ℝ) ^ β * (x : ℝ) ^ (2 - β)) * Real.log x ^ 2 := by ring
    _ = (ε * x * Real.log x) ^ 2 := by rw [hpow]; ring

/-- **Q5a**: if `η/(1+η) ≤ β`, then `TopL2Small E β` gives `AvgPairBound E η`. -/
theorem avgPairBound_of_topL2Small {E : ℕ → ℕ → ℝ} {β η : ℝ} (hβ : η / (1 + η) ≤ β)
    (hE : TopL2Small E β) : AvgPairBound E η :=
  avgPairBound_of_topL1Small hβ (topL1Small_of_topL2Small hE)

/-- **Q5a** for the centred pair error: `TopL2Small centeredErr β` gives `AvgPairHyp η` whenever
`η/(1+η) ≤ β`. -/
theorem avgPairHyp_of_topL2Small {β η : ℝ} (hβ : η / (1 + η) ≤ β)
    (hE : TopL2Small centeredErr β) : AvgPairHyp η :=
  avgPairHyp_of_topL1Small hβ (topL1Small_of_topL2Small hE)

/-- **Q5a** through the backbone for the centred pair error: for `0 < η < 1` with
`η/(1+η) ≤ β`, `RH → TopL2Small centeredErr β` gives `FNearOne 1 (1 + η')` for every
`η' ∈ (0, η)`. -/
theorem fNearOne_of_topL2Small {β η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hβ : η / (1 + η) ≤ β)
    (hE : RiemannHypothesis → TopL2Small centeredErr β) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_topL1Small hη0 hη1 hβ (fun hRH => topL1Small_of_topL2Small (hE hRH))

/-- **Q5a** for the raw Hardy–Littlewood error, under RH: for `η/(1+η) ≤ β < 1/2`,
`TopL2Small hlErr β` gives `AvgPairHyp η` (through `topL1Small_iff_hl_of_rh`). -/
theorem avgPairHyp_of_topL2Small_hl (hRH : RiemannHypothesis) {β η : ℝ}
    (hβ : η / (1 + η) ≤ β) (hβ2 : β < 1 / 2) (hE : TopL2Small hlErr β) : AvgPairHyp η :=
  avgPairHyp_of_topL1Small hβ ((topL1Small_iff_hl_of_rh hRH hβ2).mpr (topL1Small_of_topL2Small hE))

/-- **Q5a** through the backbone for the raw error: for `0 < η < 1` and `η/(1+η) ≤ β < 1/2`,
`RH → TopL2Small hlErr β` gives `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`. The open input is
then `∑_{1≤h≤x^β} (∑_{m≤x-h} Λ(m)Λ(m + h) - 𝔖(h)(x - h))² = o(x^(2-β) log² x)`. As in
`fNearOne_of_topL1Small_hl`, `hη1` follows from `hβ` and `hβ2` and is kept for uniformity. -/
theorem fNearOne_of_topL2Small_hl {β η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hβ : η / (1 + η) ≤ β)
    (hβ2 : β < 1 / 2) (hE : RiemannHypothesis → TopL2Small hlErr β) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_topL1Small_hl hη0 hη1 hβ hβ2 (fun hRH => topL1Small_of_topL2Small (hE hRH))

/-! ## Q5a′: a uniform Hardy–Littlewood error meets the `ℓ²` criterion -/

/-- A uniform Hardy–Littlewood error `C N^κ` with `0 ≤ κ`, `β < 1` and `β + κ ≤ 1` gives
`TopL2Small hlErr β`: each of the `⌊x^β⌋` shifts has `|hlErr x h| ≤ C x^κ`, so the `ℓ²` mass is at
most `C² x^(β+2κ) ≤ C² x^(2-β)`. The pointwise step is the one in `topL1Small_hl_of_hlPairUniform`. -/
theorem topL2Small_hl_of_hlPairUniform {β κ : ℝ} (hβ : β < 1) (hκ0 : 0 ≤ κ) (hβκ : β + κ ≤ 1)
    (hHL : HLPairUniform κ) : TopL2Small hlErr β := by
  obtain ⟨C, hC, N₀, hN₀⟩ := hHL
  intro ε hε
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hr : 0 < 1 - β := by linarith
  have h1 : ∀ᶠ y : ℝ in atTop, (2 : ℝ) ≤ y ^ (1 - β) :=
    (tendsto_rpow_atTop hr).eventually_ge_atTop 2
  have h2 : ∀ᶠ y : ℝ in atTop, max 1 (C ^ 2 / ε ^ 2) ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ y : ℝ in atTop, 2 * ((N₀ : ℝ) + 1) ≤ y := eventually_ge_atTop _
  have hR : ∀ᶠ y : ℝ in atTop,
      (2 : ℝ) ≤ y ^ (1 - β) ∧ max 1 (C ^ 2 / ε ^ 2) ≤ Real.log y ∧ 2 * ((N₀ : ℝ) + 1) ≤ y :=
    h1.and (h2.and h3)
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hR
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hN
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hxa, hxb, hxc⟩ := hx₀ x hx
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpos : 0 ≤ (x : ℝ) ^ β := Real.rpow_nonneg hx0.le _
  have hxβ2 : 2 * (x : ℝ) ^ β ≤ x := by
    have hsplit : (x : ℝ) ^ β * (x : ℝ) ^ (1 - β) = x := by
      rw [← Real.rpow_add hx0, show β + (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hxa hpos
    linarith
  have hB : 0 ≤ C * (x : ℝ) ^ κ := mul_nonneg hC (Real.rpow_nonneg hx0.le _)
  have hterm : ∀ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), hlErr x h ^ 2 ≤ (C * (x : ℝ) ^ κ) ^ 2 := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hh' : h ≤ ⌊(x : ℝ) ^ β⌋₊ := by
      have := (Finset.mem_Ico.mp hh).2
      omega
    have hhr : (h : ℝ) ≤ (x : ℝ) ^ β :=
      le_trans (Nat.cast_le.mpr hh') (Nat.floor_le hpos)
    have hhx : h ≤ x := by exact_mod_cast (show (h : ℝ) ≤ x by linarith)
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hcast : ((x - h : ℕ) : ℝ) = (x : ℝ) - h := Nat.cast_sub hhx
    have hdN : h ≤ x - h := by
      have : (h : ℝ) ≤ ((x - h : ℕ) : ℝ) := by rw [hcast]; linarith
      exact_mod_cast this
    have hNN : N₀ ≤ x - h := by
      have : (N₀ : ℝ) ≤ ((x - h : ℕ) : ℝ) := by rw [hcast]; linarith
      exact_mod_cast this
    have hb := hN₀ (x - h) hNN h hh1 hdN
    have hpowle : ((x - h : ℕ) : ℝ) ^ κ ≤ (x : ℝ) ^ κ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hcast]; linarith) hκ0
    have habs : |hlErr x h| ≤ C * (x : ℝ) ^ κ := by
      unfold hlErr
      rw [← hcast]
      calc _ ≤ C * ((x - h : ℕ) : ℝ) ^ κ := hb
        _ ≤ C * (x : ℝ) ^ κ := mul_le_mul_of_nonneg_left hpowle hC
    calc hlErr x h ^ 2 = |hlErr x h| ^ 2 := (sq_abs _).symm
      _ ≤ (C * (x : ℝ) ^ κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), hlErr x h ^ 2
      ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) ^ 2 := by
    calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), hlErr x h ^ 2
        ≤ ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), (C * (x : ℝ) ^ κ) ^ 2 := Finset.sum_le_sum hterm
      _ = (⌊(x : ℝ) ^ β⌋₊ : ℝ) * (C * (x : ℝ) ^ κ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hpos) (sq_nonneg _)
  have hpow : (x : ℝ) ^ β * ((x : ℝ) ^ κ) ^ 2 ≤ (x : ℝ) ^ (2 - β) := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hxb
  have hLC : C ^ 2 / ε ^ 2 ≤ Real.log x := le_trans (le_max_right _ _) hxb
  have hLL : Real.log x ≤ Real.log x ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) hL1
  have hC' : C ^ 2 ≤ ε ^ 2 * Real.log x ^ 2 := by
    rw [div_le_iff₀ hε2] at hLC
    have h4 : Real.log x * ε ^ 2 ≤ Real.log x ^ 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hLL hε2.le
    linarith
  have hXb : 0 ≤ (x : ℝ) ^ (2 - β) := Real.rpow_nonneg hx0.le _
  calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), hlErr x h ^ 2 ≤ (x : ℝ) ^ β * (C * (x : ℝ) ^ κ) ^ 2 := hsum
    _ = C ^ 2 * ((x : ℝ) ^ β * ((x : ℝ) ^ κ) ^ 2) := by ring
    _ ≤ C ^ 2 * (x : ℝ) ^ (2 - β) := mul_le_mul_of_nonneg_left hpow (sq_nonneg C)
    _ ≤ (ε ^ 2 * Real.log x ^ 2) * (x : ℝ) ^ (2 - β) := mul_le_mul_of_nonneg_right hC' hXb
    _ = ε ^ 2 * (x : ℝ) ^ (2 - β) * Real.log x ^ 2 := by ring

/-- **Chan's TPC gives the `ℓ²` criterion**: for `β < 1/2`, `ChanTPCStatement` gives
`TopL2Small hlErr β` (with `κ = 1 - β > 1/2`). TPC is open. -/
theorem topL2Small_hl_of_chanTPC (hTPC : ChanTPCStatement) {β : ℝ} (hβ : β < 1 / 2) :
    TopL2Small hlErr β :=
  topL2Small_hl_of_hlPairUniform (by linarith) (by linarith) (by linarith)
    (hTPC (1 - β) (by linarith))

/-! ## Q5c: a mean square over all shifts `h ≤ x`, and its sharp threshold -/

/-- A power saving `x^(-γ)` below the level `x²` in the mean square over ALL shifts `1 ≤ h ≤ x`:
there are `C ≥ 0` and `x₀` with `∑_{1≤h≤x} E(x, h)² ≤ C x^(2-γ)` for `x ≥ x₀`. This is the form
Bessel's inequality gives for minor-arc contributions; `γ` may be negative, so a bound
`C x² log^k x` is `AllShiftL2 E (-ε)` for every `ε > 0` (with another constant). -/
def AllShiftL2 (E : ℕ → ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, ∑ h ∈ Ico 1 (x + 1), E x h ^ 2 ≤ C * (x : ℝ) ^ (2 - γ)

/-- **Q5c**, the positive side: for `β ≤ 1` and `β ≤ γ`, `AllShiftL2 E γ` gives `TopL2Small E β`,
since the top-range sum is part of the all-shift sum and `C x^(2-γ) ≤ C x^(2-β) ≤ ε² x^(2-β) log² x`
once `log² x ≥ C/ε²`. -/
theorem topL2Small_of_allShiftL2 {E : ℕ → ℕ → ℝ} {β γ : ℝ} (hβ1 : β ≤ 1) (hβγ : β ≤ γ)
    (hE : AllShiftL2 E γ) : TopL2Small E β := by
  obtain ⟨C, hC, x₀, hx₀⟩ := hE
  intro ε hε
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hev : ∀ᶠ x : ℕ in atTop, max 1 (C / ε ^ 2) ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max x₀ x₁) 1, fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog := hx₁ x hxx₁
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hlog
  have hLC : C / ε ^ 2 ≤ Real.log x := le_trans (le_max_right _ _) hlog
  have hLL : Real.log x ≤ Real.log x ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) hL1
  have hC' : C ≤ ε ^ 2 * Real.log x ^ 2 := by
    rw [div_le_iff₀ hε2] at hLC
    have h2 : Real.log x * ε ^ 2 ≤ Real.log x ^ 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hLL hε2.le
    linarith
  have hfl : ⌊(x : ℝ) ^ β⌋₊ ≤ x := by
    have h1 : (⌊(x : ℝ) ^ β⌋₊ : ℝ) ≤ (x : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have h2 : (x : ℝ) ^ β ≤ x := by
      calc (x : ℝ) ^ β ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hβ1
        _ = x := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  have hsub : Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1) ⊆ Ico 1 (x + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  have hmono : ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), E x h ^ 2 ≤ ∑ h ∈ Ico 1 (x + 1), E x h ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hpow : (x : ℝ) ^ (2 - γ) ≤ (x : ℝ) ^ (2 - β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hXb : 0 ≤ (x : ℝ) ^ (2 - β) := Real.rpow_nonneg hx0.le _
  calc ∑ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1), E x h ^ 2 ≤ ∑ h ∈ Ico 1 (x + 1), E x h ^ 2 := hmono
    _ ≤ C * (x : ℝ) ^ (2 - γ) := hx₀ x hxx₀
    _ ≤ C * (x : ℝ) ^ (2 - β) := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ (ε ^ 2 * Real.log x ^ 2) * (x : ℝ) ^ (2 - β) := mul_le_mul_of_nonneg_right hC' hXb
    _ = ε ^ 2 * (x : ℝ) ^ (2 - β) * Real.log x ^ 2 := by ring

/-- **Q5c**, the positive side through Q5a: for `η > 0` and `η/(1+η) ≤ γ`, `AllShiftL2 E γ` gives
`AvgPairBound E η`. -/
theorem avgPairBound_of_allShiftL2 {E : ℕ → ℕ → ℝ} {γ η : ℝ} (hη : 0 < η)
    (hγ : η / (1 + η) ≤ γ) (hE : AllShiftL2 E γ) : AvgPairBound E η :=
  avgPairBound_of_topL2Small le_rfl
    (topL2Small_of_allShiftL2 (div_le_one_of_le₀ (by linarith) (by linarith)) hγ hE)

/-- The `ℓ²` model: `x · x^(-δ)` on the shifts `h ≤ x^β` and `0` beyond. All its mean square sits in
the short shifts, where the weighted sum looks. -/
noncomputable def l2Model (β δ : ℝ) (x h : ℕ) : ℝ :=
  if h ≤ ⌊(x : ℝ) ^ β⌋₊ then (x : ℝ) * (x : ℝ) ^ (-δ) else 0

/-- The model's mean square over all shifts `1 ≤ h ≤ x`, when `⌊x^β⌋ ≤ x`: exactly
`⌊x^β⌋ (x · x^(-δ))²`. -/
theorem sum_sq_l2Model (β δ : ℝ) {x : ℕ} (hNx : ⌊(x : ℝ) ^ β⌋₊ ≤ x) :
    ∑ h ∈ Ico 1 (x + 1), l2Model β δ x h ^ 2
      = (⌊(x : ℝ) ^ β⌋₊ : ℝ) * ((x : ℝ) * (x : ℝ) ^ (-δ)) ^ 2 := by
  have hsub : Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1) ⊆ Ico 1 (x + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  have hz : ∀ h ∈ Ico 1 (x + 1), h ∉ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1) → l2Model β δ x h ^ 2 = 0 := by
    intro h hA hB
    have hn : ¬ h ≤ ⌊(x : ℝ) ^ β⌋₊ := by
      rw [Finset.mem_Ico] at hA hB
      omega
    have h0 : l2Model β δ x h = 0 := by simp [l2Model, hn]
    simp [h0]
  rw [← Finset.sum_subset hsub hz]
  have hc : ∀ h ∈ Ico 1 (⌊(x : ℝ) ^ β⌋₊ + 1),
      l2Model β δ x h ^ 2 = ((x : ℝ) * (x : ℝ) ^ (-δ)) ^ 2 := by
    intro h hh
    have hp : h ≤ ⌊(x : ℝ) ^ β⌋₊ := by
      rw [Finset.mem_Ico] at hh
      omega
    have h1 : l2Model β δ x h = (x : ℝ) * (x : ℝ) ^ (-δ) := by simp [l2Model, hp]
    rw [h1]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]

/-- For `β ≤ 1` and `γ + β ≤ 2δ`, the model satisfies `AllShiftL2 _ γ` with `C = 1`:
`⌊x^β⌋ (x · x^(-δ))² ≤ x^(2 + β - 2δ) ≤ x^(2-γ)`. -/
theorem allShiftL2_l2Model {β δ γ : ℝ} (hβ1 : β ≤ 1) (hδ : γ + β ≤ 2 * δ) :
    AllShiftL2 (l2Model β δ) γ := by
  refine ⟨1, zero_le_one, 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 : (⌊(x : ℝ) ^ β⌋₊ : ℝ) ≤ (x : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have h2 : (x : ℝ) ^ β ≤ x := by
    calc (x : ℝ) ^ β ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hβ1
      _ = x := Real.rpow_one _
  have hNx : ⌊(x : ℝ) ^ β⌋₊ ≤ x := by exact_mod_cast le_trans h1 h2
  rw [sum_sq_l2Model β δ hNx]
  have hxd : (x : ℝ) * (x : ℝ) ^ (-δ) = (x : ℝ) ^ (1 - δ) := by
    rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_neg hx0.le, div_eq_mul_inv]
  have hsq : ((x : ℝ) ^ (1 - δ)) ^ 2 = (x : ℝ) ^ (2 - 2 * δ) := by
    rw [sq, ← Real.rpow_add hx0]
    congr 1
    ring
  have hprod : (x : ℝ) ^ β * (x : ℝ) ^ (2 - 2 * δ) = (x : ℝ) ^ (β + (2 - 2 * δ)) :=
    (Real.rpow_add hx0 _ _).symm
  have hexp : (x : ℝ) ^ (β + (2 - 2 * δ)) ≤ (x : ℝ) ^ (2 - γ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hX : 0 ≤ (x : ℝ) ^ (2 - 2 * δ) := Real.rpow_nonneg hx0.le _
  rw [hxd, hsq, one_mul]
  calc (⌊(x : ℝ) ^ β⌋₊ : ℝ) * (x : ℝ) ^ (2 - 2 * δ) ≤ (x : ℝ) ^ β * (x : ℝ) ^ (2 - 2 * δ) :=
        mul_le_mul_of_nonneg_right h1 hX
    _ = (x : ℝ) ^ (β + (2 - 2 * δ)) := hprod
    _ ≤ (x : ℝ) ^ (2 - γ) := hexp

/-- The weighted sum `S(x, H)` sees only the shifts `h < H`. -/
theorem weightedSum_congr {E E' : ℕ → ℕ → ℝ} {x H : ℕ} (hEE : ∀ k, k < H → E x k = E' x k) :
    weightedSum E x H = weightedSum E' x H := by
  unfold weightedSum
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [hEE k (Finset.mem_Ico.mp hk).2]

/-- For `δ < η/(1+η)` the model with `β = η/(1+η)` fails the `AvgPairHyp`-type bound: on every
`H ≤ x^(η/(1+η))` its weighted sum is that of `powModel δ` (`not_avgPairBound_powModel`). -/
theorem not_avgPairBound_l2Model {η δ : ℝ} (hη : 0 < η) (hδ : δ < η / (1 + η)) :
    ¬ AvgPairBound (l2Model (η / (1 + η)) δ) η := by
  intro hP
  apply not_avgPairBound_powModel hη hδ
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hP ε hε
  refine ⟨x₀, fun x hx H hH1 hHx => ?_⟩
  have hHN : H ≤ ⌊(x : ℝ) ^ (η / (1 + η))⌋₊ := Nat.le_floor hHx
  have hagree : ∀ k, k < H → l2Model (η / (1 + η)) δ x k = powModel δ x k := by
    intro k hk
    have hkN : k ≤ ⌊(x : ℝ) ^ (η / (1 + η))⌋₊ := by omega
    simp [l2Model, powModel, hkN]
  rw [← weightedSum_congr hagree]
  exact hx₀ x hx H hH1 hHx

/-- **Q5c**, the negative side: for `η > 0` and every `γ < η/(1+η)` (negative `γ` included), it is
false that every `E` with `AllShiftL2 E γ` satisfies `AvgPairBound E η`. The witness is
`l2Model (η/(1+η)) δ` with `δ = (γ + η/(1+η))/2`. With `avgPairBound_of_allShiftL2`, the threshold
for all-shift mean squares is exactly `γ = η/(1+η)` on the power scale. -/
theorem not_forall_allShiftL2_imp_avgPairBound {γ η : ℝ} (hη : 0 < η) (hγ : γ < η / (1 + η)) :
    ¬ ∀ E : ℕ → ℕ → ℝ, AllShiftL2 E γ → AvgPairBound E η := by
  intro h
  have hβ1 : η / (1 + η) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hδ : (γ + η / (1 + η)) / 2 < η / (1 + η) := by linarith
  exact not_avgPairBound_l2Model hη hδ
    (h _ (allShiftL2_l2Model hβ1 (le_of_eq (by ring))))

end MPCClean

#print axioms MPCClean.topL1Small_of_topL2Small
#print axioms MPCClean.avgPairBound_of_topL2Small
#print axioms MPCClean.avgPairHyp_of_topL2Small
#print axioms MPCClean.fNearOne_of_topL2Small
#print axioms MPCClean.avgPairHyp_of_topL2Small_hl
#print axioms MPCClean.fNearOne_of_topL2Small_hl
#print axioms MPCClean.topL2Small_hl_of_hlPairUniform
#print axioms MPCClean.topL2Small_hl_of_chanTPC
#print axioms MPCClean.topL2Small_of_allShiftL2
#print axioms MPCClean.avgPairBound_of_allShiftL2
#print axioms MPCClean.sum_sq_l2Model
#print axioms MPCClean.allShiftL2_l2Model
#print axioms MPCClean.weightedSum_congr
#print axioms MPCClean.not_avgPairBound_l2Model
#print axioms MPCClean.not_forall_allShiftL2_imp_avgPairBound
