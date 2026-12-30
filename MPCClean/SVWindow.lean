import Mathlib
import MPCClean.SVFixedBound

/-!
# Angle 16 (run 69): R2 and R5, so `SVWindowStatement` is a theorem under RH

`SVWindowStatement` (`SVRelFixed.lean`) says: under RH, for `0 < B₁ < 1`, Goldston's (9.1)
uniformly for `X^(-1) ≤ δ ≤ X^(-B₁)` (`RelVarAsympOn B₁ 1`) gives the window asymptotic
`WindowAsymp θ` for every `0 < θ < 1 - B₁`. Run 66 gave a paper route R1, R2, R4, R5; R1 is
`sector_eq`, `sector_lower`, `sector_upper` (`SVSector.lean`) and R4 is `svFixedBound_holds`
(`SVFixedBound.lean`). This file proves R2 and R5 and assembles the statement
(`svWindow_holds`).

Notation: `J(Y, u) = contVar Y u`, `I(Y, δ) = relVar Y δ`, `M(Y, u) = uY log(Y/u)`,
`winJ Y p q = ∫_p^q J(Y, u) du` and `mainW Y p q = ∫_p^q M(Y, u) du`.

* R2, one block (`sw_block_upper`, `sw_block_lower`). Let `Y = (1 + μ)Y'` with `Y' ≥ 1`, a window
  `[p, q]` with `q = (1 + r)p`, `p ≥ 2` (the lemmas need only `p > 0`; the caller needs
  `p ≥ 1 + μ` for the range of `δ` at `Y'`), `q ≤ Y'`, and a small parameter `s ≤ 1/40` with
  `μ ≤ s r` and `ε' ≤ s μ`. If (9.1) holds with error `ε'` at `Y` and at `Y'` for
  `δ ∈ [p/Y, q/Y']`, then
  `winJ Y p q - winJ Y' p q ≤ (1 + 20 s)(mainW Y p q - mainW Y' p q)`, and, if also
  `s log(Y/q) ≥ 1`, `(1 - 20 s)(mainW Y p q - mainW Y' p q) ≤ winJ Y p q - winJ Y' p q`.
  The outer sector `δ ∈ [p/Y, q/Y']` (`sector_lower`) gives the upper bound and the inner sector
  `δ ∈ [p/Y', q/Y]` (`sector_upper`) the lower one. The substitution `u = δY`
  (`sw_subst`) turns `∫ δ log(1/δ) dδ` over a sector into `Y⁻³ ∫ M(Y, u) du` over
  `[p, (1 + μ)q]` or `[(1 + μ)p, q]`; the extra or missing piece of length `μq` or `μp` costs
  `O(μ/r)` (`mainInt_le`, `mainInt_ge`), the `ε'` part costs `O(ε'/μ)`, and the block difference
  of the main term `mainW Y - mainW Y'` is `(1 - Y'/Y) mainW Y` up to a relative
  `O(1/log(Y/q))`. The main terms are compared without computing any of them in closed form.
* R5, the sum over blocks (`sw_tele_upper`, `sw_tele_lower`): the block bounds are stated as
  differences of `mainW`, so the sum over `Y_k = Z(1 + μ)^k`, `k < N`, telescopes exactly and no
  Riemann sum is needed.
* The bottom block (`sw_bottom`): `winJ Z p q ≤ (q - p) C q Z log⁴(2Z)` from R4.
* The assembly (`svWindow_holds`): `s = min(ε/80, 1/40)`, `μ = s r`, `ε' = s μ`, the bottom
  `Z ∈ [X^β, (1 + μ)X^β)` with the fixed exponent `β = (θ/(1 - B₁) + 1)/2 < 1`, chosen by
  `exists_nat_pow_near`, so that every block has `(1 + μ)q ≤ Y^(1-B₁)` once
  `X^(β(1-B₁)) ≥ 4X^θ`. Run 66's paper route used `Y₀ = max(c h^(1/(1-B₁)), X^(1/2))`; the fixed
  `X^β` is simpler and gives the same range of `θ`.

With `svRelToFixed_of_window` (`SVNearOne.lean`) and `gmDirect_of_split` (`GMDirect.lean`), the
converse of the backbone rests only on `GMThm7DirectStatement` and
`MontgomerySmallAlphaStatement`, both stated classical inputs (`gmDirect_of_known`,
`avgPairHyp_of_fNearOne_known`). Those two results are only as good as those two statements:
`GMThm7DirectStatement` was checked against Goldston's notes, not against the 1987 paper, and
`MontgomerySmallAlphaStatement` asks for Montgomery's theorem uniformly up to `α = 1`.

The technique is classical (Saffari–Vaughan 1977, Part II, §6; Goldston–Montgomery 1987; Chan,
arXiv math/0409530, Theorem 4.1). The restricted-range form proved here (`δ ≤ X^(-B₁)` gives
`h ≤ X^θ` for `θ < 1 - B₁`) is not stated in the sources checked: Goldston's notes (arXiv
math/0412313, §9) cite Saffari–Vaughan for (9.1) ⇒ (9.3) only on `1 ≤ h ≤ X^(1-ε)`, and Chan's
Theorem 4.1 and Languasco–Perelli–Zaccagnini (arXiv 1311.0597, Remark 5) treat essentially the full
range. So it is a routine extension of a classical argument, and the block sandwich with an exact
telescope is a variant of Saffari–Vaughan's argument, not a copy of it. RH enters only through R4
(`svFixedBound_holds`). Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Filter Set
open scoped Topology Interval

namespace MPCClean

/-- The window main term `mainW Y p q = ∫_p^q uY log(Y/u) du`. -/
noncomputable def mainW (Y p q : ℝ) : ℝ := ∫ u in p..q, u * Y * Real.log (Y / u)

/-- The window integral `winJ Y p q = ∫_p^q J(Y, u) du`. -/
noncomputable def winJ (Y p q : ℝ) : ℝ := ∫ u in p..q, contVar Y u

/-! ## `δ ↦ I(X, δ)` is measurable and locally bounded -/

/-- `δ ↦ I(X, δ)` is measurable for `X ≥ 1`. -/
theorem sw_measurable_relVar {X : ℝ} (hX : 1 ≤ X) : Measurable fun δ => relVar X δ := by
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict (Set.Ioc 1 X)) measurable_uncurry_relSq.stronglyMeasurable
  have e : (fun δ => relVar X δ) = fun δ =>
      ∫ y, relSq δ y ∂(MeasureTheory.volume.restrict (Set.Ioc 1 X)) := by
    funext δ
    rw [relVar_eq_relSq, intervalIntegral.integral_of_le hX]
  rw [e]
  exact h.measurable

/-- `I(X, δ) ≥ 0` for `X ≥ 1`. -/
theorem sw_relVar_nonneg {X : ℝ} (hX : 1 ≤ X) (δ : ℝ) : 0 ≤ relVar X δ := by
  rw [relVar_eq_relSq]
  exact intervalIntegral.integral_nonneg hX (fun y _ => relSq_nonneg δ y)

/-- `δ ↦ I(X, δ)` is interval integrable on `[a, b]` for `X ≥ 1` and `0 ≤ a ≤ b`. -/
theorem sw_relVar_intervalIntegrable {X a b : ℝ} (hX : 1 ≤ X) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun δ => relVar X δ) MeasureTheory.volume a b :=
  svIntervalIntegrable_of_bound (M := (X - 1) * (Chebyshev.psi (X + b * X) + b * X) ^ 2) hab
    (sw_measurable_relVar hX)
    (fun δ hδ => by
      show |relVar X δ| ≤ (X - 1) * (Chebyshev.psi (X + b * X) + b * X) ^ 2
      have hδ0 : 0 ≤ δ := le_trans ha hδ.1
      rw [abs_of_nonneg (sw_relVar_nonneg hX δ), relVar_eq_relSq]
      have h1 : ∫ y in (1 : ℝ)..X, relSq δ y
          ≤ ∫ _ in (1 : ℝ)..X, (Chebyshev.psi (X + b * X) + b * X) ^ 2 :=
        intervalIntegral.integral_mono_on hX
          (relSq_intervalIntegrable hδ0 zero_le_one (by linarith)) intervalIntegrable_const
          (fun y hy => relSq_le_of_le hδ0 hδ.2 (by linarith [hy.1]) hy.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1)

/-- `δ ↦ δ log(1/δ)` is interval integrable on `[a, b]` for `0 < a ≤ b`. -/
theorem sw_H_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun δ : ℝ => δ * Real.log (1 / δ)) MeasureTheory.volume a b := by
  have hpos : ∀ δ ∈ Set.Icc a b, 0 < δ := fun δ hδ => lt_of_lt_of_le ha hδ.1
  have h1 : ContinuousOn (fun δ : ℝ => 1 / δ) (Set.Icc a b) :=
    continuousOn_const.div₀ continuousOn_id (fun δ hδ => (hpos δ hδ).ne')
  have h2 : ContinuousOn (fun δ : ℝ => Real.log (1 / δ)) (Set.Icc a b) :=
    h1.log (fun δ hδ => (one_div_pos.mpr (hpos δ hδ)).ne')
  exact (continuousOn_id.mul h2).intervalIntegrable_of_Icc hab

/-! ## The substitution `u = δY` -/

/-- **The substitution `u = δY`**: `Y³ ∫_a^b δ log(1/δ) dδ = ∫_{aY}^{bY} uY log(Y/u) du`
for `Y > 0`. -/
theorem sw_subst {Y : ℝ} (hY : 0 < Y) (a b : ℝ) :
    Y ^ 3 * ∫ δ in a..b, δ * Real.log (1 / δ)
      = ∫ u in (a * Y)..(b * Y), u * Y * Real.log (Y / u) := by
  have h1 : (∫ δ in a..b, (δ * Y) * Y * Real.log (Y / (δ * Y)))
      = Y⁻¹ • ∫ u in (a * Y)..(b * Y), u * Y * Real.log (Y / u) :=
    intervalIntegral.integral_comp_mul_right (fun u => u * Y * Real.log (Y / u)) hY.ne'
  rw [smul_eq_mul] at h1
  have hpt : ∀ δ : ℝ, (δ * Y) * Y * Real.log (Y / (δ * Y)) = Y ^ 2 * (δ * Real.log (1 / δ)) := by
    intro δ
    rcases eq_or_ne δ 0 with h0 | h0
    · simp [h0]
    · have e : Y / (δ * Y) = 1 / δ := by
        rw [mul_comm δ Y, div_mul_cancel_left₀ hY.ne', one_div]
      rw [e]
      ring
  have h2 : (∫ δ in a..b, (δ * Y) * Y * Real.log (Y / (δ * Y)))
      = Y ^ 2 * ∫ δ in a..b, δ * Real.log (1 / δ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro δ _
    exact hpt δ
  rw [h2] at h1
  calc Y ^ 3 * ∫ δ in a..b, δ * Real.log (1 / δ)
      = Y * (Y ^ 2 * ∫ δ in a..b, δ * Real.log (1 / δ)) := by ring
    _ = Y * (Y⁻¹ * ∫ u in (a * Y)..(b * Y), u * Y * Real.log (Y / u)) := by rw [h1]
    _ = ∫ u in (a * Y)..(b * Y), u * Y * Real.log (Y / u) := mul_inv_cancel_left₀ hY.ne' _

/-! ## R2: one block -/

set_option maxHeartbeats 1000000 in
/-- **R2, upper bound on one block**: for `Y = (1 + μ)Y'`, `Y' ≥ 1`, a window `[p, q]` with
`q = (1 + r)p`, `p ≥ 2`, `q ≤ Y'`, `0 < r ≤ 1`, `0 < s ≤ 1/40`, `0 < μ ≤ s r` and
`0 ≤ ε' ≤ s μ`: if (9.1) holds with error `ε'` at `Y` and at `Y'` for every
`δ ∈ [p/Y, q/Y']`, then `winJ Y p q - winJ Y' p q ≤ (1 + 20 s)(mainW Y p q - mainW Y' p q)`. -/
theorem sw_block_upper {Y Y' μ r s ε' p q : ℝ}
    (hY'1 : 1 ≤ Y') (hμ0 : 0 < μ) (hY : Y = Y' * (1 + μ))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1 / 40)
    (hμr : μ ≤ s * r) (hε0 : 0 ≤ ε') (hεμ : ε' ≤ s * μ)
    (hp : 2 ≤ p) (hq : q = (1 + r) * p) (hqY : q ≤ Y')
    (hIY : ∀ δ ∈ Set.Icc (p / Y) (q / Y'),
      |relVar Y δ - 1 / 2 * δ * Y ^ 2 * Real.log (1 / δ)| ≤ ε' * δ * Y ^ 2 * Real.log (1 / δ))
    (hIY' : ∀ δ ∈ Set.Icc (p / Y) (q / Y'),
      |relVar Y' δ - 1 / 2 * δ * Y' ^ 2 * Real.log (1 / δ)|
        ≤ ε' * δ * Y' ^ 2 * Real.log (1 / δ)) :
    winJ Y p q - winJ Y' p q ≤ (1 + 20 * s) * (mainW Y p q - mainW Y' p q) := by
  have hY'0 : 0 < Y' := by linarith only [hY'1]
  have hc1 : (1 : ℝ) ≤ 1 + μ := by linarith only [hμ0]
  have hY'Y : Y' ≤ Y := by rw [hY]; exact le_mul_of_one_le_right hY'0.le hc1
  have hY0 : 0 < Y := by linarith only [hY'0, hY'Y]
  have hY1 : 1 ≤ Y := by linarith only [hY'1, hY'Y]
  have hp0 : 0 < p := by linarith only [hp]
  have hpq : p ≤ q := by rw [hq]; exact le_mul_of_one_le_left hp0.le (by linarith only [hr0])
  have hq0 : 0 < q := by linarith only [hp0, hpq]
  have hqY0 : q ≤ Y := le_trans hqY hY'Y
  have hsr : s * r ≤ 1 / 40 := by
    have := mul_le_mul hs1 hr1 hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 40)
    linarith only [this]
  have hμ1 : μ ≤ 1 := by linarith only [hμr, hsr]
  -- the window difference as one integral
  have hW : winJ Y p q - winJ Y' p q = ∫ u in p..q, (contVar Y u - contVar Y' u) := by
    unfold winJ
    rw [intervalIntegral.integral_sub (contVar_intervalIntegrable_h hY0.le hp0.le hpq)
      (contVar_intervalIntegrable_h hY'0.le hp0.le hpq)]
  obtain ⟨WD, hWD⟩ : ∃ WD : ℝ, WD = ∫ u in p..q, (contVar Y u - contVar Y' u) := ⟨_, rfl⟩
  -- the outer sector
  have ha0 : 0 ≤ p / Y := div_nonneg hp0.le hY0.le
  have hab : p / Y ≤ q / Y' := div_le_div₀ hq0.le hpq hY'0 hY'Y
  have haY : p / Y * Y = p := div_mul_cancel₀ p hY0.ne'
  have hbY' : q / Y' * Y' = q := div_mul_cancel₀ q hY'0.ne'
  have hbY : q / Y' * Y = q * (1 + μ) := by
    rw [hY, ← mul_assoc, div_mul_cancel₀ q hY'0.ne']
  have h1 : Y⁻¹ * WD ≤ ∫ δ in (p / Y)..(q / Y'), (relVar Y δ - relVar Y' δ) := by
    rw [hWD]
    exact sector_lower ha0 hab hY'1 hY'Y hp0.le hpq haY.le hbY'.ge
  obtain ⟨SI, hSI⟩ : ∃ SI : ℝ, SI = ∫ δ in (p / Y)..(q / Y'), (relVar Y δ - relVar Y' δ) :=
    ⟨_, rfl⟩
  rw [← hSI] at h1
  -- the pointwise bound on the sector
  obtain ⟨KU, hKU⟩ : ∃ KU : ℝ, KU = 1 / 2 * (Y ^ 2 - Y' ^ 2) + ε' * (Y ^ 2 + Y' ^ 2) :=
    ⟨_, rfl⟩
  have hpt : ∀ δ ∈ Set.Icc (p / Y) (q / Y'),
      relVar Y δ - relVar Y' δ ≤ KU * (δ * Real.log (1 / δ)) := by
    intro δ hδ
    have e1 := abs_le.mp (hIY δ hδ)
    have e2 := abs_le.mp (hIY' δ hδ)
    rw [hKU]
    linarith only [e1.2, e2.1]
  have hint1 : IntervalIntegrable (fun δ => relVar Y δ - relVar Y' δ) MeasureTheory.volume
      (p / Y) (q / Y') :=
    (sw_relVar_intervalIntegrable hY1 ha0 hab).sub (sw_relVar_intervalIntegrable hY'1 ha0 hab)
  have hint2 : IntervalIntegrable (fun δ : ℝ => KU * (δ * Real.log (1 / δ)))
      MeasureTheory.volume (p / Y) (q / Y') :=
    (sw_H_intervalIntegrable (div_pos hp0 hY0) hab).const_mul KU
  have h2 : SI ≤ KU * ∫ δ in (p / Y)..(q / Y'), δ * Real.log (1 / δ) := by
    rw [hSI, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hint1 hint2 hpt
  obtain ⟨IH, hIH⟩ : ∃ IH : ℝ, IH = ∫ δ in (p / Y)..(q / Y'), δ * Real.log (1 / δ) := ⟨_, rfl⟩
  rw [← hIH] at h2
  -- the substitution
  have h3 : Y ^ 3 * IH = ∫ u in p..(q * (1 + μ)), u * Y * Real.log (Y / u) := by
    rw [hIH, sw_subst hY0 (p / Y) (q / Y'), haY, hbY]
  -- the main-term integral over `[p, (1 + μ)q]`
  have iA : IntervalIntegrable (fun u : ℝ => u * Y * Real.log (Y / u)) MeasureTheory.volume p q :=
    mainTerm_intervalIntegrable hY0 hp0 hpq
  have hqq : q ≤ q * (1 + μ) := le_mul_of_one_le_right hq0.le hc1
  have iE : IntervalIntegrable (fun u : ℝ => u * Y * Real.log (Y / u)) MeasureTheory.volume
      q (q * (1 + μ)) :=
    mainTerm_intervalIntegrable hY0 hq0 hqq
  have hsplit : (∫ u in p..(q * (1 + μ)), u * Y * Real.log (Y / u))
      = mainW Y p q + ∫ u in q..(q * (1 + μ)), u * Y * Real.log (Y / u) := by
    unfold mainW
    rw [intervalIntegral.integral_add_adjacent_intervals iA iE]
  have hE := mainInt_le hY0 hq0 hqq hqY0
  have hA : (q - p) * (p * Y * Real.log (Y / q)) ≤ mainW Y p q := mainInt_ge hY0 hp0 hpq hqY0
  have hlq : 0 ≤ Real.log (Y / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith only [hqY0])
  have hPn : 0 ≤ p ^ 2 * Y * Real.log (Y / q) :=
    mul_nonneg (mul_nonneg (sq_nonneg p) hY0.le) hlq
  have hA' : r * (p ^ 2 * Y * Real.log (Y / q)) ≤ mainW Y p q := by
    have e : (q - p) * (p * Y * Real.log (Y / q)) = r * (p ^ 2 * Y * Real.log (Y / q)) := by
      rw [hq]; ring
    linarith only [hA, e]
  have hA0 : 0 ≤ mainW Y p q := le_trans (mul_nonneg hr0.le hPn) hA'
  have hE' : (∫ u in q..(q * (1 + μ)), u * Y * Real.log (Y / u))
      ≤ μ * (1 + r) ^ 2 * (1 + μ) * (p ^ 2 * Y * Real.log (Y / q)) := by
    have e : (q * (1 + μ) - q) * (q * (1 + μ) * Y * Real.log (Y / q))
        = μ * (1 + r) ^ 2 * (1 + μ) * (p ^ 2 * Y * Real.log (Y / q)) := by
      rw [hq]; ring
    linarith only [hE, e]
  have hcoef : μ * (1 + r) ^ 2 * (1 + μ) ≤ 8 * s * r := by
    have h4 : (1 + r) ^ 2 ≤ 4 := by nlinarith only [hr0, hr1]
    have h5 : (1 + r) ^ 2 * (1 + μ) ≤ 8 := by
      have := mul_le_mul h4 (show 1 + μ ≤ 2 by linarith only [hμ1]) (by linarith only [hμ0])
        (by norm_num)
      linarith only [this]
    calc μ * (1 + r) ^ 2 * (1 + μ) = μ * ((1 + r) ^ 2 * (1 + μ)) := by ring
      _ ≤ μ * 8 := mul_le_mul_of_nonneg_left h5 hμ0.le
      _ ≤ (s * r) * 8 := mul_le_mul_of_nonneg_right hμr (by norm_num)
      _ = 8 * s * r := by ring
  have hEb : (∫ u in q..(q * (1 + μ)), u * Y * Real.log (Y / u)) ≤ 8 * s * mainW Y p q := by
    have k1 : μ * (1 + r) ^ 2 * (1 + μ) * (p ^ 2 * Y * Real.log (Y / q))
        ≤ 8 * s * r * (p ^ 2 * Y * Real.log (Y / q)) := mul_le_mul_of_nonneg_right hcoef hPn
    have k2 : 8 * s * (r * (p ^ 2 * Y * Real.log (Y / q))) ≤ 8 * s * mainW Y p q :=
      mul_le_mul_of_nonneg_left hA' (by linarith only [hs0])
    linarith only [hE', k1, k2]
  have hBig : (∫ u in p..(q * (1 + μ)), u * Y * Real.log (Y / u)) ≤ (1 + 8 * s) * mainW Y p q := by
    rw [hsplit]; linarith only [hEb]
  -- the block difference of the main term
  have hT : (Y - Y') * mainW Y p q ≤ Y * (mainW Y p q - mainW Y' p q) := by
    have iA' : IntervalIntegrable (fun u : ℝ => u * Y' * Real.log (Y' / u))
        MeasureTheory.volume p q := mainTerm_intervalIntegrable hY'0 hp0 hpq
    have hpt2 : ∀ u ∈ Set.Icc p q, (Y - Y') * (u * Y * Real.log (Y / u))
        ≤ Y * (u * Y * Real.log (Y / u) - u * Y' * Real.log (Y' / u)) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hp0 hu.1
      have hlog : Real.log (Y' / u) ≤ Real.log (Y / u) :=
        Real.log_le_log (div_pos hY'0 hu0) (div_le_div₀ hY0.le hY'Y hu0 le_rfl)
      have k : 0 ≤ Y * u * Y' * (Real.log (Y / u) - Real.log (Y' / u)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hY0.le hu0.le) hY'0.le) (by linarith only [hlog])
      linarith only [k]
    have hmono : (∫ u in p..q, (Y - Y') * (u * Y * Real.log (Y / u)))
        ≤ ∫ u in p..q, Y * (u * Y * Real.log (Y / u) - u * Y' * Real.log (Y' / u)) :=
      intervalIntegral.integral_mono_on hpq (iA.const_mul _) ((iA.sub iA').const_mul _) hpt2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub iA iA'] at hmono
    exact hmono
  -- the constant
  have hKU0 : 0 ≤ KU := by
    rw [hKU]
    have hsq : Y' ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY'0.le hY'Y 2
    have := mul_nonneg hε0 (add_nonneg (sq_nonneg Y) (sq_nonneg Y'))
    linarith only [hsq, this]
  have hKUb : KU ≤ (1 + 4 * s) * ((Y - Y') * Y) := by
    have k3 : (1 + μ) ^ 2 + 1 ≤ 4 * (1 + μ) := by nlinarith only [hμ0, hμ1]
    have k4 : ε' * ((1 + μ) ^ 2 + 1) ≤ s * μ * (4 * (1 + μ)) :=
      mul_le_mul hεμ k3 (by positivity) (mul_nonneg hs0.le hμ0.le)
    have hb : 1 / 2 * ((1 + μ) ^ 2 - 1) + ε' * ((1 + μ) ^ 2 + 1)
        ≤ (1 + 4 * s) * (μ * (1 + μ)) := by
      linarith only [k4, sq_nonneg μ]
    have e1 : KU = Y' ^ 2 * (1 / 2 * ((1 + μ) ^ 2 - 1) + ε' * ((1 + μ) ^ 2 + 1)) := by
      rw [hKU, hY]; ring
    have e2 : (1 + 4 * s) * ((Y - Y') * Y) = Y' ^ 2 * ((1 + 4 * s) * (μ * (1 + μ))) := by
      rw [hY]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg Y')
  -- the chain
  have hstep1 : WD ≤ Y * SI := by
    have := mul_le_mul_of_nonneg_left h1 hY0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hY0.ne', one_mul] at this
  have hstep2 : Y * SI ≤ Y * (KU * IH) := mul_le_mul_of_nonneg_left h2 hY0.le
  have hstep3 : Y ^ 2 * (Y * (KU * IH))
      = KU * ∫ u in p..(q * (1 + μ)), u * Y * Real.log (Y / u) := by
    rw [← h3]; ring
  have hstep4 : KU * (∫ u in p..(q * (1 + μ)), u * Y * Real.log (Y / u))
      ≤ KU * ((1 + 8 * s) * mainW Y p q) := mul_le_mul_of_nonneg_left hBig hKU0
  have hstep6 : KU * ((1 + 8 * s) * mainW Y p q)
      ≤ (1 + 4 * s) * ((Y - Y') * Y) * ((1 + 8 * s) * mainW Y p q) :=
    mul_le_mul_of_nonneg_right hKUb (mul_nonneg (by linarith only [hs0]) hA0)
  have hTD0 : 0 ≤ mainW Y p q - mainW Y' p q := by
    have h0 : 0 ≤ (Y - Y') * mainW Y p q := mul_nonneg (by linarith only [hY'Y]) hA0
    exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith only [h0, hT]) hY0
  have hstep7 : (1 + 4 * s) * ((Y - Y') * Y) * ((1 + 8 * s) * mainW Y p q)
      ≤ (1 + 4 * s) * (1 + 8 * s) * Y * (Y * (mainW Y p q - mainW Y' p q)) := by
    have hc0 : 0 ≤ (1 + 4 * s) * (1 + 8 * s) * Y :=
      mul_nonneg (mul_nonneg (by linarith only [hs0]) (by linarith only [hs0])) hY0.le
    calc (1 + 4 * s) * ((Y - Y') * Y) * ((1 + 8 * s) * mainW Y p q)
        = (1 + 4 * s) * (1 + 8 * s) * Y * ((Y - Y') * mainW Y p q) := by ring
      _ ≤ (1 + 4 * s) * (1 + 8 * s) * Y * (Y * (mainW Y p q - mainW Y' p q)) :=
        mul_le_mul_of_nonneg_left hT hc0
  have hstep8 : (1 + 4 * s) * (1 + 8 * s) * Y * (Y * (mainW Y p q - mainW Y' p q))
      ≤ (1 + 20 * s) * (Y ^ 2 * (mainW Y p q - mainW Y' p q)) := by
    have hc : (1 + 4 * s) * (1 + 8 * s) ≤ 1 + 20 * s := by nlinarith only [hs0, hs1]
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg Y) hTD0)
    linarith only [this]
  have hW2 : Y ^ 2 * WD ≤ Y ^ 2 * (Y * (KU * IH)) :=
    mul_le_mul_of_nonneg_left (le_trans hstep1 hstep2) (sq_nonneg Y)
  rw [hstep3] at hW2
  have hfin : Y ^ 2 * WD ≤ Y ^ 2 * ((1 + 20 * s) * (mainW Y p q - mainW Y' p q)) := by
    linarith only [hW2, hstep4, hstep6, hstep7, hstep8]
  rw [hW, ← hWD]
  exact le_of_mul_le_mul_left hfin (pow_pos hY0 2)

set_option maxHeartbeats 1000000 in
/-- **R2, lower bound on one block**: under the hypotheses of `sw_block_upper` and
`s log(Y/q) ≥ 1`, `(1 - 20 s)(mainW Y p q - mainW Y' p q) ≤ winJ Y p q - winJ Y' p q`. -/
theorem sw_block_lower {Y Y' μ r s ε' p q : ℝ}
    (hY'1 : 1 ≤ Y') (hμ0 : 0 < μ) (hY : Y = Y' * (1 + μ))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1 / 40)
    (hμr : μ ≤ s * r) (hε0 : 0 ≤ ε') (hεμ : ε' ≤ s * μ)
    (hp : 2 ≤ p) (hq : q = (1 + r) * p) (hqY : q ≤ Y')
    (hL : 1 ≤ s * Real.log (Y / q))
    (hIY : ∀ δ ∈ Set.Icc (p / Y) (q / Y'),
      |relVar Y δ - 1 / 2 * δ * Y ^ 2 * Real.log (1 / δ)| ≤ ε' * δ * Y ^ 2 * Real.log (1 / δ))
    (hIY' : ∀ δ ∈ Set.Icc (p / Y) (q / Y'),
      |relVar Y' δ - 1 / 2 * δ * Y' ^ 2 * Real.log (1 / δ)|
        ≤ ε' * δ * Y' ^ 2 * Real.log (1 / δ)) :
    (1 - 20 * s) * (mainW Y p q - mainW Y' p q) ≤ winJ Y p q - winJ Y' p q := by
  have hY'0 : 0 < Y' := by linarith only [hY'1]
  have hc1 : (1 : ℝ) ≤ 1 + μ := by linarith only [hμ0]
  have hY'Y : Y' ≤ Y := by rw [hY]; exact le_mul_of_one_le_right hY'0.le hc1
  have hY0 : 0 < Y := by linarith only [hY'0, hY'Y]
  have hY1 : 1 ≤ Y := by linarith only [hY'1, hY'Y]
  have hp0 : 0 < p := by linarith only [hp]
  have hpq : p ≤ q := by rw [hq]; exact le_mul_of_one_le_left hp0.le (by linarith only [hr0])
  have hq0 : 0 < q := by linarith only [hp0, hpq]
  have hqY0 : q ≤ Y := le_trans hqY hY'Y
  have hsr : s * r ≤ 1 / 40 := by
    have := mul_le_mul hs1 hr1 hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 40)
    linarith only [this]
  have hμ1 : μ ≤ 1 := by linarith only [hμr, hsr]
  have hμs : μ ≤ s := by nlinarith only [hμr, hr1, hs0]
  have hW : winJ Y p q - winJ Y' p q = ∫ u in p..q, (contVar Y u - contVar Y' u) := by
    unfold winJ
    rw [intervalIntegral.integral_sub (contVar_intervalIntegrable_h hY0.le hp0.le hpq)
      (contVar_intervalIntegrable_h hY'0.le hp0.le hpq)]
  obtain ⟨WD, hWD⟩ : ∃ WD : ℝ, WD = ∫ u in p..q, (contVar Y u - contVar Y' u) := ⟨_, rfl⟩
  -- the inner sector `[p/Y', q/Y]`
  have ha0 : 0 ≤ p / Y' := div_nonneg hp0.le hY'0.le
  have hμr' : μ ≤ r := by nlinarith only [hμr, hs1, hr0]
  have hpμq : p * (1 + μ) ≤ q := by
    rw [hq]; linarith only [mul_le_mul_of_nonneg_right hμr' hp0.le]
  have hab : p / Y' ≤ q / Y := by
    rw [div_le_div_iff₀ hY'0 hY0, hY]
    linarith only [mul_le_mul_of_nonneg_right hpμq hY'0.le]
  have haY' : p / Y' * Y' = p := div_mul_cancel₀ p hY'0.ne'
  have hbY : q / Y * Y = q := div_mul_cancel₀ q hY0.ne'
  have haY : p / Y' * Y = p * (1 + μ) := by
    rw [hY, ← mul_assoc, div_mul_cancel₀ p hY'0.ne']
  have h1 : (∫ δ in (p / Y')..(q / Y), (relVar Y δ - relVar Y' δ)) ≤ Y'⁻¹ * WD := by
    rw [hWD]
    exact sector_upper ha0 hab hY'1 hY'Y hp0.le haY'.ge hbY.le
  obtain ⟨SI, hSI⟩ : ∃ SI : ℝ, SI = ∫ δ in (p / Y')..(q / Y), (relVar Y δ - relVar Y' δ) :=
    ⟨_, rfl⟩
  rw [← hSI] at h1
  -- the inner sector lies in the outer one
  have hsub1 : p / Y ≤ p / Y' := div_le_div₀ hp0.le le_rfl hY'0 hY'Y
  have hsub2 : q / Y ≤ q / Y' := div_le_div₀ hq0.le le_rfl hY'0 hY'Y
  obtain ⟨KL, hKL⟩ : ∃ KL : ℝ, KL = 1 / 2 * (Y ^ 2 - Y' ^ 2) - ε' * (Y ^ 2 + Y' ^ 2) :=
    ⟨_, rfl⟩
  have hpt : ∀ δ ∈ Set.Icc (p / Y') (q / Y),
      KL * (δ * Real.log (1 / δ)) ≤ relVar Y δ - relVar Y' δ := by
    intro δ hδ
    have hδ' : δ ∈ Set.Icc (p / Y) (q / Y') :=
      ⟨le_trans hsub1 hδ.1, le_trans hδ.2 hsub2⟩
    have e1 := abs_le.mp (hIY δ hδ')
    have e2 := abs_le.mp (hIY' δ hδ')
    rw [hKL]
    linarith only [e1.1, e2.2]
  have hint1 : IntervalIntegrable (fun δ => relVar Y δ - relVar Y' δ) MeasureTheory.volume
      (p / Y') (q / Y) :=
    (sw_relVar_intervalIntegrable hY1 ha0 hab).sub (sw_relVar_intervalIntegrable hY'1 ha0 hab)
  have hint2 : IntervalIntegrable (fun δ : ℝ => KL * (δ * Real.log (1 / δ)))
      MeasureTheory.volume (p / Y') (q / Y) :=
    (sw_H_intervalIntegrable (div_pos hp0 hY'0) hab).const_mul KL
  have h2 : KL * (∫ δ in (p / Y')..(q / Y), δ * Real.log (1 / δ)) ≤ SI := by
    rw [hSI, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hint2 hint1 hpt
  obtain ⟨IH, hIH⟩ : ∃ IH : ℝ, IH = ∫ δ in (p / Y')..(q / Y), δ * Real.log (1 / δ) := ⟨_, rfl⟩
  rw [← hIH] at h2
  have h3 : Y ^ 3 * IH = ∫ u in (p * (1 + μ))..q, u * Y * Real.log (Y / u) := by
    rw [hIH, sw_subst hY0 (p / Y') (q / Y), haY, hbY]
  -- the main-term integral over `[(1 + μ)p, q]`
  have hpp : p ≤ p * (1 + μ) := le_mul_of_one_le_right hp0.le hc1
  have iS : IntervalIntegrable (fun u : ℝ => u * Y * Real.log (Y / u)) MeasureTheory.volume
      p (p * (1 + μ)) := mainTerm_intervalIntegrable hY0 hp0 hpp
  have iR : IntervalIntegrable (fun u : ℝ => u * Y * Real.log (Y / u)) MeasureTheory.volume
      (p * (1 + μ)) q := mainTerm_intervalIntegrable hY0 (by linarith only [hp0, hpp]) hpμq
  have hsplit : mainW Y p q = (∫ u in p..(p * (1 + μ)), u * Y * Real.log (Y / u))
      + ∫ u in (p * (1 + μ))..q, u * Y * Real.log (Y / u) := by
    unfold mainW
    rw [intervalIntegral.integral_add_adjacent_intervals iS iR]
  have hS := mainInt_le hY0 hp0 hpp (by linarith only [hpq, hqY0] : p ≤ Y)
  have hA : (q - p) * (p * Y * Real.log (Y / q)) ≤ mainW Y p q := mainInt_ge hY0 hp0 hpq hqY0
  have hlq : 0 ≤ Real.log (Y / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith only [hqY0])
  have hlq40 : 40 ≤ Real.log (Y / q) := by
    have := mul_le_mul_of_nonneg_right hs1 hlq
    linarith only [this, hL]
  have hPn : 0 ≤ p ^ 2 * Y * Real.log (Y / q) :=
    mul_nonneg (mul_nonneg (sq_nonneg p) hY0.le) hlq
  have hA' : r * (p ^ 2 * Y * Real.log (Y / q)) ≤ mainW Y p q := by
    have e : (q - p) * (p * Y * Real.log (Y / q)) = r * (p ^ 2 * Y * Real.log (Y / q)) := by
      rw [hq]; ring
    linarith only [hA, e]
  have hA0 : 0 ≤ mainW Y p q := le_trans (mul_nonneg hr0.le hPn) hA'
  -- `log(Y/p) ≤ 2 log(Y/q)`
  have hlp : Real.log (Y / p) = Real.log (Y / q) + Real.log (1 + r) := by
    rw [Real.log_div hY0.ne' hp0.ne', Real.log_div hY0.ne' hq0.ne', hq,
      Real.log_mul (show (0 : ℝ) < 1 + r by linarith only [hr0]).ne' hp0.ne']
    ring
  have hlr : Real.log (1 + r) ≤ r := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + r by linarith only [hr0])
    linarith only [this]
  have hlp2 : Real.log (Y / p) ≤ 2 * Real.log (Y / q) := by
    rw [hlp]; linarith only [hlr, hr1, hlq40]
  have hSb : (∫ u in p..(p * (1 + μ)), u * Y * Real.log (Y / u)) ≤ 4 * s * mainW Y p q := by
    have e : (p * (1 + μ) - p) * (p * (1 + μ) * Y * Real.log (Y / p))
        = μ * (1 + μ) * (p ^ 2 * Y) * Real.log (Y / p) := by ring
    have hQ0 : 0 ≤ μ * (1 + μ) * (p ^ 2 * Y) :=
      mul_nonneg (mul_nonneg hμ0.le (by linarith only [hμ0])) (mul_nonneg (sq_nonneg p) hY0.le)
    have k1 : μ * (1 + μ) * (p ^ 2 * Y) * Real.log (Y / p)
        ≤ μ * (1 + μ) * (p ^ 2 * Y) * (2 * Real.log (Y / q)) :=
      mul_le_mul_of_nonneg_left hlp2 hQ0
    have hcoef : 2 * (μ * (1 + μ)) ≤ 4 * s * r := by
      have := mul_le_mul hμr (show 1 + μ ≤ 2 by linarith only [hμ1]) (by linarith only [hμ0])
        (mul_nonneg hs0.le hr0.le)
      linarith only [this]
    have k2 : 2 * (μ * (1 + μ)) * (p ^ 2 * Y * Real.log (Y / q))
        ≤ 4 * s * r * (p ^ 2 * Y * Real.log (Y / q)) := mul_le_mul_of_nonneg_right hcoef hPn
    have k3 : 4 * s * (r * (p ^ 2 * Y * Real.log (Y / q))) ≤ 4 * s * mainW Y p q :=
      mul_le_mul_of_nonneg_left hA' (by linarith only [hs0])
    linarith only [hS, e, k1, k2, k3]
  have hBig : (1 - 4 * s) * mainW Y p q ≤ ∫ u in (p * (1 + μ))..q, u * Y * Real.log (Y / u) := by
    linarith only [hsplit, hSb]
  -- the block difference of the main term, from above
  have hT : Y * (mainW Y p q - mainW Y' p q) ≤ (1 + 2 * s) * ((Y - Y') * mainW Y p q) := by
    have iA : IntervalIntegrable (fun u : ℝ => u * Y * Real.log (Y / u))
        MeasureTheory.volume p q := mainTerm_intervalIntegrable hY0 hp0 hpq
    have iA' : IntervalIntegrable (fun u : ℝ => u * Y' * Real.log (Y' / u))
        MeasureTheory.volume p q := mainTerm_intervalIntegrable hY'0 hp0 hpq
    have hpt3 : ∀ u ∈ Set.Icc p q, Y * (u * Y * Real.log (Y / u) - u * Y' * Real.log (Y' / u))
        ≤ (Y - Y') * (u * Y * Real.log (Y / u) + Y * q) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hp0 hu.1
      have hdl : Real.log (Y / u) - Real.log (Y' / u) = Real.log (1 + μ) := by
        rw [Real.log_div hY0.ne' hu0.ne', Real.log_div hY'0.ne' hu0.ne', hY,
          Real.log_mul hY'0.ne' (show (0 : ℝ) < 1 + μ by linarith only [hμ0]).ne']
        ring
      have hl1 : Real.log (1 + μ) ≤ μ := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + μ by linarith only [hμ0])
        linarith only [this]
      have f1 : Y * u * Y' * (Real.log (Y / u) - Real.log (Y' / u)) ≤ Y * u * Y' * μ := by
        rw [hdl]
        exact mul_le_mul_of_nonneg_left hl1 (mul_nonneg (mul_nonneg hY0.le hu0.le) hY'0.le)
      have f2 : 0 ≤ Y * μ * Y' * (q - u) :=
        mul_nonneg (mul_nonneg (mul_nonneg hY0.le hμ0.le) hY'0.le) (by linarith only [hu.2])
      have e3 : Y * q * Y = Y * q * (Y' * (1 + μ)) := by rw [← hY]
      linarith only [f1, f2, e3]
    have hm : (∫ u in p..q, Y * (u * Y * Real.log (Y / u) - u * Y' * Real.log (Y' / u)))
        ≤ ∫ u in p..q, (Y - Y') * (u * Y * Real.log (Y / u) + Y * q) :=
      intervalIntegral.integral_mono_on hpq ((iA.sub iA').const_mul Y)
        ((iA.add intervalIntegrable_const).const_mul (Y - Y')) hpt3
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub iA iA', intervalIntegral.integral_add iA intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hm
    change Y * (mainW Y p q - mainW Y' p q) ≤ (Y - Y') * (mainW Y p q + (q - p) * (Y * q)) at hm
    have g : (q - p) * (Y * q) ≤ 2 * s * mainW Y p q := by
      have e : (q - p) * (Y * q) = r * (1 + r) * (p ^ 2 * Y) := by rw [hq]; ring
      have hP0 : 0 ≤ r * (1 + r) * (p ^ 2 * Y) :=
        mul_nonneg (mul_nonneg hr0.le (by linarith only [hr0])) (mul_nonneg (sq_nonneg p) hY0.le)
      have g1 : r * (1 + r) * (p ^ 2 * Y) ≤ r * (1 + r) * (p ^ 2 * Y) * (s * Real.log (Y / q)) :=
        le_mul_of_one_le_right hP0 hL
      have hX0 : 0 ≤ r * (p ^ 2 * Y * Real.log (Y / q)) := mul_nonneg hr0.le hPn
      have g2 : s * (1 + r) * (r * (p ^ 2 * Y * Real.log (Y / q)))
          ≤ 2 * s * (r * (p ^ 2 * Y * Real.log (Y / q))) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hs0, hr1]) hX0
      have g3 : 2 * s * (r * (p ^ 2 * Y * Real.log (Y / q))) ≤ 2 * s * mainW Y p q :=
        mul_le_mul_of_nonneg_left hA' (by linarith only [hs0])
      linarith only [e, g1, g2, g3]
    have hYY'0 : 0 ≤ Y - Y' := by linarith only [hY'Y]
    have := mul_le_mul_of_nonneg_left g hYY'0
    linarith only [hm, this]
  -- the constant
  have hKLb : (1 - 8 * s) * (Y ^ 2 * (Y - Y')) ≤ Y' * KL := by
    have k3 : (1 + μ) ^ 2 + 1 ≤ 4 * (1 + μ) := by nlinarith only [hμ0, hμ1]
    have k4 : ε' * ((1 + μ) ^ 2 + 1) ≤ s * μ * (4 * (1 + μ)) :=
      mul_le_mul hεμ k3 (by positivity) (mul_nonneg hs0.le hμ0.le)
    have m1 : 0 ≤ 4 * s - 3 / 2 * μ - μ ^ 2 + 12 * s * μ + 8 * s * μ ^ 2 := by
      have a1 : μ * μ ≤ μ * s := mul_le_mul_of_nonneg_left hμs hμ0.le
      have a2 : s * μ ≤ s * (1 / 40) := mul_le_mul_of_nonneg_left (by linarith only [hμs, hs1]) hs0.le
      have a3 : 0 ≤ s * μ := mul_nonneg hs0.le hμ0.le
      have a4 : 0 ≤ s * μ * μ := mul_nonneg a3 hμ0.le
      linarith only [a1, a2, a3, a4, hμs, hs0]
    have hb : (1 - 8 * s) * (μ * (1 + μ) ^ 2)
        ≤ 1 / 2 * ((1 + μ) ^ 2 - 1) - ε' * ((1 + μ) ^ 2 + 1) := by
      linarith only [k4, mul_nonneg hμ0.le m1]
    have e1 : Y' * KL = Y' ^ 3 * (1 / 2 * ((1 + μ) ^ 2 - 1) - ε' * ((1 + μ) ^ 2 + 1)) := by
      rw [hKL, hY]; ring
    have e2 : (1 - 8 * s) * (Y ^ 2 * (Y - Y')) = Y' ^ 3 * ((1 - 8 * s) * (μ * (1 + μ) ^ 2)) := by
      rw [hY]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hY'0.le 3)
  -- the chain
  have hYY'0 : 0 ≤ Y - Y' := by linarith only [hY'Y]
  have hY'KL0 : 0 ≤ Y' * KL := le_trans
    (mul_nonneg (by linarith only [hs1]) (mul_nonneg (sq_nonneg Y) hYY'0)) hKLb
  have L1 : Y' * SI ≤ WD := by
    have := mul_le_mul_of_nonneg_left h1 hY'0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hY'0.ne', one_mul] at this
  have s1 : Y' * (KL * IH) ≤ WD := le_trans (mul_le_mul_of_nonneg_left h2 hY'0.le) L1
  have s2 : Y ^ 3 * (Y' * (KL * IH))
      = Y' * KL * ∫ u in (p * (1 + μ))..q, u * Y * Real.log (Y / u) := by
    rw [← h3]; ring
  have s3 : Y' * KL * ((1 - 4 * s) * mainW Y p q)
      ≤ Y' * KL * ∫ u in (p * (1 + μ))..q, u * Y * Real.log (Y / u) :=
    mul_le_mul_of_nonneg_left hBig hY'KL0
  have s4 : (1 - 8 * s) * (Y ^ 2 * (Y - Y')) * ((1 - 4 * s) * mainW Y p q)
      ≤ Y' * KL * ((1 - 4 * s) * mainW Y p q) :=
    mul_le_mul_of_nonneg_right hKLb (mul_nonneg (by linarith only [hs1]) hA0)
  have s5 : (1 - 20 * s) * (1 + 2 * s) * (Y ^ 2 * ((Y - Y') * mainW Y p q))
      ≤ (1 - 8 * s) * (Y ^ 2 * (Y - Y')) * ((1 - 4 * s) * mainW Y p q) := by
    have hc : (1 - 20 * s) * (1 + 2 * s) ≤ (1 - 8 * s) * (1 - 4 * s) := by nlinarith only [hs0]
    have := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg Y) (mul_nonneg hYY'0 hA0))
    linarith only [this]
  have s6 : (1 - 20 * s) * (Y ^ 2 * (Y * (mainW Y p q - mainW Y' p q)))
      ≤ (1 - 20 * s) * (1 + 2 * s) * (Y ^ 2 * ((Y - Y') * mainW Y p q)) := by
    have := mul_le_mul_of_nonneg_left hT (mul_nonneg (by linarith only [hs1] : (0 : ℝ) ≤ 1 - 20 * s)
      (sq_nonneg Y))
    linarith only [this]
  have hfin : Y ^ 3 * ((1 - 20 * s) * (mainW Y p q - mainW Y' p q)) ≤ Y ^ 3 * WD := by
    have := mul_le_mul_of_nonneg_left s1 (pow_nonneg hY0.le 3)
    rw [s2] at this
    linarith only [this, s3, s4, s5, s6]
  rw [hW, ← hWD]
  exact le_of_mul_le_mul_left hfin (pow_pos hY0 3)

/-! ## R5: the sum over blocks telescopes -/

/-- **Telescoping, upper**: block bounds `g(Zc^(k+1)) - g(Zc^k) ≤ κ (T(Zc^(k+1)) - T(Zc^k))` for
`k < N` give `g(Zc^N) - g(Z) ≤ κ (T(Zc^N) - T(Z))`. -/
theorem sw_tele_upper {g T : ℝ → ℝ} {Z c κ : ℝ} (N : ℕ)
    (h : ∀ k < N, g (Z * c ^ (k + 1)) - g (Z * c ^ k)
      ≤ κ * (T (Z * c ^ (k + 1)) - T (Z * c ^ k))) :
    g (Z * c ^ N) - g Z ≤ κ * (T (Z * c ^ N) - T Z) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    linarith

/-- **Telescoping, lower**: the same with the inequalities reversed. -/
theorem sw_tele_lower {g T : ℝ → ℝ} {Z c κ : ℝ} (N : ℕ)
    (h : ∀ k < N, κ * (T (Z * c ^ (k + 1)) - T (Z * c ^ k))
      ≤ g (Z * c ^ (k + 1)) - g (Z * c ^ k)) :
    κ * (T (Z * c ^ N) - T Z) ≤ g (Z * c ^ N) - g Z := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    linarith

/-! ## The bottom block, from R4 -/

/-- Monotonicity of a product of four nonnegative factors. -/
theorem sw_mul4_le {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') : a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' : 0 ≤ a' := le_trans ha h1
  have hb' : 0 ≤ b' := le_trans hb h2
  have hc' : 0 ≤ c' := le_trans hc h3
  have hab := mul_le_mul h1 h2 hb ha'
  have habc := mul_le_mul hab h3 hc (mul_nonneg ha' hb')
  exact mul_le_mul habc h4 hd (mul_nonneg (mul_nonneg ha' hb') hc')

/-- **The bottom block**: for `Z ≥ 2` and `C ≥ 0`, a pointwise bound `J(Z, l) ≤ C l Z log⁴(2Z)` for
`1 ≤ l ≤ Z` (R4) gives `winJ Z p q ≤ (q - p) C q Z log⁴(2Z)` for `1 ≤ p ≤ q ≤ Z`. -/
theorem sw_bottom {C Z p q : ℝ} (hC : 0 ≤ C) (hZ2 : 2 ≤ Z) (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hqZ : q ≤ Z) (hJ : ∀ l : ℝ, 1 ≤ l → l ≤ Z → contVar Z l ≤ C * l * Z * Real.log (2 * Z) ^ 4) :
    winJ Z p q ≤ (q - p) * (C * q * Z * Real.log (2 * Z) ^ 4) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hL0 : 0 ≤ Real.log (2 * Z) ^ 4 := by positivity
  unfold winJ
  have h := intervalIntegral.integral_mono_on hpq
    (contVar_intervalIntegrable_h hZ0 (by linarith) hpq)
    (intervalIntegrable_const (c := C * q * Z * Real.log (2 * Z) ^ 4))
    (fun u hu => le_trans (hJ u (le_trans hp1 hu.1) (le_trans hu.2 hqZ))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu.2 hC) hZ0) hL0))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

/-! ## The assembly -/

set_option maxHeartbeats 1000000 in
/-- **`SVWindowStatement` holds** (R1, R2, R4, R5 of run 66, with R4 from
`svFixedBound_holds`): under RH, for `0 < B₁ < 1`, `RelVarAsympOn B₁ 1` gives `WindowAsymp θ`
for every `0 < θ < 1 - B₁`. -/
theorem svWindow_holds : SVWindowStatement := by
  intro B₁ hB0 hB1 hRH hR θ hθ0 hθ r hr0 hr1 ε hε
  obtain ⟨C₀, hC₀⟩ := svFixedBound_holds hRH
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hCJ : ∀ Y : ℝ, 2 ≤ Y → ∀ l : ℝ, 1 ≤ l → l ≤ Y →
      contVar Y l ≤ C * l * Y * Real.log (2 * Y) ^ 4 := by
    intro Y hY l hl1 hlY
    have h := hC₀ Y hY l hl1 hlY
    have hY0 : 0 ≤ Y := by linarith
    have hL4 : 0 ≤ Real.log (2 * Y) ^ 4 := by positivity
    have hCC : C₀ ≤ C := by rw [hCdef]; exact le_max_left _ _
    have : C₀ * l * Y * Real.log (2 * Y) ^ 4 ≤ C * l * Y * Real.log (2 * Y) ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC (by linarith)) hY0) hL4
    linarith
  -- the small parameter and the block ratio
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min (ε / 80) (1 / 40) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; exact lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ 1 / 40 := by rw [hsdef]; exact min_le_right _ _
  have hsε : 80 * s ≤ ε := by
    have : s ≤ ε / 80 := by rw [hsdef]; exact min_le_left _ _
    linarith
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = s * r := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; exact mul_pos hs0 hr0
  have hμ1 : μ ≤ 1 := by rw [hμdef]; nlinarith only [hs1, hr1, hs0, hr0]
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = s * μ := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'def]; exact mul_pos hs0 hμ0
  obtain ⟨X₁, hX₁⟩ := hR ε' hε'0
  have hrel : ∀ W : ℝ, X₁ ≤ W → ∀ δ : ℝ, W⁻¹ ≤ δ → δ ≤ W ^ (-B₁) →
      |relVar W δ - 1 / 2 * δ * W ^ 2 * Real.log (1 / δ)|
        ≤ ε' * δ * W ^ 2 * Real.log (1 / δ) := by
    intro W hW δ hδ1 hδ2
    exact hX₁ W hW δ (by rw [Real.rpow_neg_one]; exact hδ1) hδ2
  -- the bottom exponent
  have h1B : 0 < 1 - B₁ := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (θ / (1 - B₁) + 1) / 2 := ⟨_, rfl⟩
  have hθB : θ / (1 - B₁) < 1 := by rw [div_lt_one h1B]; exact hθ
  have hβ0 : 0 < β := by rw [hβdef]; have := div_pos hθ0 h1B; linarith
  have hβ1 : β < 1 := by rw [hβdef]; linarith
  have hβθ : θ < β * (1 - B₁) := by
    have e1 : θ / (1 - B₁) * (1 - B₁) = θ := div_mul_cancel₀ θ h1B.ne'
    have e2 : β * (1 - B₁) = (θ / (1 - B₁) * (1 - B₁) + (1 - B₁)) / 2 := by rw [hβdef]; ring
    rw [e2, e1]; linarith
  have h1β : 0 < 1 - β := by linarith
  have hγ : 0 < β * (1 - B₁) - θ := by linarith
  obtain ⟨c₄, hc₄def⟩ : ∃ c₄ : ℝ, c₄ = ε / (128 * (C + 1)) := ⟨_, rfl⟩
  have h128 : (0 : ℝ) < 128 * (C + 1) := by linarith
  have hc₄ : 0 < c₄ := by rw [hc₄def]; exact div_pos hε h128
  have hc4e : c₄ * (128 * (C + 1)) = ε := by rw [hc₄def]; exact div_mul_cancel₀ ε h128.ne'
  have hcc : 64 * C * c₄ ≤ ε / 2 := by linarith only [hc4e, hc₄.le]
  have hsBβ : 0 < s * B₁ * β := mul_pos (mul_pos hs0 hB0) hβ0
  -- the conditions on `X`
  have e1 : ∀ᶠ X : ℝ in atTop, max X₁ 4 ≤ X ^ β :=
    (tendsto_rpow_atTop hβ0).eventually_ge_atTop _
  have e2 : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ X ^ (β * (1 - B₁) - θ) :=
    (tendsto_rpow_atTop hγ).eventually_ge_atTop 4
  have e3 : ∀ᶠ X : ℝ in atTop, 1 / (s * B₁ * β) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have e4 : ∀ᶠ X : ℝ in atTop, ‖Real.log X ^ ((4 : ℕ) : ℝ)‖ ≤ c₄ * ‖X ^ (1 - β)‖ :=
    (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) h1β).def hc₄
  have e5 : ∀ᶠ X : ℝ in atTop, 8 / ε ≤ X ^ (1 - β) :=
    (tendsto_rpow_atTop h1β).eventually_ge_atTop _
  have e6 : ∀ᶠ X : ℝ in atTop, (1 : ℝ) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have e7 : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ X := eventually_ge_atTop 4
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  refine ⟨X₀, fun X hX h hh2 hhX => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hX₀ X hX
  have hX0 : 0 < X := by linarith only [p7]
  have hX1 : 1 ≤ X := by linarith only [p7]
  have p4' : Real.log X ^ 4 ≤ c₄ * X ^ (1 - β) := by
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hX0.le _)] at p4
    exact le_trans (le_abs_self _) p4
  have p3' : 1 ≤ Real.log X * (s * B₁ * β) := (div_le_iff₀ hsBβ).mp p3
  have hXX : X ^ β * X ^ (1 - β) = X := by
    rw [← Real.rpow_add hX0, show β + (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
  have hk8 : 8 * X ^ β ≤ ε * X := by
    have h8 : 8 ≤ X ^ (1 - β) * ε := (div_le_iff₀ hε).mp p5
    have := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hX0.le β)
    calc 8 * X ^ β ≤ X ^ (1 - β) * ε * X ^ β := this
      _ = ε * (X ^ β * X ^ (1 - β)) := by ring
      _ = ε * X := by rw [hXX]
  -- the window
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (1 + r) * h := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith only [hh2]
  have hh1 : 1 ≤ h := by linarith only [hh2]
  have hhq : h ≤ q := by rw [hqdef]; exact le_mul_of_one_le_left hh0.le (by linarith only [hr0])
  have hq0 : 0 < q := by linarith only [hh0, hhq]
  have hq2h : q ≤ 2 * h := by rw [hqdef]; nlinarith only [hr1, hh0]
  have hc1 : (1 : ℝ) < 1 + μ := by linarith only [hμ0]
  have hqμ : q * (1 + μ) ≤ 4 * h := by
    have h14 := mul_le_mul (show 1 + r ≤ 2 by linarith only [hr1]) (show 1 + μ ≤ 2 by linarith only [hμ1])
      (by linarith only [hμ0]) (by norm_num)
    rw [hqdef]
    linarith only [mul_le_mul_of_nonneg_right h14 hh0.le]
  have hXβ4 : 4 ≤ X ^ β := le_trans (le_max_right _ _) p1
  have hXβX₁ : X₁ ≤ X ^ β := le_trans (le_max_left _ _) p1
  have hXβ0 : 0 < X ^ β := by linarith only [hXβ4]
  have hXβle : X ^ β ≤ X := Real.rpow_le_self_of_one_le hX1 hβ1.le
  have hpow : 4 * X ^ θ ≤ X ^ (β * (1 - B₁)) := by
    have e : X ^ (β * (1 - B₁)) = X ^ (β * (1 - B₁) - θ) * X ^ θ := by
      rw [← Real.rpow_add hX0, sub_add_cancel]
    rw [e]
    exact mul_le_mul_of_nonneg_right p2 (Real.rpow_nonneg hX0.le _)
  have hYq : ∀ Y : ℝ, X ^ β ≤ Y → q * (1 + μ) ≤ Y ^ (1 - B₁) := by
    intro Y hY
    have k1 : X ^ (β * (1 - B₁)) ≤ Y ^ (1 - B₁) := by
      rw [Real.rpow_mul hX0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hY h1B.le
    have k2 : 4 * h ≤ 4 * X ^ θ := by linarith only [hhX]
    linarith only [hqμ, k2, hpow, k1]
  -- the blocks
  have hratio : 1 ≤ X / X ^ β := by rw [le_div_iff₀ hXβ0]; linarith only [hXβle]
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hratio hc1
  have hcN0 : 0 < (1 + μ) ^ N := pow_pos (by linarith only [hμ0]) N
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = X / (1 + μ) ^ N := ⟨_, rfl⟩
  have hZX : Z * (1 + μ) ^ N = X := by rw [hZdef]; exact div_mul_cancel₀ X hcN0.ne'
  have hZβ : X ^ β ≤ Z := by
    rw [hZdef, le_div_iff₀ hcN0]
    have := (le_div_iff₀ hXβ0).mp hN1
    linarith only [this]
  have hZup : Z ≤ (1 + μ) * X ^ β := by
    rw [hZdef, div_le_iff₀ hcN0]
    have := (div_lt_iff₀ hXβ0).mp hN2
    rw [pow_succ] at this
    linarith only [this]
  have hZ0 : 0 < Z := by linarith only [hZβ, hXβ0]
  have hZleX : Z ≤ X := by rw [hZdef]; exact div_le_self hX0.le (one_le_pow₀ hc1.le)
  have hblock : ∀ k : ℕ, k < N →
      (winJ (Z * (1 + μ) ^ (k + 1)) h q - winJ (Z * (1 + μ) ^ k) h q
        ≤ (1 + 20 * s) * (mainW (Z * (1 + μ) ^ (k + 1)) h q - mainW (Z * (1 + μ) ^ k) h q)) ∧
      ((1 - 20 * s) * (mainW (Z * (1 + μ) ^ (k + 1)) h q - mainW (Z * (1 + μ) ^ k) h q)
        ≤ winJ (Z * (1 + μ) ^ (k + 1)) h q - winJ (Z * (1 + μ) ^ k) h q) := by
    intro k _
    obtain ⟨Y', hY'def⟩ : ∃ Y' : ℝ, Y' = Z * (1 + μ) ^ k := ⟨_, rfl⟩
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = Z * (1 + μ) ^ (k + 1) := ⟨_, rfl⟩
    rw [← hY'def, ← hYdef]
    have hY : Y = Y' * (1 + μ) := by rw [hYdef, hY'def, pow_succ]; ring
    have hck : 1 ≤ (1 + μ) ^ k := one_le_pow₀ hc1.le
    have hY'β : X ^ β ≤ Y' := by
      rw [hY'def]; exact le_trans hZβ (le_mul_of_one_le_right hZ0.le hck)
    have hY'0 : 0 < Y' := by linarith only [hY'β, hXβ0]
    have hY'Y : Y' ≤ Y := by rw [hY]; exact le_mul_of_one_le_right hY'0.le hc1.le
    have hYβ : X ^ β ≤ Y := le_trans hY'β hY'Y
    have hY0 : 0 < Y := by linarith only [hY'0, hY'Y]
    have hY'1 : 1 ≤ Y' := by linarith only [hY'β, hXβ4]
    have hqY' : q ≤ Y' :=
      le_trans (le_mul_of_one_le_right hq0.le hc1.le)
        (le_trans (hYq Y' hY'β) (Real.rpow_le_self_of_one_le hY'1 (by linarith only [hB0])))
    -- `s log(Y/q) ≥ 1`
    have hL : 1 ≤ s * Real.log (Y / q) := by
      have hqYB : q ≤ Y ^ (1 - B₁) :=
        le_trans (le_mul_of_one_le_right hq0.le hc1.le) (hYq Y hYβ)
      have hlq : Real.log q ≤ (1 - B₁) * Real.log Y := by
        have := Real.log_le_log hq0 hqYB
        rwa [Real.log_rpow hY0] at this
      have hlY : β * Real.log X ≤ Real.log Y := by
        have := Real.log_le_log hXβ0 hYβ
        rwa [Real.log_rpow hX0] at this
      have k1 := mul_le_mul_of_nonneg_left hlq hs0.le
      have k2 := mul_le_mul_of_nonneg_left hlY (mul_nonneg hs0.le hB0.le)
      rw [Real.log_div hY0.ne' hq0.ne']
      linarith only [k1, k2, p3']
    -- the ranges of `δ`
    have hYpow : Y ^ (1 - B₁) = Y ^ (-B₁) * Y := by
      rw [show (1 : ℝ) - B₁ = -B₁ + 1 by ring, Real.rpow_add hY0, Real.rpow_one]
    have hqYB : q / Y' ≤ Y ^ (-B₁) := by
      rw [div_le_iff₀ hY'0]
      have k1 := hYq Y hYβ
      rw [hYpow] at k1
      have k2 : Y ^ (-B₁) * Y = Y ^ (-B₁) * Y' * (1 + μ) := by rw [hY]; ring
      rw [k2] at k1
      exact le_of_mul_le_mul_right k1 (by linarith only [hμ0])
    have hYinv : Y⁻¹ ≤ h / Y := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hY0.le) hh1
    have hY'inv : Y'⁻¹ ≤ h / Y := by
      rw [le_div_iff₀ hY0, hY, ← mul_assoc, inv_mul_cancel₀ hY'0.ne', one_mul]
      linarith only [hμ1, hh2]
    have hBneg : Y ^ (-B₁) ≤ Y' ^ (-B₁) :=
      Real.rpow_le_rpow_of_nonpos hY'0 hY'Y (by linarith only [hB0])
    have hIY : ∀ δ ∈ Set.Icc (h / Y) (q / Y'),
        |relVar Y δ - 1 / 2 * δ * Y ^ 2 * Real.log (1 / δ)|
          ≤ ε' * δ * Y ^ 2 * Real.log (1 / δ) := fun δ hδ =>
      hrel Y (le_trans hXβX₁ hYβ) δ (le_trans hYinv hδ.1) (le_trans hδ.2 hqYB)
    have hIY' : ∀ δ ∈ Set.Icc (h / Y) (q / Y'),
        |relVar Y' δ - 1 / 2 * δ * Y' ^ 2 * Real.log (1 / δ)|
          ≤ ε' * δ * Y' ^ 2 * Real.log (1 / δ) := fun δ hδ =>
      hrel Y' (le_trans hXβX₁ hY'β) δ (le_trans hY'inv hδ.1)
        (le_trans hδ.2 (le_trans hqYB hBneg))
    have hμr : μ ≤ s * r := le_of_eq hμdef
    have hεμ : ε' ≤ s * μ := le_of_eq hε'def
    exact ⟨sw_block_upper hY'1 hμ0 hY hr0 hr1 hs0 hs1 hμr hε'0.le hεμ hh2 hqdef hqY' hIY hIY',
      sw_block_lower hY'1 hμ0 hY hr0 hr1 hs0 hs1 hμr hε'0.le hεμ hh2 hqdef hqY' hL hIY hIY'⟩
  have hup0 : winJ (Z * (1 + μ) ^ N) h q - winJ Z h q
      ≤ (1 + 20 * s) * (mainW (Z * (1 + μ) ^ N) h q - mainW Z h q) :=
    sw_tele_upper (g := fun Y => winJ Y h q) (T := fun Y => mainW Y h q) (Z := Z)
      (c := 1 + μ) (κ := 1 + 20 * s) N (fun k hk => (hblock k hk).1)
  have hlo0 : (1 - 20 * s) * (mainW (Z * (1 + μ) ^ N) h q - mainW Z h q)
      ≤ winJ (Z * (1 + μ) ^ N) h q - winJ Z h q :=
    sw_tele_lower (g := fun Y => winJ Y h q) (T := fun Y => mainW Y h q) (Z := Z)
      (c := 1 + μ) (κ := 1 - 20 * s) N (fun k hk => (hblock k hk).2)
  rw [hZX] at hup0 hlo0
  -- the bottom and the top
  have hZ2 : 2 ≤ Z := by linarith only [hZβ, hXβ4]
  have hqZ : q ≤ Z :=
    le_trans (le_mul_of_one_le_right hq0.le hc1.le)
      (le_trans (hYq Z hZβ) (Real.rpow_le_self_of_one_le (by linarith only [hZβ, hXβ4])
        (by linarith only [hB0])))
  have hhZ : h ≤ Z := le_trans hhq hqZ
  have hqX : q ≤ X := le_trans hqZ hZleX
  have hqh : 0 ≤ q - h := by linarith only [hhq]
  have hJZ0 : 0 ≤ winJ Z h q :=
    intervalIntegral.integral_nonneg hhq (fun u _ => contVar_nonneg hZ0.le u)
  have hTZ0 : 0 ≤ mainW Z h q := by
    have := mainInt_ge hZ0 hh0 hhq hqZ
    have hl : 0 ≤ Real.log (Z / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith only [hqZ])
    exact le_trans (mul_nonneg hqh (mul_nonneg (mul_nonneg hh0.le hZ0.le) hl)) this
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = (q - h) * h * X * Real.log X := ⟨_, rfl⟩
  have hD₀0 : 0 ≤ D₀ := by
    rw [hD₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg hqh hh0.le) hX0.le) (by linarith only [p6])
  have hZ2X : Z ≤ 2 * X ^ β := by nlinarith only [hZup, hμ1, hXβ0]
  -- the top
  have hTX2 : mainW X h q ≤ 2 * D₀ := by
    have hTX := mainInt_le hX0 hh0 hhq (by linarith only [hhq, hqX] : h ≤ X)
    have hlXh : Real.log (X / h) ≤ Real.log X :=
      Real.log_le_log (div_pos hX0 hh0) (div_le_self hX0.le hh1)
    have hlXh0 : 0 ≤ Real.log (X / h) := Real.log_nonneg (by rw [le_div_iff₀ hh0]; linarith only [hhq, hqX])
    have k : q * X * Real.log (X / h) ≤ (2 * h) * X * Real.log X :=
      mul_le_mul (mul_le_mul_of_nonneg_right hq2h hX0.le) hlXh hlXh0
        (mul_nonneg (by linarith only [hh0]) hX0.le)
    have := mul_le_mul_of_nonneg_left k hqh
    rw [hD₀]
    change mainW X h q ≤ _ at hTX
    linarith only [hTX, this]
  -- the main term of the bottom block
  have hTZb : mainW Z h q ≤ ε / 2 * D₀ := by
    have hTZ := mainInt_le hZ0 hh0 hhq hhZ
    have hlZh : Real.log (Z / h) ≤ Real.log X :=
      Real.log_le_log (div_pos hZ0 hh0) (le_trans (div_le_self hZ0.le hh1) hZleX)
    have hlZh0 : 0 ≤ Real.log (Z / h) := Real.log_nonneg (by rw [le_div_iff₀ hh0]; linarith only [hhZ])
    have k1 : q * Z * Real.log (Z / h) ≤ (2 * h) * (2 * X ^ β) * Real.log X :=
      mul_le_mul (mul_le_mul hq2h hZ2X hZ0.le (by linarith only [hh0])) hlZh hlZh0
        (mul_nonneg (by linarith only [hh0]) (by linarith only [hXβ0]))
    have k3 : h * Real.log X * (4 * X ^ β) ≤ h * Real.log X * (ε / 2 * X) :=
      mul_le_mul_of_nonneg_left (by linarith only [hk8]) (mul_nonneg hh0.le (by linarith only [p6]))
    have hq4 : q * Z * Real.log (Z / h) ≤ ε / 2 * (h * X * Real.log X) := by
      have e : (2 * h) * (2 * X ^ β) * Real.log X = h * Real.log X * (4 * X ^ β) := by ring
      linarith only [k1, e, k3]
    have := mul_le_mul_of_nonneg_left hq4 hqh
    rw [hD₀]
    change mainW Z h q ≤ _ at hTZ
    linarith only [hTZ, this]
  -- the variance of the bottom block
  have hJZb : winJ Z h q ≤ ε / 2 * D₀ := by
    have hJZ := sw_bottom hC0 hZ2 hh1 hhq hqZ (fun l hl1 hlZ => hCJ Z hZ2 l hl1 hlZ)
    have hlog2Z : Real.log (2 * Z) ≤ 2 * Real.log X := by
      have k1 : 2 * Z ≤ X ^ 2 := by nlinarith only [hZleX, p7, hZ0]
      have k2 := Real.log_le_log (by linarith only [hZ0]) k1
      rw [Real.log_pow] at k2
      push_cast at k2
      linarith only [k2]
    have hlog2Z0 : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith only [hZ2])
    have hL4 : Real.log (2 * Z) ^ 4 ≤ (2 * Real.log X) ^ 4 := pow_le_pow_left₀ hlog2Z0 hlog2Z 4
    have hb1 : C * q * Z * Real.log (2 * Z) ^ 4 ≤ C * (2 * h) * (2 * X ^ β) * (2 * Real.log X) ^ 4 :=
      sw_mul4_le hC0 hq0.le hZ0.le (by positivity) le_rfl hq2h hZ2X hL4
    have hb3 : C * (2 * h) * (2 * X ^ β) * (16 * Real.log X ^ 4)
        ≤ C * (2 * h) * (2 * X ^ β) * (16 * (c₄ * X ^ (1 - β))) :=
      mul_le_mul_of_nonneg_left (by linarith only [p4'])
        (mul_nonneg (mul_nonneg hC0 (by linarith only [hh0])) (by linarith only [hXβ0]))
    have hb4 : C * (2 * h) * (2 * X ^ β) * (16 * (c₄ * X ^ (1 - β)))
        = 64 * C * c₄ * h * (X ^ β * X ^ (1 - β)) := by ring
    rw [hXX] at hb4
    have hb5 : 64 * C * c₄ * h * X ≤ ε / 2 * h * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hh0.le) hX0.le
    have hb6 : ε / 2 * h * X ≤ ε / 2 * h * X * Real.log X :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by linarith only [hε]) hh0.le) hX0.le) p6
    have hb2 : (2 * Real.log X) ^ 4 = 16 * Real.log X ^ 4 := by ring
    have hchain : C * q * Z * Real.log (2 * Z) ^ 4 ≤ ε / 2 * h * X * Real.log X := by
      rw [hb2] at hb1
      linarith only [hb1, hb3, hb4, hb5, hb6]
    have := mul_le_mul_of_nonneg_left hchain hqh
    rw [hD₀]
    linarith only [hJZ, this]
  -- the conclusion
  rw [← hqdef]
  show |winJ X h q - mainW X h q| ≤ ε * (r * h) * h * X * Real.log X
  have heD : ε * (r * h) * h * X * Real.log X = ε * D₀ := by rw [hD₀, hqdef]; ring
  have hTX0 : 0 ≤ mainW X h q := by
    have := mainInt_ge hX0 hh0 hhq hqX
    have hl : 0 ≤ Real.log (X / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith only [hqX])
    exact le_trans (mul_nonneg hqh (mul_nonneg (mul_nonneg hh0.le hX0.le) hl)) this
  have f1 : 20 * s * mainW X h q ≤ 20 * s * (2 * D₀) :=
    mul_le_mul_of_nonneg_left hTX2 (by linarith only [hs0])
  have f2 : 0 ≤ s * mainW Z h q := mul_nonneg hs0.le hTZ0
  have f3 : 40 * s * D₀ ≤ ε / 2 * D₀ := mul_le_mul_of_nonneg_right (by linarith only [hsε]) hD₀0
  rw [heD, abs_le]
  constructor <;> linarith only [hup0, hlo0, hJZb, hJZ0, hTZb, hTZ0, f1, f2, f3]

/-! ## The converse of the backbone on known inputs -/

/-- **`GMDirectStatement` from two stated classical inputs**: `GMThm7DirectStatement` (Goldston's
Theorem 7 part 1; its Lean form was checked against Goldston's notes, not against the 1987 paper)
and `MontgomerySmallAlphaStatement` (Montgomery's theorem uniformly on `[1/2, 1]`). -/
theorem gmDirect_of_known (hT7 : GMThm7DirectStatement) (hM : MontgomerySmallAlphaStatement) :
    GMDirectStatement :=
  gmDirect_of_split hT7 (svRelToFixed_of_window svWindow_holds) hM

/-- **The converse of the backbone on two stated classical inputs**: given
`GMThm7DirectStatement` and `MontgomerySmallAlphaStatement`, for `0 < η < 1`, under RH,
`FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_known (hT7 : GMThm7DirectStatement)
    (hM : MontgomerySmallAlphaStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne_split hT7 (svRelToFixed_of_window svWindow_holds) hM hη0 hη1 hRH hF

end MPCClean

#print axioms MPCClean.sw_measurable_relVar
#print axioms MPCClean.sw_relVar_nonneg
#print axioms MPCClean.sw_relVar_intervalIntegrable
#print axioms MPCClean.sw_H_intervalIntegrable
#print axioms MPCClean.sw_subst
#print axioms MPCClean.sw_block_upper
#print axioms MPCClean.sw_block_lower
#print axioms MPCClean.sw_tele_upper
#print axioms MPCClean.sw_tele_lower
#print axioms MPCClean.sw_mul4_le
#print axioms MPCClean.sw_bottom
#print axioms MPCClean.svWindow_holds
#print axioms MPCClean.gmDirect_of_known
#print axioms MPCClean.avgPairHyp_of_fNearOne_known
