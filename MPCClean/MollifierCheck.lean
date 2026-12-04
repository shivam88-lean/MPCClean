import Mathlib

/-!
# Arithmetic behind run 8's mollifier check and the width-`L` positivity gap

Elementary facts only; no analytic statement about `ζ` is proved here.

* Radziwiłł (arXiv 1207.6583, Thm 3), under RH: every mollifier `M = Σ_{n < T^θ} a(n) n^{-s}` with
  `a(1) = 1`, `a(n) ≪ n^ε` and `a(p^k) ≪ 1` has
  `𝓘 ≥ (1/2 + ∫₁^{1+θ+ε} F)⁻¹`. AH (simple zeros) gives `∫₁^{1+θ} F = θ - θ²/2` for `θ ≤ 1`, and the
  optimal main-term value of `𝓘` is `1/θ` (Radziwiłł, Prop. B, for `θ < 1/2`). The lemmas
  `ah_value_ge`, `conrey_ge_ah_bound` and `mollifier_margin_eq` check that `1/θ` is never below the
  AH threshold for `0 < θ ≤ 1`, and that the margin is `(1 - θ²) / (θ (1 + 2θ - θ²))`.
* `FejerWidth.lean`, asymptotic reading: positivity plus Montgomery's theorem give
  `2 ∫₁ᴸ (1 - α/L) F ≥ L - 2 + 2/(3L) - o(1)`, PCC gives `(L - 1)²/L`; `pcc_minus_positivity`
  checks that the gap is `1/(3L)`.
-/

namespace MPCClean

/-- For `0 ≤ θ ≤ 1`, the AH value `θ - θ²/2` is at least `θ - 1/2`. -/
theorem ah_value_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : θ - 1 / 2 ≤ θ - θ ^ 2 / 2 := by
  nlinarith

/-- For `0 < θ ≤ 1`, the AH threshold in Radziwiłł's inequality is at most `1/θ`. -/
theorem conrey_ge_ah_bound {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    (1 / 2 + θ - θ ^ 2 / 2)⁻¹ ≤ 1 / θ := by
  have h : θ ≤ 1 / 2 + θ - θ ^ 2 / 2 := by nlinarith
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le h0 h

/-- The margin `1/θ - (1/2 + θ - θ²/2)⁻¹ = (1 - θ²) / (θ (1 + 2θ - θ²))`. -/
theorem mollifier_margin_eq {θ : ℝ} (h0 : 0 < θ) (hd : 0 < 1 + 2 * θ - θ ^ 2) :
    1 / θ - (1 / 2 + θ - θ ^ 2 / 2)⁻¹ = (1 - θ ^ 2) / (θ * (1 + 2 * θ - θ ^ 2)) := by
  have hθ : θ ≠ 0 := h0.ne'
  have hd' : 1 + 2 * θ - θ ^ 2 ≠ 0 := hd.ne'
  have he : 1 / 2 + θ - θ ^ 2 / 2 = (1 + 2 * θ - θ ^ 2) / 2 := by ring
  rw [he, inv_div, div_sub_div _ _ hθ hd']
  congr 1
  ring

/-- Width-`L` positivity misses the PCC value by exactly `1/(3L)`. -/
theorem pcc_minus_positivity {L : ℝ} (hL : 0 < L) :
    (L - 1) ^ 2 / L - (L - 2 + 2 / (3 * L)) = 1 / (3 * L) := by
  have hL0 : L ≠ 0 := hL.ne'
  field_simp
  ring

end MPCClean

#print axioms MPCClean.ah_value_ge
#print axioms MPCClean.conrey_ge_ah_bound
#print axioms MPCClean.mollifier_margin_eq
#print axioms MPCClean.pcc_minus_positivity
