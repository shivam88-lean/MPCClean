import MPCClean.PCCStatement

/-!
# The prime-pair side: singular series and centered pair errors

Ported from runs 1–2 of the checkpoint log to Mathlib v4.36.0 in run 5.

* `singSeries h` is the Hardy–Littlewood singular series `𝔖(h)`.
* `centeredErr x h` is the centered pair error `Ẽ(x, h)` of L5.
* `AvgPairHyp η` is the averaged prime-pair estimate L6 asks for on `[1, 1 + η]`.
* `AvgPairImpliesFNearOneStatement η`: run 1's derived link. Stated here; proved for `0 < η < 1`
  in run 62 (`avgPairImpliesFNearOne_holds`, `SVAssembly.lean`), with RH inside `FNearOne`.
  `AvgPairHyp η` itself is open (the core barrier).
-/

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-- Twin prime constant `C₂ = ∏_{p > 2} (1 - 1/(p-1)^2)`. -/
noncomputable def twinConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)

/-- Singular series `𝔖(h)` for the pair `(n, n+h)`; `0` for `h = 0` or `h` odd. -/
noncomputable def singSeries (h : ℕ) : ℝ :=
  if h = 0 ∨ h % 2 = 1 then 0 else
    2 * twinConst * ∏ p ∈ h.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem singSeries_zero : singSeries 0 = 0 := by
  unfold singSeries
  rw [if_pos (Or.inl rfl)]

theorem singSeries_odd {h : ℕ} (hh : Odd h) : singSeries h = 0 := by
  unfold singSeries
  rw [if_pos (Or.inr (Nat.odd_iff.mp hh))]

/-- Centered pair error `Ẽ(x,h) = ∑_{m ≤ x-h} (Λ(m)-1)(Λ(m+h)-1) - (𝔖(h)-1)(x-h)`. -/
noncomputable def centeredErr (x h : ℕ) : ℝ :=
  (∑ m ∈ Icc 1 (x - h), ((Λ m : ℝ) - 1) * ((Λ (m + h) : ℝ) - 1))
    - (singSeries h - 1) * ((x : ℝ) - h)

/-- The estimate L6 asks for on `[1, 1+η]`, pointwise in `x`
(L2 only needs it on average over `x`, so this is a sufficient form).

Note (run 16 review): expanding `Ẽ`, the weighted sum is the averaged Hardy–Littlewood error
minus `∑_{h<H} (H - h)((ψ(x - h) - (x - h)) + (ψ(x) - x) - (ψ(h) - h))`, which is about
`H² (ψ(x) - x)`. So this hypothesis alone also asks for some control of `ψ(x) - x`. Under RH, which
the backbone assumes, that part is `O(H² √x log² x) = o(H x log x)` for `H ≤ x^θ`, `θ < 1/2`, so
there it is equivalent to the averaged prime-pair estimate. -/
def AvgPairHyp (η : ℝ) : Prop :=
  ∀ ε > 0, ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ (x : ℝ) ^ (η / (1 + η)) →
    |∑ h ∈ Ico 1 H, ((H : ℝ) - h) * centeredErr x h| ≤ ε * H * x * Real.log x

/-- STATEMENT of run 1's derived link (from L2, Goldston–Montgomery 1987, and L5): the
prime-pair hypothesis gives `F ≈ 1` on `[1, 1+η']` for every `η' < η`. Proved for `0 < η < 1` in
run 62 (`avgPairImpliesFNearOne_holds`, `SVAssembly.lean`); `AvgPairHyp η` itself is open. -/
def AvgPairImpliesFNearOneStatement (η : ℝ) : Prop :=
  AvgPairHyp η → ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η')

end MPCClean

#print axioms MPCClean.singSeries_zero
#print axioms MPCClean.singSeries_odd
