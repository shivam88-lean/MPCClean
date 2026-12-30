import Mathlib
import MPCClean.EdgeWindows
import MPCClean.ContVarSmall
import MPCClean.DiscreteToCont
import MPCClean.ConverseBackbone

/-!
# Angle 16 (run 65): `GMDirectStatement` split along Goldston's Theorem 7

Run 64 reduced the converse of the backbone to one stated input, `GMDirectStatement`
(`ConverseBackbone.lean`): for `0 < η < 1`, under RH, `FNearOne 1 (1 + η)` gives `VarianceAsymp η'`
for every `η' ∈ (0, η)`. This file splits it into four links, proves two of them, and proves that
the four compose to `GMDirectStatement`.

Goldston's notes (arXiv math/0412313, §9), Theorem 7 part 1 (Goldston–Montgomery 1987): assume RH
and `0 < B₁ ≤ B₂ ≤ 1`. Then (9.1), `I(X, δ) ~ ½ δX² log(1/δ)`, holds uniformly for
`X^(-B₂) ≤ δ ≤ X^(-B₁)`, provided (9.2), `F(X, T) ~ (T/2π) log T`, holds uniformly for
`X^(B₁) (log X)^(-3) ≤ T ≤ X^(B₂) (log X)^3`. Here `F(X, T) = ∑_{0<γ,γ'≤T} X^(i(γ-γ')) w(γ - γ')`,
so `F(X, T) / ((T/2π) log T) = montgomeryF (Γ T) T (log X / log T)`.

The four links, for `η' < η'' < η` and `B₁ = 1/(1 + η'')`:

1. `thm7Hyp_of_fNearOne` (PROVED; RH enters only through the two inputs): `FNearOne 1 (1 + η)` and
   `F(α) = α + o(1)` uniformly on `[1/2, 1]` (`MontgomerySmallAlphaStatement`, a known theorem,
   stated in `PCCStatement.lean`) give `Thm7Hyp B₁ 1`, the hypothesis of Theorem 7 part 1
   with `B₂ = 1`, for every `B₁ > 1/(1 + η)`. Uniformity up to `α = 1` is needed, since the proof
   uses `α ∈ [1 - 3 log log X / log X, 1)`: Montgomery (1973) gives `[0, 1 - ε]` (Goldston's notes,
   eq. (4.10)); the range up to `1` is Goldston–Montgomery's, via a sieve bound for prime pairs
   (eq. (4.11)). The term `T^(-2α) log T` of Montgomery's theorem is `≤ T^(-1) log T` on `[1/2, 1]`.
   For `T` in that range, `α = log X / log T` lies in
   `[log X/(log X + 3 log log X), log X/(B₁ log X - 3 log log X)]`, inside `[1/2, 1 + η]` for large
   `X`, and `1 - α ≤ 3 log log X / log X` below `1`.
2. `GMThm7DirectStatement` (a STATEMENT of a known theorem, not proved here): Theorem 7 part 1,
   `RH → Thm7Hyp B₁ B₂ → RelVarAsympOn B₁ B₂`.
3. `SVRelToFixedStatement` (a STATEMENT, not in the sources in this form): under RH, (9.1) for
   `X^(-1) ≤ δ ≤ X^(-B₁)` gives `ContVarAsymp θ` for every `0 < θ < 1 - B₁`. Goldston cites
   Saffari–Vaughan for the passage from relative intervals `(x, x + δx]` to fixed ones `(x, x + h]`
   only on the full range `1 ≤ h ≤ X^(1-ε)` (eq. (9.3)); the restricted range is not in the sources.
   Run 69 proves it under RH (`svRelToFixed_of_window svWindow_holds`, `SVWindow.lean`).
   `ContVarAsymp θ` also asks for `(log X)⁻⁴ ≤ h < 1`, which holds with no hypothesis
   (`contVarAsymp_small`, `ContVarSmall.lean`).
4. `varianceAsymp_of_contVarAsymp` (continuous to discrete, PROVED, no hypothesis about `ζ`): for
   `0 < η < 1` and `η/(1 + η) ≤ θ`, `ContVarAsymp θ → VarianceAsymp η`. For integer `H`,
   `J(x, H) = ∑_{n<x} (ψ(n + H) - ψ(n) - H)²`, and `primeVar x H` differs from it only in at most
   `3H` edge windows, so by at most `3H (H (log(x + H) + 1))² = o(Hx log x)` for
   `H ≤ x^(η/(1+η))`, `η/(1 + η) < 1/2` (`abs_primeVar_sub_contVar_le`, `EdgeWindows.lean`).
   For `θ ≥ 1`, `ContVarAsymp θ` is false (for `h > X` the main term `hX log(X/h)` is negative),
   so the lemma is vacuous there; the composition uses it only with `θ < 1/2`.

`gmDirect_of_split` (PROVED): `GMThm7DirectStatement`, `SVRelToFixedStatement` and
`MontgomerySmallAlphaStatement` give `GMDirectStatement`. So, given those three stated inputs,
under RH, `FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`
(`avgPairHyp_of_fNearOne_split`).

Links 1, 2 and 4 are classical (Montgomery 1973; Goldston–Montgomery 1987), only formalized.
Link 3 is the Saffari–Vaughan (1977) technique on a range the sources do not state, so it was an
unverified input until run 69, which proves it under RH (`SVWindow.lean`). Run 65's review: under RH the range `θ < 1 - B₁` is the natural one for this
method (the part `y ≤ h^(1/(1-B₁))` must be bounded by Selberg's RH bound, which is small exactly
when `θ < 1 - B₁`). Nothing here bears on whether `AvgPairHyp η` (the core barrier) holds.
-/

open Finset Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## Link 4: continuous to discrete -/

/-- **Continuous to discrete**: for `0 < η < 1` and `η/(1 + η) ≤ θ`, with no hypothesis about `ζ`,
`ContVarAsymp θ → VarianceAsymp η`. The proof mirrors `contVar_int_bound` (`DiscreteToCont.lean`),
which runs the other way: the edge-window bound `abs_primeVar_sub_contVar_le` is symmetric. -/
theorem varianceAsymp_of_contVarAsymp {η θ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hθ : η / (1 + η) ≤ θ) (hC : ContVarAsymp θ) : VarianceAsymp η := by
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = η / (1 + η) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos hη0 (by linarith)
  have hβ1 : β < 1 / 2 := by
    rw [hβ, div_lt_iff₀ (show (0 : ℝ) < 1 + η by linarith)]
    linarith
  have hβθ : β ≤ θ := by rw [hβ]; exact hθ
  obtain ⟨X₀, hX₀⟩ := hC δ hδ
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow' (show (0 : ℝ) < 1 - 2 * β by linarith)).def
      (show (0 : ℝ) < δ / 12 by linarith))
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, max (max y₁ y₂) X₀ ≤ N₂ := exists_nat_ge _
  refine ⟨max N₂ 1, fun N hN H hH hHN => ?_⟩
  rw [← hβ] at hHN
  have hN' : max N₂ 1 ≤ N := hN
  simp only [max_le_iff] at hN'
  obtain ⟨hNN₂, hN1⟩ := hN'
  have hNr : max (max y₁ y₂) X₀ ≤ (N : ℝ) := le_trans hN₂ (by exact_mod_cast hNN₂)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNy₁ : y₁ ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNr
  have hNy₂ : y₂ ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNr
  have hNX₀ : X₀ ≤ (N : ℝ) := le_trans (le_max_right _ _) hNr
  have hL2 : 2 ≤ Real.log N := hy₂ N hNy₂
  have hlogN : Real.log N ≤ δ / 12 * (N : ℝ) ^ (1 - 2 * β) := by
    have h1 := hy₁ N hNy₁
    simp only [Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.log N by linarith),
      abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * β) by positivity)] at h1
    exact h1
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hβN : (N : ℝ) ^ β ≤ N := by
    have h1 : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    rwa [Real.rpow_one] at h1
  have hHN' : H ≤ N := by exact_mod_cast le_trans hHN hβN
  -- the continuous asymptotic at `X = N`, `h = H`
  have hlo : (Real.log (N : ℝ))⁻¹ ^ 4 ≤ (H : ℝ) := by
    have hi0 : 0 ≤ (Real.log (N : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
    have hi1 : (Real.log (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc (Real.log (N : ℝ))⁻¹ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hi0 hi1 4
      _ = 1 := one_pow 4
      _ ≤ H := hH1
  have hhi : (H : ℝ) ≤ (N : ℝ) ^ θ :=
    le_trans hHN (Real.rpow_le_rpow_of_exponent_le hN1r hβθ)
  have hCa := hX₀ (N : ℝ) hNX₀ (H : ℝ) hlo hhi
  -- the edge windows
  have hE := abs_primeVar_sub_contVar_le N H hH hHN'
  have hLNH : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log N + 1 := by
    have h1 : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log (2 * N) :=
      Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at h1
    have h2 := log_le_sub_one_of_pos' (by norm_num : (0 : ℝ) < 2)
    linarith
  have q1 : (H : ℝ) * (Real.log ((N + H : ℕ) : ℝ) + 1) ≤ H * (2 * Real.log N) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0
  have hLNH0 : 0 ≤ Real.log ((N + H : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have q2 : 0 ≤ (H : ℝ) * (Real.log ((N + H : ℕ) : ℝ) + 1) := mul_nonneg hH0 (by linarith)
  have q3 := mul_le_mul q1 q1 q2 (le_trans q2 q1)
  have q4 := mul_le_mul_of_nonneg_left q3 (show (0 : ℝ) ≤ 3 * H by positivity)
  have hprod : (N : ℝ) ^ β * (N : ℝ) ^ β * (N : ℝ) ^ (1 - 2 * β) = N := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
      show β + β + (1 - 2 * β) = (1 : ℝ) by ring, Real.rpow_one]
  have hHH : (H : ℝ) * H ≤ (N : ℝ) ^ β * (N : ℝ) ^ β :=
    mul_le_mul hHN hHN hH0 (by positivity)
  have q5 : (H : ℝ) * H * Real.log N ≤ δ / 12 * N := by
    calc (H : ℝ) * H * Real.log N
        ≤ (N : ℝ) ^ β * (N : ℝ) ^ β * (δ / 12 * (N : ℝ) ^ (1 - 2 * β)) :=
          mul_le_mul hHH hlogN (by linarith) (by positivity)
      _ = δ / 12 * ((N : ℝ) ^ β * (N : ℝ) ^ β * (N : ℝ) ^ (1 - 2 * β)) := by ring
      _ = δ / 12 * N := by rw [hprod]
  have q6 : (H : ℝ) * Real.log N * (12 * ((H : ℝ) * H * Real.log N))
      ≤ (H : ℝ) * Real.log N * (12 * (δ / 12 * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hH0 (by linarith))
  rw [hδdef] at hCa q6
  rw [abs_le] at hE hCa ⊢
  obtain ⟨hE1, hE2⟩ := hE
  obtain ⟨hC1, hC2⟩ := hCa
  constructor <;> linarith

/-! ## Link 1: the hypothesis of Theorem 7 part 1 from `FNearOne` and Montgomery's theorem -/

/-- The hypothesis of Goldston's Theorem 7 part 1 (his eq. (9.2) on his range): under the zero data,
`F(X, T) ~ (T/2π) log T` uniformly for `X^(B₁) (log X)^(-3) ≤ T ≤ X^(B₂) (log X)^3` as `X → ∞`,
where `F(X, T) / ((T/2π) log T) = montgomeryF (Γ T) T (log X / log T)`. -/
def Thm7Hyp (B₁ B₂ : ℝ) : Prop :=
  ∀ Γ : ℝ → Multiset ℝ, (∀ T, IsCriticalOrdinates T (Γ T)) →
    ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ T : ℝ,
      X ^ B₁ * (Real.log X)⁻¹ ^ 3 ≤ T → T ≤ X ^ B₂ * Real.log X ^ 3 →
        |montgomeryF (Γ T) T (Real.log X / Real.log T) - 1| ≤ ε

/-- Goldston's eq. (9.1) on the range of his Theorem 7 part 1:
`I(X, δ) = ½ δX² log(1/δ) + o(δX² log(1/δ))`, uniformly for `X^(-B₂) ≤ δ ≤ X^(-B₁)`. -/
def RelVarAsympOn (B₁ B₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ δ : ℝ, X ^ (-B₂) ≤ δ → δ ≤ X ^ (-B₁) →
    |relVar X δ - 1 / 2 * δ * X ^ 2 * Real.log (1 / δ)| ≤ ε * δ * X ^ 2 * Real.log (1 / δ)

/-- `log (X^B (log X)^(-3)) = B log X - 3 log log X`, as an inequality for `T` above it. -/
theorem log_ge_of_lower {X B T : ℝ} (hX : 0 < X) (hL : 0 < Real.log X)
    (hT : X ^ B * (Real.log X)⁻¹ ^ 3 ≤ T) :
    B * Real.log X - 3 * Real.log (Real.log X) ≤ Real.log T := by
  have hp : 0 < X ^ B * (Real.log X)⁻¹ ^ 3 :=
    mul_pos (Real.rpow_pos_of_pos hX B) (pow_pos (inv_pos.mpr hL) 3)
  have h1 := Real.log_le_log hp hT
  rw [Real.log_mul (Real.rpow_pos_of_pos hX B).ne' (pow_pos (inv_pos.mpr hL) 3).ne',
    Real.log_rpow hX, Real.log_pow, Real.log_inv] at h1
  push_cast at h1
  linarith

/-- `log (X^B (log X)^3) = B log X + 3 log log X`, as an inequality for `T` below it. -/
theorem log_le_of_upper {X B T : ℝ} (hX : 0 < X) (hL : 0 < Real.log X) (hT0 : 0 < T)
    (hT : T ≤ X ^ B * Real.log X ^ 3) :
    Real.log T ≤ B * Real.log X + 3 * Real.log (Real.log X) := by
  have h1 := Real.log_le_log hT0 hT
  rw [Real.log_mul (Real.rpow_pos_of_pos hX B).ne' (pow_pos hL 3).ne', Real.log_rpow hX,
    Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **The hypothesis of Theorem 7 part 1 with `B₂ = 1`, from `F ≈ 1` past `1` and Montgomery's
theorem**: for `η > 0` and `B₁ > 1/(1 + η)`, under RH, `MontgomerySmallAlphaStatement` and
`FNearOne 1 (1 + η)` give `Thm7Hyp B₁ 1`. -/
theorem thm7Hyp_of_fNearOne (hM : MontgomerySmallAlphaStatement) {η B₁ : ℝ} (hη : 0 < η)
    (hB₁ : 1 / (1 + η) < B₁) (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    Thm7Hyp B₁ 1 := by
  intro Γ hΓ ε hε
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hB₁0 : 0 < B₁ := lt_trans (div_pos one_pos h1η) hB₁
  have hκ : 1 < B₁ * (1 + η) := by
    have h := (div_lt_iff₀ h1η).mp hB₁
    linarith
  obtain ⟨T₁, hT₁⟩ := hF hRH Γ hΓ ε hε
  obtain ⟨T₂, hT₂⟩ := hM (1 / 2) (by norm_num) hRH Γ hΓ (ε / 2) (by linarith)
  obtain ⟨T₀, hT₀def⟩ : ∃ T₀ : ℝ, T₀ = max (max T₁ T₂) 1 := ⟨_, rfl⟩
  have hT₀1 : 1 ≤ T₀ := by rw [hT₀def]; exact le_max_right _ _
  have hT₀pos : 0 < T₀ := by linarith
  have hT₁T₀ : T₁ ≤ T₀ := by rw [hT₀def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₂T₀ : T₂ ≤ T₀ := by rw [hT₀def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  -- the constant `c` in `log log X ≤ c log X`
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = (B₁ * (1 + η) - 1) / (3 * (1 + η)) := ⟨_, rfl⟩
  have hk : 0 < k := by rw [hkdef]; exact div_pos (by linarith) (by linarith)
  have hne : 3 * (1 + η) ≠ 0 := by
    have : (0 : ℝ) < 3 * (1 + η) := by linarith
    exact this.ne'
  have hk3 : 3 * (1 + η) * k = B₁ * (1 + η) - 1 := by
    rw [hkdef]
    exact mul_div_cancel₀ _ hne
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min k (ε / 6)) (min (1 / 3) (B₁ / 6)) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact lt_min (lt_min hk (by linarith)) (lt_min (by norm_num) (by linarith))
  have hc1 : c ≤ k := by rw [hcdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2 : c ≤ ε / 6 := by rw [hcdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hc3 : c ≤ 1 / 3 := by rw [hcdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hc4 : c ≤ B₁ / 6 := by rw [hcdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- large `X`
  have hB2 : (0 : ℝ) < B₁ / 2 := by linarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (isLittleO_log_log_log.def hc)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.const_mul_atTop hB2).eventually (eventually_ge_atTop (Real.log T₀)))
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max (max X₁ X₂) (max X₃ 1), ?_⟩
  intro X hX T hTlo hThi
  have hX' : max (max X₁ X₂) (max X₃ 1) ≤ X := hX
  simp only [max_le_iff] at hX'
  obtain ⟨⟨hXX₁, hXX₂⟩, hXX₃, hX1⟩ := hX'
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := hX₃ X hXX₃
  have hLpos : 0 < Real.log X := by linarith
  have hl0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL1
  have hll : Real.log (Real.log X) ≤ c * Real.log X := by
    have h1 := hX₁ X hXX₁
    simp only [Real.norm_eq_abs] at h1
    rw [abs_of_pos hLpos] at h1
    exact le_trans (le_abs_self _) h1
  have hLT₀ : Real.log T₀ ≤ B₁ / 2 * Real.log X := hX₂ X hXX₂
  -- consequences of `c`
  have hlk : Real.log (Real.log X) ≤ k * Real.log X :=
    le_trans hll (mul_le_mul_of_nonneg_right hc1 hLpos.le)
  have hlε : Real.log (Real.log X) ≤ ε / 6 * Real.log X :=
    le_trans hll (mul_le_mul_of_nonneg_right hc2 hLpos.le)
  have hl3 : Real.log (Real.log X) ≤ 1 / 3 * Real.log X :=
    le_trans hll (mul_le_mul_of_nonneg_right hc3 hLpos.le)
  have hlB : Real.log (Real.log X) ≤ B₁ / 6 * Real.log X :=
    le_trans hll (mul_le_mul_of_nonneg_right hc4 hLpos.le)
  -- bounds on `log T`
  have hlop : 0 < X ^ B₁ * (Real.log X)⁻¹ ^ 3 :=
    mul_pos (Real.rpow_pos_of_pos hXpos B₁) (pow_pos (inv_pos.mpr hLpos) 3)
  have hTpos : 0 < T := lt_of_lt_of_le hlop hTlo
  have hlT1 := log_ge_of_lower hXpos hLpos hTlo
  have hlT2 := log_le_of_upper hXpos hLpos hTpos hThi
  have hlT3 : B₁ / 2 * Real.log X ≤ Real.log T := by linarith
  have hlogTpos : 0 < Real.log T := by
    have : 0 < B₁ / 2 * Real.log X := mul_pos hB2 hLpos
    linarith
  have hTT₀ : T₀ ≤ T := by
    rw [← Real.log_le_log_iff hT₀pos hTpos]
    linarith
  by_cases hα : 1 ≤ Real.log X / Real.log T
  · -- `α ∈ [1, 1 + η]`: `FNearOne`
    have hαη : Real.log X / Real.log T ≤ 1 + η := by
      rw [div_le_iff₀ hlogTpos]
      have h2 : 3 * (1 + η) * Real.log (Real.log X) ≤ (B₁ * (1 + η) - 1) * Real.log X := by
        calc 3 * (1 + η) * Real.log (Real.log X)
            ≤ 3 * (1 + η) * (k * Real.log X) :=
              mul_le_mul_of_nonneg_left hlk (by linarith)
          _ = (3 * (1 + η) * k) * Real.log X := by ring
          _ = (B₁ * (1 + η) - 1) * Real.log X := by rw [hk3]
      calc Real.log X
          = (B₁ * (1 + η)) * Real.log X - (B₁ * (1 + η) - 1) * Real.log X := by ring
        _ ≤ (B₁ * (1 + η)) * Real.log X - 3 * (1 + η) * Real.log (Real.log X) :=
            sub_le_sub_left h2 _
        _ = (1 + η) * (B₁ * Real.log X - 3 * Real.log (Real.log X)) := by ring
        _ ≤ (1 + η) * Real.log T := mul_le_mul_of_nonneg_left hlT1 h1η.le
    exact hT₁ T (le_trans hT₁T₀ hTT₀) _ ⟨hα, hαη⟩
  · -- `α ∈ [1/2, 1)`: Montgomery's theorem, and `α` is close to `1`
    push_neg at hα
    have hLT : Real.log X < Real.log T := (div_lt_one hlogTpos).mp hα
    have hαhalf : 1 / 2 ≤ Real.log X / Real.log T := by
      rw [le_div_iff₀ hlogTpos]
      linarith
    have hα1 : 1 - ε / 2 ≤ Real.log X / Real.log T := by
      rw [le_div_iff₀ hlogTpos]
      have h1 : ε / 2 * Real.log X ≤ ε / 2 * Real.log T :=
        mul_le_mul_of_nonneg_left hLT.le (by linarith)
      have e : (1 - ε / 2) * Real.log T = Real.log T - ε / 2 * Real.log T := by ring
      rw [e]
      linarith
    have hMo := hT₂ T (le_trans hT₂T₀ hTT₀) _ ⟨hαhalf, hα.le⟩
    have hsplit : montgomeryF (Γ T) T (Real.log X / Real.log T) - 1
        = (montgomeryF (Γ T) T (Real.log X / Real.log T) - Real.log X / Real.log T)
          + (Real.log X / Real.log T - 1) := by ring
    rw [hsplit]
    have hd : |Real.log X / Real.log T - 1| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(montgomeryF (Γ T) T (Real.log X / Real.log T) - Real.log X / Real.log T)
          + (Real.log X / Real.log T - 1)|
        ≤ |montgomeryF (Γ T) T (Real.log X / Real.log T) - Real.log X / Real.log T|
          + |Real.log X / Real.log T - 1| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hMo hd
      _ = ε := by ring

/-! ## Links 2 and 3: the stated classical inputs -/

/-- STATEMENT of a known theorem, not proved here: Goldston's notes (arXiv math/0412313),
Theorem 7 part 1 (Goldston–Montgomery 1987). Assume RH and `0 < B₁ ≤ B₂ ≤ 1`. If (9.2) holds
uniformly for `X^(B₁) (log X)^(-3) ≤ T ≤ X^(B₂) (log X)^3` (`Thm7Hyp B₁ B₂`), then (9.1) holds
uniformly for `X^(-B₂) ≤ δ ≤ X^(-B₁)` (`RelVarAsympOn B₁ B₂`). The notes sketch the proof (their
(9.9)) and send the details to Goldston–Montgomery (1987); this Lean form was checked against the
notes, not against the 1987 paper. In the notes the `X` of `F(X, T)` and of the `T`-range is the
`X` of `I(X, δ)`. -/
def GMThm7DirectStatement : Prop :=
  ∀ B₁ B₂ : ℝ, 0 < B₁ → B₁ ≤ B₂ → B₂ ≤ 1 → RiemannHypothesis → Thm7Hyp B₁ B₂ →
    RelVarAsympOn B₁ B₂

/-- STATEMENT, not proved in this file and not in the sources in this form (proved under RH in run 69:
`svRelToFixed_of_window svWindow_holds`, `SVWindow.lean`): the Saffari–Vaughan passage
from relative to fixed intervals on a restricted range. Under RH, for `0 < B₁ < 1`, (9.1) uniformly
for `X^(-1) ≤ δ ≤ X^(-B₁)` gives `ContVarAsymp θ` for every `0 < θ < 1 - B₁`. Goldston's notes
cite Saffari–Vaughan (1977) for (9.1) ⇒ (9.3) only on the full range `1 ≤ h ≤ X^(1-ε)`. Run 64's
reviewer sketched the restricted form: average `J(X, h)` over `h ∈ [h₀, (1 + λ)h₀]` as a transform
of `I(Y, δ)`, bound `J(X, k) ≪ kX log X` pointwise by averaging, unsmooth by Cauchy–Schwarz with
`λ → 0` slowly. The part `(log X)⁻⁴ ≤ h < 1` of `ContVarAsymp θ` holds with no hypothesis
(`contVarAsymp_small`). -/
def SVRelToFixedStatement : Prop :=
  ∀ B₁ : ℝ, 0 < B₁ → B₁ < 1 → RiemannHypothesis → RelVarAsympOn B₁ 1 →
    ∀ θ : ℝ, 0 < θ → θ < 1 - B₁ → ContVarAsymp θ

/-! ## The composition -/

/-- `t/(1 + t) = 1 - 1/(1 + t)` for `t > -1`. -/
theorem div_one_add_eq {t : ℝ} (ht : 0 < 1 + t) : t / (1 + t) = 1 - 1 / (1 + t) := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq ht.ne']
  ring

/-- **The split composes**: `GMThm7DirectStatement`, `SVRelToFixedStatement` and
`MontgomerySmallAlphaStatement` give `GMDirectStatement`. With `η'' = (η' + η)/2` and
`B₁ = 1/(1 + η'')`: `thm7Hyp_of_fNearOne`, then Theorem 7 part 1 with `B₂ = 1`, then the
Saffari–Vaughan step with `θ = η'/(1 + η') < 1 - B₁`, then `varianceAsymp_of_contVarAsymp`. -/
theorem gmDirect_of_split (hT7 : GMThm7DirectStatement) (hSV : SVRelToFixedStatement)
    (hM : MontgomerySmallAlphaStatement) : GMDirectStatement := by
  intro η hη0 hη1 hRH hF η' hη'
  obtain ⟨hη'0, hη'η⟩ := hη'
  obtain ⟨η₂, hη₂def⟩ : ∃ η₂ : ℝ, η₂ = (η' + η) / 2 := ⟨_, rfl⟩
  have hη₂a : η' < η₂ := by rw [hη₂def]; linarith
  have hη₂b : η₂ < η := by rw [hη₂def]; linarith
  have h1η₂ : (0 : ℝ) < 1 + η₂ := by linarith
  have h1η' : (0 : ℝ) < 1 + η' := by linarith
  obtain ⟨B₁, hB₁def⟩ : ∃ B₁ : ℝ, B₁ = 1 / (1 + η₂) := ⟨_, rfl⟩
  have hB₁0 : 0 < B₁ := by rw [hB₁def]; exact div_pos one_pos h1η₂
  have hB₁lt : 1 / (1 + η) < B₁ := by
    rw [hB₁def]
    exact one_div_lt_one_div_of_lt h1η₂ (by linarith)
  have hB₁1 : B₁ < 1 := by
    rw [hB₁def, div_lt_one h1η₂]
    linarith
  have hH : Thm7Hyp B₁ 1 := thm7Hyp_of_fNearOne hM hη0 hB₁lt hRH hF
  have hR : RelVarAsympOn B₁ 1 := hT7 B₁ 1 hB₁0 hB₁1.le le_rfl hRH hH
  have hθ0 : 0 < η' / (1 + η') := div_pos hη'0 h1η'
  have hθ : η' / (1 + η') < 1 - B₁ := by
    rw [div_one_add_eq h1η', hB₁def]
    have := one_div_lt_one_div_of_lt h1η' (show 1 + η' < 1 + η₂ by linarith)
    linarith
  have hC : ContVarAsymp (η' / (1 + η')) := hSV B₁ hB₁0 hB₁1 hRH hR _ hθ0 hθ
  exact varianceAsymp_of_contVarAsymp hη'0 (lt_trans hη'η hη1) le_rfl hC

/-- **The converse of the backbone from the split**: given `GMThm7DirectStatement`,
`SVRelToFixedStatement` and `MontgomerySmallAlphaStatement`, for `0 < η < 1`, under RH,
`FNearOne 1 (1 + η)` gives `AvgPairHyp η'` for every `η' ∈ (0, η)`. -/
theorem avgPairHyp_of_fNearOne_split (hT7 : GMThm7DirectStatement)
    (hSV : SVRelToFixedStatement) (hM : MontgomerySmallAlphaStatement) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (hRH : RiemannHypothesis) (hF : FNearOne 1 (1 + η)) :
    ∀ η' ∈ Set.Ioo 0 η, AvgPairHyp η' :=
  avgPairHyp_of_fNearOne (gmDirect_of_split hT7 hSV hM) hη0 hη1 hRH hF

end MPCClean

#print axioms MPCClean.varianceAsymp_of_contVarAsymp
#print axioms MPCClean.log_ge_of_lower
#print axioms MPCClean.log_le_of_upper
#print axioms MPCClean.thm7Hyp_of_fNearOne
#print axioms MPCClean.div_one_add_eq
#print axioms MPCClean.gmDirect_of_split
#print axioms MPCClean.avgPairHyp_of_fNearOne_split
