import Mathlib

/-!
# The support-2 Fejér kernel `K₂` and the Alternative Hypothesis (angle 8)

Run 4 of the checkpoint log reduced "refute AH" to one number. With
`K₂(u) = 2 (sin 2πu / 2πu)²`, whose Fourier transform is `(1 - |α|/2)₊` on `[-2, 2]`,
Montgomery's theorem plus positivity give, under RH, `∫₁² (2 - α) F(α) dα ≥ 1/3 - o(1)`;
AH with simple zeros (`P₀ = 1`) gives exactly `1/3`, and `1/3 + 2(P₀ - 1)` in general (multiple
or nearly coincident zeros, arXiv 2508.10857, eq. (2.14)); PCC gives `1/2`.

This file checks the finite, configuration-level facts behind that statement:

* `pair_sum_ge_diag`: for any kernel `g ≥ 0`, `∑_{i,j} g(x_i - x_j) ≥ n · g(0)`
  (the positivity step: off-diagonal pairs contribute `≥ 0`).
* `K2_half_int`: `K₂` vanishes on `½ℤ \ {0}`.
* `K2_pair_sum_halfInt`: for distinct points whose differences all lie in `½ℤ`,
  `∑_{i,j} K₂(x_i - x_j) = 2n` exactly: such configurations attain the positivity bound.
  Distinctness matters: a point of multiplicity `m` adds `2m(m - 1)` to the diagonal, which is
  why AH with multiple zeros gives `1/3 + 2(P₀ - 1)` rather than `1/3` (run 5).
* `K2_weighted_pair_sum_ge`: the bound survives Montgomery's weight `0 ≤ w ≤ 1`, `w(0) = 1`.

The Fourier side (that the pair sum equals `N(T)·∫ F(α) K̂₂(α) dα` up to `o(N(T))`) is
Montgomery's explicit-formula argument and is not formalized here.
-/

namespace MPCClean

open Real

/-- The support-2 Fejér kernel `K₂(u) = 2 · sinc(2πu)²`, so `K₂(0) = 2` and
`K₂(u) = 2 (sin 2πu / 2πu)²` for `u ≠ 0`. -/
noncomputable def K2 (u : ℝ) : ℝ := 2 * (Real.sinc (2 * π * u)) ^ 2

theorem K2_nonneg (u : ℝ) : 0 ≤ K2 u := by
  unfold K2
  positivity

theorem K2_zero : K2 0 = 2 := by
  simp [K2]

theorem K2_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    K2 u = 2 * (Real.sin (2 * π * u) / (2 * π * u)) ^ 2 := by
  unfold K2
  rw [Real.sinc_of_ne_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu

/-- `K₂` vanishes at every nonzero half-integer. -/
theorem K2_half_int {k : ℤ} (hk : k ≠ 0) : K2 ((k : ℝ) / 2) = 0 := by
  unfold K2
  have hx : 2 * π * ((k : ℝ) / 2) = (k : ℝ) * π := by ring
  have hne : (k : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  rw [hx, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi]
  simp

/-- Positivity: for any kernel `g ≥ 0`, the pair sum over a finite configuration is at least
its diagonal part `n · g 0`. -/
theorem pair_sum_ge_diag {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (n : ℝ) * g 0 ≤ ∑ i, ∑ j, g (x i - x j) := by
  have hrow : ∀ i, g 0 ≤ ∑ j, g (x i - x j) := by
    intro i
    have h := Finset.single_le_sum (f := fun j => g (x i - x j))
      (fun j _ => hg (x i - x j)) (Finset.mem_univ i)
    simpa using h
  calc (n : ℝ) * g 0 = ∑ _i : Fin n, g 0 := by simp
    _ ≤ ∑ i, ∑ j, g (x i - x j) := Finset.sum_le_sum (fun i _ => hrow i)

/-- The `K₂` pair sum of any finite configuration is at least `2n`. -/
theorem K2_pair_sum_ge {n : ℕ} (x : Fin n → ℝ) :
    2 * (n : ℝ) ≤ ∑ i, ∑ j, K2 (x i - x j) := by
  have h := pair_sum_ge_diag x K2 K2_nonneg
  rw [K2_zero] at h
  linarith

/-- With Montgomery's weight (any `w ≥ 0` with `w 0 = 1`) and any scale `L`, the pair sum
`∑_{i,j} K₂(L (x_i - x_j)) w(x_i - x_j)` is still at least `2n`. -/
theorem K2_weighted_pair_sum_ge {n : ℕ} (x : Fin n → ℝ) (L : ℝ) (w : ℝ → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hw0 : w 0 = 1) :
    2 * (n : ℝ) ≤ ∑ i, ∑ j, K2 (L * (x i - x j)) * w (x i - x j) := by
  have h := pair_sum_ge_diag x (fun u => K2 (L * u) * w u)
    (fun u => mul_nonneg (K2_nonneg _) (hw u))
  simp only [mul_zero, K2_zero, hw0, mul_one] at h
  linarith

/-- AH configurations attain the bound: if the points are distinct and every difference lies in
`½ℤ`, the `K₂` pair sum is exactly its diagonal, `2n`. -/
theorem K2_pair_sum_halfInt {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (hhalf : ∀ i j, ∃ k : ℤ, x i - x j = (k : ℝ) / 2) :
    ∑ i, ∑ j, K2 (x i - x j) = 2 * n := by
  have hrow : ∀ i, ∑ j, K2 (x i - x j) = 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [sub_self, K2_zero]
    · intro j _ hji
      obtain ⟨k, hk⟩ := hhalf i j
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hji
        apply hx
        have h0 : x i - x j = 0 := by
          rw [hk]
          simp
        linarith
      rw [hk, K2_half_int hk0]
    · intro h
      exact absurd (Finset.mem_univ i) h
  calc ∑ i, ∑ j, K2 (x i - x j) = ∑ _i : Fin n, (2 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hrow i)
    _ = 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end MPCClean

#print axioms MPCClean.K2_half_int
#print axioms MPCClean.pair_sum_ge_diag
#print axioms MPCClean.K2_pair_sum_ge
#print axioms MPCClean.K2_weighted_pair_sum_ge
#print axioms MPCClean.K2_pair_sum_halfInt
