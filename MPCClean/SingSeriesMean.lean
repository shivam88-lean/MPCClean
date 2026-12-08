import MPCClean.Diagonal

/-!
# The singular series has bounded mean (run 13, angle 13 step 3)

This file proves `SingSeriesMeanStatement` (`Backbone.lean`):
`∑_{1≤h<H} |𝔖(h)| ≤ C H` for every `H ≥ 1`, with the explicit constant
`C = 2 |C₂| exp(∑_{n≥0} 3/n²)` (`C₂ = twinConst`; the `n = 0` term is `3/0 = 0` in Lean).

Proof (a standard elementary argument for a multiplicative function, written out here; not
copied from a specific source). Write `P(h)` for the odd prime factors of `h` and `g(p) = 1/(p - 2)`.

1. `|𝔖(h)| ≤ 2 |C₂| ∏_{p ∈ P(h)} (1 + g(p))`, since `(p - 1)/(p - 2) = 1 + g(p)` and `𝔖(h) = 0` for
   `h` odd (`abs_singSeries_le`).
2. `∏_{p ∈ P}(1 + g(p)) = ∑_{t ⊆ P} ∏_{p ∈ t} g(p)` (`prod_one_add_powerset`).
3. For `h < H` every `t ⊆ P(h)` lies in the odd primes below `H`, `Q_H`. Swapping the sums,
   `∑_{1≤h<H} ∏_{P(h)}(1 + g) = ∑_{t ⊆ Q_H} (∏_t g) · #{1 ≤ h < H : t ⊆ P(h)}`.
4. `t ⊆ P(h)` forces `d_t = ∏_{p∈t} p ∣ h`, so the count is at most `H/d_t` (`card_multiples_le`).
5. `∑_{t ⊆ Q_H} ∏_{p∈t} g(p)/p = ∏_{p ∈ Q_H} (1 + g(p)/p) ≤ exp(∑_p g(p)/p)`, and
   `g(p)/p = 1/(p(p - 2)) ≤ 3/p²` for `p ≥ 3`.

The bound holds for whatever real number `twinConst` is, so it does not use `TwinConst.lean`.

With this, the conditional backbone needs two named inputs, `SingSeriesAvgStatement` and
`GoldstonMontgomeryStatement`, plus RH (inside `FNearOne`) and the open hypothesis
`AvgPairHyp η` (`fNearOne_of_avgPair_two`). Runs 14–16 replace the first by its weak form and prove
that (`fNearOne_of_avgPair_one` in `SingSeriesAvgWeak.lean`). Nothing here is new mathematics.
-/

open Finset

namespace MPCClean

/-- The odd prime factors of `h`. -/
def oddPrimeFactors (h : ℕ) : Finset ℕ := h.primeFactors.filter (fun p => 2 < p)

/-- The odd primes below `H`. -/
def oddPrimesBelow (H : ℕ) : Finset ℕ := (Finset.range H).filter (fun p => p.Prime ∧ 2 < p)

/-- `g(p) = 1/(p - 2)`. -/
noncomputable def ssg (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

theorem sub_two_pos {p : ℕ} (hp : 2 < p) : (0 : ℝ) < (p : ℝ) - 2 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  linarith

theorem ssg_pos {p : ℕ} (hp : 2 < p) : 0 < ssg p := by
  unfold ssg
  exact one_div_pos.mpr (sub_two_pos hp)

/-- `(p - 1)/(p - 2) = 1 + 1/(p - 2)` for `p > 2`. -/
theorem oddFactor_eq {p : ℕ} (hp : 2 < p) :
    ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + ssg p := by
  unfold ssg
  have hne : (p : ℝ) - 2 ≠ 0 := (sub_two_pos hp).ne'
  first
    | (rw [one_add_div hne]; ring)
    | (field_simp; ring)
    | field_simp

theorem prod_oddFactor_nonneg (h : ℕ) :
    0 ≤ ∏ p ∈ oddPrimeFactors h, (1 + ssg p) := by
  apply Finset.prod_nonneg
  intro p hp
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2
  have h3 := ssg_pos h2
  linarith

/-- Step 1: `|𝔖(h)| ≤ 2 |C₂| ∏_{p ∈ P(h)} (1 + 1/(p - 2))`. -/
theorem abs_singSeries_le (h : ℕ) :
    |singSeries h| ≤ 2 * |twinConst| * ∏ p ∈ oddPrimeFactors h, (1 + ssg p) := by
  have hP := prod_oddFactor_nonneg h
  have hR : 0 ≤ 2 * |twinConst| * ∏ p ∈ oddPrimeFactors h, (1 + ssg p) :=
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hP
  unfold singSeries
  split_ifs with hh
  · rw [abs_zero]
    exact hR
  · have he : ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        = ∏ p ∈ oddPrimeFactors h, (1 + ssg p) :=
      Finset.prod_congr rfl (fun p hp => oddFactor_eq (Finset.mem_filter.mp hp).2)
    exact le_of_eq (by rw [he, abs_mul, abs_mul, abs_two, abs_of_nonneg hP])

/-- Step 2: `∏_{p∈s} (1 + f(p)) = ∑_{t ⊆ s} ∏_{p∈t} f(p)`. -/
theorem prod_one_add_powerset (s : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ s, (1 + f p) = ∑ t ∈ s.powerset, ∏ p ∈ t, f p := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha, add_mul, one_mul,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_insert (fun hat => ha (Finset.mem_powerset.mp ht hat))]

theorem oddPrimeFactors_subset {h H : ℕ} (hh : h ∈ Ico 1 H) :
    oddPrimeFactors h ⊆ oddPrimesBelow H := by
  intro p hp
  unfold oddPrimeFactors at hp
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpr, hdvd, _⟩, h2⟩ := hp
  rw [Finset.mem_Ico] at hh
  unfold oddPrimesBelow
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hpr, h2⟩
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Step 3, for one `h`: the subsets of `P(h)` are the subsets of `Q_H` contained in `P(h)`. -/
theorem sum_powerset_oddPrimeFactors {h H : ℕ} (hh : h ∈ Ico 1 H) (G : Finset ℕ → ℝ) :
    ∑ t ∈ (oddPrimeFactors h).powerset, G t
      = ∑ t ∈ (oddPrimesBelow H).powerset, if t ⊆ oddPrimeFactors h then G t else 0 := by
  have hset : (oddPrimeFactors h).powerset
      = (oddPrimesBelow H).powerset.filter (fun t => t ⊆ oddPrimeFactors h) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro ht
      exact ⟨ht.trans (oddPrimeFactors_subset hh), ht⟩
    · intro ht
      exact ht.2
  rw [hset, Finset.sum_filter]

/-- Step 4: there are at most `H/d` multiples of `d` in `(0, H]`. -/
theorem card_multiples_le (H d : ℕ) (hd : 0 < d) :
    ((Ioc 0 H).filter (fun h => d ∣ h)).card ≤ H / d := by
  have hsub : (Ioc 0 H).filter (fun h => d ∣ h) ⊆ (Ioc 0 (H / d)).image (fun k => d * k) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Ioc] at hh
    obtain ⟨⟨h0, hH⟩, hdh⟩ := hh
    rw [Finset.mem_image]
    refine ⟨h / d, ?_, Nat.mul_div_cancel' hdh⟩
    rw [Finset.mem_Ioc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd h0 hdh) hd
    · exact Nat.div_le_div_right hH
  calc ((Ioc 0 H).filter (fun h => d ∣ h)).card
      ≤ ((Ioc 0 (H / d)).image (fun k => d * k)).card := Finset.card_le_card hsub
    _ ≤ (Ioc 0 (H / d)).card := Finset.card_image_le
    _ = H / d := by simp

/-- Step 4: `#{1 ≤ h < H : t ⊆ P(h)} ≤ H / ∏_{p∈t} p` for a set `t` of primes. -/
theorem card_filter_subset_le (H : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (((Ico 1 H).filter (fun h => t ⊆ oddPrimeFactors h)).card : ℝ)
      ≤ (H : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := by
  have hd : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (ht p hp).pos)
  have hsub : (Ico 1 H).filter (fun h => t ⊆ oddPrimeFactors h)
      ⊆ (Ioc 0 H).filter (fun h => (∏ p ∈ t, p) ∣ h) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Ico] at hh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (ht p hp).prime
    · intro p hp
      have hp' := h3 hp
      unfold oddPrimeFactors at hp'
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp'
      exact hp'.1.2.1
  have h1 := Finset.card_le_card hsub
  have h2 := card_multiples_le H (∏ p ∈ t, p) hd
  have h12 := h1.trans h2
  calc (((Ico 1 H).filter (fun h => t ⊆ oddPrimeFactors h)).card : ℝ)
      ≤ ((H / ∏ p ∈ t, p : ℕ) : ℝ) := by exact_mod_cast h12
    _ ≤ (H : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := Nat.cast_div_le

/-- Steps 3–4 for one `t`. -/
theorem inner_le (H : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    ∑ h ∈ Ico 1 H, (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0)
      ≤ (H : ℝ) * ∏ p ∈ t, (ssg p / p) := by
  have hG : 0 ≤ ∏ p ∈ t, ssg p :=
    Finset.prod_nonneg (fun p hp => (ssg_pos (ht p hp).2).le)
  have hcard := card_filter_subset_le H t (fun p hp => (ht p hp).1)
  calc ∑ h ∈ Ico 1 H, (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0)
      = ∑ h ∈ (Ico 1 H).filter (fun h => t ⊆ oddPrimeFactors h), ∏ p ∈ t, ssg p := by
        rw [Finset.sum_filter]
    _ = (((Ico 1 H).filter (fun h => t ⊆ oddPrimeFactors h)).card : ℝ) * ∏ p ∈ t, ssg p := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((H : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) * ∏ p ∈ t, ssg p :=
        mul_le_mul_of_nonneg_right hcard hG
    _ = (H : ℝ) * ∏ p ∈ t, (ssg p / p) := by
        rw [Finset.prod_div_distrib, Nat.cast_prod]
        ring

/-- Steps 1–4 combined: `∑_{1≤h<H} ∏_{P(h)} (1 + g) ≤ H ∏_{p ∈ Q_H} (1 + g(p)/p)`. -/
theorem sum_prod_oddFactor_le (H : ℕ) :
    ∑ h ∈ Ico 1 H, ∏ p ∈ oddPrimeFactors h, (1 + ssg p)
      ≤ (H : ℝ) * ∏ p ∈ oddPrimesBelow H, (1 + ssg p / p) := by
  have hQ : ∀ t ∈ (oddPrimesBelow H).powerset, ∀ p ∈ t, p.Prime ∧ 2 < p := by
    intro t ht p hp
    rw [Finset.mem_powerset] at ht
    have hp' := ht hp
    unfold oddPrimesBelow at hp'
    rw [Finset.mem_filter] at hp'
    exact hp'.2
  calc ∑ h ∈ Ico 1 H, ∏ p ∈ oddPrimeFactors h, (1 + ssg p)
      = ∑ h ∈ Ico 1 H, ∑ t ∈ (oddPrimesBelow H).powerset,
          (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [prod_one_add_powerset]
        exact sum_powerset_oddPrimeFactors hh _
    _ = ∑ t ∈ (oddPrimesBelow H).powerset, ∑ h ∈ Ico 1 H,
          (if t ⊆ oddPrimeFactors h then ∏ p ∈ t, ssg p else 0) := Finset.sum_comm
    _ ≤ ∑ t ∈ (oddPrimesBelow H).powerset, (H : ℝ) * ∏ p ∈ t, (ssg p / p) := by
        apply Finset.sum_le_sum
        intro t ht
        exact inner_le H t (hQ t ht)
    _ = (H : ℝ) * ∑ t ∈ (oddPrimesBelow H).powerset, ∏ p ∈ t, (ssg p / p) := by
        rw [Finset.mul_sum]
    _ = (H : ℝ) * ∏ p ∈ oddPrimesBelow H, (1 + ssg p / p) := by
        rw [prod_one_add_powerset]

/-- `g(p)/p = 1/(p(p - 2)) ≤ 3/p²` for `p ≥ 3`. -/
theorem ssg_div_le {p : ℕ} (hp : 2 < p) : ssg p / p ≤ 3 * (1 / (p : ℝ) ^ 2) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have e1 : ssg p / p = 1 / (((p : ℝ) - 2) * p) := by
    unfold ssg
    rw [div_div]
  have e2 : 3 * (1 / (p : ℝ) ^ 2) = 1 / ((p : ℝ) ^ 2 / 3) := by
    rw [one_div_div]
    ring
  rw [e1, e2]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ p - 3)]

/-- `∏ f ≤ ∏ g` when `0 ≤ f ≤ g` on `s` (by induction; Mathlib's `Finset.prod_le_prod` is now
the ordered-monoid version). -/
theorem prod_le_prod_of_nonneg (s : Finset ℕ) (f g : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert h0 h1
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih h0 h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h0 a (Finset.mem_insert_self a s)
    have hfga := h1 a (Finset.mem_insert_self a s)
    have hf : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hfg := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := hfa.trans hfga
    nlinarith [mul_le_mul_of_nonneg_left hfg hga, mul_le_mul_of_nonneg_right hfga hf]

/-- Step 5: `∏_{p ∈ Q_H} (1 + g(p)/p) ≤ exp(∑_n 3/n²)`. -/
theorem prod_one_add_le_exp (H : ℕ) :
    ∏ p ∈ oddPrimesBelow H, (1 + ssg p / p)
      ≤ Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2)) := by
  have h2 : ∀ p ∈ oddPrimesBelow H, 2 < p := by
    intro p hp
    unfold oddPrimesBelow at hp
    rw [Finset.mem_filter] at hp
    exact hp.2.2
  have hx0 : ∀ p ∈ oddPrimesBelow H, 0 ≤ ssg p / p :=
    fun p hp => div_nonneg (ssg_pos (h2 p hp)).le (Nat.cast_nonneg p)
  have hs : Summable (fun n : ℕ => 3 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 3
  have hnn : ∀ n : ℕ, 0 ≤ 3 * (1 / (n : ℝ) ^ 2) := fun n => by positivity
  have htsum : ∑ p ∈ oddPrimesBelow H, 3 * (1 / (p : ℝ) ^ 2)
      ≤ ∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2) := by
    first
      | exact hs.sum_le_tsum _ (fun n _ => hnn n)
      | exact sum_le_tsum _ (fun n _ => hnn n) hs
      | exact Summable.sum_le_tsum _ (fun n _ => hnn n) hs
  calc ∏ p ∈ oddPrimesBelow H, (1 + ssg p / p)
      ≤ ∏ p ∈ oddPrimesBelow H, Real.exp (ssg p / p) := by
        apply prod_le_prod_of_nonneg
        · intro p hp
          linarith [hx0 p hp]
        · intro p _
          linarith [Real.add_one_le_exp (ssg p / p)]
    _ = Real.exp (∑ p ∈ oddPrimesBelow H, ssg p / p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ oddPrimesBelow H, 3 * (1 / (p : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum (fun p hp => ssg_div_le (h2 p hp)))
    _ ≤ Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr htsum

/-- The explicit bound: `∑_{1≤h<H} |𝔖(h)| ≤ 2 |C₂| exp(∑_n 3/n²) · H` for every `H`. -/
theorem sum_abs_singSeries_le (H : ℕ) :
    ∑ h ∈ Ico 1 H, |singSeries h|
      ≤ 2 * |twinConst| * Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2)) * H := by
  have hc : 0 ≤ 2 * |twinConst| := mul_nonneg zero_le_two (abs_nonneg _)
  calc ∑ h ∈ Ico 1 H, |singSeries h|
      ≤ ∑ h ∈ Ico 1 H, 2 * |twinConst| * ∏ p ∈ oddPrimeFactors h, (1 + ssg p) :=
        Finset.sum_le_sum (fun h _ => abs_singSeries_le h)
    _ = 2 * |twinConst| * ∑ h ∈ Ico 1 H, ∏ p ∈ oddPrimeFactors h, (1 + ssg p) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * |twinConst| * ((H : ℝ) * ∏ p ∈ oddPrimesBelow H, (1 + ssg p / p)) :=
        mul_le_mul_of_nonneg_left (sum_prod_oddFactor_le H) hc
    _ ≤ 2 * |twinConst| * ((H : ℝ) * Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact mul_le_mul_of_nonneg_left (prod_one_add_le_exp H) (Nat.cast_nonneg H)
    _ = 2 * |twinConst| * Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2)) * H := by ring

/-- **`SingSeriesMeanStatement` holds**, with `C = 2 |C₂| exp(∑_n 3/n²)` (`sum_abs_singSeries_le`).
The bound is crude (`C ≈ 184`; the true mean of `𝔖` is `1`) but enough for the backbone. -/
theorem singSeriesMeanStatement_holds : SingSeriesMeanStatement :=
  ⟨2 * |twinConst| * Real.exp (∑' n : ℕ, 3 * (1 / (n : ℝ) ^ 2)),
    fun H _ => sum_abs_singSeries_le H⟩

/-- **The backbone with two named inputs left.** For `0 < η < 1`, RH (inside `FNearOne`), the
open hypothesis `AvgPairHyp η`, `SingSeriesAvgStatement` and `GoldstonMontgomeryStatement` give
`F(α) = 1 + o(1)` uniformly on `[1, 1 + η']` for every `η' ∈ (0, η)`. -/
theorem fNearOne_of_avgPair_two (hGM : GoldstonMontgomeryStatement)
    (hS : SingSeriesAvgStatement) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hP : AvgPairHyp η) :
    ∀ η' ∈ Set.Ioo 0 η, FNearOne 1 (1 + η') :=
  fNearOne_of_avgPair_three hGM hS singSeriesMeanStatement_holds hη0 hη1 hP

end MPCClean

#print axioms MPCClean.oddFactor_eq
#print axioms MPCClean.abs_singSeries_le
#print axioms MPCClean.prod_one_add_powerset
#print axioms MPCClean.sum_powerset_oddPrimeFactors
#print axioms MPCClean.card_multiples_le
#print axioms MPCClean.card_filter_subset_le
#print axioms MPCClean.inner_le
#print axioms MPCClean.sum_prod_oddFactor_le
#print axioms MPCClean.ssg_div_le
#print axioms MPCClean.prod_le_prod_of_nonneg
#print axioms MPCClean.prod_one_add_le_exp
#print axioms MPCClean.sum_abs_singSeries_le
#print axioms MPCClean.singSeriesMeanStatement_holds
#print axioms MPCClean.fNearOne_of_avgPair_two
