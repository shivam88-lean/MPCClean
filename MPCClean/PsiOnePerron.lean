import Mathlib
import MPCClean.VonKoch

/-!
# Angle 13 step 33 (run 43): the Perron identity for `ψ₁` on the line `Re s = 2`

`PsiOneExplicitStatement` (`VonKoch.lean`), Ingham's explicit formula for `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x - n)`,
is stated there, not proved. Its proof starts from a Perron-type identity on the line `Re s = 2` and
then moves the line of integration to the left. This file proves the first part, the identity itself,
with no hypothesis beyond `x > 0`:

`ψ₁(x) = (x/2π) ∫_ℝ L(Λ, 2 + iy) x^{2+iy} / ((2 + iy)(3 + iy)) dy`
`      = (x/2π) ∫_ℝ (-ζ'/ζ)(2 + iy) x^{2+iy} / ((2 + iy)(3 + iy)) dy`

(`psiOne_perron`, `psiOne_perron_zeta`). The route:

1. The kernel `g(u) = (1 - u)₊` (`perronG`) has Mellin transform `1/(s(s + 1))` for `Re s > 0`, from
   Mathlib's `hasMellin_one_Ioc`, `hasMellin_cpow_Ioc` and `hasMellin_sub` (`hasMellin_perronG`).
2. On `Re s = 2` the transform is `perronM y = 1/((2 + iy)(3 + iy))`, with `‖perronM y‖ ≤ (1 + y²)⁻¹`,
   so it is integrable (`norm_perronM_le`, `integrable_perronM`).
3. Mellin inversion (Mathlib's `mellinInv_mellin_eq`; `g` is continuous) gives the kernel identity
   `∫_ℝ u^{-(2+iy)} perronM y dy = 2π (1 - u)₊` for `u > 0` (`perron_kernel`).
4. At `u = n/x`, `Λ(n) n^{-s} x^s perronM = Λ(n) (n/x)^{-s} perronM` (`perronF_eq`), so the `n`-th term of
   the Dirichlet series integrates to `2π Λ(n)(1 - n/x)₊` (`integral_perronF`). The norms of the terms
   integrate to `‖Λ(n) n^{-2}‖ x² ∫ ‖perronM‖`, which is summable because `L(Λ, s)` converges absolutely
   at `s = 2` (`summable_integral_norm_perronF`). So the sum and the integral can be swapped
   (`integral_tsum_of_summable_integral_norm`), and `(1 - n/x)₊ = 0` for `n > x` leaves the finite sum
   `x ∑_{n ≤ x} Λ(n)(1 - n/x) = ψ₁(x)` (`psiOne_perron`).
5. `L(Λ, s) = -ζ'(s)/ζ(s)` for `Re s > 1` (Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`)
   gives `psiOne_perron_zeta`.

6. The integrand is integrable on `ℝ`, with norm at most `C (1 + y²)⁻¹`, `C = x² ∑ ‖Λ(n) n^{-2}‖`
   (`integrable_perron_integrand`), so the line integral can be split at `|y| = T`. The pointwise
   bound and the integrability of the `-ζ'/ζ` form are exported in `PsiOneContour.lean`
   (`norm_perronIntegrand_le`, `integrable_perronIntegrand`).

The kernel `(1/2πi)∫_{(c)} w^s/(s(s + 1)) ds = (1 - 1/w)₊` for `c > 0`, `w > 0` (with `w = x/n` this is
`(K)` at `u = 1/w`) is the classical first Riesz-mean kernel
(Ingham, *The Distribution of Prime Numbers*, ch. II and ch. IV; Davenport, ch. 17, for the analogous
identity for `ψ`); this file only formalizes it. The contour shift that turns (P) into
`PsiOneExplicitStatement` is not in this file; its first links (truncation, the residue theorem on
rectangles) are in `PsiOneContour.lean` (run 44). The planned route moves the line to `Re s = -1/2`
and collects the residues at `1`, `0` and the nontrivial zeros. The left line then contributes
`O(√x)`, so it needs no residue at `-1` and no trivial zeros. It does need bounds for `ζ'/ζ` on
horizontal lines and on `Re s = -1/2`. Nothing here bears on `AvgPairHyp η`.
-/

open Finset MeasureTheory Filter
open Complex (I)
open scoped Real ArithmeticFunction.vonMangoldt

namespace MPCClean

/-! ## The kernel `(1 - u)₊` and its Mellin transform `1/(s(s + 1))` -/

/-- The Perron kernel in Mellin form, `g(u) = (1 - u)₊`, as a complex-valued function on `ℝ`. -/
noncomputable def perronG (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

theorem continuous_perronG : Continuous perronG := by
  unfold perronG
  exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)

/-- On `(0, ∞)`, `g = 1_{(0,1]} - 1_{(0,1]} · t`, the two pieces Mathlib's Mellin lemmas cover. -/
theorem perronG_eq_indicator {t : ℝ} (ht : 0 < t) :
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
      (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t = perronG t := by
  by_cases h1 : t ≤ 1
  · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    simp only [Set.indicator_apply, hmem, ↓reduceIte, Complex.cpow_one, perronG,
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  · have hmem : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => h1 h.2
    simp only [Set.indicator_apply, hmem, ↓reduceIte, perronG,
      max_eq_right (by linarith : 1 - t ≤ (0 : ℝ)), sub_zero, Complex.ofReal_zero]

/-- `HasMellin` depends only on the values on `(0, ∞)`. -/
theorem hasMellin_congr_Ioi {f g : ℝ → ℂ} {s m : ℂ} (hfg : Set.EqOn f g (Set.Ioi 0))
    (h : HasMellin f s m) : HasMellin g s m := by
  have hfg' : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) (Set.Ioi 0) := by
    intro t ht
    simp only [hfg ht]
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Set.Ioi 0) := h.1
  refine ⟨hconv.congr_fun hfg' measurableSet_Ioi, ?_⟩
  rw [← h.2]
  exact (setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun t ht => hfg' ht)).symm

/-- **The Mellin transform of the kernel.** For `Re s > 0`, `∫₀^∞ t^{s-1}(1 - t)₊ dt = 1/(s(s + 1))`. -/
theorem hasMellin_perronG {s : ℂ} (hs : 0 < s.re) : HasMellin perronG s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by
    rw [div_sub_div _ _ hs0 hs1]
    ring
  rw [hval] at h3
  exact hasMellin_congr_Ioi (fun t ht => perronG_eq_indicator ht) h3

/-! ## The transform on the line `Re s = 2` -/

/-- `1/((2 + iy)(3 + iy))`, the Mellin transform of `perronG` at `2 + iy`. -/
noncomputable def perronM (y : ℝ) : ℂ := 1 / (((2 : ℂ) + y * I) * ((3 : ℂ) + y * I))

theorem mellin_perronG_vert (y : ℝ) : mellin perronG ((2 : ℂ) + y * I) = perronM y := by
  have hre : 0 < ((2 : ℂ) + y * I).re := by simp
  rw [(hasMellin_perronG hre).2, perronM]
  congr 1
  ring

theorem mellin_perronG_vert' (y : ℝ) : mellin perronG (((2 : ℝ) : ℂ) + y * I) = perronM y := by
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
  exact mellin_perronG_vert y

theorem norm_sq_ofReal_add_mul_I (a y : ℝ) : ‖(a : ℂ) + y * I‖ ^ 2 = a ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- `‖(2 + iy)(3 + iy)‖ ≥ 1 + y²`. -/
theorem one_add_sq_le_norm_perron_denom (y : ℝ) :
    1 + y ^ 2 ≤ ‖((2 : ℂ) + y * I) * ((3 : ℂ) + y * I)‖ := by
  have hA : ‖(2 : ℂ) + y * I‖ ^ 2 = 2 ^ 2 + y ^ 2 := by
    simpa using norm_sq_ofReal_add_mul_I 2 y
  have hB : ‖(3 : ℂ) + y * I‖ ^ 2 = 3 ^ 2 + y ^ 2 := by
    simpa using norm_sq_ofReal_add_mul_I 3 y
  have hsq : (1 + y ^ 2) ^ 2 ≤ (‖(2 : ℂ) + y * I‖ * ‖(3 : ℂ) + y * I‖) ^ 2 := by
    rw [mul_pow, hA, hB]
    nlinarith [sq_nonneg y]
  rw [norm_mul]
  nlinarith [hsq, mul_nonneg (norm_nonneg ((2 : ℂ) + y * I)) (norm_nonneg ((3 : ℂ) + y * I)),
    sq_nonneg y]

theorem perron_denom_ne_zero (y : ℝ) : ((2 : ℂ) + y * I) * ((3 : ℂ) + y * I) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (one_add_sq_le_norm_perron_denom y))

/-- `‖1/((2 + iy)(3 + iy))‖ ≤ (1 + y²)⁻¹`. -/
theorem norm_perronM_le (y : ℝ) : ‖perronM y‖ ≤ (1 + y ^ 2)⁻¹ := by
  have h := one_add_sq_le_norm_perron_denom y
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [perronM, norm_div, norm_one, ← one_div]
  exact one_div_le_one_div_of_le hpos h

theorem continuous_perronM : Continuous perronM := by
  have hc : Continuous fun y : ℝ => (y : ℂ) * I := Complex.continuous_ofReal.mul continuous_const
  have hg : Continuous fun y : ℝ => ((2 : ℂ) + y * I) * ((3 : ℂ) + y * I) :=
    (continuous_const.add hc).mul (continuous_const.add hc)
  have h := hg.inv₀ perron_denom_ne_zero
  have heq : perronM = fun y : ℝ => (((2 : ℂ) + y * I) * ((3 : ℂ) + y * I))⁻¹ := by
    funext y
    rw [perronM, one_div]
  rw [heq]
  exact h

theorem integrable_perronM : Integrable perronM :=
  integrable_inv_one_add_sq.mono' continuous_perronM.aestronglyMeasurable
    (ae_of_all _ norm_perronM_le)

/-! ## The kernel identity (Mellin inversion) -/

/-- The integrand of Mellin inversion for `perronG` at `u`, on `Re s = 2`:
`u^{-(2+iy)} / ((2 + iy)(3 + iy))`. -/
noncomputable def perronKint (u y : ℝ) : ℂ := (u : ℂ) ^ (-((2 : ℂ) + y * I)) * perronM y

theorem norm_perronKint {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ‖perronKint u y‖ = u ^ (-2 : ℝ) * ‖perronM y‖ := by
  rw [perronKint, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  congr 2
  simp

theorem continuous_perronKint {u : ℝ} (hu : 0 < u) : Continuous (perronKint u) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hc : Continuous fun y : ℝ => -((2 : ℂ) + y * I) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  exact (hc.const_cpow (Or.inl hu0)).mul continuous_perronM

theorem integrable_perronKint {u : ℝ} (hu : 0 < u) : Integrable (perronKint u) := by
  refine (integrable_perronM.norm.const_mul (u ^ (-2 : ℝ))).mono'
    (continuous_perronKint hu).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_perronKint hu y]

/-- **Kernel identity (K).** For `u > 0`,
`∫_ℝ u^{-(2+iy)} / ((2 + iy)(3 + iy)) dy = 2π (1 - u)₊`: Mellin inversion for `perronG` on
`Re s = 2` (Mathlib's `mellinInv_mellin_eq`). -/
theorem perron_kernel {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, perronKint u y = 2 * (π : ℂ) * perronG u := by
  have hre : 0 < (((2 : ℝ) : ℂ)).re := by simp
  have hconv : MellinConvergent perronG ((2 : ℝ) : ℂ) := (hasMellin_perronG hre).1
  have hvert : Complex.VerticalIntegrable (mellin perronG) 2 :=
    integrable_perronM.congr (ae_of_all _ fun y => (mellin_perronG_vert' y).symm)
  have h := mellinInv_mellin_eq 2 perronG hu hconv hvert continuous_perronG.continuousAt
  have h2 : ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, perronKint u y = perronG u := by
    rw [← h, mellinInv, Complex.real_smul]
    simp only [Complex.ofReal_ofNat, mellin_perronG_vert, smul_eq_mul, perronKint]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  calc ∫ y : ℝ, perronKint u y
      = (2 * (π : ℂ) * (1 / (2 * (π : ℂ)))) * ∫ y : ℝ, perronKint u y := by
        rw [mul_one_div_cancel h2pi, one_mul]
    _ = 2 * (π : ℂ) * (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, perronKint u y) := by
        push_cast
        ring
    _ = 2 * (π : ℂ) * perronG u := by rw [h2]

/-! ## The Perron identity (P) -/

/-- `((a/x : ℝ) : ℂ)^{-s} = x^s / a^s` for `a, x > 0`. -/
theorem ofReal_div_cpow_neg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (s : ℂ) :
    ((a / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s / (a : ℂ) ^ s := by
  have hax : 0 < a / x := div_pos ha hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hax.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log hax.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log ha.le,
    Real.log_div ha.ne' hx.ne', ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Term `n` of the Perron integrand: `Λ(n) n^{-(2+iy)} · x^{2+iy} / ((2 + iy)(3 + iy))`. -/
noncomputable def perronF (x : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  LSeries.term (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) n *
    ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y)

theorem perronF_zero (x y : ℝ) : perronF x 0 y = 0 := by
  rw [perronF, LSeries.term_zero, zero_mul]

theorem perronF_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    perronF x n y = (Λ n : ℂ) * perronKint ((n : ℝ) / x) y := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [perronF, perronKint, LSeries.term_def, hn, ↓reduceIte]
  rw [ofReal_div_cpow_neg hn0 hx, Complex.ofReal_natCast]
  ring

theorem integrable_perronF {x : ℝ} (hx : 0 < x) (n : ℕ) : Integrable (perronF x n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : perronF x 0 = fun _ => (0 : ℂ) := funext (perronF_zero x)
    rw [h0]
    exact integrable_zero _ _ _
  · have h0 : perronF x n = fun y => (Λ n : ℂ) * perronKint ((n : ℝ) / x) y :=
      funext (perronF_eq hx hn.ne')
    rw [h0]
    exact (integrable_perronKint (div_pos (Nat.cast_pos.mpr hn) hx)).const_mul _

/-- Term `n` integrates to `2π Λ(n)(1 - n/x)₊`. -/
theorem integral_perronF {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ y : ℝ, perronF x n y = 2 * (π : ℂ) * (((Λ n : ℝ) * max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [perronF_zero]
  · have hu : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn) hx
    calc ∫ y : ℝ, perronF x n y
        = ∫ y : ℝ, (Λ n : ℂ) * perronKint ((n : ℝ) / x) y :=
          integral_congr_ae (ae_of_all _ (perronF_eq hx hn.ne'))
      _ = (Λ n : ℂ) * ∫ y : ℝ, perronKint ((n : ℝ) / x) y := integral_const_mul _ _
      _ = 2 * (π : ℂ) * (((Λ n : ℝ) * max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ) := by
          rw [perron_kernel hu, perronG]
          push_cast
          ring

/-- `‖term Λ (2 + iy) n‖ = ‖term Λ 2 n‖`: the norm of an `L`-series term depends only on `Re s`. -/
theorem norm_term_vonMangoldt (n : ℕ) (y : ℝ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) n‖ =
      ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · simp only [LSeries.term_def, hn.ne', ↓reduceIte, norm_div,
      Complex.norm_natCast_cpow_of_pos hn]
    simp

theorem norm_perronF {x : ℝ} (hx : 0 < x) (n : ℕ) (y : ℝ) :
    ‖perronF x n y‖ = ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * x ^ (2 : ℝ) * ‖perronM y‖ := by
  rw [perronF, norm_mul, norm_mul, norm_term_vonMangoldt, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : ((2 : ℂ) + y * I).re = 2 := by simp
  rw [hre]
  ring

/-- The norms of the terms are summable after integration, since `L(Λ, s)` converges absolutely
at `s = 2`. -/
theorem summable_integral_norm_perronF {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ∫ y : ℝ, ‖perronF x n y‖ := by
  have hsum : Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  have heq : (fun n : ℕ => ∫ y : ℝ, ‖perronF x n y‖) =
      fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * x ^ (2 : ℝ) * ∫ y : ℝ, ‖perronM y‖ := by
    funext n
    simp_rw [norm_perronF hx n]
    exact integral_const_mul _ _
  rw [heq]
  exact (hsum.mul_right _).mul_right _

/-- For each `y`, the terms `‖perronF x n y‖` are summable in `n`. -/
theorem summable_norm_perronF {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Summable fun n : ℕ => ‖perronF x n y‖ := by
  have hsum : Summable fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  simp_rw [norm_perronF hx]
  exact (hsum.mul_right _).mul_right _

/-- The Perron integrand is the sum of the `perronF x n`. -/
theorem perron_integrand_eq_tsum (x y : ℝ) :
    LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) * ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) =
      ∑' n : ℕ, perronF x n y := by
  rw [LSeries, ← tsum_mul_right]
  rfl

/-- **The Perron integrand is integrable** on `ℝ`, with norm at most `C (1 + y²)⁻¹`, where
`C = ∑ ‖Λ(n) n^{-2}‖ x²`. (A Bochner integral of a non-integrable function is `0`, so splitting the
line integral at `|y| = T` needs this.) -/
theorem integrable_perron_integrand {x : ℝ} (hx : 0 < x) :
    Integrable fun y : ℝ => LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) := by
  have hfun : (fun y : ℝ => LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y)) = fun y => ∑' n : ℕ, perronF x n y :=
    funext (perron_integrand_eq_tsum x)
  rw [hfun]
  have hpart : ∀ N : ℕ, Integrable (fun y : ℝ => ∑ n ∈ Finset.range N, perronF x n y) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact integrable_zero _ _ _
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (integrable_perronF hx N)
  have hmeas : AEStronglyMeasurable (fun y : ℝ => ∑' n : ℕ, perronF x n y) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N : ℕ => fun y : ℝ => ∑ n ∈ Finset.range N, perronF x n y)
      (fun N => (hpart N).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (Summable.of_norm (summable_norm_perronF hx y)).hasSum.tendsto_sum_nat
  refine (integrable_inv_one_add_sq.const_mul
    (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * x ^ (2 : ℝ))).mono' hmeas
    (ae_of_all _ fun y => ?_)
  calc ‖∑' n : ℕ, perronF x n y‖ ≤ ∑' n : ℕ, ‖perronF x n y‖ :=
        norm_tsum_le_tsum_norm (summable_norm_perronF hx y)
    _ = (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * x ^ (2 : ℝ)) * ‖perronM y‖ := by
        simp_rw [norm_perronF hx]
        rw [tsum_mul_right]
    _ ≤ (∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * x ^ (2 : ℝ)) * (1 + y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_perronM_le y)
          (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _))

/-- **Perron identity (P).** For `x > 0`,
`ψ₁(x) = (x/2π) ∫_ℝ L(Λ, 2 + iy) x^{2+iy} / ((2 + iy)(3 + iy)) dy`. -/
theorem psiOne_perron {x : ℝ} (hx : 0 < x) :
    (psiOne x : ℂ) = (x : ℂ) / (2 * π) *
      ∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
        ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) := by
  have hpt : ∀ y : ℝ, LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) = ∑' n : ℕ, perronF x n y := by
    intro y
    rw [LSeries, ← tsum_mul_right]
    rfl
  have hI : (∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y)) = ∫ y : ℝ, ∑' n : ℕ, perronF x n y :=
    integral_congr_ae (ae_of_all _ hpt)
  have hswap : ∫ y : ℝ, ∑' n : ℕ, perronF x n y = ∑' n : ℕ, ∫ y : ℝ, perronF x n y :=
    (integral_tsum_of_summable_integral_norm (integrable_perronF hx)
      (summable_integral_norm_perronF hx)).symm
  have hfin : ∑' n : ℕ, ∫ y : ℝ, perronF x n y =
      ∑ n ∈ Icc 0 ⌊x⌋₊, 2 * (π : ℂ) * (((Λ n : ℝ) * max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ) := by
    simp_rw [integral_perronF hx]
    apply tsum_eq_sum
    intro n hn
    have hlt : ⌊x⌋₊ < n := by
      by_contra hle
      exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le n, not_lt.mp hle⟩)
    have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hlt
    have hmax : max (1 - (n : ℝ) / x) 0 = 0 :=
      max_eq_right (by rw [sub_nonpos, le_div_iff₀ hx]; linarith)
    rw [hmax, mul_zero, Complex.ofReal_zero, mul_zero]
  have hreal : x * ∑ n ∈ Icc 0 ⌊x⌋₊, (Λ n : ℝ) * max (1 - (n : ℝ) / x) 0 = psiOne x := by
    rw [psiOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : x * (1 - (n : ℝ) / x) = x - n := by
      rw [mul_sub, mul_one, mul_comm, div_mul_cancel₀ (n : ℝ) hx.ne']
    rw [mul_left_comm, mul_max_of_nonneg _ _ hx.le, h1, mul_zero]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  rw [hI, hswap, hfin, ← hreal, ← Finset.mul_sum]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff h2pi]
  ring

/-- **Perron identity with `-ζ'/ζ`.** For `x > 0`,
`ψ₁(x) = (x/2π) ∫_ℝ (-ζ'/ζ)(2 + iy) x^{2+iy} / ((2 + iy)(3 + iy)) dy`. -/
theorem psiOne_perron_zeta {x : ℝ} (hx : 0 < x) :
    (psiOne x : ℂ) = (x : ℂ) / (2 * π) *
      ∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + y * I) / riemannZeta ((2 : ℂ) + y * I)) *
        ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) := by
  have hfun : ∀ y : ℝ, LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) =
      (-deriv riemannZeta ((2 : ℂ) + y * I) / riemannZeta ((2 : ℂ) + y * I)) *
        ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) := by
    intro y
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]
  have hI : (∫ y : ℝ, LSeries (fun n => (Λ n : ℂ)) ((2 : ℂ) + y * I) *
      ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y)) =
      ∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + y * I) / riemannZeta ((2 : ℂ) + y * I)) *
        ((x : ℂ) ^ ((2 : ℂ) + y * I) * perronM y) :=
    integral_congr_ae (ae_of_all _ hfun)
  rw [psiOne_perron hx, hI]

end MPCClean

#print axioms MPCClean.continuous_perronG
#print axioms MPCClean.perronG_eq_indicator
#print axioms MPCClean.hasMellin_congr_Ioi
#print axioms MPCClean.hasMellin_perronG
#print axioms MPCClean.mellin_perronG_vert
#print axioms MPCClean.mellin_perronG_vert'
#print axioms MPCClean.norm_sq_ofReal_add_mul_I
#print axioms MPCClean.one_add_sq_le_norm_perron_denom
#print axioms MPCClean.perron_denom_ne_zero
#print axioms MPCClean.norm_perronM_le
#print axioms MPCClean.continuous_perronM
#print axioms MPCClean.integrable_perronM
#print axioms MPCClean.norm_perronKint
#print axioms MPCClean.continuous_perronKint
#print axioms MPCClean.integrable_perronKint
#print axioms MPCClean.perron_kernel
#print axioms MPCClean.ofReal_div_cpow_neg
#print axioms MPCClean.perronF_zero
#print axioms MPCClean.perronF_eq
#print axioms MPCClean.integrable_perronF
#print axioms MPCClean.integral_perronF
#print axioms MPCClean.norm_term_vonMangoldt
#print axioms MPCClean.norm_perronF
#print axioms MPCClean.summable_integral_norm_perronF
#print axioms MPCClean.summable_norm_perronF
#print axioms MPCClean.perron_integrand_eq_tsum
#print axioms MPCClean.integrable_perron_integrand
#print axioms MPCClean.psiOne_perron
#print axioms MPCClean.psiOne_perron_zeta
