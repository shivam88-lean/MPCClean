import Mathlib

/-!
# Probe (run 46): names for conjugation, real integrals and the zero set

Scratch file on the branch `probe/run46` only; `main` never imports it. A failed `#check` is a
finding, not a bug.
-/

open scoped ComplexConjugate

#check @riemannZeta_conj
#check @DifferentiableAt.conj_conj
#check @HasDerivAt.conj_conj
#check @Complex.analyticAt_iff_eventually_differentiableAt
#check @DifferentiableOn.analyticAt
#check @Complex.cpow_conj
#check @Complex.conj_cpow
#check @Complex.ofReal_cpow
#check @integral_complex_ofReal
#check @integral_ofReal
#check @MeasureTheory.integral_complex_ofReal
#check @convex_halfSpace_lt
#check @convex_halfSpace_re_gt
#check @Complex.smul_re
#check @Complex.add_conj
#check @Complex.conj_ofReal
#check @Complex.conj_conj
#check @Complex.continuous_conj
#check @Complex.arg_ofReal_of_nonneg
#check @Complex.cpow_add
#check @Complex.ofReal_sum
#check @Complex.ofReal_natCast
#check @Complex.ofReal_eq_zero
#check @Complex.div_ofNat_re
#check @Finset.sum_multiset_map_count
#check @Finset.sum_image
#check @Finset.sum_union
#check @Finset.mul_sum
#check @Multiset.count_ne_zero
#check @Set.Icc_infinite
#check @setIntegral_nonneg
#check @MeasureTheory.setIntegral_nonneg
#check @div_mul_cancel₀
#check @map_ne_zero
#check @Function.Injective.injOn
#check @riemannZeta_eq_zero_iff_of_re_nonpos
#check @log_deriv_riemannZeta_add_inv_sub_bounded
#check @logDeriv_riemannZeta_one_sub
#check @riemannZeta_one_sub
#check @Complex.Gamma_conj
#check @Complex.digamma
#check @Complex.borelCaratheodory
#check @Complex.norm_deriv_le_of_forall_mem_sphere_norm_le

example : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
example : (1 / 2 : ℂ).re - (1 / 2 : ℂ).im < 1 := by norm_num
