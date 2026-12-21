import Mathlib

/-!
# Probe (run 42): Mathlib v4.36.0 inventory for an explicit formula

Scratch file on the branch `probe/run42` only; `main` never imports it. Each line asks whether a
name exists. A failed `#check` is a finding (the name is absent), not a bug.
-/

open scoped ArithmeticFunction.vonMangoldt

-- Mellin transform and inversion
#check @mellin
#check @MellinConvergent
#check @mellin_inversion
#check @mellinInv
#check @mellin_comp_rpow
#check @hasMellin_one_Ioc

-- Cauchy's theorem on rectangles and circles
#check @Complex.integral_boundary_rect_eq_zero_of_differentiableOn
#check @Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
#check @Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable
#check @Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
#check @Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable

-- ζ and -ζ'/ζ
#check @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
#check @LSeries_vonMangoldt_eq_deriv_riemannZeta_div
#check @riemannZeta_residue_one
#check @riemannZeta_ne_zero_of_one_le_re
#check @riemannZeta_ne_zero_of_one_lt_re
#check @riemannZeta_zero
#check @riemannZeta_neg_two_mul_nat_add_one
#check @riemannZeta_one_sub
#check @differentiableAt_riemannZeta
#check @completedRiemannZeta
#check @riemannZeta_eq_tsum_one_div_nat_cpow
#check @LSeries_vonMangoldt_eq
#check @ArithmeticFunction.vonMangoldt_sum

-- meromorphic orders and residues of log-derivatives
#check @meromorphicOrderAt
#check @MeromorphicAt.order
#check @MeromorphicOn.divisor
#check @MeromorphicAt.logDeriv
#check @logDeriv
#check @residue

-- Borel–Carathéodory, Hadamard, Perron
#check @Complex.borelCaratheodory
#check @borelCaratheodory
#check @Complex.norm_le_of_re_le_of_analyticOn
#check @hadamardFactorization
#check @Complex.hadamard_three_lines
#check @LSeries.perronFormula
#check @perron_formula

-- names this run's VonKoch.lean relies on
#check @integral_cpow
#check @Filter.Tendsto.abs
#check @Filter.Tendsto.limUnder_eq
#check @Multiset.filter_add_not
#check @Multiset.filter_le
#check @le_of_tendsto'
#check @div_le_div_of_nonneg_left
#check @Complex.norm_cpow_eq_rpow_re_of_pos
#check @Chebyshev.psi_eq_sum_Icc
#check @Chebyshev.psi_le_const_mul_self
#check @Chebyshev.psi_nonneg
#check @Real.sqrt_mul_self
#check @hasDerivAt_ofReal_cpow_const
