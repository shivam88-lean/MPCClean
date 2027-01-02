# MPCClean

Lean 4 + Mathlib workspace for an attempt to formalize work on Montgomery's
pair correlation conjecture for the zeros of the Riemann zeta function.

- Lean: `v4.36.0` (see `lean-toolchain`)
- Mathlib: `v4.36.0` (pinned in `lakefile.toml`)

## Building

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download Mathlib's prebuilt files (much faster than building Mathlib)
lake build
```

## Continuous integration

Every push and pull request runs `.github/workflows/lean_build.yml` on GitHub
Actions: it installs Lean, fetches the Mathlib cache, builds the project and
lists any `sorry`. A theorem counts as Lean-checked only when the build is green
**and** its `#print axioms` line in the build log shows no `sorryAx` (only
`propext`, `Classical.choice`, `Quot.sound`). Assumptions such as RH go in as
explicit hypotheses of a theorem, never as `axiom` declarations.

## Layout

- `MPCClean.lean`: root file; imports every file under `MPCClean/`.
- `MPCClean/Basic.lean`: setup check against Mathlib's `riemannZeta` and
  `riemannZetaZeros`.
- `MPCClean/WindowIdentity.lean`: the window identity (L3), turning short-interval
  variances into weighted correlation sums.
- `MPCClean/PCCStatement.lean`: Montgomery's `F(α, T)`, the zero data (with a proof that
  they exist at every height), SPC, the counting form of PCC, and angle 8's target.
- `MPCClean/PrimePairs.lean`: singular series, centered prime-pair errors, and the
  averaged prime-pair hypothesis (L6).
- `MPCClean/AHWitness.lean`: the support-2 Fejér kernel `K₂`, the positivity bound, and
  the fact that Alternative-Hypothesis configurations with distinct points attain it.
- `MPCClean/AHTarget.lean`: angle 8's targets (the plain one-number test and the gapped
  off-diagonal form that allows multiple zeros), and a check that SPC implies the plain test.
- `MPCClean/FejerSide.lean`: the Fourier side of angle 8: `∫_{-2}^{2} (1 - |α|/2) F(α, T) dα`
  equals the normalized `K₂` pair sum at every finite `T`, the finite-`T` positivity bound, and the
  split `2 ∫₀¹ (1 - α/2) F + ∫₁² (2 - α) F`.
- `MPCClean/FejerWidth.lean`: the Fejér weight `(1 - |α|/L)₊` of every width `L > 0`: its Fourier
  transform `K_L(u) = L · sinc(πLu)²`, the exact pair-sum identity for `∫_{-L}^{L} (1 - |α|/L) F(α, T) dα`,
  finite-`T` positivity, the split at `α = 1`, and the fact that AH configurations attain the
  positivity bound at every even width.
- `MPCClean/MollifierCheck.lean`: the arithmetic behind run 8's mollifier check (the optimal
  main-term value `1/θ` is never below the AH threshold `(1/2 + θ - θ²/2)⁻¹` for `θ ≤ 1`) and the
  `1/(3L)` gap between width-`L` positivity and PCC.
- `MPCClean/CircleMethod.lean`: the finite circle-method identity (angle 11): for `a` vanishing off
  a finite set, `∫₀¹ |S(α)|² |D_H(α)|² dα = ∑_{|h|<H} (H - |h|) ∑_m a(m) a(m+h)`, with
  `S(α) = ∑ a(m) e(mα)` and `D_H(α) = ∑_{h=1}^{H} e(hα)`; combined with the window identity, the
  short-window variance `∑_n (∑_{n<m≤n+H} a(m))²` equals that integral.
- `MPCClean/TailAsymptotic.lean`: `#Γ ~ (T/2π) log T` and Montgomery's theorem on `[0, 1]` (with
  its `T^{-2α} log T` term) as stated inputs, and the proof from them that
  `2 ∫₁ᴸ (1 - α/L) F ≥ L - 2 + 2/(3L) - ε` for all large `T` (run 4's `1/3` bound at `L = 2`).
- `MPCClean/ClassWeights.lean`: angle 12 (run 10). Orthogonality of `q`-th roots of unity, the
  Fejér sums `∑_{a∈s} |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) ∑_{a∈s} e(ha/q)` (with `s` the reduced
  residues this is `∑*_a |D_H(a/q)|² = ∑_{|h|<H} (H - |h|) c_q(h)`), Parseval on `ℤ/q`
  (`∑_b |ŵ(b)|² = q ∑_a w(a)²`), and, as a statement only, the class-weighted average
  `∑_{0<|k|<H} (H - |k|)(R_w(k) - 1) = -m₂(w) H log H + O(H)` (known in substance:
  Lemke Oliver–Soundararajan, arXiv 1603.03720, Prop. 2.1).
- `MPCClean/Backbone.lean`: angle 13 (run 11), the formal conditional backbone. The exact
  variance expansion L5 (`primeVar_eq`: `V(x, H) = H·D(x) + 2∑_{1≤h<H}(H - h)((𝔖(h) - 1)(x - h) + Ẽ(x, h))`,
  an identity), and the Lean-checked deduction `AvgPairHyp η → F ≈ 1 on [1, 1 + η']` for
  `0 < η' < η < 1` from four named classical inputs stated as `Prop`s (`DiagonalStatement`,
  `SingSeriesAvgStatement`, `SingSeriesMeanStatement`, `GoldstonMontgomeryStatement`).
- `MPCClean/TwinConst.lean`: the product defining `twinConst` is multipliable, so `twinConst` is
  the twin prime constant and not Mathlib's junk value `1` for a divergent `tprod`.
- `MPCClean/MeanSquare.lean`: Montgomery's positivity `F(α, T) ≥ 0` for every finite multiset of
  ordinates, every real `α` and `T > 1` (`montgomeryF_nonneg`), from the exact Laplace form
  `w(d) = 2∫₀^R e^{-2s} cos(ds) ds - 2G_d(R)` of the weight and
  `∑_{γ,γ'} cos(t(γ - γ')) = (∑ cos tγ)² + (∑ sin tγ)²`.
- `MPCClean/CauchyKernel.lean`: run 12, the Cauchy-kernel identity (Goldston's notes, eq. 4.2):
  `∫_ℝ dt/((1 + (t-a)²)(1 + (t-b)²)) = 2π/(4 + (a-b)²)` (`integral_cauchy_pair`), and for a finite
  multiset `Γ`, `∫_ℝ (C(t)² + S(t)²) dt = (π/2) ∑_{γ,γ'} cos(y(γ - γ')) w(γ - γ')`
  (`integral_cauchy_sq_eq`), so `F(α, T)` is a normalized mean square (`montgomeryF_eq_integral`).
- `MPCClean/MontgomeryInputs.lean`: run 12, the inputs of Montgomery's `α ≤ 1` theorem as
  statements: the explicit-formula lemma (eq. 3.11), truncation (eq. 4.4), the Montgomery–Vaughan
  mean value theorem (eq. 4.6), and the assembly; plus eq. 4.2 with its right side in complex form
  (`pairSumW_eq_integral_normSq`).
- `MPCClean/Diagonal.lean`: run 12, proofs from Mathlib's prime number theorem
  (`Chebyshev.tendsto_psi_div_atTop`) of `∑_{m≤n} Λ(m)² ~ n log n` (`vonMangoldtSqStatement_holds`)
  and of `DiagonalStatement` (`diagonalStatement_holds`). `fNearOne_of_avgPair_three` is the
  backbone with three named inputs left (`SingSeriesAvgStatement`, `SingSeriesMeanStatement`,
  `GoldstonMontgomeryStatement`), plus RH and the open hypothesis `AvgPairHyp η`.
- `MPCClean/SingSeriesMean.lean`: run 13, a proof of `SingSeriesMeanStatement`,
  `∑_{1≤h<H} |𝔖(h)| ≤ 2|C₂| exp(∑ 3/n²) · H` (`sum_abs_singSeries_le`,
  `singSeriesMeanStatement_holds`), by expanding `∏_{p|h, p>2}(1 + 1/(p - 2))` over subsets of
  primes and counting multiples. `fNearOne_of_avgPair_two` is the backbone with two named inputs
  left (`SingSeriesAvgStatement`, `GoldstonMontgomeryStatement`), plus RH and the open
  hypothesis `AvgPairHyp η`.
- `MPCClean/MeanValue.lean`: run 13, the exact mean value identity
  `∫₀ᵀ |∑ a(n) n^{-it}|² dt = ∑_{m,n} a(m) conj(a(n)) K(log n - log m, T)` with
  `K(c, T) = ∫₀ᵀ e^{ict} dt` (`integral_normSq_dirichlet`), `|log m - log n| ≥ 1/(2n)`
  (`log_gap`), Hilbert's inequality in Montgomery–Vaughan's weighted form as a statement
  (`HilbertMVStatement`), and the proof that it gives `MontgomeryVaughanStatement` with `C = 6π`
  (`mv_bound_of_hilbert`, `montgomeryVaughan_of_hilbert`).
- `MPCClean/SingSeriesAvg.lean`: run 14, toward `SingSeriesAvgStatement`. The weak form
  `SingSeriesAvgWeakStatement` (error `o(H log H)`) suffices for the backbone
  (`fNearOne_of_avgPair_weak`: `GoldstonMontgomeryStatement`, the weak form and `AvgPairHyp η` give
  `F ≈ 1` on `[1, 1 + η']`); the product identity `C₂ ∏_{p>2}(1 + 1/(p(p - 2))) = 1`
  (`twinConst_mul_twinDual`) and `C₂ > 0` (`twinConst_pos`); the exact Fejér step
  `∑_{1≤h<H} (H - h) 𝔖(h) = 2 C₂ ∑_{t ⊆ Q_H} (∏_{p∈t} 1/(p - 2)) (H K_t - d_t K_t (K_t + 1))`
  (`sum_weighted_singSeries_eq`) with its closed form (`fejer_closed_form`); and, as statements only,
  the Mertens-type estimate `∑_{d≤y, d odd squarefree} ∏_{p∣d} 1/(p - 2) = log y/(2 C₂) + O(1)`
  (`OddSqfreeMertensStatement`) and the route from it (`MertensToAvgStatement`).
- `MPCClean/OddSqfree.lean`: run 15, toward `SingSeriesAvgWeakStatement`. With `g(d) = ∏_{p∣d} 1/(p - 2)`
  on odd squarefree `d`: `g` is multiplicative (`ssgD_mul`); a general Euler product for functions
  supported on cube-free numbers (`summable_norm_of_local`, `tsum_eq_tprod_local`, from Mathlib's
  `EulerProduct`); the Euler-product identity `∑ g(d)/d = ∏_{p>2}(1 + 1/(p(p - 2)))`
  (`tsum_ssgDiv`), so `C₂ ∑ g(d)/d = 1`; the convolution identity `∑_{e∣n} k(e) = n g(n)` with
  `k = μ ⋆ (n g(n))` (`sum_divisors_kfun`) and the values of `k` at prime powers; the finite identity
  `∑_{d≤N} g(d) = ∑_{e≤N} (k(e)/e) ∑_{m≤N/e} 1/m` (`sum_ssgD_Ioc`); `∑ k(e)/e = 1/(2 C₂)`
  (`tsum_kDiv_eq_inv`); and the weak Mertens-type estimate
  `∑_{d≤N} g(d) = log N/(2 C₂) + o(log N)` (`oddSqfreeMertensWeak_holds`).
- `MPCClean/SingSeriesAvgWeak.lean`: run 16, a proof of `SingSeriesAvgWeakStatement`
  (`singSeriesAvgWeak_holds`): `|2 ∑_{1≤h<H} (H - h)(𝔖(h) - 1) + H log H| ≤ ε H log H + C(ε) H`. Steps:
  the Fejér step reindexed over odd squarefree `d ≤ (H - 1)/2` (`sum_weighted_singSeries_eq_Icc`),
  the fractional-part range `0 ≤ W(H, d) - (H²/(4d) - H/2) ≤ d/4` (`fejW_sub_bounds`), the `O(D)`
  bound `∑_{d≤N} d g(d) ≤ S N` (`sum_mul_ssgD_le`), the tail `∑_{d>D} g(d)/d ≤ 2S/D` by an Abel-summation
  induction (`tail_ssgDiv_le`), and the assembly (`weak_avg_combine`). `fNearOne_of_avgPair_one` is the
  backbone with one unproved named input left, `GoldstonMontgomeryStatement` (Goldston–Montgomery
  1987 in substance; this discrete form is unverified), plus RH inside `FNearOne` and the open
  hypothesis `AvgPairHyp η`.
- `MPCClean/GMSplit.lean`: run 17, `GoldstonMontgomeryStatement` split into three named inputs along
  Goldston's notes §9: `DiscreteToContStatement` (discrete integer-`H` variance to the continuous
  `J(X, h) = ∫₀^X (ψ(y+h) - ψ(y) - h)² dy`, elementary), `SaffariVaughanStatement` (fixed `h` to
  relative `δy`, known in substance; proved in run 23) and `GMConverseStatement` (Theorem 7's converse with `A₁ = 1`,
  known). `goldstonMontgomery_of_split` proves that they compose to `GoldstonMontgomeryStatement`, and
  `fNearOne_of_avgPair_split` is the backbone with them. Toward the first: the exact step-function
  identity `J(X, h) = ∑_{n<X} ((1-f)(ψ(n+H) - ψ(n) - h)² + f(ψ(n+H+1) - ψ(n) - h)²)`, `H = ⌊h⌋`,
  `f = h - H` (`contVar_natCast_eq`), its integer case (`contVar_natCast_natCast`), the interpolation
  between integer windows (`contVar_interp`) and the closed form for `h < 1` (`contVar_small`).
- `MPCClean/EdgeWindows.lean`: run 17, the integer-window step: for `1 ≤ H ≤ x`,
  `|primeVar x H - J(x, H)| ≤ 3H (H (log(x + H) + 1))²` (`abs_primeVar_sub_contVar_le`), which is
  `o(H x log x)` for `H ≤ x^θ`, `θ < 1/2`; windows inside `[1, x]` see no truncation
  (`window_primeDev_mid`).
- `MPCClean/ContVarSmall.lean`: run 18, the windows shorter than 1 in `DiscreteToContStatement`,
  unconditionally (from Mathlib's prime number theorem): for every `ε > 0` and all large real `X`,
  `|J(X, h) - hX log(X/h)| ≤ ε hX log X` for `(log X)⁻⁴ ≤ h < 1` (`contVarAsymp_small`). Steps: the
  natural-`N` bound `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ h (2(log 4 + 4) + 1) N` (`contVar_small_sub_le`),
  two-sided bounds from `∑ Λ² ~ N log N` (`contVar_nat_small_bounds`), and the sandwich
  `J(⌊X⌋, h) ≤ J(X, h) ≤ J(⌊X⌋ + 1, h)` for every `h ≥ 0` (`contVar_floor_sandwich`).
- `MPCClean/DiscreteToCont.lean`: run 18, `DiscreteToContStatement` proved (`discreteToCont_holds`).
  The part `1 ≤ h ≤ X^θ` (`contVarAsymp_large`) comes from `VarianceAsymp η` through integer windows
  (`contVar_int_bound`: the edge-window bound is `o(HN log N)` because `H² ≤ N^{2β}` and
  `log N = o(N^{1-2β})`), the interpolation `contVar_interp` with an `O(N)` remainder
  (`interp_rem_bound`, Chebyshev) and the interpolation defect of `t log t` (`interp_mul_log_bound`),
  and the floor sandwich. `fNearOne_of_avgPair_two_split` is the backbone with two named inputs,
  `SaffariVaughanStatement` (proved in run 23) and `GMConverseStatement`, plus RH inside `FNearOne` and the
  open hypothesis `AvgPairHyp η`.
- `MPCClean/SVPieces.lean`: run 19, the exact pieces of the Saffari–Vaughan passage
  (`SaffariVaughanStatement`). Proved: the window identity
  `f(y, δy) - f(y, Δy) = f(y(1 + Δ), (δ - Δ)y)` (`winDev_shift`), `I(X, δ) = ∫₁^X f(y, δy)² dy`
  (`relVar_eq`), the quadratic step and the Minkowski unsmoothing step on reals (`quad_step`,
  `sq_sub_le_of_abs_sqrt_sub_le`), and integration by parts against the primitive,
  `∫_a^b f(y, h)² dy/y = J(b, h)/b - J(a, h)/a + ∫_a^b J(t, h) t⁻² dt`
  (`winSq_integral_div_eq`, from the general `integral_div_eq_of_primitive` and the measurability
  and right-continuity of `ψ`). Stated as `Prop`s: the averaged block asymptotic
  (`SVAvgStatement`, proved in run 23), unsmoothing (`SVUnsmoothStatement`, proved in run 21) and the dyadic sum
  (`SVDyadicStatement`, proved in run 20); `saffariVaughan_of_split` checks that they compose to
  `SaffariVaughanStatement`, and `fNearOne_of_avgPair_sv_split` is the backbone with them.
- `MPCClean/SVDyadic.lean`: run 20, `SVDyadicStatement` proved (`svDyadic_holds`): `BlockAsymp θ`
  gives `RelVarAsymp A₂` for `1 - 1/A₂ < θ`. Steps: `g_δ(y) = f(y, δy)²` is interval integrable on every
  bounded interval in `[0, ∞)` (`relSq_intervalIntegrable`); the exact dyadic decomposition
  `I(X, δ) = ∑_{k<K} B(X/2^k, δ) + ∫₁^{X/2^K} g_δ` (`relSq_integral_dyadic`); the rest is at most
  `2Y₁(ψ(4Y₁) + 2Y₁)² + (4/3) C δ Z² log Z` from the block upper bound (`relSq_integral_le_blocks`); the
  blocks `X/2^k`, `k ≤ K`, meet both hypotheses of `BlockAsymp θ` on the range of `RelVarAsymp A₂`
  (`block_lower_cond`, `upper_cond`). `fNearOne_of_avgPair_sv_two` is the backbone with two
  Saffari–Vaughan steps as hypotheses (`SVAvgStatement`, `SVUnsmoothStatement`; both now proved) plus `GMConverseStatement`,
  RH inside `FNearOne` and the open hypothesis `AvgPairHyp η`.
- `MPCClean/SVUnsmooth.lean`: run 21, `SVUnsmoothStatement` proved (`svUnsmooth_holds`):
  `AvgBlockAsymp θ` gives `BlockAsymp θ`. Steps: `δ ↦ B(Y, δ)` is measurable and interval integrable
  on every `[a, b] ⊆ [0, ∞)` (`measurable_svB`, `svB_intervalIntegrable`), so `svA` is a genuine
  integral; the exact substitutions for the shifted term (`shift_term_eq`, `shift_avg_eq`); the
  pointwise bounds `t(u - v)² ≤ t(1 + t)u² + (1 + t)v²` and `t(1 - t)u² - (1 - t)v² ≤ t(u - v)²`
  with `f(y, Δy) = u - v` (`winDev_shift`), integrated over `y ∈ [Y/2, Y]` and
  `δ ∈ [Δ, Δ(1 + t²)]` (`block_sandwich`, `avg_sandwich`); and the bookkeeping with
  `t = ε/(ε + 5 + 12C)` (`unsmooth_combine`, `main_term_bound`, `shifted_upper`).
  `fNearOne_of_avgPair_sv_one` is the backbone with one Saffari–Vaughan step as a hypothesis
  (`SVAvgStatement`, proved in run 23)
  plus `GMConverseStatement`, RH inside `FNearOne` and the open hypothesis `AvgPairHyp η`.
- `MPCClean/SVAvgReduce.lean`: run 22, toward `SVAvgStatement`. Fubini–Tonelli on a rectangle for
  bounded measurable functions (`intervalIntegral_swap_of_bound`); the substitution `h = δy`
  (`relSq_integral_subst`); the exact reduction
  `A(Y, Δ) = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y f(y, h)² dy/y dh` for `Y ≥ 2`, `Δ > 0` (`svA_eq_reduced`)
  and its form through `J` (`svA_eq_contVar`); `J(Y, h) ≤ K hY log Y` for `0 ≤ h ≤ Y^θ` from
  `ContVarAsymp θ` (`contVar_upper`); and the upper clause of `AvgBlockAsymp θ`
  (`avgBlock_upper`). The asymptotic clause is stated as `SVAvgMainStatement` (proved in run 23);
  `svAvg_of_main` and `fNearOne_of_avgPair_svMain` reduce the backbone to it.
- `MPCClean/SVAvgModel.lean`: run 22, the model density `m(y, h) = h(log(y/h) + 1)` (`svModel`) and
  its average `∫₀^Δ ∫_{Y/2}^Y m(y, δy) dy dδ = (3/16) Δ²Y² log(1/Δ) + (9/32) Δ²Y²` (`svModel_avg`).
- `MPCClean/SVAvgGeneral.lean`: run 23, the pieces of `SVAvgMainStatement`. The reduction for a
  general bounded measurable integrand,
  `∫₀^Δ ∫_{Y/2}^Y g(y, δy) dy dδ = ∫₀^{ΔY} ∫_{max(Y/2, h/Δ)}^Y g(y, h)/y dy dh` (`genAvg_eq_reduced`);
  `|m(y, h)| ≤ y + D² + D` (`svModel_abs_le`); integration by parts for the model and for `f² - m`
  against `J_M(t, h) = ht log(t/h)` and `E = J - J_M` (`svModel_integral_div_eq`,
  `winSq_sub_model_integral_div_eq`); `|∫_a^b (f² - m)/y| ≤ 3β` when `|E(t, h)| ≤ βt` on `[a, b]`,
  `b ≤ 2a` (`abs_integral_sub_model_le`); the unconditional small-window bound
  `|J(X, h) - hX log X| ≤ δ hX log X + (4 + 2·smallC) hX` for all `0 ≤ h < 1` (`contVar_small_real`);
  and the pointwise error `|E(t, h)| ≤ (ε h log Y + (4 + 2·smallC) h + 4h log log Y + H) t` from
  `ContVarAsymp θ` (`svE_bound`).
- `MPCClean/SVAvgMain.lean`: run 23, `SVAvgMainStatement` proved (`svAvgMain_holds`), hence
  `SVAvgStatement` (`svAvg_holds`) and `SaffariVaughanStatement` (`saffariVaughan_holds`).
  `goldstonMontgomery_of_gmConverse` derives `GoldstonMontgomeryStatement` from `GMConverseStatement`
  alone, and `fNearOne_of_avgPair_gmc` is the backbone with one unproved named input left,
  `GMConverseStatement` (Goldston–Montgomery 1987, converse direction), plus RH inside `FNearOne`
  and the open hypothesis `AvgPairHyp η`. These are implications: `ContVarAsymp θ` and
  `AvgPairHyp η` are open, and nothing here bears on the core barrier.
- `MPCClean/FejerTauber.lean`: run 24, angle 13 step 14, toward G3, the Tauberian step inside
  `GMConverseStatement` (Goldston–Montgomery 1987, Lemma 4; Chan's Lemma 3.5). States G3 as
  `FejerTauberStatement` (proved in run 28, `FejerAssembly.lean`). Proved here: the Fejér kernel bounds
  `0 ≤ (sin κt/t)² ≤ min(κ², t⁻²)` and Jordan's lower bound (`fejerKer_lower`); the Fejér integral
  `I_f(κ) = ∫_{t>0} (sin κt/t)² f(t) dt` is a genuine integral when `0 ≤ f ≤ C₀ log²(t + 2)`
  (`fejer_integrableOn`); the a priori bound `∫₀ᵁ f ≤ (π²/4) U² I_f(1/U)` (`fejer_apriori`,
  `fejer_apriori_window`); and the integration-by-parts identity `fejer_ibp` behind the
  representation of the smoothed indicator `φ_{N,a}` as a Fejér mixture. States
  `FejerKernelIntegralStatement`, `FejerCrudeBoundStatement` and `ConvReprStatement`, all three
  proved in run 25 (below).
- `MPCClean/FejerKernel.lean`: run 25, K1: `∫_{t>0} (sin κt/t)² dt = πκ/2` for `κ > 0`
  (`fejerKernelIntegral_holds`; not in Mathlib; Goldberg–Vinciguerra, arXiv 2608.07366, prove it
  in Lean outside Mathlib by another route), via `t⁻² = ∫_{y>0} y e^{-ty} dy`, Fubini on
  `(0, ∞)²` (`integrable_lapF`, `integral_fejerKer_one`), the Laplace integral
  `∫_{t>0} e^{-yt} sin² t dt = 2/(y(y² + 4))` and `∫_{y>0} 2/(y² + 4) dy = π/2`.
- `MPCClean/FejerRepr.lean`: run 25, L3: `ConvReprStatement` (`convRepr_holds`), the smoothed
  indicator `φ_{N,a}` as an atom plus a bounded density of Fejér kernels, from the cosine form
  `(sin Nv/v)² = 2∫₀ᴺ (N - λ) cos(2λv) dλ`, three swaps on boxes and `fejer_ibp`.
- `MPCClean/FejerCrude.lean`: run 25, `FejerCrudeBoundStatement` (`fejerCrudeBound_holds`):
  `I_f(κ) ≤ C₀ (κL² + κ(L² + 2L + 2))`, `L = log(1/κ + 2)`, by splitting at `t = 1/κ`.
- `MPCClean/FejerSandwich.lean`: run 25, L1 of run 24's G3 chain (not the backbone's L1), the majorant: `φ_{N,1+δ}(u) ≥ 1 - 2/(πNδ)` for
  `0 < u ≤ 1` (`convCut_majorant`), and the scaling `K(λ, t/T) = T² K(λ/T, t)`. It states
  `MinorantStatement` (L2), `ConvCutLeOneStatement` and `MixtureStatement` (L4), all three proved
  in run 26 (below).
- `MPCClean/FejerMixture.lean`: run 26, angle 13 step 16. Proves `ConvCutLeOneStatement`
  (`convCutLeOne_holds`: `φ_{N,a} ≤ 1`), `MinorantStatement` (`minorant_holds`, L2:
  `φ_{N,1-δ}(u) ≤ 2/(πNδ²u²)` and `∫₀² (sin λu/u)² dλ = u⁻²(1 - sin 4u/(4u)) ≥ 3/(4u²)` for
  `u ≥ 1`) and `MixtureStatement` (`mixture_holds`, L4, by Fubini on `(0, ∞) × (0, Λ]` with the
  majorant `min(Λ², T²/t²) f(t) W`). Also: L4 applied to `φ_{N,a}` through L3 (`convCut_mixture`,
  with `|w_{N,a}| ≤ (4/(πN))(a + a²N)(2a)` and `w_{N,a}` measurable); `t ↦ f(t) φ(t/T)` is
  integrable on `(0, ∞)` for a Fejér mixture and for `φ_{N,a}` (`mixture_integrable`,
  `convCut_integrable`); the mass of a Fejér mixture, `T (π/2)(βΛ + ∫₀^Λ wλ)` (`mixture_one`,
  from L4 with `f ≡ 1` and K1); and `convCut_coef_of_mass`, which turns the mass statement into
  the main-term coefficient `a` of `φ_{N,a}`. Stated here: `MixtureAsympStatement` (L5–L6,
  the main term of a mixture from the window hypothesis) and `ConvCutMassStatement`
  (`∫₀^∞ φ_{N,a} = a`), both proved in run 28 (below).
- `MPCClean/FejerAssembly.lean`: run 28, angle 13 step 17. Proves `ConvCutMassStatement`
  (`convCutMass_holds`, through the antiderivative `G(R) = (Q(R + a) - Q(R - a))/(πN)` of
  `φ_{N,a}`, with `Q` the second primitive of `(sin Nv/v)²`), `MixtureAsympStatement`
  (`mixtureAsymp_holds`, from the explicit `mixture_asymp_bound`: the window gives the main term on
  `[(2 log T)⁻¹, Λ]`, the crude bound controls `[0, (2 log T)⁻¹]`) and G3, `FejerTauberStatement`
  (`fejerTauber_holds`), by the sandwich `(1 - τ) 1_{(0,T]} ≤ φ_{N,1+δ}(·/T)` and
  `φ_{N,1-δ}(·/T) - c ∫₀² K(λ, ·/T) dλ ≤ 1_{(0,T]}` with `δ = min(ε', 1)/8`, `N = 8/(3δ³)`,
  `τ = 2/(πNδ) ≤ δ`, `cπ = δ`. G3 is known mathematics (a uniform windowed leading-order variant
  of Goldston–Montgomery 1987, Lemma 4; Chan's Lemma 3.5). `GMConverseStatement` still needed G1
  (zero counting) and G2 (Montgomery's explicit formula) at run 28; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/GMConverseSplit.lean`: run 29, angle 13 step 18. Proves `gmConverse_of_split`:
  `GMConverseStatement` follows from G1 (run 12's `TruncationStatement`,
  `F(X, T) = (2/π) ∫₀ᵀ |Z(X, t)|² dt + O(log³ T)` with `Z` the full zero sum), G2
  (`PrimesToFejerStatement`: under RH, `RelVarAsymp A₂` gives the Fejér integral of
  `f_X = 4|Z(X, ·)|²` (`montF`) on `[(2X log X)⁻¹, 2X^{-1/A₂} log² X]`), `ZeroSumConvergesStatement`
  (the truncations `zeroCauchySum` converge), `ZeroSumBoundStatement` (`|Z(X, t)|² ≤ C₀ log²(t + 2)`
  with `C₀` independent of `X`, Chan's Lemma 3.7) and G3 (`fejerTauber_holds`). Also proved:
  `f_X` is measurable (`measurable_montF`, as a pointwise limit of the truncations), so it meets
  G3's growth condition (`montF_logSqBounded`); G3's window at `T` lies inside G2's range at
  `X = T^α` for `1 ≤ α ≤ A₂` (`window_nest`); the final estimate (`gmConverse_final_bound`); and
  the backbone `fNearOne_of_avgPair_g12` with those four named inputs besides RH and `AvgPairHyp η`.
  G1 and the two zero-sum facts are classical; G2 is known in substance (Goldston–Montgomery 1987,
  Chan §4) but not stated in this exact form in the literature. The two zero-sum facts are proved
  from one input in `ZeroSumChan.lean` (below); G1 is proved from `LocalZeroCountStatement` in run 31
  (`TruncationProof.lean`), and G2 is not proved, since Mathlib has no explicit formula. Nothing here bears on `AvgPairHyp η`.
- `MPCClean/ZeroSumChan.lean`: run 29, per review. Proves `ZeroSumConvergesStatement`
  (`zeroSumConverges_of_chan`) and `ZeroSumBoundStatement` (`zeroSumBound_of_chan`, `C₀ = C²`) from
  `ChanLemma37Statement`, Chan's Lemma 3.7 on the truncations,
  `∑_{γ∈Γ T} (1/(1 + (t - γ)²) + 1/(1 + (t + γ)²)) ≤ C log(t + 2)` for `t ≥ 0` (`cauchyMaj`): the zero
  data are nested (`zeroData_mono`), `|x^{iγ}| = 1` gives `‖zeroCauchySum‖ ≤ cauchyMaj`, the majorant
  is even in `t` and monotone and bounded in `T`, so the truncations are Cauchy. Then
  `gmConverse_of_chan` and the backbone `fNearOne_of_avgPair_chan` need three named inputs,
  `TruncationStatement` (G1), `ChanLemma37Statement` and `PrimesToFejerStatement` (G2), besides RH and
  `AvgPairHyp η`.
- `MPCClean/ZeroCounting.lean`: run 30, angle 13 step 19. Proves `ChanLemma37Statement` from the
  classical local zero count `LocalZeroCountStatement` (Titchmarsh Thm 9.2, Davenport ch. 15:
  `#{γ ∈ Γ T : u < γ ≤ u + 1} ≤ C log(|u| + 2)`, unconditional), `chanLemma37_of_localCount`. Steps:
  unit blocks at distance `j` from `t` (`cauchy_le_blocks`), block counts as sums of indicators
  (`sum_map_blockInd`), `log(|t| + j + 3) ≤ log(|t| + 2) + log(j + 2)` (`log_block_le`), the
  telescoping bounds `∑_{j<J} 1/(1 + j²) ≤ 4` and `∑_{j<J} log(j + 2)/(1 + j²) ≤ 8`, and the general
  bound `∑_{γ∈s} 1/(1 + (t - γ)²) ≤ 32 C log(|t| + 2)` for every finite multiset with block counts
  `≤ C log(|u| + 2)` (`cauchySum_le_of_blockCount`). Also `oneSidedSum_bound_of_localCount`
  (`‖∑_{γ∈Γ T} x^{iγ}/(1 + (t - γ)²)‖ ≤ C log(|t| + 2)`, an ingredient toward `TruncationStatement`,
  used in run 31's `TruncationProof.lean`), and
  `gmConverse_of_lzc` and the backbone `fNearOne_of_avgPair_lzc` with named inputs
  `TruncationStatement` (G1), `LocalZeroCountStatement` and `PrimesToFejerStatement` (G2), besides RH
  and `AvgPairHyp η`. This swaps one classical input (Chan's lemma) for a more elementary one by
  routine unit-block summation; it does not reduce the number of unproved inputs.
- `MPCClean/CauchyDecay.lean`: run 30, toward `TruncationStatement`. The decay bound
  `cauchySum_le_of_blockCount_far`: with block counts `≤ C log(|u| + 2)`, if every point is at
  distance `≥ m + 1` from `t`, then `∑ 1/(1 + (t - γ)²) ≤ 8 C (log(|t| + 2) + log(m + 1) + 2)/(m + 1)`.
  Steps: `exists_block`, the majorant from index `m` (`cauchy_le_blocks_from`), and shifted
  telescoping sums (`sum_inv_one_add_sq_from`, `sum_log_div_one_add_sq_from`). Applied to
  `TruncationStatement` in run 31 (`TruncationProof.lean`).
- `MPCClean/TruncationBounds.lean`: run 31, the elementary inputs of `TruncationProof.lean`: block
  counts are monotone (`blockCount_mono`), zeros added between heights `T ≤ T'` lie above `T`
  (`zeroData_split_gt`), `∑_{j<J} 1/(j + 1) ≤ 2 log(J + 1)`, the weighted block sum
  `∑_{γ∈s} 1/(1 + |γ - t|) ≤ 4 C log(|t| + J + 2) log(J + 1)` (`sum_inv_one_add_abs_le`), the decay
  bound at a real distance `d ≥ 0`, `∑ 1/(1 + (t - γ)²) ≤ 64 C (log(|t| + 2) + log(d + 1) + 2)/(1 + d)`
  (`cauchySum_le_of_blockCount_dist`), the scaled Cauchy integral `∫_ℝ dt/(w² + (t - c)²) = π/w` for
  `w ≥ 1` (`integral_scaledCauchy`), `∫₀ᵀ ((1 + t)⁻¹ + (1 + T - t)⁻¹) = 2 log(1 + T)`
  (`integral_inv_pair`), the split `zeroCauchySum = oneSidedSum + reflSum`, and integrability of
  `|S_T|²` on `ℝ`.
- `MPCClean/TruncationProof.lean`: run 31, angle 13 step 20. Proves `TruncationStatement` (G1) from
  `LocalZeroCountStatement` alone (`truncation_of_localCount`; the `RiemannHypothesis →` hypothesis of
  `TruncationStatement` is not used, because the zero data list critical-line zeros, so
  `|x^{iγ}| = 1` by definition; constant
  `14·10⁶ max(C, 0)²`). The tails `t ∉ (0, T]` cost `≤ 2048 π C² log³(T + 2)`
  (`tail_integral_le_log`, via the integrable majorant `tailMaj`); on `[0, T]`,
  `‖Z(t) - S_T(t)‖ ≤ 640 C log(T + 2)((1 + t)⁻¹ + (1 + T - t)⁻¹)` (`norm_zeroSum_sub_le`), so the
  cross terms cost `≤ 1720320 C² log³(T + 2)` (`cross_term_le`). Hence `gmConverse_of_lzc_g2` and the
  backbone `fNearOne_of_avgPair_lzc_g2` need two named inputs, `LocalZeroCountStatement` and
  `PrimesToFejerStatement` (G2), besides RH and `AvgPairHyp η`.
- `MPCClean/LocalCount.lean`: run 32, angle 13 step 21. Proves `LocalZeroCountStatement` from one
  named analytic input, `ZetaStripGrowthStatement` (`‖ζ(s)‖ ≤ A(|Im s| + 2)^K` for
  `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1`; classical, not in Mathlib), with Mathlib's Jensen formula
  (`AnalyticOnNhd.circleAverage_log_norm`): `localZeroCount_of_growth`. Steps: `‖ζ(s)‖ ≥ 2 - π²/6`
  on `Re s = 2` (`norm_riemannZeta_ge_of_re_eq_two`); the divisor of an analytic function is
  `analyticOrderNatAt` (`divisor_eq_analyticOrderNatAt`); Jensen's inequality for a finite set of
  points in the disc of radius `r` (`jensen_count`); for `u ≥ 3`, the disc of radius `7/4` about
  `2 + i(u + 1/2)` avoids `s = 1` and its circle lies in the strip, and the disc of radius `8/5`
  holds `1/2 + i(u, u + 1]`; for `u < 3` the block count is at most `#Γ(4)`. Hence
  `fNearOne_of_avgPair_growth_g2` needs `ZetaStripGrowthStatement` and `PrimesToFejerStatement` (G2)
  besides RH and `AvgPairHyp η`. This swaps `LocalZeroCountStatement` for a more elementary classical
  input; the number of unproved named inputs stays at two.
- `MPCClean/ZetaGrowth.lean`: run 33, angle 13 step 22. Proves `ZetaStripGrowthStatement` with
  `A = 10`, `K = 1` (`zetaStripGrowth_holds`): `‖ζ(s)‖ ≤ 10(|Im s| + 2)` for `1/4 ≤ Re s ≤ 4`,
  `|Im s| ≥ 1` (`norm_riemannZeta_le_strip`). Steps: for `Re s > 1`, `ζ(s) = s/(s - 1) - s G(s)` with
  `G(s) = ∫_{t>1} {t} t^{-s-1} dt` (`riemannZeta_eq_of_one_lt_re`, from Mathlib's Abel-summation
  formula `LSeries_eq_mul_integral`); `G` is the Mellin transform of `{t}·1_{t>1}` at `-s`, so it is
  complex differentiable on `Re s > 0` (`differentiableAt_fracIntegral`); the identity theorem on the
  convex open sets `{Re s > 0, ±Im s > 1/2}` extends the formula there (`riemannZeta_eq_fracIntegral`);
  `‖G(s)‖ ≤ 1/Re s` (`norm_fracIntegral_le`). Hence `LocalZeroCountStatement`,
  `TruncationStatement` (G1) and `ChanLemma37Statement` are theorems (`localZeroCount_holds`,
  `truncation_holds`, `chanLemma37_holds`; also `zeroSumConverges_holds`, `zeroSumBound_holds`), and the
  backbone `fNearOne_of_avgPair_g2` needs one named
  input, `PrimesToFejerStatement` (G2), besides RH and `AvgPairHyp η`. Classical (Titchmarsh §2.1),
  only formalized here.
- `MPCClean/FejerPlancherel.lean`: run 34, angle 13 step 23, the Fourier part of G2. The cosine
  transform of the Fejér kernel, `∫_{t>0} (sin κt/t)² cos(ut) dt = (π/4)(2κ - |u|)₊` for `κ ≥ 0`
  (`integral_fejerKer_mul_cos`, from `∫_{t>0} (1 - cos at)/t² dt = π|a|/2`, `integral_oneCosKer`);
  the window overlap `∫_ℝ 1{u < a ≤ u + 2κ} 1{u < b ≤ u + 2κ} du = (2κ - |a - b|)₊`
  (`integral_winInd_mul`); and the Fejér–Plancherel identity
  `∫_{t>0} (sin κt/t)² |D(t)|² dt = (π/4) ∫_ℝ W(u)² du`, `W(u)` the mass of the window `(u, u + 2κ]`,
  for finite sums with real coefficients and real frequencies (`fejerPlancherel_finite`), for
  `D(t) = ∫ ρ e^{-iφt} dμ` with `μ` s-finite, `ρ ∈ L¹(μ)` real and `φ` measurable, by Fubini
  (`fejerPlancherel_measure`), and for Dirichlet polynomials in `fejerInt` form
  (`fejerPlancherel_dirichlet`; `winInd_log_eq`: the window is `e^u < n ≤ e^{2κ} e^u`, so
  `1 + δ = e^{2κ}`). States, without proof, the two classical RH inputs the rest of G2 needs besides
  `ExplicitFormulaLemmaStatement`: `VonKochStatement` (`|ψ(x) - x| ≤ C √x log² x`) and
  `SaffariVaughanBoundStatement` (`I(X, δ) ≤ C δ X² log²(2/δ)` for `0 < δ ≤ 1`, Saffari–Vaughan
  1977). The identity is applied to the explicit formula's prime-minus-main-term side in
  `G2Plancherel.lean` (run 35); G2 is derived from the three RH inputs in `G2Assembly.lean` (run 41).
  `VonKochStatement` is derived from Ingham's `ψ₁` formula (`PsiOneExplicitStatement`) in
  `VonKoch.lean` (run 42). Classical, only formalized here.
- `MPCClean/G2Plancherel.lean`: run 35, angle 13 step 24, G2b. Applies `fejerPlancherel_measure` to
  the prime-minus-main-term side of Montgomery's explicit formula, a measure on `ℕ ⊕ ℝ`
  (`g2Measure`: counting measure on `ℕ`, the density vanishing off prime powers, and Lebesgue
  measure on `(0, ∞)`; density `Λ(n) a_n(X)` at `log n` and `-a(v/X)` at `log v`,
  `a(v) = min(v^{1/2}, v^{-3/2})`, `contWeight`). Proves the density is in `L¹`
  (`integrable_g2Rho`, from `Λ(n) a_n(X) ≤ 4X^{3/2} n^{-5/4}`), the Mellin transform
  `∫_0^∞ a(v/X) v^{-it} dv = 2X^{1-it}/((1/2 + it)(3/2 - it))` (`mellin_contWeight`), and, for
  `X > 0` and `κ ≥ 0`, `∫_{t>0} (sin κt/t)² |D_X(t) - M_X(t)|² dt = (π/4) ∫_ℝ W_X(u)² du` with
  `D_X(t) = ∑ Λ(n) a_n(X) n^{-it}` and `M_X(t)` the main term of `ExplicitFormulaLemmaStatement`
  (`primeDirichlet`, `mainTerm`) and `W_X(u) = ∑_{e^u < n ≤ e^{2κ} e^u} Λ(n) a_n(X) -
  ∫_{e^u}^{e^{2κ} e^u} a(v/X) dv` (`windowMass`) (`g2b_holds`). Also: `t ↦ D_X(t) - M_X(t)` is
  continuous and the Fejér integrand is integrable on `t > 0` (`continuous_primeDirichlet_sub_mainTerm`,
  `integrableOn_fejer_normSq`). G2a is in `G2Explicit.lean` (run 36, conditional on
  `ExplicitFormulaLemmaStatement`); weight removal (G2c) holds window by window in
  `G2WeightRemoval.lean` (run 37), and its `u`-integral holds conditional on RH and
  `VonKochStatement` (`weightRemoval_of_vonKoch`, `G2WeightIntegral.lean`, run 38), partial summation
  (G2d) holds unconditionally (`g2d_uncond`, `g2d_relVar`, `G2Tonelli.lean`, run 39), and the
  asymptotics (G2e) hold conditional on RH, `SaffariVaughanBoundStatement` and `RelVarAsymp A₂`
  (`g2e_holds`, `G2Asymp.lean`, run 40); their assembly derives G2 from the three stated RH inputs
  (`primesToFejer_of_inputs`, `G2Assembly.lean`, run 41). Classical (Goldston–Montgomery 1987; Goldston's notes §9),
  only formalized here.
- `MPCClean/G2Explicit.lean`: run 36, angle 13 step 25, G2a. Assuming RH and the stated (unproved)
  input `ExplicitFormulaLemmaStatement`, compares the zero-sum side with the prime side inside the
  Fejér integral. With `f_X = 4|Z(X, ·)|²`, `B_X = D_X - M_X` and
  `E = C₁ crudeMaj(κ)/X` (`crudeMaj κ = κL² + κ(L² + 2L + 2)`, `L = log(1/κ + 2)`), there is `C₁ ≥ 0`
  depending only on the explicit formula's constant such that for `X ≥ 1` and `κ > 0`:
  `|√(X I_{f_X}(κ)) - √(I_{|B_X|²}(κ))| ≤ √E` (`g2a_of_explicitFormula`),
  `|X I_{f_X}(κ) - I_{|B_X|²}(κ)| ≤ E + 2√(I_{|B_X|²}(κ) E)` (`g2a_sq_of_explicitFormula`), and, with
  `g2b_holds`, the same with `(π/4) ∫ W_X²` in place of `I_{|B_X|²}(κ)` (`g2a_window_of_explicitFormula`).
  Inputs proved here: `|X^{1/2-it}| = √X` (`norm_cpow_half_sub`), `|2X^{1/2-it}Z|² = X f_X`
  (`normSq_zeroSide`), the reduction from the explicit formula's error to the pointwise remainder
  bound `X^{-1/2}(log(|t| + 2) + 2|C|)` (`norm_add_le_of_explicit`), `|a|² ≤ (1 + l)|b|² + (1 + 1/l)|a + b|²` (`normSq_le_weighted`) and
  its optimization over `l` (`sqrt_le_of_forall_weighted`). Also, unconditionally, `u ↦ W_X(u)²` is
  integrable for `X > 0`, `κ ≥ 0` (`integrable_windowMass_sq`, via `integrable_fWin_sq`), the `u`-side
  regularity G2c needs. Classical (Montgomery 1973;
  Goldston–Montgomery 1987), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/G2WeightRemoval.lean`: run 37, angle 13 step 26, G2c (weight removal) window by window.
  With `Y = e^u`, `Y' = e^{2κ} Y`, `A = a(Y/X)`, `E(v) = ψ(v) - v` (`psiErr`) and
  `Δ_κ(Y) = ψ(Y') - ψ(Y) - (Y' - Y)` (`windowDelta`): Abel summation against `E`
  (`abelPhi_eq`, from Mathlib's `sum_mul_eq_sub_sub_integral_mul` plus integration by parts) and its
  one-sign bound (`abelPhi_bound`); `W_X(u) - A Δ_κ(Y) = ∑_{Y < n ≤ Y'} Λ(n)(a(n/X) - A) -
  ∫_Y^{Y'} (a(v/X) - A) dv` (`windowMass_sub_eq`); `e^{-3κ} A ≤ a(v/X) ≤ e^κ A` on the window
  (`contWeight_window_bounds`). Main results: unconditionally, for `X > 0`, `0 ≤ κ ≤ 1` and any
  `M ≥ sup_{[Y, Y']} |E|`, `|W_X(u) - A Δ_κ(Y)| ≤ 24 κ A M` (`windowMass_sub_le`, the window split at
  the kink `v = X`); under RH and the stated (unproved) `VonKochStatement`,
  `|E(v)| ≤ C₀ √v log²(v + 2)` for `v ≥ 0` and so `|W_X(u) - A Δ_κ(Y)| ≤ 24 κ A C₀ √Y' log²(Y' + 2)`
  (`psiErr_bound_of_vonKoch`, `windowMass_sub_le_of_vonKoch`). States the `u`-integral
  `WeightRemovalStatement` (`∫ (W_X - A Δ_κ)² du ≤ C₂ κ² X log⁴ X` for `X ≥ 2`, `0 < κ ≤ 1`, with
  integrability), proved from `VonKochStatement` in `G2WeightIntegral.lean`. Classical (Goldston's
  notes §9, the step to eq. 9.9; Goldston–Montgomery 1987), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/G2WeightIntegral.lean`: run 38, angle 13 step 27, G2c's `u`-integral.
  `VonKochStatement → WeightRemovalStatement` (`weightRemoval_of_vonKoch`): under RH and the stated
  (unproved) `VonKochStatement`, for `X ≥ 2` and `0 < κ ≤ 1`, `u ↦ (W_X(u) - a(e^u/X) Δ_κ(e^u))²` is
  integrable and its integral is at most `C₂ κ² X log⁴ X`, `C₂ = 18432 · 2401 · π · C₀²`. Inputs:
  unconditionally `u ↦ W_X(u)` is integrable (`integrable_windowMass`, from `integrable_fWin`: the
  window mass of an `L¹` density against an s-finite measure has `‖W‖₁ ≤ 2κ‖ρ‖₁`); the majorant
  `a(Y/X)² Y' log⁴(Y' + 2) ≤ 8 X (log X + 4)⁴ e^{-|u - log X|}` for `X ≥ 2`, `κ ≤ 1`
  (`weight_sq_majorant`); `e^{-|t|} ≤ 4/(1 + t²)` (`wi_exp_neg_abs_le`), so the integrand is at most
  `18432 C₀² κ² X (log X + 4)⁴/(1 + (u - log X)²)` (`weightRemoval_sq_le`), whose integral is `π`
  times the constant (`integral_scaledCauchy`). Classical (Goldston's notes §9; Goldston–Montgomery
  1987), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/G2PartialSum.lean`: run 38, angle 13 step 28, G2d (partial summation), first half. With
  `Δ(y) = ψ(e^{2κ} y) - ψ(y) - (e^{2κ} y - y)` (`relDelta`; `windowDelta κ u = Δ(e^u)`) and
  `w_X(y) = X³ max(X, y)⁻⁴` (`psWeight`): `a(y/X)² = y w_X(y)` (`contWeight_sq_eq_mul_psWeight`), the
  change of variables `∫_ℝ e^u g(e^u) du = ∫_{y>0} g` for every `g` and its `L¹` form
  (`integral_exp_mul_comp_exp`, `integrableOn_Ioi_iff_integrable_exp_mul`, from Mathlib's
  `integral_image_eq_integral_abs_deriv_smul`), hence
  `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = ∫_{y>0} Δ(y)² w_X(y) dy` for `X > 0` (`integral_weighted_windowDelta_sq`).
  Under RH and `VonKochStatement` the integrand is integrable for `X ≥ 2`, `0 < κ ≤ 1`
  (`integrable_weighted_windowDelta_sq`, `integrableOn_weighted_relDelta_sq`; `G2Tonelli.lean` makes it
  unconditional with `ψ(x) ≤ (log 4 + 4)x`). States `TonelliWeightStatement` (proved in run 39,
  `tonelliWeight_holds`)
  (`∫_{y>0} g w_X = 4X³ ∫_{Y>X} (∫_{(0,Y]} g) Y⁻⁵ dY` for measurable `g ≥ 0` with `g w_X ∈ L¹`), and
  derives G2d from it (`g2d_of_tonelli`: `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} I₀(Y) Y⁻⁵ dY`,
  `I₀(Y) = ∫_{(0,Y]} Δ²`, Goldston's eq. 9.9 form). Classical, only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/G2Tonelli.lean`: run 39, angle 13 step 29, G2d's second half. The kernel integral
  `∫_{Y>c} Y⁻⁵ dY = c⁻⁴/4` (`integral_Ioi_inv_pow_five`); the kernel `K_g(y, Y) = g(y) Y⁻⁵ 1{0 < y < Y}`
  (`tonKer`), its sections (`integral_tonKer_left`: `g(y) max(X, y)⁻⁴/4`; `integral_tonKer_right`:
  `(∫_{(0,Y]} g) Y⁻⁵`) and its integrability on `(0, ∞) × (X, ∞)` (`integrable_tonKer`); Fubini gives
  `TonelliWeightStatement` (`tonelliWeight_holds`). Chebyshev's bound `ψ(x) ≤ (log 4 + 4)x` gives
  `Δ(y)² ≤ ((log 4 + 5) e^{2κ} y)²` (`relDelta_sq_le`), so `Δ² w_X ∈ L¹(0, ∞)` for `X > 0`, `κ ≥ 0`
  without RH (`integrableOn_weighted_relDelta_sq_uncond`), and G2d holds unconditionally
  (`g2d_uncond`: `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = 4X³ ∫_{Y>X} I₀(Y) Y⁻⁵ dY` for `X > 0`, `κ ≥ 0`).
  The bridge to Goldston's `relVar` with `δ = e^{2κ} - 1`: `I₀(Y) = relVar Y δ + ∫_{(0,1]} Δ²` for
  `Y ≥ 1` (`integral_Ioc_relDelta_sq_eq`), hence `g2d_relVar` (`X ≥ 1`, `κ ≥ 0`). Inputs for G2e, all
  unconditional: `u ↦ a(e^u/X)² Δ_κ(e^u)²` is integrable (`integrable_weighted_windowDelta_sq_uncond`),
  `Y ↦ I₀(Y) Y⁻⁵` and `Y ↦ relVar(Y, δ) Y⁻⁵` are integrable on `(X, ∞)`
  (`integrableOn_I0_mul_inv_pow_five`, `integrableOn_relVar_mul_inv_pow_five`),
  `∫_{(0,1]} Δ² ≤ ((log 4 + 5) e^{2κ})²` (`integral_Ioc_zero_one_relDelta_sq_le`) and
  `∫_{Y>c} Y⁻³ dY = c⁻²/2` (`integral_Ioi_inv_pow_three`). Classical
  (Goldston–Montgomery 1987; Goldston's notes §9), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/G2Asymp.lean`: run 40, angle 13 step 30, G2e. With `V(X, δ) = 4X³ ∫_{Y>X} relVar(Y, δ) Y⁻⁵ dY`
  (`wVar`): if `RelVarAsymp A₂` holds (`A₂ ≥ 1`) and `relVar Y δ ≤ C δ Y² log²(2/δ)` for `Y ≥ 2`,
  `0 < δ ≤ 1`, then `|V(X, δ) - X δ log(1/δ)| ≤ ε X δ log(1/δ)` for all large `X`, uniformly for
  `(X log X)⁻¹ ≤ δ ≤ 5 X^{-1/A₂} log² X` (`weightedVarAsymp_of_bound`; cut at `T = X (log X/5)^{A₂}`:
  the window check `g2e_window`, the main range `g2e_main_range`, the tail `g2e_tail`). The unit-interval
  term: `∫_ℝ a(e^u/X)² Δ_κ(e^u)² du = V(X, e^{2κ} - 1) + (∫_{(0,1]} Δ²)/X` (`g2d_wVar`). δ against
  `2κ`: `2κ ≤ e^{2κ} - 1 ≤ 2κ e^{2κ}` and `|δ log(1/δ) - 2κ log(1/κ)| ≤ 2κ (δ log(1/κ) + log 2 + 2κ)`
  (`exp_two_mul_sub_one_bounds`, `delta_log_sub_le`). G2e in κ-form on G2's range
  `(2X log X)⁻¹ ≤ κ ≤ 2X^{-1/A₂} log² X`: `|∫_ℝ a(e^u/X)² Δ_κ(e^u)² du - 2Xκ log(1/κ)| ≤ ε Xκ log(1/κ)`
  (`g2e_kappa_of_bound`). The RH forms, with the bound from `SaffariVaughanBoundStatement`, are
  `weightedVarAsymp_holds` and `g2e_holds`. `RelVarAsymp A₂` is a hypothesis, as in
  `PrimesToFejerStatement`. Classical in substance (Goldston–Montgomery 1987; Goldston's notes §9),
  only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/G2Assembly.lean`: run 41, angle 13 step 31, G2's assembly. The `L²` triangle inequality
  on `ℝ`, `|√∫f² - √∫g²| ≤ √∫(f - g)²` when `f²`, `g²`, `(f - g)²` are integrable, and its squared form
  `|∫f² - ∫g²| ≤ R + 2√(∫g² · R)` (`abs_sqrt_integral_sq_sub_le`, `abs_integral_sq_sub_le`); weight
  removal into the main term, `|∫W_X² - ∫a(e^u/X)²Δ_κ(e^u)²| ≤ R + 2√(SR)` under RH and
  `VonKochStatement` (`windowSq_sub_main_le`); `crudeMaj κ ≤ 26κ log²(1/κ)` when `log(1/κ) ≥ 1`
  (`crudeMaj_le_of_small`); and the ε-count on G2's range (`primesToFejer_of_inputs`):
  `ExplicitFormulaLemmaStatement`, `VonKochStatement` and `SaffariVaughanBoundStatement` give
  `PrimesToFejerStatement`. So the backbone needs RH, those three stated classical inputs and
  `AvgPairHyp η` (`fNearOne_of_avgPair_rhInputs`). The three inputs are stated, not proved;
  classical (Goldston–Montgomery 1987; Goldston's notes §9; Chan §4), only formalized; nothing here
  bears on `AvgPairHyp η`.
- `MPCClean/VonKoch.lean`: run 42, angle 13 step 32, `VonKochStatement` from Ingham's explicit
  formula for `ψ₁(x) = ∑_{n≤x} Λ(n)(x - n)` (`PsiOneExplicitStatement`, stated, not proved:
  `|ψ₁(x) - x²/2 + ∑_ρ x^{ρ+1}/(ρ(ρ+1))| ≤ C x` for `x ≥ 2` under RH, Ingham ch. IV Thm 28).
  Unsmoothing `h ψ(x) ≤ ψ₁(x + h) - ψ₁(x) ≤ h ψ(x + h)` (`psiOne_sub_ge`, `psiOne_sub_le`); per-zero
  increment bounds `12 h √x/(1 + |γ|)` and `40 x √x/(1 + γ²)` (`vk_term_sub_le_A`, `_B`); the zero-sum
  increment `≤ 24576 C (h √x log² x + √x log x)` from the local zero count, uniformly in the height
  (`psiOneZeroSum_sub_le`); `h = √x` (`vonKoch_of_smoothed`); so `vonKoch_of_psiOne` and the backbone
  corollary `fNearOne_of_avgPair_psiOne`. Under RH the truncated zero sums converge
  (`psiOneZeroSum_converges`), so only the bound is an input (`psiOneExplicit_of_bound`). Trades one
  stated classical input for a more basic one, which still carries the contour-integral content;
  classical (Ingham ch. IV), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/PsiOnePerron.lean`: run 43, angle 13 step 33, the first step toward
  `PsiOneExplicitStatement`: the Perron identity for `ψ₁` on the line `Re s = 2`, with no hypothesis
  beyond `x > 0`. The kernel `(1 - u)₊` has Mellin transform `1/(s(s+1))` for `Re s > 0`
  (`hasMellin_perronG`, from `hasMellin_one_Ioc`, `hasMellin_cpow_Ioc`, `hasMellin_sub`); Mathlib's
  Mellin inversion `mellinInv_mellin_eq` gives the kernel identity
  `∫_ℝ u^{-(2+iy)}/((2+iy)(3+iy)) dy = 2π (1 - u)₊` for `u > 0` (`perron_kernel`); summing it against
  `Λ(n)` at `u = n/x`, with the sum and integral swapped by `integral_tsum_of_summable_integral_norm`,
  gives `ψ₁(x) = (x/2π) ∫_ℝ L(Λ, 2+iy) x^{2+iy}/((2+iy)(3+iy)) dy` (`psiOne_perron`) and the same with
  `-ζ'/ζ` (`psiOne_perron_zeta`). The integrand is integrable (`integrable_perron_integrand`). The
  contour shift to `PsiOneExplicitStatement` is not here. Classical (the Riesz-mean kernel; Ingham
  ch. II and IV), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/PsiOneContour.lean`: run 44, angle 13 step 34, the first links of the contour shift from
  `psiOne_perron_zeta` toward `PsiOneExplicitStatement`, with no hypothesis about ζ. Pointwise bound
  `‖integrand(y)‖ ≤ perronSum · x² · (1 + y²)⁻¹`, `perronSum = ∑ ‖Λ(n) n^{-2}‖`
  (`norm_perronIntegrand_le`), and integrability of the `-ζ'/ζ` form (`integrable_perronIntegrand`).
  S2, truncation: `‖ψ₁(x) - (x/2π) ∫_{-T}^{T} (-ζ'/ζ)(2+iy) x^{2+iy}/((2+iy)(3+iy)) dy‖ ≤ x³ · perronSum/(πT)`
  for `x, T > 0` (`psiOne_perron_trunc`, via `∫_{|y|>T} (1 + y²)⁻¹ = π - 2 arctan T ≤ 2/T`). S3, the
  rectangle lemma: `rectBdry f a b c d` is the boundary integral in the orientation of Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, and `rectBdry (fun s => (s - p)⁻¹) = 2πi`
  for `p` strictly inside (`rectBdry_inv_sub`; each side by an exact branch of `log`, the corners by
  `log w - log(-w) = ±πi`). S4, the residue theorem for simple poles on a rectangle, given the
  principal parts (the `R(p)` are coefficients of an assumed decomposition): if
  `f = ∑_{p∈P} R(p)/(s - p) + g` on the closed rectangle off a finite set `P` of interior points and `g`
  is complex differentiable there, then `rectBdry f = 2πi ∑_{p∈P} R(p)` (`rectBdry_residues`). Still
  missing for the shift, among others: the principal-part decomposition of `(-ζ'/ζ)(s) x^{s+1}/(s(s+1))`
  (removable singularities), heights `T` off the ordinates, the passage from `∑ R(p)` to
  `psiOneZeroSum` (`ζ(1/2) ≠ 0`, equal orders at `ρ` and `ρ̄`), `ζ ≠ 0` and bounds for `ζ'/ζ` on
  `Re s = -1/2` and on horizontal lines, and `T → ∞`. PNT+ (PrimeNumberTheoremAnd) has the
  single-pole case (`ResidueTheoremOnRectangleWithSimplePole`) under another pin; S4 allows finitely
  many poles. Classical
  (Ingham ch. IV), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/PsiOneResidues.lean`: run 45, angle 13 step 35, the principal parts of the Perron
  integrand `h_x(s) = (-ζ'/ζ)(s) x^s/(s(s + 1))` (`perronH`; on `Re s = 2` it is `perronIntegrand`,
  `perronIntegrand_eq_perronH`) and the rectangle formula, with no hypothesis about ζ. S4′, the residue
  theorem from local principal parts: if `f` is differentiable at every point of the closed rectangle
  off a finite set `P` of interior points and `f - R(p)/(s - p) = O(1)` on `𝓝[≠] p`, then
  `rectBdry f = 2πi ∑ R(p)` (`rectBdry_residues_of_isBigO`; the `g` of `rectBdry_residues` is built by
  Mathlib's removable-singularity theorem, `differentiableAt_ite_limUnder`). S5a: `-F'/F + n/(s - ρ) = O(1)`
  when `F = (s - ρ)^n u` near `ρ`, `n ∈ ℤ`, `u(ρ) ≠ 0` (`negLogDeriv_sub_isBigO_of_eq`); for ζ at `ρ ≠ 1`
  with `n = analyticOrderNatAt ζ ρ` (`negLogDeriv_riemannZeta_sub_isBigO`) and at the pole `1` with
  residue `1` (`negLogDeriv_riemannZeta_sub_isBigO_one`, via `(s - 1)ζ(s)` extended by `1`,
  `differentiable_zetaMulSubOne`); multiplying by a function differentiable at `p`
  (`mul_sub_isBigO_of_isBigO`). Residues of `h_x`: `x/2` at `1`, `-ζ'(0)/ζ(0)` at `0`,
  `-m_ρ x^ρ/(ρ(ρ + 1))` at `ρ ∉ {0, -1, 1}`. The rectangle formula (`rectBdry_perronH`): for
  `-1 < a < 0`, `1 < b`, `c < 0 < d` and a finite set `Z` of interior points, none `0` or `1`, holding
  every zero of ζ in the closed rectangle, `∮ h_x = 2πi (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1)))`.
  Still missing for `PsiOneExplicitStatement`: building `Z` from the zero data `Γ T` (`ζ(1/2) ≠ 0`,
  equal orders at `ρ` and `ρ̄`), good heights `T` off the ordinates, bounds for `ζ'/ζ` on `Re s = a`
  and on horizontal lines, and `T → ∞`. Classical (Ingham ch. IV; Davenport chs. 12 and 17), only
  formalized; nothing here bears on `AvgPairHyp η`. `Z` from the zero data and the passage to
  `psiOneZeroSum` are in `PsiOneZeros.lean` (run 46).
- `MPCClean/PsiOneZeros.lean`: run 46, angle 13 step 36, the explicit formula for `ψ₁` at height `T`
  under RH, with the remaining edges kept exactly. M0 (no RH): with `Z` as in `rectBdry_perronH` on
  `[a, 2] × [-T, T]`, `∫_{-T}^{T} h_x(2 + iy) dy = 2π (x/2 - ζ'(0)/ζ(0) - ∑_{ρ∈Z} m_ρ x^ρ/(ρ(ρ + 1))) + E`,
  `E = perronEdges x a T = i(∫_a^2 h_x(σ - iT) - ∫_a^2 h_x(σ + iT)) + ∫_{-T}^{T} h_x(a + iy) dy`
  (`integral_perronIntegrand_eq`, `perron_integral_eq_rect`). `ζ(1/2) ≠ 0`
  (`riemannZeta_half_ne_zero`): `ζ(1/2) = -1 - G(1/2)/2` by the identity theorem on
  `{Re s > 0, Re s - Im s < 1}`, and `G(1/2) = ∫_{t>1} {t} t^{-3/2} dt ≥ 0`. Equal orders at `ρ` and `ρ̄`
  (`analyticOrderAt_riemannZeta_conj`, from Mathlib's `riemannZeta_conj`). The zero set
  `{1/2 ± iγ : γ ∈ Γ}` (`zeroSet`): inside the box when `ζ(1/2 + iT) ≠ 0` (`zeroSet_mem_box`), holding
  every zero of the rectangle under RH (`zeroSet_complete`), with
  `x ∑_{ρ∈zeroSet Γ} m_ρ x^ρ/(ρ(ρ + 1)) = psiOneZeroSum Γ x` (`sum_zeroSet_eq`). Under RH, for `x, T > 0`
  with `ζ(1/2 + iT) ≠ 0` and zero data `Γ` at height `T`:
  `(x/2π) ∫_{-T}^{T} h_x(2 + iy) dy = x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) perronEdges x (-1/2) T`
  (`perron_integral_eq_zeroSum`), and with truncation
  `‖ψ₁(x) - (x²/2 - x ζ'(0)/ζ(0) - psiOneZeroSum Γ x + (x/2π) E)‖ ≤ x³ perronSum/(πT)`
  (`psiOne_explicit_trunc`). Heights with `ζ(1/2 + iT) ≠ 0` exist in every `[T₀, T₀ + 1]`
  (`exists_height_ne_zero`). Still missing for `PsiOneExplicitStatement`: bounds for `ζ'/ζ` on the
  horizontal edges at good heights, and `T → ∞`; the left edge `Re s = -1/2` is bounded in
  `PsiOneLeftEdge.lean` (run 47), with the digamma bound it needs proved in `DigammaBound.lean` (run 48). Classical (Ingham ch. IV;
  Davenport chs. 12 and 17), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/GoodHeights.lean`: run 46, angle 13 step 36, M3. Pigeonhole: for a finite `S ⊆ ℝ`, some
  `t ∈ [a, a + 1]` has `|t - γ| ≥ 1/(2(#S + 1))` for all `γ ∈ S` (`exists_far_point`). Good heights,
  without RH: there is `c > 0` such that every `[T₀, T₀ + 1]`, `T₀ ≥ 2`, contains `T` with
  `|T - γ| ≥ c/log(T₀ + 3)` for every `γ` with `ζ(1/2 + iγ) = 0` (`exists_good_height`, from
  `localZeroCount_holds`), and such `T` are not ordinates (`good_height_ne_zero`). Only critical-line
  ordinates are avoided; under RH these are all the nontrivial zeros. Classical (Davenport chs. 15
  and 17), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/PsiOneLeftEdge.lean`: run 47, angle 13 step 37, M5, the left edge `Re s = -1/2` of the
  contour shift. Without hypotheses on ζ: `ζ(-1/2 + iy) ≠ 0` (`riemannZeta_leftPt_ne_zero`, from
  Mathlib's `riemannZeta_eq_zero_iff_of_re_nonpos`), `‖tan(π s/2)‖ ≤ 1` on the line
  (`norm_tan_leftPt_le`), `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n) n^{-3/2}` on `Re w = 3/2` (`norm_logDeriv_zeta_le_of_re`),
  and from Mathlib's `logDeriv_riemannZeta_one_sub` the bound
  `‖ζ'/ζ(-1/2 + iy)‖ ≤ leftConst + ‖ψ(-1/2 + iy)‖`, `ψ = Complex.digamma`
  (`norm_logDeriv_zeta_leftPt_le`); also `‖h_x(-1/2 + iy)‖ = ‖ζ'/ζ‖ x^{-1/2}/(1/4 + y²)`
  (`norm_perronH_leftPt`). **Stated here, proved in `DigammaBound.lean` (run 48):** `DigammaStripBoundStatement`,
  `‖ψ(s)‖ ≤ C log(|Im s| + 2)` on `1 ≤ Re s ≤ 2` (classical; Whittaker–Watson §12.16, Abramowitz–Stegun
  6.3.16 and 6.3.18; Mathlib v4.36.0 has no series or growth bound for `Complex.digamma`). It gives the
  line form `DigammaLeftBoundStatement` by the recurrence (`digammaLeftBound_of_strip`), and that gives
  L5 (`leftEdge_of_digamma`, `leftEdge_of_strip`): a `K` with `y ↦ h_x(-1/2 + iy)` integrable,
  `∫_ℝ ‖h_x(-1/2 + iy)‖ dy ≤ K x^{-1/2}` and `‖∫_{-T}^{T} h_x(-1/2 + iy) dy‖ ≤ K x^{-1/2}` for all
  `x > 0` and `T`; with the factor `x/2π`, `≤ K' x` for `x ≥ 1` (`leftEdge_scaled_of_strip`), the
  left-edge input of M6. Classical (Davenport ch. 17; Ingham ch. IV), only formalized; nothing here
  bears on `AvgPairHyp η`.
- `MPCClean/DigammaBound.lean`: run 48, angle 13 step 38, proves `DigammaStripBoundStatement`
  (`digammaStripBound_holds`, `C = 7/log 2 + 6`), so M5 holds with no stated input
  (`digammaLeftBound_holds`, `leftEdge_holds`, `leftEdge_scaled_holds`). D1: for real `x > 0`,
  `Complex.digamma x` is the real `Γ'(x)/Γ(x)` (`digamma_ofReal`), increasing by Mathlib's
  `Real.convexOn_log_Gamma` and `ConvexOn.monotoneOn_deriv` (`realDigamma_mono`). D2: partial sums
  of `t_n(s) = 1/(1 + n) - 1/(s + n)` (`digTerm`) are `(ψ(1 + K) - ψ(1)) - (ψ(s + K) - ψ(s))`
  (`sum_digTerm`). D3: for `1/2 < x ≤ 1` the error of the `(N + 1)`-term partial sum is in
  `[0, 1/(N + 1)]` (`partial_err_le`), so `ψ(x) = ψ(1) + ∑ t_n(x)` (`digamma_eq_digSeries_real`).
  D4: `‖t_n(s)‖ ≤ 2‖s - 1‖/(1 + n)²` on `Re s > 1/2` (`norm_digTerm_le`), the series is holomorphic
  on `{Re s > 1/2, |s| < R}` (`differentiableOn_tsum_digTerm`), and the identity theorem gives
  `ψ = ψ(1) + ∑ t_n` on `Re s > 1/2` (`digamma_eq_digSeries`). D5: on `1 ≤ Re s ≤ 2`,
  `‖t_n(s)‖ ≤ 6(1/(1 + n) - 1/(M + 1 + n))` for `|Im s| + 1 ≤ M ≤ |Im s| + 2`
  (`norm_digTerm_le_rTerm`), whose sum is `6 H_M` (`tsum_rTerm`), so
  `‖ψ(s)‖ ≤ 7 + 6 log(|Im s| + 2)`. Classical (DLMF 5.7.6 and 5.11.2; Abramowitz–Stegun 6.3.16
  and 6.3.18), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/PsiOneHorizontal.lean`: run 49, angle 13 step 39, M4, the horizontal edges
  `σ ± iT`, `-1/2 ≤ σ ≤ 2`, of the contour behind the explicit formula for `ψ₁`. Without
  hypotheses on ζ: `‖ζ'/ζ(w)‖ ≤ ∑ Λ(n) n^{-c}` for `1 < c ≤ Re w` (`norm_logDeriv_zeta_le_of_le_re`);
  `‖tan(πs/2)‖ ≤ 2` for `|Im s| ≥ 1` (`norm_tan_pi_mul_div_two_le`); the digamma bound on
  `-1 ≤ Re s ≤ 1`, `|Im s| ≥ 1` (`digamma_bound_mid`); and the reflection
  `‖ζ'/ζ(s)‖ ≤ ‖ζ'/ζ(1 - s)‖ + C log(|Im s| + 2) + const` there (`norm_logDeriv_zeta_reflect`).
  **Stated here:** `LandauLemmaStatement` (Montgomery–Vaughan, *MNT I*, Lemma 6.3), proved in
  `LandauLemma.lean` (run 51).
  Under RH and that statement: for `|T| ≥ 4` and `ε > 0` with `|T - γ| ≥ ε` for every ordinate
  `γ`, `‖ζ'/ζ(σ + iT)‖ ≤ K (1 + 1/ε) log(|T| + 2)` on `1/2 ≤ σ ≤ 3/2` (`norm_logDeriv_zeta_middle`,
  Landau's lemma on the disc of radius `7/4` about `2 + iT` with Jensen's count) and on
  `-1/2 ≤ σ ≤ 2` (`norm_logDeriv_zeta_horiz`); the horizontal edges are at most
  `5K (1 + 1/ε) log(T + 2) x²/T²` (`horizEdges_le`); and at the good heights of
  `exists_good_height`, `‖(x/2π) perronEdges x (-1/2) T‖ ≤ K₁ x + K₂ (1 + log(T₀ + 3)/c)
  log(T₀ + 3) x³/T₀²` for some `T ∈ [T₀, T₀ + 1]` (`perronEdges_good_height`). Classical
  (Titchmarsh Thm 9.6(A); Davenport chs. 15 and 17), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/PsiOneLimit.lean`: run 50, angle 13 step 40, M6, the limit `T → ∞`. Under RH, the
  explicit formula at one height as a real inequality,
  `|ψ₁(x) - x²/2 + psiOneZeroSum Γ x| ≤ ‖ζ'(0)/ζ(0)‖ x + B + x³ perronSum/(πT)` when the scaled
  edges are at most `B` (`psiOne_abs_le_of_trunc`); the explicit edge error
  `(1 + log(N + 3)/c) log(N + 3) ≤ (3 + 9/c) N` for `N ≥ 4` (`edgeErr_le`, `edgeErr_div_le`). Along
  good heights `T_n ∈ [n + 4, n + 5]` the truncations converge and the error tends to `0`, so
  **`LandauLemmaStatement → PsiOneExplicitStatement`** (`psiOneExplicit_of_landau`), hence
  `LandauLemmaStatement → VonKochStatement` (`vonKoch_of_landau`) and the backbone
  `fNearOne_of_avgPair_landau` (RH, `ExplicitFormulaLemmaStatement`, `LandauLemmaStatement`,
  `SaffariVaughanBoundStatement` and `AvgPairHyp η`). Classical (Ingham ch. IV, Thm 28; Davenport
  ch. 17), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/LandauZeroFree.lean`: run 50, the zero-free case of `LandauLemmaStatement`. L4: if `h`
  is holomorphic on `ball z₀ R`, `h z₀ = 0` and `Re h ≤ A` (`A > 0`), then
  `‖h'(z)‖ ≤ 8AR/(R - ρ)²` for `|z - z₀| ≤ ρ < R` (`norm_deriv_le_of_re_le`, from Mathlib's
  `Complex.borelCaratheodory_zero` and Cauchy's estimate). L3: a zero-free holomorphic `F` on a
  ball has a holomorphic `H` with `H z₀ = 0`, `F = F(z₀) e^H` and `H' = F'/F` there
  (`exists_log_ball`, from `DifferentiableOn.isExactOn_ball`). Together: if `F` is holomorphic and
  zero-free on `ball z₀ R` and `‖F‖ ≤ M ‖F(z₀)‖` there, then `‖F'/F(z)‖ ≤ 8 R log M/(R - ρ)²`
  for `|z - z₀| ≤ ρ` (`norm_logDeriv_le_of_zeroFree`). The zeros are divided out in `LandauLemma.lean`. Classical
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §3.9; Montgomery–Vaughan Lemma 6.3).
- `MPCClean/LandauLemma.lean`: run 51, angle 13 step 41, **`LandauLemmaStatement` proved**
  (`landauLemma_holds`). L1a: the order of `f` is finite on the connected closed ball. L1b: one
  zero divided out, `f = (z - ρ)^m g` with `g` analytic and `g ρ ≠ 0`
  (`exists_eq_sub_pow_mul`), then all zeros of the smaller ball by Finset induction,
  `f = ∏_{ρ∈Z}(z - ρ)^{m_ρ} · F` with `F` zero-free there (`exists_eq_prod_mul`). L2: on
  `|w - z₀| = r`, `|w - ρ| ≥ δr`, and the maximum modulus principle gives
  `‖F‖ ≤ M((1 - δ)/δ)^N ‖F(z₀)‖` on the smaller ball. L5: Jensen (`jensen_count`) for `f/f(z₀)`
  gives `N log(r/((1 - δ)r)) ≤ log M`. With `norm_logDeriv_le_of_zeroFree` and
  `logDeriv f = ∑ m_ρ/(z - ρ) + logDeriv F` (`logDeriv_prod_sub_pow`), the constant is
  `C = 8(1 - δ)r/(δr)² (1 + log((1 - δ)/δ)/log(r/((1 - δ)r)))`. Consequences:
  `psiOneExplicit_holds : PsiOneExplicitStatement`, `vonKoch_holds : VonKochStatement` (both
  stated under RH) and the backbone `fNearOne_of_avgPair_ef_sv` (RH,
  `ExplicitFormulaLemmaStatement`, `SaffariVaughanBoundStatement` and `AvgPairHyp η`). Classical
  (Titchmarsh §3.9; Montgomery–Vaughan Lemma 6.3; also formalized on the unit disc in the Strong
  PNT project, Lemma 382 `final_inequality`), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/MontPerron.lean`: run 52, angle 13 step 42, the first two links toward
  `ExplicitFormulaLemmaStatement` (Montgomery's explicit-formula lemma), with no hypothesis beyond
  `x > 0`. With `a(u) = min(u^{1/2}, u^{-3/2})` (`montA`, so `montWeight x n = a(n/x)`,
  `montWeight_eq_contWeight_one`) and `K(s) = 2/((s + 1/2)(3/2 - s))` (`montK`). E1: for
  `-1/2 < Re s < 3/2` the Mellin transform of `a` is `K(s)` (`hasMellin_montA`, from Mathlib's
  `hasMellin_cpow_Ioc` and `mont_hasMellin_Ioi`, `∫_{t>1} t^{s-1} t^a dt = -1/(s + a)` for
  `Re(s + a) < 0`). On `Re s = 5/4`, `‖K‖ ≤ 5(1 + y²)⁻¹` (`norm_montK_line_le`), and Mellin
  inversion gives `∫_ℝ u^{-(5/4+iy)} K(5/4 + iy) dy = 2π a(u)` for `u > 0` (`mont_kernel`). E2:
  `2π ∑ Λ(n) a(n/x) n^{-it} = ∫_ℝ (-ζ'/ζ)(5/4 + i(y + t)) x^{5/4+iy} K(5/4 + iy) dy` for `x > 0`,
  real `t` (`mont_perron`, `mont_perron_zeta`), with the integrand integrable
  (`integrable_mont_integrand`). Stated here: `DigammaLogStatement`,
  `‖ψ(s) - log(|Im s| + 2)‖ ≤ 4` on `1 ≤ Re s ≤ 2` (Stirling, DLMF 5.11.2), for the residue at
  `s = -1/2` (proved in run 57, `DigammaLog.lean`). The contour shift is not here. Classical (Montgomery 1973; Goldston's notes §3),
  only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/MontLeftEdge.lean`: run 53, angle 13 step 43, E4(ii), the left edge of the contour
  shift behind `ExplicitFormulaLemmaStatement`, on the lines `Re s = σ_k = -(2k + 1)`, with no
  hypothesis about ζ. With `h(s) = (-ζ'/ζ)(s + it) x^s K(s)` (`montH`; on `Re s = 5/4` it is run 52's
  integrand, `montH_line`, `mont_perron_montH`) and `s_k(y) = σ_k + iy` (`montLeftPt`). Digamma at
  large real part: `ψ(u + n) = ψ(u) + ∑_{j<n} (u + j)⁻¹` for `Re u > 0` (`digamma_add_nat`) and
  `‖ψ(u + n)‖ ≤ ‖ψ(u)‖ + H_n` for `Re u ≥ 1` (`norm_digamma_add_nat_le`). On the line:
  `ζ(s_k(τ)) ≠ 0` (`riemannZeta_montLeftPt_ne_zero`); for `τ ≠ 0`, Mathlib's
  `logDeriv_riemannZeta_one_sub` at `1 - w` gives
  `ζ'/ζ(w) = -ζ'/ζ(1 - w) + log 2π - ψ(1 - w) + (π/2) tan(π(1 - w)/2)` (`logDeriv_zeta_montLeftPt_eq`),
  with `‖tan(π(1 - w)/2)‖ ≤ 1` (`norm_tan_add_mul_I_le_one`, `norm_tan_one_sub_montLeftPt_le`), so
  `‖ζ'/ζ(s_k(τ))‖ ≤ montLeftConst + H_{2k} + C log(|τ| + 2)` with run 48's strip constant `C`, for
  every `τ` by continuity (`norm_negLogDeriv_montLeftPt_le`). `‖K(s_k(y))‖ ≤ 2/((2k + 1/2)² + y²)`
  (`norm_montK_left_le`). The integrand is at most `x^{σ_k}(2/a²) G(y/a)`, `a = 2k + 1/2`,
  `G(u) = (E + C log(|u| + 2))/(1 + u²)` (`cauchyG`), and `∫ G(y/a) dy = a(Eπ + C L₀)` with
  `L₀ = ∫ log(|u| + 2)/(1 + u²) du` (`logCauchyInt`; Mathlib's `Measure.integral_comp_div`). So
  `y ↦ h(s_k(y))` is integrable and `∫_ℝ ‖h(s_k(y))‖ dy ≤ montLeftBound C x t k` for `x > 0`, `k ≥ 1`
  (`montLeftEdge_le`, `montLeftEdge_bound`), with
  `montLeftBound C x t k = x^{σ_k}(2/a)((montLeftConst + 1 + C log(|t| + 2) + (1 + C) log(2k + 3))π + C L₀)`;
  for `x ≥ 1` it tends to `0` as `k → ∞` (`tendsto_montLeftBound`), so every truncation
  `‖∫_{-T}^{T} h(s_k(y)) dy‖` is small for large `k`, uniformly in `T` (`montLeftEdge_tendsto`,
  `montLeftEdge_small`). Still missing for `ExplicitFormulaLemmaStatement`: the residues on
  `[σ_k, 5/4] × [-T, T]`, the horizontal edges, the limits and `DigammaLogStatement`. Classical
  (Davenport chs. 12 and 17; Montgomery 1973), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/MontResidues.lean`: run 54, angle 13 step 44, E3, the residues of Montgomery's integrand
  `h(s) = (-ζ'/ζ)(s + it) x^s K(s)` on the rectangle `[σ_k, 5/4] × [-T - t, T - t]`,
  `σ_k = -(2k + 1)`. In `w = s + it`, `h(s) = g(s + it)` with `g(w) = (-ζ'/ζ)(w) φ(w)`,
  `φ(w) = x^{w-it} K(w - it)` (`montG`, `montPhi`, `montH_eq_montG`), and translating moves the
  rectangle (`rectBdry_comp_add_mul_I`). Residues of `g` for `x > 0`: `φ(1)` at `1`, `-m_ρ φ(ρ)` at
  every other `ρ` with `Re ρ < 3/2` and `ρ ≠ w₀`, and `(-ζ'/ζ)(w₀) x^{-1/2}` at `w₀ = -1/2 + it`, the
  pole of `K(w - it)` (`montG_sub_isBigO_at_one`, `montG_sub_isBigO_at_ne`,
  `montG_sub_isBigO_at_leftPt`, `montPsi0_leftPt`). Rectangle formula without hypotheses on ζ
  (`rectBdry_montG`): for `a < -1/2`, `1 < b < 3/2`, `c < min(0, t)`, `d > max(0, t)` and a finite
  set `Z` of interior points holding every zero in the closed rectangle,
  `∮ g = 2πi(φ(1) + ψ₀(w₀) - ∑_{ρ∈Z} m_ρ φ(ρ))`. Under RH, for `|t| < T`, `ζ(1/2 + iT) ≠ 0` and zero
  data `Γ`, with `Z = zeroSet Γ ∪ {-2, …, -2k}`: the nontrivial part is
  `2x^{1/2-it} zeroCauchySum Γ x t` (`sum_zeroSet_montPhi`) and `φ(1) = 2x^{1-it}/((1/2+it)(3/2-it))`
  (`montPhi_one`), so `∮ h = 2πi · montResSum Γ x t k` (`rectBdry_montG_zeros`,
  `rectBdry_montH_zeros`) and the right edge is
  `∫_{-T-t}^{T-t} h(5/4 + iy) dy = 2π montResSum + i montEdges` (`montRight_eq`). The trivial-zero
  multiplicities are kept as `analyticOrderNatAt` values (that they equal `1` is proved in
  `TrivialZeros.lean`, run 55).
  Classical (Montgomery 1973; Goldston's notes §3; Davenport ch. 17), only formalized; nothing here
  bears on `AvgPairHyp η`.
- `MPCClean/TrivialZeros.lean`: run 55, angle 13 step 45, E5a, the trivial zeros of ζ are simple.
  For `Re w < 0`, Mathlib's `riemannZeta_one_sub` at `1 - w` gives `ζ(w) = A(w) C(w)` with
  `A(w) = 2(2π)^{-(1-w)} Γ(1 - w) ζ(1 - w)` (`trivFactor`, differentiable and nonzero there) and
  `C(w) = cos(π(1 - w)/2)` (`trivCos`) (`riemannZeta_eq_trivFactor_mul`). At `ρ = -2(n + 1)`,
  `C(ρ) = 0` and `ζ'(ρ) = A(ρ)(π/2) sin(π(1 - ρ)/2) ≠ 0` (`deriv_riemannZeta_trivZero`,
  `deriv_riemannZeta_trivZero_ne_zero`), so `ord_ρ ζ = 1` (`analyticOrderAt_riemannZeta_trivZero`,
  `analyticOrderNatAt_riemannZeta_trivZero`, by Mathlib's
  `AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero`) and `-ζ'/ζ + 1/(s - ρ)` is bounded near
  `ρ` (`negLogDeriv_riemannZeta_trivZero_isBigO`). Hence
  `montResSum Γ x t k = montResMain Γ x t - ∑_{j<k} φ(-2(j + 1))` (`montResSum_eq`),
  `‖φ(-2(j + 1))‖ ≤ 2x^{-2(j+1)}/((2j + 3/2)(2j + 7/2))` for `x > 0` (`norm_montPhi_trivZero_le`),
  `≤ (1/2)(1 + j)⁻²` for `x ≥ 1` (`norm_montPhi_trivZero_le_inv_sq`), the trivial-zero series is
  summable for `x ≥ 1` (`summable_montPhi_trivZero`) and
  `montResSum Γ x t k → montResMain Γ x t - ∑' j, φ(-2(j + 1))` as `k → ∞` (`tendsto_montResSum`).
  For `0 < x < 1` the series diverges. Classical (Titchmarsh ch. II; Davenport chs. 12 and 17), only
  formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/MontHorizontal.lean`: run 56, angle 13 step 46, E4(i), the horizontal edges of
  `[σ_k, 5/4] × [-T - t, T - t]` for Montgomery's integrand `h`, and the limit `T → ∞` for fixed `k`.
  `H_m ≤ H_n` for `m ≤ n` (`harmonic_le_of_le`); `‖ψ(v)‖ ≤ C log(|Im v| + 2) + H_N` on
  `1 ≤ Re v ≤ N + 1`, by stepping down `⌊Re v - 1⌋₊` times into run 48's strip
  (`norm_digamma_le_of_re_le`). With no hypothesis about ζ, for `σ_k ≤ Re w ≤ -1/2` and
  `|Im w| ≥ 1`, Mathlib's `logDeriv_riemannZeta_one_sub` at `1 - w` gives
  `‖ζ'/ζ(w)‖ ≤ horizLeftConst + H_{2k+1} + C log(|Im w| + 2)`,
  `horizLeftConst = ∑ Λ(n) n^{-3/2} + ‖log 2π‖ + π` (`norm_logDeriv_zeta_leftPart_le`). Under RH,
  with run 49's middle bound and Landau's lemma (run 51), for `|T| ≥ 4`, an `ε`-good `T` and
  `σ_k ≤ u ≤ 2`: `‖ζ'/ζ(u + iT)‖ ≤ horizLeftConst + H_{2k+1} + K(1 + 1/ε) log(|T| + 2)`
  (`norm_logDeriv_zeta_segment`). `‖K(s)‖ ≤ 2/D²` for `|Im s| ≥ D > 0` (`norm_montK_le_of_im`).
  E4(i): for `x ≥ 1`, `T ≥ 4`, `|t| < T` and an `ε`-good `T`, the two horizontal edges
  (`montHoriz`; `montEdges = montHoriz - i·(left edge)`, `montEdges_eq`) are at most
  `4(2k + 9/4)(horizLeftConst + H_{2k+1} + K(1 + 1/ε) log(T + 2)) x^{5/4}/(T - |t|)²`
  (`montHorizEdges_le`). Along good heights `T_n ≥ n + |t| + 4` that depend on `t` only,
  `montHoriz x t k T_n → 0` for every `x ≥ 1` and `k` (`montHorizEdges_tendsto`), and for any zero
  data `Γ_n` at height `T_n`, `2π montResSum Γ_n x t k → ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`
  (`tendsto_montResSum_T`, from `montRight_eq` and Mathlib's `intervalIntegral_tendsto_integral`).
  Classical (Davenport chs. 15 and 17; Titchmarsh Thm 9.6(A); Montgomery 1973), only formalized;
  nothing here bears on `AvgPairHyp η`.
- `MPCClean/MontExplicit.lean`: run 57, angle 13 step 47, E6, the exact explicit formula for
  `x ≥ 1`, and `ExplicitFormulaLemmaStatement` from `DigammaLogStatement`. `montResMainZ Z x t` is
  `montResMain` with the truncated zero sum replaced by `Z` (continuous in `Z`,
  `tendsto_montResMainZ`). E6a, under RH: for zero data `Γ` at every height, `x ≥ 1` and `Z` the
  limit of `zeroCauchySum (Γ T) x t`, for every `k`,
  `2π(montResMainZ Z x t - ∑_{j<k} φ(-2(j + 1))) = ∫_ℝ h(5/4 + iy) dy - ∫_ℝ h(σ_k + iy) dy`
  (`montResMainZ_eq_edges`, from run 56's `tendsto_montResSum_T` and `tendsto_nhds_unique`). The left
  edge tends to `0` as `k → ∞` for `x ≥ 1` (`tendsto_montLeftEdge_integral`). E6, under RH:
  `∑ Λ(n) a(n/x) n^{-it} = montResMainZ Z x t - ∑'_j φ(-2(j + 1))` (`mont_explicit_exact`). With no
  hypothesis about ζ, `‖∑'_j φ(-2(j + 1))‖ ≤ trivB · x^{-2}` for `x ≥ 1`,
  `trivB = ∑'_j (1/2)(1 + j)⁻²` (`norm_tsum_montPhi_trivZero_le`). Under `DigammaLogStatement`,
  `‖ψ(-1/2 + it) - log(|t| + 2)‖ ≤ 8` (`norm_digamma_leftPt_sub_log_le`, from
  `ψ(s) = ψ(s + 2) - 1/s - 1/(s + 1)`) and, by Mathlib's `logDeriv_riemannZeta_one_sub` at
  `-1/2 + it`, `‖(-ζ'/ζ)(-1/2 + it) - log(|t| + 2)‖ ≤ leftConst + 8`
  (`norm_negLogDeriv_leftPt_sub_log_le`). Assembly: `DigammaLogStatement →
  ExplicitFormulaLemmaStatement` with `C = leftConst + 8 + trivB` (`explicitFormulaLemma_of_digammaLog`;
  the zero sum is `zeroSumConverges_holds`'s), and the backbone `fNearOne_of_avgPair_digammaLog_sv`
  needs RH, `DigammaLogStatement`, `SaffariVaughanBoundStatement` and `AvgPairHyp η`. Classical
  (Montgomery 1973; Goldston's notes, Prop. 1; Davenport chs. 12 and 17), only formalized; nothing
  here bears on `AvgPairHyp η`.
- `MPCClean/DigammaLog.lean`: run 57, angle 13 step 48, `DigammaLogStatement`, so
  `ExplicitFormulaLemmaStatement` is a theorem. With `e(z) = 1/z - (log(z + 1) - log z)`
  (`logStepErr`, principal log): `∫_0^1 (z + u)⁻¹ du = log(z + 1) - log z` for `Re z > 0`
  (`integral_inv_add_eq_log`, by Mathlib's `HasDerivAt.clog` and the fundamental theorem of
  calculus), so `‖e(z)‖ ≤ 1/(2c²)` for `0 < c ≤ Re z` (`norm_logStepErr_le`). Telescoping,
  `∑_{n<N} 1/(s + n) = ∑_{n<N} e(s + n) + log(s + N) - log s` (`sum_logStepErr_eq`);
  `∑_{n<N} 1/(1 + n) = H_N` (`sum_inv_one_add_natCast`); `log(s + N) - log(1 + N) → 0` for
  `Re s > 0` (`tendsto_log_add_sub_log_one_add`). With run 48's series and Mathlib's
  `Complex.digamma_one` and `Real.tendsto_harmonic_sub_log_add_one`:
  `ψ(s) - log s = -∑_{n≥0} e(s + n)` for `Re s ≥ 1` (`digamma_sub_log_eq`). `trivB = π²/12`
  (`trivB_eq`, from `hasSum_zeta_two`) bounds that sum (`norm_tsum_logStepErr_le`); with
  `(|Im s| + 2)/3 ≤ ‖s‖ ≤ |Im s| + 2` and `|arg s| ≤ π/2` this gives
  `‖ψ(s) - log(|Im s| + 2)‖ ≤ 0.83 + 2 log 2 + π/2 < 4` on `1 ≤ Re s ≤ 2` (`digammaLog_holds`).
  Corollaries: `explicitFormulaLemma_holds : ExplicitFormulaLemmaStatement` and the backbone
  `fNearOne_of_avgPair_sv` (RH, `SaffariVaughanBoundStatement`, `AvgPairHyp η`). Classical
  (DLMF 5.7.6, 5.11.2; Whittaker–Watson ch. 12), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/SVSmooth.lean`: run 58, angle 13 step 49, SV1–SV2 toward
  `SaffariVaughanBoundStatement`, with no hypothesis about ζ. Four-point smoothed differences
  `svDplus f δ ε y = (f((1+δ+ε)y) - f((1+δ)y) - f(y) + f((1-ε)y))/(εy)` and
  `svDminus f δ ε y = (f((1+δ)y) - f((1+δ-ε)y) - f((1+ε)y) + f(y))/(εy)`. SV1, from run 42's
  `psiOne_sub_ge`, `psiOne_sub_le`: `svDminus ψ₁ ≤ ψ((1+δ)y) - ψ(y) ≤ svDplus ψ₁` for `δ ≥ 0`,
  `ε, y > 0` (`sv_sandwich_lower`, `sv_sandwich_upper`). SV2: if `ψ₁(x) = x²/2 - κx - Z(x) + R(x)`
  for every `x ≥ 2` and `(1 - ε)y ≥ 2`, then `-εy - D₋Z + D₋R ≤ Δ(y) ≤ εy - D₊Z + D₊R` for
  `Δ(y) = ψ((1+δ)y) - ψ(y) - δy` (`svDplus_psiOne_eq`, `svDminus_psiOne_eq`, `sv_delta_bounds`) and
  `Δ(y)² ≤ 5((εy)² + (D₊Z)² + (D₋Z)² + (D₊R)² + (D₋R)²)` (`sv_delta_sq_le`). Coefficients: with
  `q_γ(u) = u^{ρ+1}/(ρ(ρ+1))` (`vkQuot`), `svDplus` of `2 Re q_γ` is `2 Re(y^ρ c⁺_γ)` and `svDminus`
  is `2 Re(y^ρ c⁻_γ)` (`svDplus_zeroTerm`, `svDminus_zeroTerm`, and over a multiset
  `svDplus_zeroSum`, `svDminus_zeroSum`), where `c⁺_γ = (q(1+δ+ε) - q(1+δ) - q(1) + q(1-ε))/ε`,
  `c⁻_γ = (q(1+δ) - q(1+δ-ε) - q(1+ε) + q(1))/ε` (`svCoefPlus`, `svCoefMinus`). For `0 ≤ δ ≤ 1`,
  `0 < ε ≤ 1/2`: `‖c⁺_γ‖ ≤ 2(δ + ε)`, `‖c⁻_γ‖ ≤ 2δ` if `ε ≤ δ`, both `≤ 12/(1 + |γ|)` and
  `≤ 128/(ε(1 + γ²))` (`norm_svCoefPlus_le_A`, `_B`, `_C`, and the `Minus` forms), from
  `‖B^ρ - A^ρ‖ ≤ 2‖ρ‖(B - A)` for `1/2 ≤ A ≤ B` (`norm_cpow_crit_sub_le`) and
  `q(p + ε) - q(p) - (q(q₀ + ε) - q(q₀)) = ρ⁻¹∫₀^ε ((s + p)^ρ - (s + q₀)^ρ) ds`
  (`norm_vkQuot_dd_le_A`). Still to do (run 58's plan): the exact formula SV2a with `R` the
  integrable left edge, the mean square SV3 with the Fejér majorant, SV0 and the assembly SV4.
  Classical (Ingham ch. IV; Saffari–Vaughan 1977, Part II §6), only formalized; nothing here bears
  on `AvgPairHyp η`.
- `MPCClean/PsiOneExact.lean`: run 58 (merged in run 59), angle 13 step 49, SV2a under RH: the
  exact explicit formula for `ψ₁` with the left edge kept as an integral. At the good heights of
  `exists_good_height`, some `T ∈ [T₀, T₀ + 1]` has `ζ(1/2 + iT) ≠ 0` and
  `‖(x/2π) perronHoriz x T‖ ≤ K₂ (3 + 9/c) x³/T₀` (`perronHoriz_good_height`). For zero data `Γ`,
  `x ≥ 2` and `Z` the limit of `psiOneZeroSum (Γ T) x`:
  `ψ₁(x) = x²/2 - x ζ'(0)/ζ(0) - Z + (x/2π) ∫_ℝ h_x(-1/2 + iy) dy` (`psiOne_exact`), and in real form
  `ψ₁(x) = x²/2 - κx - Z + R(x)` with `κ = Re(ζ'(0)/ζ(0))`, `R = psiOneLeftR` (`psiOne_exact_re`).
  Corollaries: SV2 under RH (`sv_delta_bounds_rh`) and the differenced zero sums as limits of the
  finite sums (`tendsto_svDplus_zeroSum`, `tendsto_svDminus_zeroSum`). Classical (Ingham ch. IV,
  Thm 28), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/SVLeftEdge.lean`: run 59, angle 13 step 50, SV2d with no hypothesis about ζ: the
  four-point differences of the left-edge term `R = psiOneLeftR`. With `g(τ) = h_1(-1/2 + iτ)`
  (`svLeftG`) and `ρ = 1/2 + iτ`, `R(x) = Re(∫ g(τ) x^ρ dτ)/(2π)` (`psiOneLeftR_eq`) and
  `D₊R(y) = Re(∫ g(τ) y^ρ e⁺(τ) dτ)/(2πεy)` with `e⁺ = (1+δ+ε)^ρ - (1+δ)^ρ - 1 + (1-ε)^ρ`
  (`svDplus_leftR_eq`; likewise `svDminus_leftR_eq`). `‖e±‖ ≤ min(4ε(1 + |τ|), 8)`,
  `‖g(τ)‖ ≤ M(1 + |τ|)^{-3/2}`, and the kernel `svKer` with `∫_ℝ svKer ε |τ| dτ = 48/√ε`
  (`svKer_abs`) give `|D±R(y)| ≤ C/√(εy)` for `0 ≤ δ ≤ 1`, `0 < ε ≤ 1/2`, `y > 0`
  (`abs_svDplus_leftR_le`, `abs_svDminus_leftR_le`), and on a block with `ε = √(δ/Y)`, `Y ≥ 4`,
  `δY ≥ 1`, `y ≥ Y`: `(D±R(y))² ≤ C δY` (`sq_svDplus_leftR_block`, `sq_svDminus_leftR_block`).
  Classical (Ingham ch. IV), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/SVFejer.lean`: run 59, angle 13 step 50, SV3a with no hypothesis about ζ: the Fejér
  mean value on the whole line. `∫_ℝ K_κ(t) cos(ξt) dt = (π/2)(2κ - |ξ|)₊` and
  `∫_ℝ K_κ(t) sin(ξt) dt = 0` (`integral_fejerKer_mul_cos_real`, `integral_fejerKer_mul_sin`);
  for complex `c_j` and real `λ_j`,
  `∫_ℝ K_κ(u)|∑_j c_j e^{iλ_j u}|² du = (π/2) ∑_{j,k} Re(c_j c̄_k)(2κ - |λ_j - λ_k|)₊`
  (`fejer_meanValue`), the bound with `|c_j||c_k|` (`fejer_meanValue_le`) and the same bound for the
  kernel centred at any `u₀` (`fejer_meanValue_shift_le`); and the majorant `1 ≤ 5 K_{1/2}(s)` for
  `0 < |s| ≤ 1/2` (`one_le_five_fejerKer_half`). Classical, only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/SVBlock.lean`: run 60, angle 13 step 51, SV3 and SV3b on a dyadic block with no
  hypothesis about ζ. For a finite family, `u ↦ K_κ(u - u₀)|∑_j c_j e^{iλ_j u}|²` is integrable
  (`integrable_fejerKer_shift_mul_normSq`); for `a ≤ b ≤ a + 1`,
  `∫_a^b |S|² ≤ 5 ∫_ℝ K_{1/2}(u - (a + b)/2)|S|²` (`intervalIntegral_normSq_le_fejer`), so on
  `[log Y, log 2Y]` the integral is `≤ 5(π/2)∑_{j,k}|c_j||c_k|(1 - |λ_j - λ_k|)₊`
  (`intervalIntegral_normSq_dyadic_le`). `y^ρ = √y e^{iγ log y}` (`cpow_critPt_eq`) and `y = e^u`
  give `∫_Y^{2Y} F² ≤ 4Y² ∫_{log Y}^{log 2Y} |W|²` for `F(y) = √y Re W(log y)`
  (`intervalIntegral_sq_block_le`, `sq_block_zeroSum_le`). SV3b: the near-pair sum is at most
  `∑_j m_j b_j² ∑_{|λ_j - λ_k| < 1} m_k` (`sum_sum_mul_triW_le`), and the near count is at most
  `blockCount s (γ - 1) + blockCount s γ` (`nearCount_le`, `nearPair_sum_le`). Result:
  `∫_Y^{2Y} (D±Z_s)² ≤ 4Y²·5·(π/2)·∑_{γ∈s} 8C|c±_γ|² log(|γ| + 3)` under a local count with constant
  `C` (`sq_block_svDplus_zeroSum`, `sq_block_svDminus_zeroSum`), and for the zero data at every
  height with `C` from `localZeroCount_holds` (`sq_block_zeroData`). Classical (Saffari–Vaughan
  1977; Gallagher 1970), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/SVCoefSum.lean`: run 60, angle 13 step 51, SV3c with no hypothesis about ζ. Unit-block
  majorants (`exists_blockInd_eq_one`, `le_sum_blockInd_mul`, `msum_sum_blockInd_eq`); the
  telescoping bound `log²(a + 4)/(a + 1)² ≤ 2(φ(a) - φ(a + 1))`, `φ(a) = (log(a + 4) + 2)²/(a + 1)`
  (`logSq_telescope_step`, `sum_logSq_div_sq_from`). If every point of `s` is positive,
  `blockCount s u ≤ C log(|u| + 2)`, `0 < δ ≤ 1`, `|c_γ| ≤ 4δ` and `|c_γ| ≤ 12/(1 + |γ|)`, then
  `∑_{γ∈s} |c_γ|² log(|γ| + 3) ≤ 4736 C δ log²(4/δ)` (`coefSum_le`), with the split at `⌈1/δ⌉`; the
  same for `c±` when `0 < ε ≤ min(δ, 1/2)` (`coefSum_svCoefPlus_le`, `coefSum_svCoefMinus_le`).
  With `sq_block_zeroData`: there is `K` with `∫_Y^{2Y} (D±Z_{Γ T})² ≤ K δ Y² log²(4/δ)` for every
  `T`, `0 < δ ≤ 1`, `0 < ε ≤ min(δ, 1/2)`, `Y > 0` (`sq_block_zeroData_uniform`). Classical
  (Saffari–Vaughan 1977), only formalized; nothing here bears on `AvgPairHyp η`.
- `MPCClean/SVLimit.lean`: run 61, angle 13 step 52, SV3d and SV4 on one block. Measurability of
  the truncated zero sums and their four-point differences; under a local count,
  `|D±Z_s(y)| ≤ 2√y (128/ε)(32 C log 2)` (`abs_svDplus_zeroSum_le`); the pointwise limit
  `D±Z_{Γ T}(y) → D±Z(y)` (`tendsto_svDplus_trunc`); dominated convergence on a block
  (`block_sq_limit`). SV3d (`sv3d_block`, no hypothesis about ζ beyond the convergence of the
  truncations): `(D±Z)²` is interval integrable on `[Y, 2Y]` and `∫_Y^{2Y} (D±Z)² ≤ K δY² log²(4/δ)`
  for `0 < δ ≤ 1`, `0 < ε ≤ min(δ, 1/2)`, `Y ≥ 4`. SV4 on one block (`sv4_block`, under RH): with
  `Δ(y) = ψ((1+δ)y) - ψ(y) - δy`, `∫_Y^{2Y} Δ² ≤ C δY² log²(4/δ)` for `0 < δ ≤ 1`, `Y ≥ 4`,
  `δY ≥ 1`. Classical (Saffari–Vaughan 1977, Part II, §6), only formalized; nothing here bears on
  `AvgPairHyp η`.
- `MPCClean/SVAssembly.lean`: run 62, angle 13 step 53, `SaffariVaughanBoundStatement` is a theorem
  (`saffariVaughanBound_holds`, under RH, its own hypothesis). The increment bound
  `ψ(b) - ψ(a) ≤ (b - a + 1) log b` for `0 ≤ a ≤ b`, `b ≥ 1` (`psi_sub_le_of_le`); the first moment
  `∫₁^Z (ψ(y + h) - ψ(y)) dy ≤ h ψ(Z + h)` (`integral_psi_shift_sub_le`); the small range
  `∫₁^Z (ψ(y + δy) - ψ(y) - δy)² ≤ 256 δZ² log²(4/δ)` for `0 < δ ≤ 1`, `Z ≥ 1`, `δZ ≤ 8`
  (`relSq_integral_le_small`), which covers the case `δX < 1` and the bottom range; the dyadic
  induction from `sv4_block` with threshold `max(8, 2/δ)` (`relSq_integral_le_of_sv4`,
  `relSq_integral_le_all`); `log(4/δ) ≤ 2 log(2/δ)` (`log_four_div_le_two_mul`). The backbone
  `fNearOne_of_avgPairHyp` then needs no stated input: for `0 < η < 1`, `AvgPairHyp η` gives
  `FNearOne 1 (1 + η')` for every `η' ∈ (0, η)`, with RH inside `FNearOne`
  (`avgPairImpliesFNearOne_holds`). Classical (Saffari–Vaughan 1977; Selberg 1943;
  Goldston–Montgomery 1987), only formalized; `AvgPairHyp η`, the core barrier, stays open.
- `MPCClean/BarrierQuant.lean`: run 63, angle 15, a quantitative form of the core barrier, for a
  general error `E : ℕ → ℕ → ℝ` and `S(x, H) = ∑_{1≤h<H} (H - h) E(x, h)`. Q1:
  `|S| ≤ H ∑_{1≤h<H} |E|` (`abs_weightedSum_le`, `abs_weightedSum_le_top`). Q2, the `ℓ¹` criterion:
  if `∑_{1≤h≤x^β} |E(x, h)| = o(x log x)` (`TopL1Small`) and `η/(1+η) ≤ β`, then `AvgPairBound E η`
  (`avgPairBound_of_topL1Small`); for `centeredErr` this is `AvgPairHyp η`, and
  `RH → TopL1Small centeredErr β` gives `FNearOne 1 (1 + η')` (`fNearOne_of_topL1Small`); a top-scale
  power saving with `β ≤ κ` suffices (`topL1Small_of_topPowerSaving`, `fNearOne_of_topPowerSaving`).
  Q2′: the same from a bound at every scale (`AbsPowerSaving`, `avgPairBound_of_absPowerSaving`),
  a hypothesis of pointwise strength (twin primes; false for `κ ≥ 1/2` by Littlewood). Q3: the
  models `x (log x)^(-A)` (`logModel`) and `x · x^(-δ)` (`powModel`) have the shape of
  Matomäki–Radziwiłł–Tao's theorem (`MRTShape`; for every `A` in the second case) but fail
  `AvgPairBound E η` (for `δ < η/(1+η)` in the second case), so no argument from such a bound alone
  gives `AvgPairHyp η` (`not_forall_mrtShape_imp_avgPairBound`,
  `not_forall_mrtShapeAll_imp_avgPairBound`, `not_forall_absLogSaving_imp_avgPairBound`).
  Elementary and standard; it locates the barrier and does not touch whether `AvgPairHyp η` holds.
- `MPCClean/HLError.lean`: run 64, angle 15, Q4: the `ℓ¹` criterion for the raw Hardy–Littlewood
  error `hlErr x h = ∑_{m ≤ x-h} Λ(m)Λ(m+h) - 𝔖(h)(x - h)`. With no hypothesis, for `h ≤ x`,
  `Ẽ(x, h) = hlErr x h - (ψ(x-h) - (x-h)) - (ψ(x) - x) + (ψ(h) - h)` (`centeredErr_eq_hlErr`, from
  `sum_Icc_vonMangoldt_shift`). Under RH and for `β < 1/2`, von Koch's bound makes the `ψ` terms
  `o(x log x)` in `ℓ¹` (`psiTerms_l1_small`), so `TopL1Small centeredErr β ↔ TopL1Small hlErr β`
  (`topL1Small_iff_hl_of_rh`) and `RH → TopL1Small hlErr β` gives `FNearOne 1 (1 + η')`
  (`fNearOne_of_topL1Small_hl`). `HLPairUniform κ` is Hardy–Littlewood with an error `C N^κ`
  uniform in `1 ≤ d ≤ N`, and `ChanTPCStatement` is it for every `κ > 1/2` (Chan, arXiv
  math/0305340, §4, for positive shifts). It gives `TopL1Small hlErr β` when `β + κ ≤ 1`
  (`topL1Small_hl_of_hlPairUniform`), so RH and TPC give `AvgPairHyp η` for `0 < η < 1`
  (`avgPairHyp_of_chanTPC`) and `F ≈ 1` on `[1, 1 + η']` for every `η' < 1`
  (`fNearOne_of_chanTPC_all`): the leading-order case of Chan's Theorem 1.4, an implication that
  goes back to Montgomery (1973), Bolanz (1987) and Goldston–Montgomery (1987). Known, only
  formalized; TPC is open.
- `MPCClean/ConverseBackbone.lean`: run 64, angle 16, step 1 (the converse of the backbone). With no
  hypothesis about `ζ`, for `0 < η < 1`, `VarianceAsymp η → AvgPairHyp η` (the L5 identity read the
  other way; `avgPairHyp_of_varianceAsymp`), so `VarianceAsymp η ↔ AvgPairHyp η`
  (`varianceAsymp_iff_avgPairHyp`). `GMDirectStatement`, stated and not proved, is the direct
  direction of Goldston–Montgomery in this discrete form (under RH, `FNearOne 1 (1 + η)` gives
  `VarianceAsymp η'` for `η' < η`). Given it, under RH, `FNearOne 1 (1 + η)` gives `AvgPairHyp η'`
  (`avgPairHyp_of_fNearOne`), and `AvgPairHyp` holds for some `η ∈ (0, 1)` exactly when `F ≈ 1` does on
  some `[1, 1 + η]` (`exists_avgPairHyp_iff_exists_fNearOne`). Classical, only formalized.
- `MPCClean/GMDirect.lean`: run 65, angle 16, step 2. `GMDirectStatement` split along Goldston's
  Theorem 7 part 1 (Goldston–Montgomery 1987). Proved with no hypothesis about `ζ`: for `0 < η < 1`
  and `η/(1 + η) ≤ θ`, `ContVarAsymp θ → VarianceAsymp η` (`varianceAsymp_of_contVarAsymp`, by the
  edge-window bound). Proved: under RH, `FNearOne 1 (1 + η)` and `MontgomerySmallAlphaStatement`
  give `Thm7Hyp B₁ 1`, Theorem 7's hypothesis `F(X, T) ~ (T/2π) log T` uniformly for
  `X^(B₁) (log X)^(-3) ≤ T ≤ X (log X)^3`, for every `B₁ > 1/(1 + η)` (`thm7Hyp_of_fNearOne`).
  Stated, not proved: `GMThm7DirectStatement` (Theorem 7 part 1, known) and `SVRelToFixedStatement`
  (relative to fixed intervals on a restricted range, not in the sources). Proved: the three
  stated inputs give `GMDirectStatement` (`gmDirect_of_split`), hence the converse
  `FNearOne 1 (1 + η) → AvgPairHyp η'` (`avgPairHyp_of_fNearOne_split`). Classical, only formalized.
- `MPCClean/SVRelFixed.lean`: run 66, angle 16, step 3. `SVRelToFixedStatement` from two
  stated inputs. Proved with no hypothesis about `ζ`: R3, `ψ(y + u) - ψ(y) - u = f(y, h) +
  f(y + h, u - h)` and `t J(X, h) ≤ t(1 + t) J(X, u) + (1 + t) J(X + h, u - h)` with its reverse
  (`contVar_split_le`, `contVar_split_le'`); `u ↦ J(X, u)` measurable and interval integrable;
  R3′, `l J(Y, l) ≤ 2 ∫_{2l}^{3l} J(Y, k) dk + 2 ∫_l^{2l} J(Y + l, m) dm` (`contVar_le_avg`); the a
  priori bound `J(Y, l) ≪ lY log Y` from the window asymptotic (`contVar_apriori_of_window`); and
  the unsmoothing `WindowAsymp θ → ContVarAsymp θ` (`contVarAsymp_of_window`). Stated here, proved in run 69
  (`SVWindow.lean`): `SVWindowStatement` (under RH, (9.1) for `X^(-1) ≤ δ ≤ X^(-B₁)` gives the window asymptotic
  `∫_h^{(1+r)h} J(X, u) du = ∫_h^{(1+r)h} uX log(X/u) du + o(rh·hX log X)` for `2 ≤ h ≤ X^θ`,
  `θ < 1 - B₁`; not in the sources in this range) and `ContVarNearOneStatement` (`1 ≤ h ≤ 2`,
  elementary; proved in run 67, `SVNearOne.lean`). Proved: they give `SVRelToFixedStatement` (`svRelToFixed_of_steps`) and, with run
  65's inputs, `GMDirectStatement` (`gmDirect_of_window`). The reduction is lossless
  (`SVRelToFixedStatement` gives `SVWindowStatement` back by integration), so `SVWindowStatement`
  carries all the analytic content of the link. Classical technique, only formalized.
- `MPCClean/SVSector.lean`: run 66, angle 16, R1. The sector identity
  `∫_a^b (I(Y, δ) - I(Y', δ)) dδ = ∫_{Y'}^Y y⁻¹ ∫_{ay}^{by} w(y, u) du dy` (`sector_eq`) and the
  inner and outer rectangle bounds by `Y⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du` and
  `Y'⁻¹ ∫_p^q (J(Y, u) - J(Y', u)) du` (`sector_lower`, `sector_upper`), with no hypothesis about
  `ζ`. Tools for the proof of `SVWindowStatement` (run 69, `SVWindow.lean`).
- `MPCClean/SVNearOne.lean`: run 67, angle 16. `ContVarNearOneStatement` proved with no hypothesis
  about `ζ` (`contVarNearOne_holds`): `Λ(m) ≤ log 2` for even `m`, so
  `Λ(n + 1)Λ(n + 2) ≤ log 2 · (Λ(n + 1) + Λ(n + 2))` (`lamS_mul_succ_le`); for `1 ≤ h ≤ 2` the unit
  term is `(2 - h)(Λ(n+1) - h)² + (h - 1)(Λ(n+1) + Λ(n+2) - h)²` (`unitTerm_near_one`), which gives a
  closed form for `J(N, h)` (`contVar_near_one_eq`) and `|J(N, h) - h ∑_{m≤N} Λ(m)²| ≤ nearC (N + 1)`
  (`contVar_near_one_sub_le`); then `∑ Λ² ~ N log N` and the floor sandwich. So
  `SVWindowStatement → SVRelToFixedStatement` (`svRelToFixed_of_window`) and `GMThm7DirectStatement`,
  `SVWindowStatement` and `MontgomerySmallAlphaStatement` give `GMDirectStatement`
  (`gmDirect_of_window_nearOne`). Elementary, only formalized.
- `MPCClean/SVFixedBound.lean`: run 67, angle 16, R4 of `SVWindowStatement`'s route. Under RH,
  `J(Y, l) ≤ C l Y log⁴(2Y)` for `Y ≥ 2` and `1 ≤ l ≤ Y` (`svFixedBound_holds`), weaker than
  Saffari–Vaughan's `l Y log²(2Y/l)` and enough for R5: von Koch's bound on the bottom block
  (`fb_contVar_crude`), `sector_lower` with the Saffari–Vaughan relative bound on one dyadic block
  (`fb_window_step`), telescoping (`fb_window_uniform`) and R3′. Classical, only formalized. R2 and R5
  are formalized in run 69 (`SVWindow.lean`).
- `MPCClean/BarrierL2.lean`: run 68, angle 15, Q5: the `ℓ²` form of the core barrier.
  `TopL2Small E β` (`∑_{1≤h≤x^β} E(x, h)² ≤ ε² x^(2-β) log² x` eventually, for every `ε > 0`) gives
  `TopL1Small E β` by Cauchy–Schwarz (`topL1Small_of_topL2Small`), so under RH, for
  `η/(1+η) ≤ β < 1/2`, `TopL2Small hlErr β` gives `AvgPairHyp η` and `F ≈ 1` on `[1, 1 + η']`
  (`avgPairHyp_of_topL2Small_hl`, `fNearOne_of_topL2Small_hl`). A uniform Hardy–Littlewood error
  meets it: `HLPairUniform κ` with `β + κ ≤ 1` gives `TopL2Small hlErr β`, so Chan's TPC (open) gives
  it for every `β < 1/2` (`topL2Small_hl_of_hlPairUniform`, `topL2Small_hl_of_chanTPC`). For mean
  squares over all shifts `1 ≤ h ≤ x`, `AllShiftL2 E γ` (`≤ C x^(2-γ)`), the threshold is sharp: for
  `η > 0`, `γ ≥ η/(1+η)` gives `AvgPairBound E η` (`avgPairBound_of_allShiftL2`) and `γ < η/(1+η)`
  does not (`not_forall_allShiftL2_imp_avgPairBound`, witness `l2Model`). Elementary and standard; it
  says why Parseval and Bessel bounds on minor arcs fall short by a factor `H`, and does not touch
  whether `AvgPairHyp η` holds.
- `MPCClean/SVWindow.lean`: run 69, angle 16, R2 and R5 of `SVWindowStatement`'s route, so
  `SVWindowStatement` is a theorem (`svWindow_holds`; RH enters only through R4,
  `svFixedBound_holds`). R2 on one block `Y = (1 + μ)Y'` (`sw_block_upper`, `sw_block_lower`): the
  outer and inner sectors of `sector_lower` and `sector_upper`, the substitution `u = δY`
  (`sw_subst`) and `mainInt_le`, `mainInt_ge` give
  `(1 - 20s) ΔmainW ≤ winJ Y - winJ Y' ≤ (1 + 20s) ΔmainW` when `μ ≤ sr`, `ε' ≤ sμ`,
  `s ≤ 1/40` and `s log(Y/q) ≥ 1` (the upper bound needs no log condition). The bounds are differences
  of `mainW`, so R5 is an exact telescope (`sw_tele_upper`, `sw_tele_lower`) from a bottom
  `Z ∈ [X^β, (1 + μ)X^β)` (`exists_nat_pow_near`), with the bottom block bounded by R4
  (`sw_bottom`). So the converse of the backbone rests on `GMThm7DirectStatement` and
  `MontgomerySmallAlphaStatement` only (`gmDirect_of_known`, `avgPairHyp_of_fNearOne_known`).
  Classical (Saffari–Vaughan 1977, Part II, §6), only formalized; it does not touch whether
  `AvgPairHyp η` holds.
- `MPCClean/GMThm7.lean`: run 70, angle 16 step 7, `GMThm7DirectStatement` (Goldston's Theorem 7
  part 1) split along the forward G2 chain read backwards. T1, the Abelian step from `Thm7Hyp B₁ B₂`
  to the Fejér-integral asymptotic `FejerAsympOn B₁ B₂` (κ from `X^(-B₂)/log X` to `X^(-B₁)`), and
  T2–T3, from `FejerAsympOn` to the weighted-variance asymptotic `WVarAsympOn B₁ B₂`
  (`wVar(X, δ) ~ X δ log(1/δ)` for `3X^(-B₂)/log X ≤ δ ≤ (3/2)X^(-B₁)`), are stated
  (`GMAbelianStatement`, `GMFejerToVarStatement`; both under RH, inputs all theorems here; T2–T3 is
  proved in run 73, `GMFejerToVar.lean`). T4,
  unweighting, is proved with no hypothesis about `ζ` (`relVarAsympOn_of_wVar`): `I(·, δ)` is
  nondecreasing, so the blocks `[X, X/r]` and `[rX, X]` with `r = 1 - min(ε, 1)/8` bracket
  `I(X, δ)` between `(1/2 ± ε) δX² log(1/δ)` (`t4_block`, `t4_range`, `t4_G_bounds`,
  `t4_alg_upper`, `t4_alg_lower`). Composition: `gmThm7Direct_of_steps`, `gmDirect_of_steps`,
  `avgPairHyp_of_fNearOne_steps` (the converse on `GMAbelianStatement`, `GMFejerToVarStatement` and
  `MontgomerySmallAlphaStatement`). Classical (Goldston–Montgomery 1987; Goldston's notes, eq. (9.9)),
  only formalized; it does not touch whether `AvgPairHyp η` holds.
- `MPCClean/CMRBound.lean`: run 71, angle 4, upper bounds for long averages of `F(α)` past `α = 1`.
  With no hypothesis about `ζ`, for every finite multiset `Γ`, `T > 1`, `b` and `n ∈ ℕ`,
  `∫_b^{b+n} F ≤ (n + 1) ∫_{-1}^{1} (1 - |α|) F` (`integral_le_fejer1`; `ℓ + 2` for real `ℓ`,
  `integral_le_fejer1_real`), by the trapezoid majorant `trapW` (the sum of `n + 1` unit Fejér
  triangles), whose cosine transform is `4 cos(cD) sin((n + 1)x) sin x / D²` with `x = D/2`
  (`integral_trapW_cos_ne`, `integral_trapW_cos_le`, `abs_sin_nat_mul_le`). With the upper half of
  `MontgomeryFullStatement`: `∫_{-1}^{1} (1 - |α|) F ≤ 4/3 + ε` (`fejer1_le_of_montgomery`), so
  `(1/ℓ) ∫_b^{b+ℓ} F ≤ 4/3 + ε` for `ℓ ≥ ℓ₀(ε)`, `T ≥ T₀(ε)`, uniformly in `b`
  (`avgUpper_four_thirds_uniform`, `avgUpperBound_four_thirds`). `CMRUpperStatement` states
  Carneiro–Milinovich–Ramos's `C₁ < 1.3208` in the weaker form `AvgUpperBound` (not proved).
  Known and not optimal: the Fejér case of Carneiro–Chandee–Chirre–Milinovich (arXiv 2108.09258,
  §2.2, §2.4.1; their Theorem 9 is sharper at every `ℓ`, their Corollary 2 gives `1.3302`), only
  formalized; no long-average bound separates PCC from the Alternative Hypothesis.
- `MPCClean/CMRLower.lean`: run 72, angle 4, lower bounds for long averages of `F(α)` past
  `α = 1`. The shadow `G_L(α) = ∫_{-L}^{L} (1 - |α - y|)₊ dy` (`shadowW`) has `0 ≤ G_L ≤ 1`
  and, by Fubini, pair-sum kernel `sinc(D/2)² · 2L sinc(LD)` (`integral_shadowW_montgomeryF`).
  With `sinc ≥ -1/4` (`sinc_ge_neg_quarter`) and the diagonal, with no hypothesis about `ζ`, for
  every finite multiset `Γ`, `T > 1` and `L > 0`:
  `∫_{-L-1}^{L+1} F ≥ (5L/2) #Γ ((T/2π) log T)⁻¹ - (L/2) ∫_{-1}^{1} (1 - |α|) F`
  (`fejer1_lower_window`). With `ZeroCountAsymptoticStatement` and `MontgomeryFullStatement`:
  `(1/ℓ) ∫_b^{b+ℓ} F ≥ 11/12 - ε` for `b ≥ 0`, `ℓ ≥ (3b + 8)/min(ε, 1/2)` and `T ≥ T₀(ε)`
  (`avgLower_eleven_twelfths_uniform`), `AvgLowerBound (11/12)` in CMR's form
  (`avgLowerBound_eleven_twelfths`), and with run 71 the window `[11/12, 4/3]`
  (`avgWindow_two_sided`). `CMRLowerStatement` states CMR's `0.9303` (not proved). Known and not
  optimal: the Fejér case of Carneiro–Milinovich–Ramos, arXiv 2310.01913, Lemma 8 (their
  `1 + c₀(C₁ - 1)`), with `-1/4` in place of `c₀`; the Fejér constant `1 + c₀/3 = 0.92758…` is in
  Carneiro–Chandee–Chirre–Milinovich, arXiv 2108.09258, §2.4.2. Only formalized; no long-average
  bound separates PCC from the Alternative Hypothesis.
- `MPCClean/GMFejerToVar.lean`: run 73, angle 16 step 8, T2–T3 of run 70's split proved under RH:
  `gmFejerToVar_holds : GMFejerToVarStatement` (`FejerAsympOn B₁ B₂ → WVarAsympOn B₁ B₂` for
  `0 < B₁ ≤ B₂ ≤ 1`). G2a (`g2a_window_of_explicitFormula` with `explicitFormulaLemma_holds`) and
  G2c (`windowSq_sub_main_le` with `vonKoch_holds`) are read backwards with the square-root
  reversal `abs_sub_le_of_sqrt_tri` (`|P - Q| ≤ E + 2√(QE)`, `P ≤ 3K`, `E ≤ η²K` give
  `|P - Q| ≤ 9ηK`, using `2√(QE) ≤ Q/2 + 2E`), G2d is `g2d_wVar` (the unit-interval term is at most
  `100/X`), and `delta_log_sub_le` turns `2κ log(1/κ)` into `δ log(1/δ)` at `κ = log(1 + δ)/2`
  (`fv_kappa_range`: `δ/3 ≤ κ ≤ δ/2`). All errors are relative to `K = Xκ log(1/κ)`, so no change to
  `WVarAsympOn`'s range is needed. Compositions: `gmThm7Direct_of_abelian` (`GMThm7DirectStatement`
  from `GMAbelianStatement` alone), `gmDirect_of_abelian`, `avgPairHyp_of_fNearOne_abelian` (the
  converse of the backbone on `GMAbelianStatement` and `MontgomerySmallAlphaStatement`). Classical
  (Goldston–Montgomery 1987; Goldston's notes, §9 and eq. (9.9)), only formalized; it does not touch
  whether `AvgPairHyp η` holds. The two-sided identity behind it is in Goldston's notes, §9,
  eqs. (9.7)–(9.9).
- `MPCClean/GMAbelian.lean`: run 74, angle 16 step 9, T1 of run 70's split proved under RH:
  `gmAbelian_holds : GMAbelianStatement` (`Thm7Hyp B₁ B₂ → FejerAsympOn B₁ B₂` for
  `0 < B₁ ≤ B₂ ≤ 1`), so `gmThm7Direct_holds : GMThm7DirectStatement` and the converse of the
  backbone rests on `MontgomerySmallAlphaStatement` alone (`avgPairHyp_of_fNearOne_small`,
  `gmDirect_of_small`). A1 (`abel_A1`): `Thm7Hyp` and `truncation_holds` give
  `|G(t) - t log t| ≤ ε' t log t` for `G(t) = ∫₀ᵗ 4|Z|²` on `X^(B₁)(log X)^(-3) ≤ t ≤ X^(B₂)(log X)^3`.
  A2 (`abel_fejer_bound`, no hypothesis about ζ): the Fejér integral is split at `A` and `B`; the
  middle uses integration by parts for absolutely continuous functions (`abel_ibp`, from Mathlib's
  `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`) with `|K'(t)| ≤ 8κ²/(t(1 + κt))`
  (`abs_abelKerDeriv_le`), and the tail the majorant `t⁻²` integrated by parts against `G`
  (`abel_tail_interval`) plus the crude bound (`abel_tail_crude`). `abel_err_le` bounds the error by
  `20 η κ log(1/κ)` with `A = (log X)^(-2)/κ`, `B = N/κ`, `N = 1/η`, `Q = X^(B₂)(log X)^3`. Classical
  (Goldston–Montgomery 1987, Lemma 2; Chan, math/0206292, Lemma 3.2; Goldston's notes, Theorem 7),
  only formalized; it does not touch whether `AvgPairHyp η` holds.
- `MPCClean/MontgomeryLink.lean`: run 75, angle 16 step 10, step 1:
  `montgomerySmallAlpha_of_full : MontgomeryFullStatement → MontgomerySmallAlphaStatement`
  (for `α ≥ δ` the term `E = T^{-2α} log T` is at most `T^{-2δ} log T → 0`). So the converse of the
  backbone rests on `MontgomeryFullStatement` alone (`avgPairHyp_of_fNearOne_full`,
  `gmDirect_of_full`, `exists_avgPairHyp_iff_exists_fNearOne_full`), and angle 4's window on it and
  `ZeroCountAsymptoticStatement` (`window_and_converse_of_full`). Elementary.
- `MPCClean/EndpointGap.lean`: run 75, angle 16 step 10, step 2's first link, toward the endpoint
  `α = 1` of Montgomery's theorem. `primeNbrGap p` is the distance from `p` to the nearest other
  prime; `primeGapSum_small` proves `∑_{p≤N} log² p / g(p) = o(N log N)` from
  `BoundedShiftStatement` (for each fixed `h ≥ 1`, `∑_{n≤N} Λ(n)Λ(n + h) = o(N log N)`; known, Brun's
  pure sieve; not proved here), by a cut at `K` (`gap_term_le`, `primeGapSum_le_split`) and the
  pair bounds `upPairSum_le`, `downPairSum_le`. This is the arithmetic input of the weighted
  (`δ_n`) mean value route to the endpoint; the rest of that route is paper only, and a smoothed
  mean value reaches the same endpoint more directly (see the file header). Classical in technique.
- `MPCClean/RatiosInput.lean`: run 76, angle 17 (the L-functions ratios conjecture as a conditional
  input). `RatiosLogDerivStatement` states, under RH and in a form no stronger than the source,
  Conrey–Snaith's Theorem 2.5 (arXiv math/0509480, eq. 2.12): the averaged product of `ζ'/ζ` at
  shifts `α, β` equals their main term (`csDensity`, with the Euler product `csArith` and the prime
  sum `csPrimeSum`) up to `O(T^(1/2+ε))`. `ratiosScale_of_logDeriv` proves that it implies
  `RatiosScaleStatement`, a sufficient sup-norm form at real parts `c/log T` with error
  `o(T log T)`; `csArith_factor_eq` and `csArith_zero` check the Euler factor. With the stated,
  unproved derivation `RatiosScaleToFNearOneStatement` (paper sketch in the file header), the ratios
  input gives SPC, `AvgPairHyp η` for every `η ∈ (0, 1)` (with `MontgomeryFullStatement`) and angle
  9's atom target (`spc_of_ratios`, `avgPairHyp_of_ratios`, `atomTargetHolds_of_ratios`). Strength
  (paper): the scale form is a pair-correlation statement stronger than SPC at face value, so the
  route is circular; that the ratios conjecture gives pair correlation is known (Farmer 1995;
  Conrey–Snaith §4). The ratios conjecture is open.
- `MPCClean/FunctionField.lean`: run 77, angle 18 (the function-field comparison). Over a finite
  field `F` with `q` elements, `ffVonMangoldt` is `Λ` on `F[X]` (`ffVonMangoldt_prime_pow`:
  `Λ(P^k) = deg P`), the monic polynomials of degree `n` are `X^n + degreeLT F n`
  (`ffMonic_iff`), and a short interval is a coset of the shifts of degree `≤ h` (`lowDeg`,
  `card_lowDeg`: `q^(h+1)` of them). `coset_sq_sum` is the exact window identity for cosets,
  with the flat weight `#W` in place of `H − h`. `FFAvgPairHyp S θ` is the analogue of
  `AvgPairHyp η` (`θ = η/(1+η)`) and `FFUniformHL S ω` the analogue of Chan's TPC, known over
  `𝔽_q[T]` for fixed large `q` (Gou–Wang–Xu, arXiv 2611.18825, Theorem 1.6, `ω = 1/24`,
  unrefereed; Sawin–Shusterman, Annals 2022, Theorem 6.3, monic shifts) and stated here, not
  proved. `ffAvgPairHyp_of_uniformHL` and, with the prime polynomial theorem
  (`FFPrimePolynomialStatement`, stated), `ffVariance_asymp` give the short-interval variance
  `q^(h+1)(∑Λ²/q^n + ∑_{0≠u} S(u) − q^(h+1)) + o(n q^(h+1))` for `h + 1 ≤ ω n`. None of this
  transfers to `ℚ`: the uniform power saving comes from characteristic-`p` geometry.
- `MPCClean/HilbertPolya.lean`: run 27, angle 14 (Hilbert–Pólya operators). `HPOperator Z` is a
  symmetric linear map on a complex inner product space (not necessarily complete) with
  `-i(ρ - 1/2)` an eigenvalue for each `ρ ∈ Z`. Proves that such an operator exists iff every
  `ρ ∈ Z` has real part `1/2` (`hpRealization_iff`, and `hpRealizationExact_iff` for operators
  whose eigenvalues are exactly those numbers), via `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`
  one way and the diagonal operator `diag(Im ρ)` on the finitely supported vectors of `ℓ²(Z)`
  (`diagOp`) the other way. For ζ: `hpRealization_zeta_iff` (a Hilbert–Pólya operator exists iff
  Mathlib's `RiemannHypothesis`) and `hp_imp_iff_rh_imp` (`(HP → P) ↔ (RH → P)` for every `P`,
  PCC included). So a bare Hilbert–Pólya operator carries no information beyond RH.
- `MPCClean/AtomTarget.lean`: angle 9 (the atom of `F` at `α = 2`): the zero data count
  exactly the critical zeros, the bump target and a check that SPC implies it, and the
  2-periodicity of `F` for exact half-integer (AH) configurations.

Known theorems and unproved derivations appear only as `Prop`-valued statements whose
names end in `Statement`; no file asserts them with `sorry`.

New files go in `MPCClean/` and must be added as an import to `MPCClean.lean`
so that CI builds them.
