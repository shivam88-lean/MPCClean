import Mathlib
import MPCClean.PCCStatement

/-!
# Hilbert–Pólya realizations and RH (run 27, angle 14)

The Hilbert–Pólya idea is to find a self-adjoint operator whose eigenvalues are the ordinates of
the nontrivial zeros, `ρ = 1/2 + iμ`. This file proves that, stated with no further structure on
the operator, the existence of such an operator is *equivalent* to the Riemann Hypothesis. So it
adds nothing to RH, and in particular nothing about the spacing of the zeros:
`(∃ HP operator → P) ↔ (RH → P)` for every statement `P`, PCC included.

* `HPOperator Z`: a complex inner product space `E` and a symmetric linear map `T : E → E`
  (`⟪T x, y⟫ = ⟪x, T y⟫`) such that `-i(ρ - 1/2)` is an eigenvalue of `T` for every `ρ ∈ Z`.
  `E` must be allowed to be incomplete: on a complete `E` an everywhere-defined symmetric map is
  bounded (Hellinger–Toeplitz), so its eigenvalues are bounded and an infinite set of ordinates
  could not occur. Any self-adjoint operator restricted to an invariant core (for example its
  `C^∞` vectors, or the finitely supported vectors below) is an instance, so the forward
  direction covers every genuine candidate, and symmetry is all it uses.
* `HPRealization Z`: such an operator exists. `HPRealizationExact Z`: one exists whose
  eigenvalues *on `E`* are exactly the numbers `-i(ρ - 1/2)`, `ρ ∈ Z`, and no others. (This is
  about eigenvalues, not the spectrum of a closure: a spectrum is closed, so for a non-discrete
  `Z` such as `1/2 + iℚ` no self-adjoint operator has spectrum exactly `Z`. For ζ the ordinates
  are discrete and the closure of `diagOp` below has spectrum exactly the ordinates.)
* `re_eq_half_of_hasEigenvalue`: an eigenvalue of a symmetric map is real, so `ρ` is on the
  critical line (this uses `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`).
* `diagOp γ`: the diagonal operator `(T f)(i) = γ(i) f(i)` on the finitely supported vectors
  `finL2 ι` of `ℓ²(ι)`. It is symmetric, each `γ(j)` is an eigenvalue (eigenvector `e_j`), and it
  has no other eigenvalues. Its closure in `ℓ²(ι)` is the self-adjoint multiplication operator
  (standard, not formalized here).
* `hpRealization_iff`, `hpRealizationExact_iff`: for every `Z ⊆ ℂ`, a realization exists iff
  every `ρ ∈ Z` has real part `1/2`.
* `hpRealization_zeta_iff`, `hpRealizationExact_zeta_iff`: for the nontrivial zeros of
  `riemannZeta`, in the form Mathlib's `RiemannHypothesis` quantifies over, a realization exists
  iff `RiemannHypothesis`.
* `hp_imp_iff_rh_imp`: for every `P`, `(HPRealization zeros → P) ↔ (RiemannHypothesis → P)`.

The construction in the `←` direction uses the zeros themselves, so it is circular as a route
to RH; that is the point: existence alone is cheap once RH is known. The observation is folklore
(compare Connes, Selecta Math. 5 (1999), where the content of a spectral realization lies in a
positivity property); the Lean proofs here are short and are recorded only to pin the logic
down. `hp_imp_iff_rh_imp` is pure logic once `hpRealization_zeta_iff` is known; if RH is a
theorem (the Lean proof announced on 20 Nov 2026, not imported here), it reduces to `P`.

Multiplicities are not tracked: `diagOp` has simple eigenvalues, so it is isospectral to the
zeros (and its eigenvalue pair correlation equals Montgomery's `F`) only if all zeros are simple,
which is open. Indexing the basis by pairs `(ρ, k)` with `k` below the order of `ρ` would match
multiplicities; the equivalences with RH do not depend on this.
-/

namespace MPCClean

open scoped InnerProductSpace ComplexConjugate

/-! ## The definition -/

/-- A **Hilbert–Pólya operator** for a set `Z ⊆ ℂ`: a symmetric linear map on a complex inner
product space with `-i(ρ - 1/2)` as an eigenvalue for each `ρ ∈ Z`, i.e. `ρ = 1/2 + iμ` with
`T v = μ v` for some `v ≠ 0`. -/
structure HPOperator (Z : Set ℂ) where
  /-- The space the operator acts on. -/
  E : Type
  [instNormed : NormedAddCommGroup E]
  [instInner : InnerProductSpace ℂ E]
  /-- The operator. -/
  T : E →ₗ[ℂ] E
  isSymmetric : T.IsSymmetric
  hasEigenvalue : ∀ ρ ∈ Z, Module.End.HasEigenvalue T (-Complex.I * (ρ - 1 / 2))

attribute [instance] HPOperator.instNormed HPOperator.instInner

/-- Some Hilbert–Pólya operator for `Z` exists. -/
def HPRealization (Z : Set ℂ) : Prop := Nonempty (HPOperator Z)

/-- Some Hilbert–Pólya operator for `Z` exists whose eigenvalues are exactly the numbers
`-i(ρ - 1/2)`, `ρ ∈ Z`. -/
def HPRealizationExact (Z : Set ℂ) : Prop :=
  ∃ H : HPOperator Z, ∀ μ : ℂ, Module.End.HasEigenvalue H.T μ →
    ∃ ρ ∈ Z, μ = -Complex.I * (ρ - 1 / 2)

theorem HPRealizationExact.hpRealization {Z : Set ℂ} (h : HPRealizationExact Z) :
    HPRealization Z := by
  obtain ⟨H, _⟩ := h
  exact ⟨H⟩

/-! ## Operator ⇒ critical line -/

/-- If `-i(ρ - 1/2)` is an eigenvalue of a symmetric map, then `Re ρ = 1/2`. -/
theorem re_eq_half_of_hasEigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {ρ : ℂ}
    (h : Module.End.HasEigenvalue T (-Complex.I * (ρ - 1 / 2))) : ρ.re = 1 / 2 := by
  have h1 : conj (-Complex.I * (ρ - 1 / 2)) = -Complex.I * (ρ - 1 / 2) :=
    hT.conj_eigenvalue_eq_self h
  have h2 := congrArg Complex.im h1
  norm_num [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_im] at h2
  linarith

/-- Every zero in `Z` lies on the critical line if `Z` has a Hilbert–Pólya operator. -/
theorem re_eq_half_of_hpRealization {Z : Set ℂ} (h : HPRealization Z) :
    ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  obtain ⟨H⟩ := h
  intro ρ hρ
  exact re_eq_half_of_hasEigenvalue H.isSymmetric (H.hasEigenvalue ρ hρ)

/-! ## The diagonal operator on finitely supported vectors of `ℓ²(ι)` -/

section Diagonal

variable {ι : Type}

/-- The finitely supported vectors of `ℓ²(ι)`, an (incomplete) inner product space. -/
def finL2 (ι : Type) : Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {f | (Function.support (f : ι → ℂ)).Finite}
  zero_mem' := by
    show (Function.support ((0 : lp (fun _ : ι => ℂ) 2) : ι → ℂ)).Finite
    refine Set.finite_empty.subset ?_
    intro i hi
    rw [Function.mem_support] at hi
    exact hi (by simp)
  add_mem' := by
    intro f g hf hg
    have hf' : (Function.support (f : ι → ℂ)).Finite := hf
    have hg' : (Function.support (g : ι → ℂ)).Finite := hg
    show (Function.support ((f + g : lp (fun _ : ι => ℂ) 2) : ι → ℂ)).Finite
    refine (hf'.union hg').subset ?_
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hni
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hni
    exact hi (by simp [hni.1, hni.2])
  smul_mem' := by
    intro c f hf
    have hf' : (Function.support (f : ι → ℂ)).Finite := hf
    show (Function.support ((c • f : lp (fun _ : ι => ℂ) 2) : ι → ℂ)).Finite
    refine hf'.subset ?_
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hni
    simp only [Function.mem_support, ne_eq, not_not] at hni
    exact hi (by simp [hni])

/-- A finitely supported function is in `ℓ²`. -/
theorem memℓp_two_of_finite_support {g : ι → ℂ} (hg : (Function.support g).Finite) :
    Memℓp g 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := hg.toFinset)
  intro i hi
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
  simp [hi]

theorem diag_support_finite (γ : ι → ℝ) (f : finL2 ι) :
    (Function.support fun i => (γ i : ℂ) * ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i).Finite := by
  have hf : (Function.support ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ)).Finite := f.2
  refine hf.subset ?_
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi ⊢
  intro h0
  exact hi (by rw [h0, mul_zero])

/-- The diagonal map `f ↦ (γ(i) f(i))ᵢ` on `finL2 ι`, before bundling. -/
noncomputable def diagFun (γ : ι → ℝ) (f : finL2 ι) : finL2 ι :=
  ⟨⟨fun i => (γ i : ℂ) * ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i,
    memℓp_two_of_finite_support (diag_support_finite γ f)⟩, diag_support_finite γ f⟩

@[simp] theorem diagFun_apply (γ : ι → ℝ) (f : finL2 ι) (i : ι) :
    ((diagFun γ f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i =
      (γ i : ℂ) * ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i :=
  rfl

/-- The **diagonal operator** `(T f)(i) = γ(i) f(i)` on the finitely supported vectors. -/
noncomputable def diagOp (γ : ι → ℝ) : finL2 ι →ₗ[ℂ] finL2 ι where
  toFun := diagFun γ
  map_add' f g := by
    apply Subtype.ext
    apply lp.ext
    funext i
    simp [diagFun_apply, mul_add]
  map_smul' c f := by
    apply Subtype.ext
    apply lp.ext
    funext i
    simp [diagFun_apply]
    ring

@[simp] theorem diagOp_apply_coe (γ : ι → ℝ) (f : finL2 ι) (i : ι) :
    ((diagOp γ f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i =
      (γ i : ℂ) * ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i :=
  rfl

/-- The diagonal operator is symmetric: `⟪T x, y⟫ = ⟪x, T y⟫`, since `γ` is real. -/
theorem diagOp_isSymmetric (γ : ι → ℝ) : (diagOp γ).IsSymmetric := by
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [diagOp_apply_coe, diagOp_apply_coe]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem single_support_finite [DecidableEq ι] (j : ι) :
    (Function.support (Pi.single j (1 : ℂ) : ι → ℂ)).Finite := by
  refine (Set.finite_singleton j).subset ?_
  intro i hi
  rw [Function.mem_support] at hi
  by_contra hij
  rw [Set.mem_singleton_iff] at hij
  exact hi (Pi.single_eq_of_ne hij 1)

/-- The basis vector `e_j ∈ finL2 ι`. -/
noncomputable def basisVec [DecidableEq ι] (j : ι) : finL2 ι :=
  ⟨⟨Pi.single j (1 : ℂ), memℓp_two_of_finite_support (single_support_finite j)⟩,
    single_support_finite j⟩

@[simp] theorem basisVec_apply [DecidableEq ι] (j i : ι) :
    ((basisVec j : lp (fun _ : ι => ℂ) 2) : ι → ℂ) i = (Pi.single j (1 : ℂ) : ι → ℂ) i :=
  rfl

theorem basisVec_ne_zero [DecidableEq ι] (j : ι) : basisVec j ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : finL2 ι => ((v : lp (fun _ : ι => ℂ) 2) : ι → ℂ) j) h
  simp at h1

/-- `T e_j = γ(j) e_j`. -/
theorem diagOp_basisVec [DecidableEq ι] (γ : ι → ℝ) (j : ι) :
    diagOp γ (basisVec j) = (γ j : ℂ) • basisVec j := by
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [diagOp_apply_coe, basisVec_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- Each `γ(j)` is an eigenvalue of the diagonal operator. -/
theorem diagOp_hasEigenvalue (γ : ι → ℝ) (j : ι) :
    Module.End.HasEigenvalue (diagOp γ) (γ j : ℂ) := by
  classical
  have hmem : basisVec j ∈ Module.End.eigenspace (diagOp γ) (γ j : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (diagOp_basisVec γ j)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := basisVec j)
  exact Module.End.hasEigenvector_iff.mpr ⟨hmem, basisVec_ne_zero j⟩

/-- The diagonal operator has no eigenvalues other than the values of `γ`. -/
theorem exists_eq_of_diagOp_hasEigenvalue (γ : ι → ℝ) {μ : ℂ}
    (h : Module.End.HasEigenvalue (diagOp γ) μ) : ∃ j, μ = (γ j : ℂ) := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hTv : diagOp γ v = μ • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hex : ∃ j, ((v : lp (fun _ : ι => ℂ) 2) : ι → ℂ) j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hv0
    apply Subtype.ext
    apply lp.ext
    funext j
    simpa using hall j
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have h2 := congrArg (fun w : finL2 ι => ((w : lp (fun _ : ι => ℂ) 2) : ι → ℂ) j) hTv
  simp only [diagOp_apply_coe] at h2
  have h3 : (γ j : ℂ) * ((v : lp (fun _ : ι => ℂ) 2) : ι → ℂ) j =
      μ * ((v : lp (fun _ : ι => ℂ) 2) : ι → ℂ) j := by
    rw [h2]
    simp
  exact (mul_right_cancel₀ hj h3).symm

end Diagonal

/-! ## Critical line ⇒ operator, and the equivalences -/

/-- On the critical line, `-i(ρ - 1/2) = Im ρ`. -/
theorem neg_I_mul_sub_half {ρ : ℂ} (h : ρ.re = 1 / 2) :
    -Complex.I * (ρ - 1 / 2) = (ρ.im : ℂ) := by
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, h]

/-- If every `ρ ∈ Z` is on the critical line, the diagonal operator `diag(Im ρ)` on the finitely
supported vectors of `ℓ²(Z)` is an exact Hilbert–Pólya operator for `Z`. -/
theorem hpRealizationExact_of_re_eq_half {Z : Set ℂ} (h : ∀ ρ ∈ Z, ρ.re = 1 / 2) :
    HPRealizationExact Z := by
  let γ : Z → ℝ := fun ρ => (ρ : ℂ).im
  let H : HPOperator Z :=
    { E := finL2 Z
      T := diagOp γ
      isSymmetric := diagOp_isSymmetric γ
      hasEigenvalue := by
        intro ρ hρ
        rw [neg_I_mul_sub_half (h ρ hρ)]
        exact diagOp_hasEigenvalue γ ⟨ρ, hρ⟩ }
  refine ⟨H, ?_⟩
  intro μ hμ
  obtain ⟨j, hj⟩ := exists_eq_of_diagOp_hasEigenvalue γ hμ
  refine ⟨(j : ℂ), j.2, ?_⟩
  rw [neg_I_mul_sub_half (h j j.2)]
  exact hj

/-- **Hilbert–Pólya realizations are exactly RH-type statements**: `Z` has a Hilbert–Pólya
operator iff every `ρ ∈ Z` has real part `1/2`. -/
theorem hpRealization_iff (Z : Set ℂ) : HPRealization Z ↔ ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  ⟨re_eq_half_of_hpRealization,
    fun h => (hpRealizationExact_of_re_eq_half h).hpRealization⟩

/-- The same for exact realizations (eigenvalues exactly the `-i(ρ - 1/2)`). -/
theorem hpRealizationExact_iff (Z : Set ℂ) : HPRealizationExact Z ↔ ∀ ρ ∈ Z, ρ.re = 1 / 2 :=
  ⟨fun h => re_eq_half_of_hpRealization h.hpRealization, hpRealizationExact_of_re_eq_half⟩

/-- Sanity check that the definition is not vacuous: `{0}` has no Hilbert–Pólya operator. -/
theorem not_hpRealization_zero : ¬ HPRealization ({0} : Set ℂ) := by
  rw [hpRealization_iff]
  intro h
  have h0 := h 0 (Set.mem_singleton 0)
  norm_num at h0

/-! ## The zeros of ζ -/

/-- The zeros of `riemannZeta` that Mathlib's `RiemannHypothesis` quantifies over: not a trivial
zero `-2(n + 1)` and not `s = 1`. -/
def zetaNontrivialZeros : Set ℂ :=
  {s | riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1}

theorem riemannHypothesis_iff_zeros :
    RiemannHypothesis ↔ ∀ ρ ∈ zetaNontrivialZeros, ρ.re = 1 / 2 := by
  constructor
  · rintro hRH ρ ⟨h1, h2, h3⟩
    exact hRH ρ h1 h2 h3
  · intro h
    unfold RiemannHypothesis
    intro s h1 h2 h3
    exact h s ⟨h1, h2, h3⟩

/-- **A Hilbert–Pólya operator for ζ exists iff RH holds.** -/
theorem hpRealization_zeta_iff : HPRealization zetaNontrivialZeros ↔ RiemannHypothesis := by
  rw [hpRealization_iff, riemannHypothesis_iff_zeros]

/-- The same with eigenvalues exactly the ordinates. -/
theorem hpRealizationExact_zeta_iff :
    HPRealizationExact zetaNontrivialZeros ↔ RiemannHypothesis := by
  rw [hpRealizationExact_iff, riemannHypothesis_iff_zeros]

/-- **A bare Hilbert–Pólya operator adds nothing to RH**: for every statement `P` (for example
`SPC` or `PCCcounting`), deriving `P` from the existence of a Hilbert–Pólya operator for ζ is the
same as deriving it from RH. -/
theorem hp_imp_iff_rh_imp (P : Prop) :
    (HPRealization zetaNontrivialZeros → P) ↔ (RiemannHypothesis → P) := by
  rw [hpRealization_zeta_iff]

/-- The instance for SPC, Montgomery's strong pair correlation conjecture. -/
theorem hp_imp_spc_iff : (HPRealization zetaNontrivialZeros → SPC) ↔ (RiemannHypothesis → SPC) :=
  hp_imp_iff_rh_imp SPC

end MPCClean

#print axioms MPCClean.HPRealizationExact.hpRealization
#print axioms MPCClean.re_eq_half_of_hasEigenvalue
#print axioms MPCClean.re_eq_half_of_hpRealization
#print axioms MPCClean.memℓp_two_of_finite_support
#print axioms MPCClean.diag_support_finite
#print axioms MPCClean.diagOp_isSymmetric
#print axioms MPCClean.single_support_finite
#print axioms MPCClean.basisVec_ne_zero
#print axioms MPCClean.diagOp_basisVec
#print axioms MPCClean.diagOp_hasEigenvalue
#print axioms MPCClean.exists_eq_of_diagOp_hasEigenvalue
#print axioms MPCClean.neg_I_mul_sub_half
#print axioms MPCClean.hpRealizationExact_of_re_eq_half
#print axioms MPCClean.hpRealization_iff
#print axioms MPCClean.hpRealizationExact_iff
#print axioms MPCClean.not_hpRealization_zero
#print axioms MPCClean.riemannHypothesis_iff_zeros
#print axioms MPCClean.hpRealization_zeta_iff
#print axioms MPCClean.hpRealizationExact_zeta_iff
#print axioms MPCClean.hp_imp_iff_rh_imp
#print axioms MPCClean.hp_imp_spc_iff
