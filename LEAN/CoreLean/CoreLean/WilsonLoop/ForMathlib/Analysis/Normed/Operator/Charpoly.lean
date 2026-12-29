module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The roots of the characteristic polynomial of a bounded linear map

For a linear map `T` of a finite-dimensional vector space and a norm on the space, every root of
the characteristic polynomial of `T` has a modulus of at most the operator norm of `T`; over `ℝ`
this holds for the complex roots.  Hence `|det T| ≤ ‖T‖^d`, `|tr T| ≤ d ‖T‖`, and for `‖T‖ ≤ ε`,
`(1 - ε)^d ≤ |det (1 + T)| ≤ (1 + ε)^d`, `d` being the dimension; for `ε < 1` the logarithm of
`|det (1 + T)|` has a modulus of at most `d ε / (1 - ε)`.

The norm is any norm: it is that of a normed space `F` read through an injective linear map
`ι : E → F` (`‖ι (T x)‖ ≤ K ‖ι x‖`), as in `LinearMap.det_one_sub_pos_of_norm_comp_le`, so that a
subspace `E` with a norm of its own (an inner product space) can be measured in the norm of an
ambient space.

## Main statements

* `ContinuousLinearMap.norm_le_of_norm_apply_mul_le_mul`: if a nonzero real linear map `v` of a
  normed division algebra satisfies `‖v (ν z)‖ ≤ K ‖v z‖`, then `‖ν‖ ≤ K`.
* `LinearMap.exists_apply_eq_apply_mul_of_mem_roots_map_charpoly`: a complex root `μ` of the
  characteristic polynomial of a real linear map `T` gives a real plane, the image of a nonzero real
  linear map `u : ℂ → E`, on which `T` acts as the multiplication by `μ`.
* `LinearMap.norm_sub_le_of_mem_roots_charpoly`, `norm_sub_le_of_mem_roots_map_charpoly`: the roots
  of the characteristic polynomial lie in the closed ball of radius `K` around `a` if
  `‖ι (T x - a x)‖ ≤ K ‖ι x‖`; over `ℝ`, for the complex roots.
* `LinearMap.norm_algebraMap_det_le_pow`, `pow_le_norm_algebraMap_det`,
  `norm_algebraMap_trace_le`: bounds of the determinant and the trace by those of the roots.
* `LinearMap.norm_trace_le_of_norm_comp_le`: over an algebraically closed normed field,
  `‖tr T‖ ≤ d K` if `‖ι (T x)‖ ≤ K ‖ι x‖`.
* `LinearMap.abs_det_le_pow_of_norm_comp_le`, `abs_trace_le_of_norm_comp_le`,
  `abs_det_one_add_le_of_norm_comp_le`, `pow_le_abs_det_one_add_of_norm_comp_le`,
  `abs_log_abs_det_one_add_le_of_norm_comp_le`: the bounds for real linear maps; the forms
  `…_of_norm_le` for a real linear map of a normed space.
* `LinearIsometryEquiv.abs_det_eq_one`: a linear isometry of a finite-dimensional real normed space
  has a determinant of modulus `1`.

## Implementation notes

Over `ℝ` the roots of the characteristic polynomial are complex, and there is no complex space on
which to take an eigenvector.  A root `μ` gives instead, in the coordinates of a basis, a complex
eigenvector `w` of the matrix of `T`, and the real linear map `u z = Σ_i Re (z w_i) e_i` of `ℂ`
satisfies `T (u z) = u (μ z)`; the bound `|μ| ≤ K` then follows from the operator norm of
`ι ∘ u`, with no norm on a complexification.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:jacobian-factor`(ii): "the
  trace of a linear map of the space `𝔤^c` of the dimension `d` is at most `d` times its norm, its
  eigenvalues being of a modulus of at most the norm", and `|tr log (I + E_c)| ≤ d/3` for
  `‖E_c‖ ≤ 1/4`.
-/

@[expose] public section

open Polynomial Module

/-! ### A multiplication intertwined with a bounded map -/

namespace ContinuousLinearMap

/-- **A multiplication intertwined with a bounded map is bounded**: if a nonzero continuous real
linear map `v` of a normed division algebra `𝕜` over `ℝ` satisfies `‖v (ν z)‖ ≤ K ‖v z‖` for every
`z`, then `‖ν‖ ≤ K`. -/
theorem norm_le_of_norm_apply_mul_le_mul {𝕜 F : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : 𝕜 →L[ℝ] F} (hv : v ≠ 0) {ν : 𝕜} {K : ℝ}
    (h : ∀ z, ‖v (ν * z)‖ ≤ K * ‖v z‖) : ‖ν‖ ≤ K := by
  obtain ⟨z₀, hz₀⟩ : ∃ z, v z ≠ 0 := by
    by_contra! h₀
    exact hv (ext h₀)
  have hK : 0 ≤ K :=
    le_of_mul_le_mul_right (by simpa using (norm_nonneg _).trans (h z₀)) (norm_pos_iff.2 hz₀)
  rcases eq_or_ne ν 0 with rfl | hν
  · simpa using hK
  have hνn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hb : ‖v‖ ≤ K * ‖v‖ / ‖ν‖ := by
    refine opNorm_le_bound _ (by positivity) fun z ↦ ?_
    calc ‖v z‖ = ‖v (ν * (ν⁻¹ * z))‖ := by rw [mul_inv_cancel_left₀ hν]
      _ ≤ K * ‖v (ν⁻¹ * z)‖ := h _
      _ ≤ K * (‖v‖ * ‖ν⁻¹ * z‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) hK
      _ = K * ‖v‖ / ‖ν‖ * ‖z‖ := by rw [norm_mul, norm_inv]; field_simp
  rw [le_div_iff₀ hνn, mul_comm] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.2 hv)

end ContinuousLinearMap

namespace LinearMap

/-! ### The roots of the characteristic polynomial -/

section Roots

variable {E F : Type*} [AddCommGroup E] [NormedAddCommGroup F]

/-- **The eigenvalues lie in the ball of radius the norm**: if `‖ι (T x - a x)‖ ≤ K ‖ι x‖` for an
injective linear map `ι` into a normed space, every root `μ` of the characteristic polynomial of
`T` satisfies `‖μ - a‖ ≤ K`: it is an eigenvalue (`Module.End.hasEigenvalue_iff_isRoot_charpoly`).
For `ι = id` on a complete space this is a case of `spectrum.norm_le_norm_of_mem`. -/
theorem norm_sub_le_of_mem_roots_charpoly {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedSpace 𝕜 F] (T : E →ₗ[𝕜] E) {ι : E →ₗ[𝕜] F}
    (hι : Function.Injective ι) {a : 𝕜} {K : ℝ} (hT : ∀ x, ‖ι (T x - a • x)‖ ≤ K * ‖ι x‖)
    {μ : 𝕜} (hμ : μ ∈ (charpoly T).roots) : ‖μ - a‖ ≤ K := by
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).2
    (mem_roots'.1 hμ).2).exists_hasEigenvector
  have hιv : 0 < ‖ι v‖ := norm_pos_iff.2 ((map_ne_zero_iff ι hι).2 hv.2)
  refine le_of_mul_le_mul_right ?_ hιv
  simpa [hv.apply_eq_smul, ← sub_smul, norm_smul] using hT v

variable [Module ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]

/-- **A complex root of the characteristic polynomial of a real linear map acts on a real plane**:
if `μ` is a root of the characteristic polynomial of `T` mapped to `ℂ`, there is a nonzero real
linear map `u : ℂ → E` with `T (u z) = u (μ z)`.  In the coordinates of a basis, `μ` has an
eigenvector `w` of the matrix of `T` read in `ℂ`, and `u z = Σ_i Re (z w_i) e_i`. -/
theorem exists_apply_eq_apply_mul_of_mem_roots_map_charpoly (T : E →ₗ[ℝ] E) {μ : ℂ}
    (hμ : μ ∈ ((charpoly T).map (algebraMap ℝ ℂ)).roots) :
    ∃ u : ℂ →ₗ[ℝ] E, u ≠ 0 ∧ ∀ z, T (u z) = u (μ * z) := by
  classical
  let b := Module.finBasis ℝ E
  set A := toMatrix b b T
  have hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
    rw [Matrix.charpoly_map, charpoly_toMatrix]
    exact (mem_roots'.1 hμ).2
  rw [IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hAw : ∀ i, ∑ j, (A i j : ℂ) * w j = μ * w i := fun i ↦ by
    have := congrFun hw i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply, sub_eq_zero] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]
  let u : ℂ →ₗ[ℝ] E := b.equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i ↦ Complex.reLm ∘ₗ LinearMap.mulRight ℝ (w i)
  have hu : ∀ z, b.equivFun (u z) = fun i ↦ (z * w i).re := fun z ↦ by
    simp only [u, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨u, fun h0 ↦ ?_, fun z ↦ b.equivFun.injective ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    have := congrFun (hu ((starRingEnd ℂ) (w i))) i
    rw [h0, LinearMap.zero_apply, map_zero, Pi.zero_apply, mul_comm, Complex.mul_conj,
      Complex.ofReal_re] at this
    exact hi (Complex.normSq_eq_zero.1 this.symm)
  · funext i
    rw [hu, Module.Basis.equivFun_apply, ← toMatrix_mulVec_repr b b, ← b.equivFun_apply, hu]
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_comm μ, mul_assoc, ← hAw i, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, Complex.re_ofReal_mul]

/-- **The complex eigenvalues of a real linear map lie in the ball of radius the norm**: if
`‖ι (T x - a x)‖ ≤ K ‖ι x‖` for an injective linear map `ι` into a real normed space and a real
`a`, every complex root `μ` of the characteristic polynomial of `T` satisfies `‖μ - a‖ ≤ K`.  The
map `T - a` acts as the multiplication by `μ - a` on the plane of
`exists_apply_eq_apply_mul_of_mem_roots_map_charpoly`
(`ContinuousLinearMap.norm_le_of_norm_apply_mul_le_mul`). -/
theorem norm_sub_le_of_mem_roots_map_charpoly (T : E →ₗ[ℝ] E) {ι : E →ₗ[ℝ] F}
    (hι : Function.Injective ι) {a K : ℝ} (hT : ∀ x, ‖ι (T x - a • x)‖ ≤ K * ‖ι x‖) {μ : ℂ}
    (hμ : μ ∈ ((charpoly T).map (algebraMap ℝ ℂ)).roots) : ‖μ - a‖ ≤ K := by
  obtain ⟨u, hu0, hu⟩ := T.exists_apply_eq_apply_mul_of_mem_roots_map_charpoly hμ
  set v : ℂ →L[ℝ] F := toContinuousLinearMap (ι ∘ₗ u)
  have hv : v ≠ 0 := fun h ↦ hu0 <| LinearMap.ext fun z ↦ hι <| by
    simpa [v] using congr($h z)
  refine ContinuousLinearMap.norm_le_of_norm_apply_mul_le_mul hv fun z ↦ ?_
  have e : u ((μ - a) * z) = T (u z) - a • u z := by
    rw [sub_mul, map_sub, hu, ← map_smul, Complex.real_smul]
  simpa [v, e] using hT (u z)

end Roots

/-! ### The determinant and the trace through the roots -/

section DetTrace

variable {K Ω E : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The roots of the characteristic polynomial read in an algebraically closed field are
`dim E` in number, with multiplicities. -/
theorem card_roots_map_charpoly (T : E →ₗ[K] E) :
    Multiset.card ((charpoly T).map (algebraMap K Ω)).roots = finrank K E := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, charpoly_natDegree]

/-- The determinant is the product of the roots of the characteristic polynomial in an
algebraically closed field (`LinearMap.det_baseChange`,
`Module.End.det_eq_prod_roots_charpoly_of_splits`; for matrices, `Matrix.det_eq_prod_roots_charpoly`
reads the roots in the ring of the entries). -/
theorem algebraMap_det_eq_prod_roots (T : E →ₗ[K] E) :
    algebraMap K Ω (LinearMap.det T) = ((charpoly T).map (algebraMap K Ω)).roots.prod := by
  rw [← det_baseChange, Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    charpoly_baseChange]

/-- The trace is the sum of the roots of the characteristic polynomial in an algebraically closed
field (`LinearMap.trace_baseChange`, `Module.End.trace_eq_sum_roots_charpoly_of_splits`). -/
theorem algebraMap_trace_eq_sum_roots (T : E →ₗ[K] E) :
    algebraMap K Ω (trace K E T) = ((charpoly T).map (algebraMap K Ω)).roots.sum := by
  rw [← trace_baseChange, Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits _), charpoly_baseChange]

end DetTrace

section NormDetTrace

variable {K Ω E : Type*} [Field K] [NormedField Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **A bound of the determinant by the roots**: if the roots of the characteristic polynomial have
a modulus of at most `r`, the determinant has a modulus of at most `r ^ dim E`. -/
theorem norm_algebraMap_det_le_pow (T : E →ₗ[K] E) {r : ℝ}
    (h : ∀ μ ∈ ((charpoly T).map (algebraMap K Ω)).roots, ‖μ‖ ≤ r) :
    ‖algebraMap K Ω (LinearMap.det T)‖ ≤ r ^ finrank K E := by
  rw [algebraMap_det_eq_prod_roots, Multiset.norm_prod, ← card_roots_map_charpoly T (Ω := Ω)]
  refine (Multiset.prod_map_le_prod_map₀ _ (fun _ ↦ r) (fun _ _ ↦ norm_nonneg _) h).trans_eq ?_
  rw [Multiset.map_const', Multiset.prod_replicate]

/-- **A lower bound of the determinant by the roots**: if the roots of the characteristic
polynomial have a modulus of at least `r ≥ 0`, the determinant has a modulus of at least
`r ^ dim E`. -/
theorem pow_le_norm_algebraMap_det (T : E →ₗ[K] E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ ∈ ((charpoly T).map (algebraMap K Ω)).roots, r ≤ ‖μ‖) :
    r ^ finrank K E ≤ ‖algebraMap K Ω (LinearMap.det T)‖ := by
  rw [algebraMap_det_eq_prod_roots, Multiset.norm_prod, ← card_roots_map_charpoly T (Ω := Ω)]
  refine le_of_eq_of_le ?_ (Multiset.prod_map_le_prod_map₀ (fun _ ↦ r) _ (fun _ _ ↦ hr) h)
  rw [Multiset.map_const', Multiset.prod_replicate]

/-- **A bound of the trace by the roots**: if the roots of the characteristic polynomial have a
modulus of at most `r`, the trace has a modulus of at most `dim E * r`. -/
theorem norm_algebraMap_trace_le (T : E →ₗ[K] E) {r : ℝ}
    (h : ∀ μ ∈ ((charpoly T).map (algebraMap K Ω)).roots, ‖μ‖ ≤ r) :
    ‖algebraMap K Ω (trace K E T)‖ ≤ finrank K E * r := by
  rw [algebraMap_trace_eq_sum_roots, ← card_roots_map_charpoly T (Ω := Ω)]
  refine (norm_multiset_sum_le _).trans ?_
  simpa using Multiset.sum_map_le_sum_map _ (fun _ ↦ r) h

end NormDetTrace

/-! ### Linear maps over an algebraically closed field -/

section AlgClosed

variable {𝕜 E F : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : E →ₗ[𝕜] F}

/-- **`‖tr T‖ ≤ d ‖T‖`** over an algebraically closed normed field (Core, the proofs of
`lem:jacobian-factor`(ii) and `lem:determinant-polymers`: "the trace of a linear map of `𝔤^c` is
the sum of its eigenvalues, each of which is at most its norm"): if `‖ι (T x)‖ ≤ K ‖ι x‖` for an
injective linear map `ι` into a normed space, then `‖tr T‖ ≤ dim E * K`. -/
theorem norm_trace_le_of_norm_comp_le (T : E →ₗ[𝕜] E) (hι : Function.Injective ι) {K : ℝ}
    (hT : ∀ x, ‖ι (T x)‖ ≤ K * ‖ι x‖) : ‖trace 𝕜 E T‖ ≤ finrank 𝕜 E * K := by
  simpa using norm_algebraMap_trace_le (Ω := 𝕜) T fun μ hμ ↦ by
    simpa using T.norm_sub_le_of_mem_roots_charpoly hι (a := 0) (by simpa using hT)
      (by simpa using hμ)

end AlgClosed

/-! ### Real linear maps -/

section Real

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →ₗ[ℝ] F}

/-- **`|det T| ≤ ‖T‖^d`**: if `‖ι (T x)‖ ≤ K ‖ι x‖` for an injective linear map `ι` into a normed
space, then `|det T| ≤ K ^ dim E`. -/
theorem abs_det_le_pow_of_norm_comp_le (T : E →ₗ[ℝ] E) (hι : Function.Injective ι) {K : ℝ}
    (hT : ∀ x, ‖ι (T x)‖ ≤ K * ‖ι x‖) : |LinearMap.det T| ≤ K ^ finrank ℝ E := by
  rw [← Real.norm_eq_abs, ← norm_algebraMap' ℂ]
  exact norm_algebraMap_det_le_pow T fun μ hμ ↦ by
    simpa using T.norm_sub_le_of_mem_roots_map_charpoly hι (a := 0) (by simpa using hT) hμ

/-- **`|tr T| ≤ d ‖T‖`** (Core, the proof of `lem:jacobian-factor`(ii)): if `‖ι (T x)‖ ≤ K ‖ι x‖`
for an injective linear map `ι` into a normed space, then `|tr T| ≤ dim E * K`. -/
theorem abs_trace_le_of_norm_comp_le (T : E →ₗ[ℝ] E) (hι : Function.Injective ι) {K : ℝ}
    (hT : ∀ x, ‖ι (T x)‖ ≤ K * ‖ι x‖) : |trace ℝ E T| ≤ finrank ℝ E * K := by
  rw [← Real.norm_eq_abs, ← norm_algebraMap' ℂ]
  exact norm_algebraMap_trace_le T fun μ hμ ↦ by
    simpa using T.norm_sub_le_of_mem_roots_map_charpoly hι (a := 0) (by simpa using hT) hμ

/-- The complex roots of the characteristic polynomial of `1 + T` lie within `ε` of `1` if
`‖ι (T x)‖ ≤ ε ‖ι x‖`. -/
theorem norm_sub_one_le_of_mem_roots_map_charpoly_one_add (T : E →ₗ[ℝ] E)
    (hι : Function.Injective ι) {ε : ℝ} (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) {μ : ℂ}
    (hμ : μ ∈ ((charpoly (1 + T)).map (algebraMap ℝ ℂ)).roots) : ‖μ - 1‖ ≤ ε := by
  simpa using (1 + T).norm_sub_le_of_mem_roots_map_charpoly hι (a := 1) (by simpa using hT) hμ

/-- **`|det (1 + T)| ≤ (1 + ε)^d`** if `‖ι (T x)‖ ≤ ε ‖ι x‖` for an injective linear map `ι` into a
normed space. -/
theorem abs_det_one_add_le_of_norm_comp_le (T : E →ₗ[ℝ] E) (hι : Function.Injective ι) {ε : ℝ}
    (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) : |LinearMap.det (1 + T)| ≤ (1 + ε) ^ finrank ℝ E := by
  rw [← Real.norm_eq_abs, ← norm_algebraMap' ℂ]
  refine norm_algebraMap_det_le_pow _ fun μ hμ ↦ ?_
  have := norm_sub_one_le_of_mem_roots_map_charpoly_one_add T hι hT hμ
  calc ‖μ‖ ≤ ‖μ - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + ε := by rw [norm_one]; linarith

/-- **`(1 - ε)^d ≤ |det (1 + T)|`** if `‖ι (T x)‖ ≤ ε ‖ι x‖` with `ε ≤ 1`, for an injective
linear map `ι` into a normed space. -/
theorem pow_le_abs_det_one_add_of_norm_comp_le (T : E →ₗ[ℝ] E) (hι : Function.Injective ι)
    {ε : ℝ} (hε : ε ≤ 1) (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) :
    (1 - ε) ^ finrank ℝ E ≤ |LinearMap.det (1 + T)| := by
  rw [← Real.norm_eq_abs, ← norm_algebraMap' ℂ]
  refine pow_le_norm_algebraMap_det _ (by linarith) fun μ hμ ↦ ?_
  have := norm_sub_one_le_of_mem_roots_map_charpoly_one_add T hι hT hμ
  calc 1 - ε ≤ ‖(1 : ℂ)‖ - ‖μ - 1‖ := by rw [norm_one]; linarith
    _ ≤ ‖μ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - μ)
      rwa [sub_sub_cancel, norm_sub_rev] at this

/-- **`|log |det (1 + T)|| ≤ d ε / (1 - ε)`** (Core, the proof of `lem:jacobian-factor`(ii):
`|tr log (I + T)| ≤ d ‖T‖ / (1 - ‖T‖)`, here for the modulus of the determinant) if
`‖ι (T x)‖ ≤ ε ‖ι x‖` with `0 ≤ ε < 1`, for an injective linear map `ι` into a normed space.  The
bounds `(1 - ε)^d ≤ |det (1 + T)| ≤ (1 + ε)^d` are sharper. -/
theorem abs_log_abs_det_one_add_le_of_norm_comp_le (T : E →ₗ[ℝ] E) (hι : Function.Injective ι)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) :
    |Real.log (|LinearMap.det (1 + T)|)| ≤ finrank ℝ E * (ε / (1 - ε)) := by
  have h1 : 0 < 1 - ε := by linarith
  have hlo := pow_le_abs_det_one_add_of_norm_comp_le T hι hε₁.le hT
  have hd : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hq : ε ≤ ε / (1 - ε) := le_div_self hε₀ h1 (by linarith)
  refine abs_le.2 ⟨?_, ?_⟩
  · have hl : -(ε / (1 - ε)) ≤ Real.log (1 - ε) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
      have e : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp; ring
      rw [Real.log_inv, e] at this
      linarith
    have := Real.log_le_log (pow_pos h1 _) hlo
    rw [Real.log_pow] at this
    nlinarith [mul_le_mul_of_nonneg_left hl hd]
  · have := Real.log_le_log ((pow_pos h1 _).trans_le hlo)
      (abs_det_one_add_le_of_norm_comp_le T hι hT)
    rw [Real.log_pow] at this
    have hl : Real.log (1 + ε) ≤ ε := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    nlinarith [mul_le_mul_of_nonneg_left (hl.trans hq) hd]

/-- **`|det D| ≤ (1 + ε)^d`** if `‖ι (D x - x)‖ ≤ ε ‖ι x‖` for an injective linear map `ι` into a
normed space (`abs_det_one_add_le_of_norm_comp_le` at `D - 1`). -/
theorem abs_det_le_of_norm_comp_sub_le (D : E →ₗ[ℝ] E) (hι : Function.Injective ι) {ε : ℝ}
    (hD : ∀ x, ‖ι (D x - x)‖ ≤ ε * ‖ι x‖) : |LinearMap.det D| ≤ (1 + ε) ^ finrank ℝ E := by
  have h := abs_det_one_add_le_of_norm_comp_le (D - 1) hι fun x ↦ by
    simpa only [LinearMap.sub_apply, one_apply_eq_self] using hD x
  rwa [add_sub_cancel] at h

/-- **`|log |det D|| ≤ d ε / (1 - ε)`** if `‖ι (D x - x)‖ ≤ ε ‖ι x‖` with `0 ≤ ε < 1`, for an
injective linear map `ι` into a normed space (`abs_log_abs_det_one_add_le_of_norm_comp_le` at
`D - 1`). -/
theorem abs_log_abs_det_le_of_norm_comp_sub_le (D : E →ₗ[ℝ] E) (hι : Function.Injective ι)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hD : ∀ x, ‖ι (D x - x)‖ ≤ ε * ‖ι x‖) :
    |Real.log (|LinearMap.det D|)| ≤ finrank ℝ E * (ε / (1 - ε)) := by
  have h := abs_log_abs_det_one_add_le_of_norm_comp_le (D - 1) hι hε₀ hε₁ fun x ↦ by
    simpa only [LinearMap.sub_apply, one_apply_eq_self] using hD x
  rwa [add_sub_cancel] at h

end Real

/-! ### Real linear maps of a normed space -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **`|det T| ≤ K^d`** if `‖T x‖ ≤ K ‖x‖` (`abs_det_le_pow_of_norm_comp_le`). -/
theorem abs_det_le_pow_of_norm_le (T : F →ₗ[ℝ] F) {K : ℝ} (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) :
    |LinearMap.det T| ≤ K ^ finrank ℝ F :=
  abs_det_le_pow_of_norm_comp_le T (ι := LinearMap.id) Function.injective_id hT

/-- **`|tr T| ≤ d K`** if `‖T x‖ ≤ K ‖x‖` (`abs_trace_le_of_norm_comp_le`). -/
theorem abs_trace_le_of_norm_le (T : F →ₗ[ℝ] F) {K : ℝ} (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) :
    |trace ℝ F T| ≤ finrank ℝ F * K :=
  abs_trace_le_of_norm_comp_le T (ι := LinearMap.id) Function.injective_id hT

/-- **`|det (1 + T)| ≤ (1 + ε)^d`** if `‖T x‖ ≤ ε ‖x‖` (`abs_det_one_add_le_of_norm_comp_le`). -/
theorem abs_det_one_add_le_of_norm_le (T : F →ₗ[ℝ] F) {ε : ℝ} (hT : ∀ x, ‖T x‖ ≤ ε * ‖x‖) :
    |LinearMap.det (1 + T)| ≤ (1 + ε) ^ finrank ℝ F :=
  abs_det_one_add_le_of_norm_comp_le T (ι := LinearMap.id) Function.injective_id hT

/-- **`(1 - ε)^d ≤ |det (1 + T)|`** if `‖T x‖ ≤ ε ‖x‖` with `ε ≤ 1`
(`pow_le_abs_det_one_add_of_norm_comp_le`). -/
theorem pow_le_abs_det_one_add_of_norm_le (T : F →ₗ[ℝ] F) {ε : ℝ} (hε : ε ≤ 1)
    (hT : ∀ x, ‖T x‖ ≤ ε * ‖x‖) : (1 - ε) ^ finrank ℝ F ≤ |LinearMap.det (1 + T)| :=
  pow_le_abs_det_one_add_of_norm_comp_le T (ι := LinearMap.id) Function.injective_id hε hT

/-- **`|log |det (1 + T)|| ≤ d ε / (1 - ε)`** if `‖T x‖ ≤ ε ‖x‖` with `0 ≤ ε < 1`
(`abs_log_abs_det_one_add_le_of_norm_comp_le`). -/
theorem abs_log_abs_det_one_add_le_of_norm_le (T : F →ₗ[ℝ] F) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1) (hT : ∀ x, ‖T x‖ ≤ ε * ‖x‖) :
    |Real.log (|LinearMap.det (1 + T)|)| ≤ finrank ℝ F * (ε / (1 - ε)) :=
  abs_log_abs_det_one_add_le_of_norm_comp_le T (ι := LinearMap.id) Function.injective_id hε₀ hε₁
    hT

end NormedSpace

end LinearMap

/-- **A linear isometry has a determinant of modulus `1`**: `|det f| ≤ 1` and `|det f⁻¹| ≤ 1`
(`LinearMap.abs_det_le_pow_of_norm_le`), and `det f det f⁻¹ = 1`. -/
theorem LinearIsometryEquiv.abs_det_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
  have hle : ∀ g : E ≃ₗᵢ[ℝ] E, |LinearMap.det (g.toLinearEquiv : E →ₗ[ℝ] E)| ≤ 1 := fun g ↦ by
    simpa using LinearMap.abs_det_le_pow_of_norm_le (g.toLinearEquiv : E →ₗ[ℝ] E) (K := 1)
      (by simp)
  have hmul : LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E) *
      LinearMap.det (f.symm.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
    have e : (f.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ (f.symm.toLinearEquiv : E →ₗ[ℝ] E) =
        LinearMap.id := by
      ext x
      simp
    rw [← LinearMap.det_comp, e, LinearMap.det_id]
  have h₁ := hle f
  have h₂ := hle f.symm
  have h₃ := congrArg abs hmul
  rw [abs_mul, abs_one] at h₃
  refine le_antisymm h₁ ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂
    (abs_nonneg (LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E)))]
