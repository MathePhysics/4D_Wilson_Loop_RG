module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Pointwise convergence of linear maps in finite dimension

A family of linear maps `T i : E →ₗ[𝕜] F` converges *pointwise* to `T₀` along a filter `l` when
`T i e → T₀ e` for every `e`.  On a finite-dimensional topological vector space `E` over a complete
field this is the natural notion of convergence of linear maps (no topology on `E →ₗ[𝕜] F` is
chosen), and it is preserved by the operations of linear algebra:

* evaluation at converging vectors (`LinearMap.tendsto_apply_apply`), hence composites
  (`LinearMap.tendsto_comp_apply`) and bilinear maps at converging arguments
  (`LinearMap.tendsto_apply_apply₂`);
* linear functions of the converging functionals (`LinearMap.tendsto_apply_dual`), such as
  `(B.toDual hB).symm`, the operator of a functional for a nondegenerate form;
* inverses where the limit is invertible: `Ring.inverse (T i) → Ring.inverse T₀` pointwise
  (`LinearMap.tendsto_ringInverse_apply`), and invertibility is an open condition
  (`LinearMap.eventually_isUnit_of_tendsto`).

The last two reduce to matrices in a basis (`LinearMap.tendsto_toMatrix`), where the determinant
and the inverse are continuous at the invertible matrices (`continuousAt_matrix_inv`).

These are the operations by which the operators of a step of the renormalisation group are built
from a configuration, so that they converge with it where the inverses involved exist.

## Main statements

* `LinearMap.tendsto_apply_apply`, `LinearMap.tendsto_comp_apply`,
  `LinearMap.tendsto_apply_apply₂`, `LinearMap.tendsto_apply_dual`.
* `LinearMap.tendsto_ringInverse_apply`, `LinearMap.eventually_isUnit_of_tendsto`.
* `Matrix.isEmbedding_units_val`: the invertible matrices carry the topology of the matrices.

## Implementation notes

A Mathlib candidate, next to `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`.  The
normed special case of `LinearMap.tendsto_comp_apply` was in
`ForMathlib/Analysis/Normed/Module/OpenConditions.lean`; this statement replaces it.
-/

@[expose] public section

open Filter Topology Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E F G : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G]
  {ι : Type*} {l : Filter ι}

namespace LinearMap

/-- **A pointwise converging family of linear maps of finite-dimensional domain converges at
converging vectors**: `T i (x i) → T₀ x₀`.  In a basis `b`, `T i (x i) = Σ_k x_i^k T i (b k)`, and
the coordinates are continuous. -/
theorem tendsto_apply_apply [T2Space E] [FiniteDimensional 𝕜 E] {T : ι → E →ₗ[𝕜] F}
    {T₀ : E →ₗ[𝕜] F} (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) {x : ι → E} {x₀ : E}
    (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun i ↦ T i (x i)) l (𝓝 (T₀ x₀)) := by
  set b := Module.finBasis 𝕜 E
  have e (S : E →ₗ[𝕜] F) (y : E) : S y = ∑ k, b.coord k y • S (b k) := by
    simpa only [map_sum, map_smul, Basis.coord_apply] using congrArg S (b.sum_repr y).symm
  rw [show (fun i ↦ T i (x i)) = fun i ↦ ∑ k, b.coord k (x i) • T i (b k) from
    funext fun i ↦ e (T i) (x i), e T₀ x₀]
  refine tendsto_finsetSum _ fun k _ ↦ Tendsto.smul ?_ (hT _)
  exact ((b.coord k).continuous_of_finiteDimensional.tendsto x₀).comp hx

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] in
/-- **Pointwise convergence passes to composites** of linear maps of finite-dimensional
domains. -/
theorem tendsto_comp_apply [T2Space F] [FiniteDimensional 𝕜 F] {S : ι → F →ₗ[𝕜] G}
    {S₀ : F →ₗ[𝕜] G} {T : ι → E →ₗ[𝕜] F} {T₀ : E →ₗ[𝕜] F}
    (hS : ∀ f, Tendsto (fun i ↦ S i f) l (𝓝 (S₀ f)))
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) (e : E) :
    Tendsto (fun i ↦ (S i ∘ₗ T i) e) l (𝓝 ((S₀ ∘ₗ T₀) e)) :=
  tendsto_apply_apply hS (hT e)

/-- **A pointwise converging family of bilinear maps of finite-dimensional domains converges at
converging arguments**: `β i (x i) (y i) → β₀ x₀ y₀`. -/
theorem tendsto_apply_apply₂ [T2Space E] [FiniteDimensional 𝕜 E] [T2Space F]
    [FiniteDimensional 𝕜 F] {β : ι → E →ₗ[𝕜] F →ₗ[𝕜] G} {β₀ : E →ₗ[𝕜] F →ₗ[𝕜] G}
    (hβ : ∀ e f, Tendsto (fun i ↦ β i e f) l (𝓝 (β₀ e f))) {x : ι → E} {x₀ : E}
    (hx : Tendsto x l (𝓝 x₀)) {y : ι → F} {y₀ : F} (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ β i (x i) (y i)) l (𝓝 (β₀ x₀ y₀)) :=
  tendsto_apply_apply (fun f ↦ tendsto_apply_apply (T := fun i ↦ (β i).flip f)
    (T₀ := β₀.flip f) (fun e ↦ hβ e f) hx) hy

omit [CompleteSpace 𝕜] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] in
/-- **A linear function of the functionals of a finite-dimensional space is continuous for their
pointwise convergence**: if `φ i e → φ₀ e` for every `e`, then `Φ (φ i) → Φ φ₀`.  In a basis `b`,
`φ = Σ_k φ(b k) b_k^*`.  For instance `Φ = (B.toDual hB).symm` for a nondegenerate form `B`. -/
theorem tendsto_apply_dual [Module.Free 𝕜 E] [Module.Finite 𝕜 E] (Φ : Module.Dual 𝕜 E →ₗ[𝕜] F)
    {φ : ι → Module.Dual 𝕜 E} {φ₀ : Module.Dual 𝕜 E}
    (hφ : ∀ e, Tendsto (fun i ↦ φ i e) l (𝓝 (φ₀ e))) :
    Tendsto (fun i ↦ Φ (φ i)) l (𝓝 (Φ φ₀)) := by
  set b := Module.finBasis 𝕜 E
  have e (ψ : Module.Dual 𝕜 E) : Φ ψ = ∑ k, ψ (b k) • Φ (b.coord k) := by
    simpa only [map_sum, map_smul] using congrArg Φ (b.sum_dual_apply_smul_coord ψ).symm
  rw [show (fun i ↦ Φ (φ i)) = fun i ↦ ∑ k, φ i (b k) • Φ (b.coord k) from
    funext fun i ↦ e (φ i), e φ₀]
  exact tendsto_finsetSum _ fun k _ ↦ (hφ (b k)).smul tendsto_const_nhds

section Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] in
/-- **Pointwise convergence of linear maps is convergence of their matrices** in bases of
finite-dimensional spaces. -/
theorem tendsto_toMatrix [T2Space F] (b : Basis m 𝕜 E) (c : Basis n 𝕜 F) {T : ι → E →ₗ[𝕜] F}
    {T₀ : E →ₗ[𝕜] F} (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) :
    Tendsto (fun i ↦ toMatrix b c (T i)) l (𝓝 (toMatrix b c T₀)) := by
  have := c.finiteDimensional_of_finite
  refine tendsto_pi_nhds.2 fun r ↦ tendsto_pi_nhds.2 fun s ↦ ?_
  simp only [toMatrix_apply]
  exact ((c.coord r).continuous_of_finiteDimensional.tendsto _).comp (hT (b s))

omit [CompleteSpace 𝕜] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] in
/-- **A linear map is the image of its matrix**, applied to a vector:
`T e = c.equivFun.symm (toMatrix b c T *ᵥ b.repr e)`. -/
theorem apply_eq_equivFun_symm_toMatrix_mulVec (b : Basis m 𝕜 E) (c : Basis n 𝕜 F)
    (T : E →ₗ[𝕜] F) (e : E) :
    T e = c.equivFun.symm ((toMatrix b c T).mulVec (b.repr e)) := by
  rw [toMatrix_mulVec_repr]
  exact (c.equivFun.symm_apply_apply (T e)).symm

end Matrix

variable [T2Space E] [FiniteDimensional 𝕜 E] {T : ι → Module.End 𝕜 E} {T₀ : Module.End 𝕜 E}

/-- **Invertibility is an open condition** along a pointwise converging family of endomorphisms
of a finite-dimensional space: the determinant is continuous in the matrix. -/
theorem eventually_isUnit_of_tendsto (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e)))
    (h : IsUnit T₀) : ∀ᶠ i in l, IsUnit (T i) := by
  set b := Module.finBasis 𝕜 E
  have hdet (S : Module.End 𝕜 E) : IsUnit S ↔ (toMatrix b b S).det ≠ 0 := by
    rw [isUnit_iff_isUnit_det, ← det_toMatrix b, isUnit_iff_ne_zero]
  have hc : Tendsto (fun i ↦ (toMatrix b b (T i)).det) l (𝓝 (toMatrix b b T₀).det) :=
    ((continuous_id.matrix_det).tendsto _).comp (tendsto_toMatrix b b hT)
  filter_upwards [hc.eventually_ne ((hdet T₀).1 h)] with i hi
  exact (hdet _).2 hi

/-- **The inverses of a pointwise converging family of endomorphisms of a finite-dimensional
space converge pointwise where the limit is invertible**: in a basis the inverse is the inverse
matrix, continuous at the invertible matrices (`continuousAt_matrix_inv`). -/
theorem tendsto_ringInverse_apply (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e)))
    (h : IsUnit T₀) (e : E) :
    Tendsto (fun i ↦ Ring.inverse (T i) e) l (𝓝 (Ring.inverse T₀ e)) := by
  set b := Module.finBasis 𝕜 E
  set M := toMatrixAlgEquiv b
  have hM (S : Module.End 𝕜 E) : toMatrix b b (Ring.inverse S) = (toMatrix b b S)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact map_ringInverse M S
  have hdet : (toMatrix b b T₀).det ≠ 0 := by
    rwa [det_toMatrix, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  have hinv : Tendsto (fun i ↦ (toMatrix b b (T i))⁻¹) l (𝓝 (toMatrix b b T₀)⁻¹) :=
    (continuousAt_matrix_inv _ (by
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).tendsto.comp
      (tendsto_toMatrix b b hT)
  simp only [apply_eq_equivFun_symm_toMatrix_mulVec b b (Ring.inverse _) e, hM]
  exact ((LinearEquiv.toContinuousLinearEquiv b.equivFun.symm).continuous.tendsto _).comp
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hinv)

end LinearMap

section MatrixUnits

variable {R : Type*} [Field R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousInv₀ R]

/-- **The invertible matrices carry the topology of the matrices**: the coercion
`GL(n, R) → Matrix n n R` is an embedding, the inverse being continuous at the invertible
matrices (`continuousAt_matrix_inv`).  So a family of invertible matrices converges iff their
values do. -/
theorem Matrix.isEmbedding_units_val {n : Type*} [Fintype n] [DecidableEq n] :
    Topology.IsEmbedding (Units.val : (Matrix n n R)ˣ → Matrix n n R) := by
  refine Units.isEmbedding_val_mk' (f := Ring.inverse) (fun A hA ↦ ?_) Ring.inverse_unit
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  have h := continuousAt_matrix_inv A
    (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  rw [show (Inv.inv : Matrix n n R → Matrix n n R) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse] at h
  exact h.continuousWithinAt

end MatrixUnits
