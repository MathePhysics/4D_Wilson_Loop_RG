module

public import CoreLean.WilsonLoop.Core.BondCurvature
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.IsMinOn
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiScalarPart
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The pairing `⟨∂A, ∂A'⟩` of the fields on the bonds of the torus

The energy `⟨∂A, ∂A⟩ = Σ_x ½ Σ_{μν} ‖(∂A)_{μν}(x)‖²` of `Core/BondCurvature.lean` is the quadratic
form of the symmetric bilinear form `⟨∂A, ∂A'⟩ = Σ_x ½ Σ_{μν} ⟪(∂A)_{μν}(x), (∂A')_{μν}(x)⟫`, on the
fields with values in a real inner product space `E` (Core `prop:momentum-space`(iv), Supplement
`S-lem:alias-summability`).  Its first variation is what the variational problems of the averages
read: a field `A₀` minimises `⟨∂A, ∂A⟩` under a linear constraint `Q A = Q A₀` iff
`⟨∂A₀, ∂δ⟩ = 0` for every `δ` with `Q δ = 0` (`isMinOn_curvatureEnergy_iff`).  The gradients are
orthogonal to everything (`curvaturePairing_bondGradient_left`), and the pairing reads the
components of the values in an orthonormal basis of `E` one at a time
(`curvaturePairing_eq_sum_inner`, `curvaturePairing_smul_const_right`).

## Main definitions

* `CoreLean.WilsonLoop.curvaturePairing`: `⟨∂A, ∂A'⟩`, a symmetric bilinear form.

## Main statements

* `curvaturePairing_self`: `⟨∂A, ∂A⟩` is `curvatureEnergy A`.
* `curvaturePairing_bondGradient_left`, `curvaturePairing_bondGradient_right`: `⟨∂(dλ), ∂A⟩ = 0`.
* `isMinOn_curvatureEnergy_iff`: the minimisers of `⟨∂A, ∂A⟩` under a linear constraint are its
  critical points.
* `bondCurvature_eq_of_forall_curvaturePairing_eq_zero`: two critical points under one linear
  constraint have the same curvature.
* `curvaturePairing_smul_const_right`: `⟨∂A, ∂(w X)⟩ = ⟨∂⟪X, A⟫, ∂w⟩` for a real field `w`.
* `curvaturePairing_eq_sum_inner`: `⟨∂A, ∂A'⟩ = Σ_i ⟨∂⟪e_i, A⟫, ∂⟪e_i, A'⟫⟩` for an orthonormal
  basis `e` of `E`.
* `curvaturePairing_piScalarPart`: the pairing of the scalar part of a linear map `T` of the
  fields with values in `E` is the normalised trace of the pairings of `T(v e_i)` with `w e_i`.
* `curvaturePairing_piExtend`: the pairing of `(A ⊗ id_E) B` is the sum over the components.

## References

* Core `prop:momentum-space`(iv), Supplement `S-lem:alias-summability`.
-/

@[expose] public section

open Finset LinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- **The pairing `⟨∂A, ∂A'⟩`** of two fields on the bonds of the torus `(ℤ/n)^d` with values in a
real inner product space: `Σ_x ½ Σ_{μν} ⟪(∂A)_{μν}(x), (∂A')_{μν}(x)⟫`, the symmetric bilinear form
of the energy `⟨∂A, ∂A⟩` (`curvaturePairing_self`). -/
def curvaturePairing : LinearMap.BilinForm ℝ (Fin d × (Fin d → ZMod n) → E) :=
  LinearMap.mk₂ ℝ
    (fun A A' ↦ ∑ x, 1 / 2 * ∑ μ, ∑ ν, ⟪bondCurvature A μ ν x, bondCurvature A' μ ν x⟫_ℝ)
    (fun A₁ A₂ A' ↦ by
      simp only [bondCurvature_add, Pi.add_apply, inner_add_left, sum_add_distrib, mul_add])
    (fun c A A' ↦ by
      simp only [bondCurvature_smul, Pi.smul_apply, real_inner_smul_left, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (fun A A₁ A₂ ↦ by
      simp only [bondCurvature_add, Pi.add_apply, inner_add_right, sum_add_distrib, mul_add])
    (fun c A A' ↦ by
      simp only [bondCurvature_smul, Pi.smul_apply, real_inner_smul_right, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

theorem curvaturePairing_apply (A A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E A A' =
      ∑ x, 1 / 2 * ∑ μ, ∑ ν, ⟪bondCurvature A μ ν x, bondCurvature A' μ ν x⟫_ℝ :=
  rfl

/-- **`⟨∂A, ∂A⟩` is the energy** `curvatureEnergy A`. -/
@[simp]
theorem curvaturePairing_self (A : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E A A = curvatureEnergy A := by
  simp only [curvaturePairing_apply, real_inner_self_eq_norm_sq, curvatureEnergy]

/-- The pairing is symmetric. -/
theorem isSymm_curvaturePairing : (curvaturePairing E : LinearMap.BilinForm ℝ
    (Fin d × (Fin d → ZMod n) → E)).IsSymm :=
  ⟨fun A A' ↦ by simp only [curvaturePairing_apply, real_inner_comm]⟩

theorem curvaturePairing_comm (A A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E A A' = curvaturePairing E A' A :=
  isSymm_curvaturePairing.eq A A'

/-- **The gradients are orthogonal to every field**: `⟨∂(dλ), ∂A⟩ = 0`, since `∂(dλ) = 0`. -/
@[simp]
theorem curvaturePairing_bondGradient_left (l : (Fin d → ZMod n) → E)
    (A : Fin d × (Fin d → ZMod n) → E) : curvaturePairing E (bondGradient E l) A = 0 := by
  simp [curvaturePairing_apply]

/-- **Every field is orthogonal to the gradients**: `⟨∂A, ∂(dλ)⟩ = 0`. -/
@[simp]
theorem curvaturePairing_bondGradient_right (A : Fin d × (Fin d → ZMod n) → E)
    (l : (Fin d → ZMod n) → E) : curvaturePairing E A (bondGradient E l) = 0 := by
  simp [curvaturePairing_apply]

/-- **The minimisers of `⟨∂A, ∂A⟩` under a linear constraint are its critical points**: for a
linear map `Q` of the fields, `A₀` minimises the energy among the fields `A` with `Q A = Q A₀` iff
`⟨∂A₀, ∂δ⟩ = 0` for every `δ` with `Q δ = 0` (the first variation;
`LinearMap.BilinForm.isMinOn_iff_forall_apply_eq_zero`). -/
theorem isMinOn_curvatureEnergy_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (Q : (Fin d × (Fin d → ZMod n) → E) →ₗ[ℝ] F) (A₀ : Fin d × (Fin d → ZMod n) → E) :
    IsMinOn curvatureEnergy {A | Q A = Q A₀} A₀ ↔
      ∀ δ, Q δ = 0 → curvaturePairing E A₀ δ = 0 := by
  rw [← LinearMap.BilinForm.isMinOn_iff_forall_apply_eq_zero isSymm_curvaturePairing Q
    (fun A _ ↦ by rw [curvaturePairing_self]; exact curvatureEnergy_nonneg A) A₀]
  simp only [curvaturePairing_self]

/-- **Two critical points under one linear constraint have the same curvature** (Supplement
`S-lem:alias-summability`(i), its last assertion): if `Q A = Q A'` and `⟨∂A, ∂δ⟩ = ⟨∂A', ∂δ⟩ = 0`
for every `δ` with `Q δ = 0`, then `δ = A - A'` gives `⟨∂(A - A'), ∂(A - A')⟩ = 0`.  This is
`bondCurvature_eq_of_isMinOn` for the critical points instead of the minimisers. -/
theorem bondCurvature_eq_of_forall_curvaturePairing_eq_zero {F : Type*} [AddCommGroup F]
    [Module ℝ F] (Q : (Fin d × (Fin d → ZMod n) → E) →ₗ[ℝ] F)
    {A A' : Fin d × (Fin d → ZMod n) → E} (hQ : Q A = Q A')
    (hA : ∀ δ, Q δ = 0 → curvaturePairing E A δ = 0)
    (hA' : ∀ δ, Q δ = 0 → curvaturePairing E A' δ = 0) :
    bondCurvature A = bondCurvature A' := by
  have hδ : Q (A - A') = 0 := by rw [map_sub, hQ, sub_self]
  rw [← sub_eq_zero, ← bondCurvature_sub, ← curvatureEnergy_eq_zero_iff, ← curvaturePairing_self,
    map_sub (curvaturePairing E), LinearMap.sub_apply, hA _ hδ, hA' _ hδ, sub_zero]

/-! ### The components of the values -/

omit [NeZero n] in
/-- The curvature of a field of one direction `X` of `E` is `(∂w) X`. -/
theorem bondCurvature_smul_const {M : Type*} [AddCommGroup M] [Module ℝ M]
    (w : Fin d × (Fin d → ZMod n) → ℝ) (X : M) (μ ν : Fin d) (x : Fin d → ZMod n) :
    bondCurvature (fun b ↦ w b • X) μ ν x = bondCurvature w μ ν x • X := by
  simp only [bondCurvature_apply, sub_smul]

omit [NeZero n] in
/-- The curvature of a component `⟪X, A⟫` is the component of the curvature. -/
theorem bondCurvature_inner (A : Fin d × (Fin d → ZMod n) → E) (X : E) (μ ν : Fin d)
    (x : Fin d → ZMod n) :
    bondCurvature (fun b ↦ ⟪X, A b⟫_ℝ) μ ν x = ⟪X, bondCurvature A μ ν x⟫_ℝ := by
  simp only [bondCurvature_apply, inner_sub_right]

/-- **The pairing with a field of one direction of `E` reads one component**:
`⟨∂A, ∂(w X)⟩ = ⟨∂⟪X, A⟫, ∂w⟩` for a real field `w` and `X ∈ E`. -/
theorem curvaturePairing_smul_const_right (A : Fin d × (Fin d → ZMod n) → E)
    (w : Fin d × (Fin d → ZMod n) → ℝ) (X : E) :
    curvaturePairing E A (fun b ↦ w b • X) = curvaturePairing ℝ (fun b ↦ ⟪X, A b⟫_ℝ) w := by
  simp only [curvaturePairing_apply, bondCurvature_smul_const, bondCurvature_inner,
    real_inner_smul_right, real_inner_comm X, conj_trivial, RCLike.inner_apply, mul_comm]

/-- **The pairing reads the components in an orthonormal basis one at a time**:
`⟨∂A, ∂A'⟩ = Σ_i ⟨∂⟪e_i, A⟫, ∂⟪e_i, A'⟫⟩` (Parseval's identity on each plaquette). -/
theorem curvaturePairing_eq_sum_inner {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (A A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E A A' =
      ∑ i, curvaturePairing ℝ (fun b ↦ ⟪e i, A b⟫_ℝ) (fun b ↦ ⟪e i, A' b⟫_ℝ) := by
  simp only [curvaturePairing_apply, bondCurvature_inner, conj_trivial, RCLike.inner_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum]
  congr 1
  refine (sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_).trans
    (sum_comm.trans (sum_congr rfl fun μ _ ↦ sum_comm)).symm
  rw [← e.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_comm]

variable {β : Type*}

/-- **The pairing of the scalar part of a linear map is a normalised trace**: for a linear map `T`
of the fields with values in a finite-dimensional `E`, the scalar part (`LinearMap.piScalarPart`)
pairs with a real field `w` as `⟨∂(T̄ v), ∂w⟩ = (dim E)⁻¹ Σ_i ⟨∂T(v e_i), ∂(w e_i)⟩`, for an
orthonormal basis `e` of `E`. -/
theorem curvaturePairing_piScalarPart [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (T : (β → E) →ₗ[ℝ] (Fin d × (Fin d → ZMod n) → E)) (v : β → ℝ)
    (w : Fin d × (Fin d → ZMod n) → ℝ) :
    curvaturePairing ℝ (piScalarPart T v) w =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∑ i, curvaturePairing E (T fun b ↦ v b • e i) (fun b ↦ w b • e i) := by
  have hT : piScalarPart T v =
      (Module.finrank ℝ E : ℝ)⁻¹ • ∑ i, fun b' ↦ ⟪e i, T (fun b ↦ v b • e i) b'⟫_ℝ := by
    funext b'
    rw [piScalarPart_apply, LinearMap.trace_eq_sum_inner _ e]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  rw [hT, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, smul_eq_mul]
  simp only [curvaturePairing_smul_const_right]

/-- **The pairing of an extension is the sum over the components**: for a linear map `A` of the
real fields and an orthonormal basis `e` of `E`,
`⟨∂(A ⊗ id_E) B, ∂A'⟩ = Σ_i ⟨∂A⟪e_i, B⟫, ∂⟪e_i, A'⟫⟩` (`LinearMap.piExtend`). -/
theorem curvaturePairing_piExtend [Fintype β] [DecidableEq β] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (A : (β → ℝ) →ₗ[ℝ] (Fin d × (Fin d → ZMod n) → ℝ)) (B : β → E)
    (A' : Fin d × (Fin d → ZMod n) → E) :
    curvaturePairing E (piExtend E A B) A' =
      ∑ i, curvaturePairing ℝ (A fun b ↦ ⟪e i, B b⟫_ℝ) (fun b ↦ ⟪e i, A' b⟫_ℝ) := by
  rw [curvaturePairing_eq_sum_inner e]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := comp_piExtend (innerSL ℝ (e i)).toLinearMap A B
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [show (fun b ↦ ⟪e i, piExtend E A B b⟫_ℝ) = _ from h, piExtend_self]
  rfl

end CoreLean.WilsonLoop
