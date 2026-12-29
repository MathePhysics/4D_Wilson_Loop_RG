module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSchur
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ProdSndMap

/-!
# Positive definite maps of complexifications acting on each slice

On the functions `X → V₀` with values in a complexification `V₀` of a real inner product space
`E₀` (`RealForm.piLp`), with the extended inner product `b(f, g) = Σ_x b₀(f x, g x)`
(`RealForm.sesqExtend_piLp_inner`), the extended inner product of the functions on `ι × X` is the
sum over `i` of those of the slices `x ↦ f (i, x)` (`RealForm.sesqExtend_piLp_inner_prod_apply`).
So a map acting on each slice (`LinearMap.prodSndMap`) has the adjoint acting on each slice
(`RealForm.adjoint_prodSndMap`), and it is positive definite when the map of one slice is
(`RealForm.IsPosDef.prodSndMap`).

For the symbols of the operators of a lattice gauge theory at `U = 1`, on the functions on the
cell `Fin 4 × D` of the bonds, this gives the positivity of the symbol of the Laplacian of the
components of the `1`-forms from that of the Laplacian of the `0`-forms, `σ^* σ` with `σ` the
injective symbol of the gradient (`RealForm.isPosDef_adjoint_comp_self`).

## Main statements

* `RealForm.isPosDef_one`, `RealForm.isPosDef_adjoint_comp_self`: `1` and `T^* T` for injective
  `T` are positive definite.
* `RealForm.sesqExtend_piLp_inner_prod_apply`: the extended inner product of the functions on
  `ι × X` is the sum of those of the slices.
* `RealForm.adjoint_prodSndMap`, `RealForm.IsPosDef.prodSndMap`: the adjoint of a map acting on
  each slice acts on each slice, and it is positive definite when the map of one slice is.

## Implementation notes

Goes with `RealForm` (`LinearAlgebra/Complex/RealForm.lean`), and with it a Mathlib candidate,
next to the complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

open Function

namespace RealForm

section PosDef

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')

/-- **The identity is positive definite** for the extended inner product
(`sesqExtend_inner_self`, `sesqExtend_inner_self_eq_zero`). -/
theorem isPosDef_one : e.IsPosDef 1 := by
  refine ⟨e.adjoint_id, fun v hv ↦ ?_⟩
  have h := e.sesqExtend_inner_self v
  rw [one_apply_eq_self, h, Complex.ofReal_re]
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hv ?_
  rw [← e.sesqExtend_inner_self_eq_zero, h, ← h0, Complex.ofReal_zero]

variable {e} in
/-- **`T^* T` is positive definite for an injective `T`** (`IsPosDef.adjoint_comp_comp` with the
identity). -/
theorem isPosDef_adjoint_comp_self {T : V →ₗ[ℂ] V'} (hT : Injective T) :
    e.IsPosDef (e.adjoint e' T ∘ₗ T) := by
  have h := (e'.isPosDef_one).adjoint_comp_comp (e := e) hT
  rwa [Module.End.one_eq_id, LinearMap.id_comp] at h

end PosDef

section ProdSnd

variable {E₀ E₁ V₀ V₁ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (e₀ : RealForm E₀ V₀) (e₁ : RealForm E₁ V₁) {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]

omit [FiniteDimensional ℝ E₀] in
/-- **The extended inner product of the functions on `ι × X` is the sum of those of the
slices** `x ↦ f (i, x)` (`sesqExtend_piLp_inner`). -/
theorem sesqExtend_piLp_inner_prod_apply (f g : ι × X → V₀) :
    (piLp (fun _ : ι × X ↦ e₀) 2).sesqExtend (innerₗ (PiLp 2 fun _ : ι × X ↦ E₀)) f g =
      ∑ i, (piLp (fun _ : X ↦ e₀) 2).sesqExtend (innerₗ (PiLp 2 fun _ : X ↦ E₀))
        (fun x ↦ f (i, x)) (fun x ↦ g (i, x)) := by
  simp only [sesqExtend_piLp_inner, LinearMap.piSum_apply, Fintype.sum_prod_type]

/-- **The adjoint of a map acting on each slice acts on each slice**, by the adjoint of the map
of one slice (`sesqExtend_piLp_inner_prod_apply`, `eq_adjoint_of_isAdjointPair`), for slices
with values in complexifications `V₀`, `V₁` of two real inner product spaces. -/
theorem adjoint_prodSndMap (T : (X → V₀) →ₗ[ℂ] (Y → V₁)) :
    (piLp (fun _ : ι × X ↦ e₀) 2).adjoint (piLp (fun _ : ι × Y ↦ e₁) 2)
        (LinearMap.prodSndMap ℂ ι T) =
      LinearMap.prodSndMap ℂ ι ((piLp (fun _ : X ↦ e₀) 2).adjoint (piLp (fun _ : Y ↦ e₁) 2) T) :=
  ((piLp (fun _ : ι × X ↦ e₀) 2).eq_adjoint_of_isAdjointPair _ fun f g ↦ by
    rw [sesqExtend_piLp_inner_prod_apply, sesqExtend_piLp_inner_prod_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (piLp (fun _ : X ↦ e₀) 2).isAdjointPair_adjoint
      (piLp (fun _ : Y ↦ e₁) 2) T (fun x ↦ f (i, x)) fun y ↦ g (i, y)).symm

variable {e₀} in
/-- **A map acting on each slice is positive definite when the map of one slice is**: the
extended inner product is the sum over the slices (`sesqExtend_piLp_inner_prod_apply`), each
term nonnegative and one of them positive for `f ≠ 0`. -/
theorem IsPosDef.prodSndMap {A : Module.End ℂ (X → V₀)}
    (hA : (piLp (fun _ : X ↦ e₀) 2).IsPosDef A) :
    (piLp (fun _ : ι × X ↦ e₀) 2).IsPosDef (LinearMap.prodSndMap ℂ ι A) := by
  refine ⟨by rw [adjoint_prodSndMap e₀ e₀, hA.1], fun f hf ↦ ?_⟩
  have hnn (g : X → V₀) :
      0 ≤ ((piLp (fun _ : X ↦ e₀) 2).sesqExtend (innerₗ (PiLp 2 fun _ : X ↦ E₀)) (A g) g).re := by
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    · exact (hA.2 g hg).le
  obtain ⟨⟨i, x⟩, hix⟩ := Function.ne_iff.1 hf
  rw [sesqExtend_piLp_inner_prod_apply, Complex.re_sum]
  simp only [LinearMap.prodSndMap_apply]
  refine Finset.sum_pos' (fun i _ ↦ hnn fun x ↦ f (i, x))
    ⟨i, Finset.mem_univ _, hA.2 (fun x ↦ f (i, x)) fun h ↦ hix (congrFun h x)⟩

end ProdSnd

end RealForm
