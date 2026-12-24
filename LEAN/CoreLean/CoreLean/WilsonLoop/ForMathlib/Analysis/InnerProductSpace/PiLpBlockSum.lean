module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Sums over the blocks of a partition, twisted by isometries, and their adjoints

Let the finite type `ι` be partitioned into blocks of equal size, indexed by `κ`, through an
equivalence `e : κ × β ≃ ι`, and let `A p`, `p : κ × β`, be linear isometries of an inner product
space `E`.  The *block sum* sends `f : ι → E` to the function `y ↦ Σ_b A (y, b) (f (e (y, b)))` on
the blocks; its adjoint *spreads* `g : κ → E` over the blocks, `e (y, b) ↦ (A (y, b))⁻¹ (g y)`, and
the block sum after the spread is `|β|` times the identity, so that the block sum divided by
`√|β|` is a coisometry.

## Main definitions

* `PiLp.blockSum e A`: the block sum `f ↦ (y ↦ Σ_b A (y, b) (f (e (y, b))))`.
* `PiLp.blockSpread e A`: the spread `g ↦ (e (y, b) ↦ (A (y, b))⁻¹ (g y))`.

## Main statements

* `PiLp.adjoint_blockSum`: the adjoint of the block sum is the spread.
* `PiLp.blockSum_comp_blockSpread`, `PiLp.blockSum_comp_adjoint`: the block sum after its
  adjoint is `|β|` times the identity.
-/

open Finset

noncomputable section

namespace PiLp

variable {ι κ β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The block sum** of a function on `ι` over the blocks `e (y, ·)`, twisted by the
isometries `A`: `(blockSum e A f) y = Σ_b A (y, b) (f (e (y, b)))`. -/
def blockSum [Fintype β] (e : κ × β ≃ ι) (A : κ × β → E ≃ₗᵢ[ℝ] E) :
    PiLp 2 (fun _ : ι ↦ E) →ₗ[ℝ] PiLp 2 (fun _ : κ ↦ E) where
  toFun f := WithLp.toLp 2 fun y ↦ ∑ b, A (y, b) (f.ofLp (e (y, b)))
  map_add' f g := WithLp.ofLp_injective 2 <| funext fun y ↦ by simp [sum_add_distrib]
  map_smul' c f := WithLp.ofLp_injective 2 <| funext fun y ↦ by simp [smul_sum]

/-- **The spread** of a function on the blocks over the blocks, twisted back by the isometries:
`(blockSpread e A g) (e (y, b)) = (A (y, b))⁻¹ (g y)`. -/
def blockSpread (e : κ × β ≃ ι) (A : κ × β → E ≃ₗᵢ[ℝ] E) :
    PiLp 2 (fun _ : κ ↦ E) →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ E) where
  toFun g := WithLp.toLp 2 fun x ↦ (A (e.symm x)).symm (g.ofLp (e.symm x).1)
  map_add' f g := WithLp.ofLp_injective 2 <| funext fun x ↦ by simp
  map_smul' c f := WithLp.ofLp_injective 2 <| funext fun x ↦ by simp

variable (e : κ × β ≃ ι) (A : κ × β → E ≃ₗᵢ[ℝ] E)

@[simp]
theorem ofLp_blockSum_apply [Fintype β] (f : PiLp 2 (fun _ : ι ↦ E)) (y : κ) :
    (blockSum e A f).ofLp y = ∑ b, A (y, b) (f.ofLp (e (y, b))) :=
  rfl

@[simp]
theorem ofLp_blockSpread_apply (g : PiLp 2 (fun _ : κ ↦ E)) (x : ι) :
    (blockSpread e A g).ofLp x = (A (e.symm x)).symm (g.ofLp (e.symm x).1) :=
  rfl

/-- **The block sum after the spread is `|β|` times the identity.** -/
theorem blockSum_comp_blockSpread [Fintype β] :
    blockSum e A ∘ₗ blockSpread e A = (Fintype.card β : ℝ) • LinearMap.id := by
  refine LinearMap.ext fun g ↦ WithLp.ofLp_injective 2 <| funext fun y ↦ ?_
  simp [card_univ, Nat.cast_smul_eq_nsmul]

variable [Fintype ι] [Fintype κ] [Fintype β] [FiniteDimensional ℝ E]

/-- **The adjoint of the block sum is the spread.** -/
theorem adjoint_blockSum : (blockSum e A).adjoint = blockSpread e A := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  simp only [PiLp.inner_apply, ofLp_blockSpread_apply, ofLp_blockSum_apply, inner_sum]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [e.symm_apply_apply, ← (A (y, b)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- **The block sum after its adjoint is `|β|` times the identity**: the block sum divided by
`√|β|` is a coisometry. -/
theorem blockSum_comp_adjoint :
    blockSum e A ∘ₗ (blockSum e A).adjoint = (Fintype.card β : ℝ) • LinearMap.id := by
  rw [adjoint_blockSum, blockSum_comp_blockSpread]

end PiLp
