module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The sum of a sesquilinear form over the points of a finite set

A form `b` on `V`, linear in the first and `I`-semilinear in the second argument, gives the form
`b_X(f, g) = Σ_x b(f x, g x)` on the functions `X → V` on a finite set (`LinearMap.piSum`): for
the inner product of a real inner product space it is the inner product of `PiLp 2`, and for the
`𝔤^c`-valued fields of a lattice the sesquilinear form of their Bloch fibres.

## Main definitions

* `LinearMap.piSum X b`: the form `(f, g) ↦ Σ_x b(f x, g x)` on the functions `X → V`.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean`.
-/

@[expose] public section

namespace LinearMap

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] {I : k →+* k}
  (X : Type*) [Fintype X]

/-- **The sum of a sesquilinear form over the points of a finite set**: the form
`(f, g) ↦ Σ_x b(f x, g x)` on the functions `X → V`, linear in `f` and `I`-semilinear in `g`. -/
def piSum (b : V →ₗ[k] V →ₛₗ[I] k) : (X → V) →ₗ[k] (X → V) →ₛₗ[I] k :=
  mk₂'ₛₗ (RingHom.id k) I (fun f g ↦ ∑ x, b (f x) (g x))
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum])
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum])

@[simp]
theorem piSum_apply (b : V →ₗ[k] V →ₛₗ[I] k) (f g : X → V) :
    piSum X b f g = ∑ x, b (f x) (g x) :=
  rfl

end LinearMap
