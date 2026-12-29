module

public import Mathlib.LinearAlgebra.Pi

/-!
# Splitting the functions by extensions by zero along maps with complementary images

For maps `f : ι' → ι` and `g : κ → ι` whose images are complementary, every function on
`ι` is the sum of the extensions by zero of its restrictions along `f` and along `g`:
`ext_f ∘ funLeft f + ext_g ∘ funLeft g = id`
(`LinearMap.extendByZero_comp_funLeft_add_extendByZero_comp_funLeft`).

## Main statements

* `LinearMap.extendByZero_comp_funLeft_add_extendByZero_comp_funLeft`: the splitting.
-/

@[expose] public section

open Function

namespace LinearMap

variable (R M : Type*) {ι ι' κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Two maps with complementary images split the functions**:
`ext_f ∘ funLeft f + ext_g ∘ funLeft g = id`, for `IsCompl (range f) (range g)`. -/
theorem extendByZero_comp_funLeft_add_extendByZero_comp_funLeft {f : ι' → ι} {g : κ → ι}
    (h : IsCompl (Set.range f) (Set.range g)) :
    ExtendByZero.linearMap R M f ∘ₗ funLeft R M f + ExtendByZero.linearMap R M g ∘ₗ funLeft R M g =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  change extend f (x ∘ f) 0 i + extend g (x ∘ g) 0 i = x i
  have hi : i ∈ Set.range f ∪ Set.range g := h.sup_eq_top ▸ Set.mem_univ i
  rcases hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [(FactorsThrough.rfl.comp_left x).extend_apply, extend_apply' _ _ _ fun ⟨k', hk'⟩ ↦
      h.disjoint.ne_of_mem ⟨k, rfl⟩ ⟨k', rfl⟩ hk'.symm, Pi.zero_apply, add_zero]
    rfl
  · rw [(FactorsThrough.rfl.comp_left x).extend_apply, extend_apply' _ _ _ fun ⟨k', hk'⟩ ↦
      h.disjoint.ne_of_mem ⟨k', rfl⟩ ⟨k, rfl⟩ hk', Pi.zero_apply, zero_add]
    rfl

end LinearMap
