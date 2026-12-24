module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplit

@[expose] public section

/-!
# The extension by zero of the functions on the first part of `β ≃ σ ⊕ κ`

For an equivalence `e : σ ⊕ κ ≃ β`, `ContinuousLinearMap.piInr e R F` extends the functions on `κ`
by zero to `β`; this file adds its companion on `σ`, so that the splitting
`ContinuousLinearEquiv.piSumSplit` of the functions on `β` into their restrictions to `σ` and to
`κ` has both inclusions of the factors.

## Main definitions

* `ContinuousLinearMap.piInl e R F`: the extension by zero of the functions on `σ`,
  `ContinuousLinearMap.extendByZero R F (e ∘ Sum.inl)` (`ContinuousLinearMap.coe_piInl`).

## Main statements

* `ContinuousLinearMap.piInl_apply_inl`, `piInl_apply_inr`: its values.
* `ContinuousLinearMap.piInl_eq`: it is the inclusion of the first factor in the splitting;
  `ContinuousLinearEquiv.piSumSplit_symm_mk_zero`: `(piSumSplit e).symm (f, 0) = piInl e f`.
* `ContinuousLinearEquiv.piSumSplit_symm_apply_eq_add`: **every function on `β` is the sum of the
  extensions by zero of its two restrictions**,
  `(piSumSplit e).symm (f, g) = piInl e f + piInr e g`.
* `ContinuousLinearEquiv.forall_piSumSplit_symm_apply_mem_iff`: a function on `β` takes its
  values in a set `s` iff both of its restrictions do.

## Implementation notes

`piInr` is in `CoreLean/WilsonLoop/ForMathlib/MeasureTheory/PiSumSplit.lean`; `piInl` is in a
file of its own only to spare the modules that import that file a rebuild.  They belong together
when upstreamed.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii): the
  fluctuation field on a union of separated parts is the sum of the fields on the parts.
-/

variable {σ κ β : Type*} (e : σ ⊕ κ ≃ β) (R F : Type*) [Semiring R] [AddCommMonoid F] [Module R F]
  [TopologicalSpace F]

namespace ContinuousLinearMap

/-- **The extension by zero of the functions on `σ`** to `β ≃ σ ⊕ κ`, a continuous linear map:
the extension by zero along `e ∘ Sum.inl` (`ContinuousLinearMap.coe_piInl`); in the splitting
`piSumSplit` it is the inclusion of the first factor (`ContinuousLinearMap.piInl_eq`). -/
noncomputable def piInl : (σ → F) →L[R] (β → F) :=
  extendByZero R F (e ∘ Sum.inl)

variable {e R F}

@[simp]
theorem piInl_apply_inl (f : σ → F) (s : σ) : piInl e R F f (e (.inl s)) = f s :=
  extendByZero_apply_apply (e.injective.comp Sum.inl_injective) f s

@[simp]
theorem piInl_apply_inr (f : σ → F) (k : κ) : piInl e R F f (e (.inr k)) = 0 :=
  extendByZero_apply_of_notMem_range f fun ⟨_, hs⟩ ↦ Sum.inl_ne_inr (e.injective hs)

variable (e R F)

/-- The extension by zero `piInl` is `Function.ExtendByZero.linearMap` along `e ∘ Sum.inl`. -/
theorem coe_piInl :
    (piInl e R F : (σ → F) →ₗ[R] β → F) = Function.ExtendByZero.linearMap R F (e ∘ Sum.inl) :=
  rfl

/-- In the splitting `piSumSplit`, the extension by zero `piInl` is the inclusion of the first
factor. -/
theorem piInl_eq :
    piInl e R F =
      (ContinuousLinearEquiv.piSumSplit e R F).symm.toContinuousLinearMap ∘L
        inl R (σ → F) (κ → F) := by
  ext f b
  obtain ⟨i, rfl⟩ := e.surjective b
  rcases i with s | k
  · simp [Equiv.piSumSplit_symm_apply_inl]
  · simp [Equiv.piSumSplit_symm_apply_inr]

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {e R F}

/-- **The functions with the restriction `0` to `κ`** are the extensions by zero of their
restrictions to `σ`: `(piSumSplit e).symm (f, 0) = piInl e f`. -/
@[simp]
theorem piSumSplit_symm_mk_zero (f : σ → F) :
    (piSumSplit e R F).symm (f, 0) = ContinuousLinearMap.piInl e R F f := by
  rw [ContinuousLinearMap.piInl_eq]
  rfl

/-- **A function on `β ≃ σ ⊕ κ` is the sum of the extensions by zero of its restrictions**:
`(piSumSplit e).symm (f, g) = piInl e f + piInr e g`. -/
theorem piSumSplit_symm_apply_eq_add (p : (σ → F) × (κ → F)) :
    (piSumSplit e R F).symm p =
      ContinuousLinearMap.piInl e R F p.1 + ContinuousLinearMap.piInr e R F p.2 := by
  rw [← piSumSplit_symm_mk_zero, ← piSumSplit_symm_zero, ← map_add, Prod.mk_add_mk, add_zero,
    zero_add]

/-- **A function on `β ≃ σ ⊕ κ` takes its values in a set iff both of its restrictions do.** -/
theorem forall_piSumSplit_symm_apply_mem_iff {s : Set F} (p : (σ → F) × (κ → F)) :
    (∀ b, (piSumSplit e R F).symm p b ∈ s) ↔ (∀ i, p.1 i ∈ s) ∧ ∀ j, p.2 j ∈ s := by
  rw [← e.forall_congr_right, Sum.forall]
  simp [Equiv.piSumSplit_symm_apply_inl, Equiv.piSumSplit_symm_apply_inr]

end ContinuousLinearEquiv
