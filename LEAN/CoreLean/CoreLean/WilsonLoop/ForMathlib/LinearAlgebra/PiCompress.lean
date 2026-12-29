module

public import Mathlib.LinearAlgebra.Pi

/-!
# Compressions of linear maps between spaces of functions

For maps `f : ι' → ι` and `g : κ' → κ`, a linear map `T : (ι → M) → (κ → N)` has the compression
`a ↦ (T (ext_f a)) ∘ g` (`LinearMap.piCompress f g T`): extend `a` by zero along `f`
(`Function.ExtendByZero.linearMap`), apply `T`, and restrict along `g` (`LinearMap.funLeft`).
For the inclusions of subsets it is the block of `T` on the subsets, and its matrix entries are
those of `T` (`LinearMap.piCompress_apply_single`).  The compression is linear in `T`, and it is
the identity on the identity along an injective map (`LinearMap.piCompress_id`,
`LinearMap.funLeft_comp_extendByZero`).  The extensions by
zero compose along injective maps (`Function.ExtendByZero.linearMap_comp`).

## Main definitions

* `LinearMap.piCompress f g`: `T ↦ funLeft g ∘ T ∘ ext_f`, as a linear map.

## Main statements

* `LinearMap.piCompress_apply`, `LinearMap.piCompress_apply_apply`: its values.
* `LinearMap.funLeft_comp_extendByZero`: restricting the extension by zero along an injective map
  gives back the function.
* `LinearMap.piCompress_id`: the compression of the identity along an injective map.
* `LinearMap.piCompress_apply_single`: the matrix entries of the compression.
* `Function.ExtendByZero.linearMap_comp`: the extensions by zero along injective maps compose.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`, next to
`Function.ExtendByZero.linearMap`; `LinearMap.funLeft` is in
`Mathlib/Algebra/Module/Equiv/Basic.lean`.
-/

@[expose] public section

open Function

namespace LinearMap

section Semiring

variable (R M : Type*) {ι ι' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Restricting the extension by zero along an injective map gives back the function**:
`funLeft f ∘ ext_f = id`. -/
theorem funLeft_comp_extendByZero {f : ι' → ι} (hf : Injective f) :
    funLeft R M f ∘ₗ ExtendByZero.linearMap R M f = LinearMap.id :=
  LinearMap.ext fun a ↦ funext fun i ↦ hf.extend_apply a 0 i

end Semiring

variable {R M N ι ι' κ κ' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

variable (R M N) in
/-- **The compression of linear maps between spaces of functions** along `f : ι' → ι` and
`g : κ' → κ`: `T ↦ (a ↦ (T (ext_f a)) ∘ g)`, with the extension by zero along `f`
(`Function.ExtendByZero.linearMap`) and the restriction along `g` (`LinearMap.funLeft`). -/
noncomputable def piCompress (f : ι' → ι) (g : κ' → κ) :
    ((ι → M) →ₗ[R] κ → N) →ₗ[R] (ι' → M) →ₗ[R] κ' → N where
  toFun T := funLeft R N g ∘ₗ T ∘ₗ ExtendByZero.linearMap R M f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem piCompress_apply (f : ι' → ι) (g : κ' → κ) (T : (ι → M) →ₗ[R] κ → N) :
    piCompress R M N f g T = funLeft R N g ∘ₗ T ∘ₗ ExtendByZero.linearMap R M f :=
  rfl

@[simp]
theorem piCompress_apply_apply (f : ι' → ι) (g : κ' → κ) (T : (ι → M) →ₗ[R] κ → N) (a : ι' → M)
    (k : κ') : piCompress R M N f g T a k = T (extend f a 0) (g k) :=
  rfl

/-- **The compression of the identity along an injective map is the identity**
(`LinearMap.funLeft_comp_extendByZero`). -/
@[simp]
theorem piCompress_id {f : ι' → ι} (hf : Injective f) :
    piCompress R M M f f LinearMap.id = LinearMap.id :=
  funLeft_comp_extendByZero R M hf

/-- **The matrix entries of the compression are those of the map**: along an injective `f`,
`(T̃ δ_i x)(k) = (T δ_{f i} x)(g k)`. -/
theorem piCompress_apply_single [DecidableEq ι] [DecidableEq ι'] {f : ι' → ι} (hf : Injective f)
    (g : κ' → κ) (T : (ι → M) →ₗ[R] κ → N) (i : ι') (x : M) (k : κ') :
    piCompress R M N f g T (Pi.single i x) k = T (Pi.single (f i) x) (g k) := by
  rw [piCompress_apply_apply, hf.extend_single]

end LinearMap

namespace Function.ExtendByZero

variable {R M ι ι' ι'' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **The extensions by zero along injective maps compose**: `ext_f ∘ ext_g = ext_{f ∘ g}`
(`Function.Injective.extend_comp`). -/
theorem linearMap_comp {f : ι' → ι} (hf : Injective f) {g : ι'' → ι'} (hg : Injective g) :
    linearMap R M f ∘ₗ linearMap R M g = linearMap R M (f ∘ g) :=
  LinearMap.ext fun a ↦ (hg.extend_comp hf a 0).symm

end Function.ExtendByZero
