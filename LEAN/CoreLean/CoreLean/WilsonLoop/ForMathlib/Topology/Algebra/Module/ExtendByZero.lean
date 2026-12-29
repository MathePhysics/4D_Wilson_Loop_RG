module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Precomposition and extension by zero of functions, as continuous linear maps

For a map `f : ι → η` and a topological module `M`, Mathlib has the linear maps
`LinearMap.funLeft R M f : (η → M) →ₗ[R] ι → M` (precomposition with `f`) and
`Function.ExtendByZero.linearMap R M f : (ι → M) →ₗ[R] η → M` (`g ↦ Function.extend f g 0`).
Both are continuous for the product topologies, coordinate by coordinate, with no finiteness
assumption; this file bundles them as continuous linear maps.

## Main definitions

* `ContinuousLinearMap.funLeft R M f`: `g ↦ g ∘ f`.
* `ContinuousLinearMap.extendByZero R M f`: `g ↦ Function.extend f g 0`.

## Main statements

* `ContinuousLinearMap.extendByZero_apply_apply`: for injective `f`, the extension takes the value
  `g i` at `f i`; `extendByZero_apply_of_notMem_range`: it vanishes off the range of `f`.
* `ContinuousLinearMap.extendByZero_subtypeVal_apply`: from a subtype, the extension is a
  `dite`.
* `ContinuousLinearMap.funLeft_comp_extendByZero`: for injective `f`, restricting the extension
  along `f` gives back the function.
-/

@[expose] public section

namespace ContinuousLinearMap

variable (R : Type*) {ι η : Type*} (M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M]

/-- **Precomposition with `f : ι → η`**, `g ↦ g ∘ f`, as a continuous linear map
(`LinearMap.funLeft`). -/
def funLeft (f : ι → η) : (η → M) →L[R] (ι → M) where
  toLinearMap := LinearMap.funLeft R M f
  cont := Pi.continuous_precomp' f

@[simp]
theorem funLeft_apply (f : ι → η) (g : η → M) (i : ι) : funLeft R M f g i = g (f i) :=
  rfl

@[simp]
theorem coe_funLeft (f : ι → η) :
    (funLeft R M f : (η → M) →ₗ[R] ι → M) = LinearMap.funLeft R M f :=
  rfl

@[simp]
theorem funLeft_id : funLeft R M (id : ι → ι) = ContinuousLinearMap.id R (ι → M) :=
  rfl

theorem funLeft_comp {κ : Type*} (f : ι → η) (f' : η → κ) :
    funLeft R M (f' ∘ f) = funLeft R M f ∘L funLeft R M f' :=
  rfl

/-- **The extension by zero along `f : ι → η`**, `g ↦ Function.extend f g 0`, as a continuous
linear map (`Function.ExtendByZero.linearMap`). -/
noncomputable def extendByZero (f : ι → η) : (ι → M) →L[R] (η → M) where
  toLinearMap := Function.ExtendByZero.linearMap R M f
  cont := continuous_pi fun b ↦ by
    classical
    by_cases h : ∃ a, f a = b
    · simpa [Function.extend, h] using
        (continuous_apply h.choose : Continuous fun g : ι → M ↦ g h.choose)
    · simpa [Function.extend, h] using continuous_const

@[simp]
theorem coe_extendByZero (f : ι → η) :
    (extendByZero R M f : (ι → M) →ₗ[R] η → M) = Function.ExtendByZero.linearMap R M f :=
  rfl

variable {R M}

theorem extendByZero_apply (f : ι → η) (g : ι → M) :
    extendByZero R M f g = Function.extend f g 0 :=
  rfl

/-- For injective `f`, the extension of `g` by zero takes the value `g i` at `f i`. -/
@[simp]
theorem extendByZero_apply_apply {f : ι → η} (hf : f.Injective) (g : ι → M) (i : ι) :
    extendByZero R M f g (f i) = g i :=
  hf.extend_apply g 0 i

/-- The extension by zero vanishes off the range of `f`. -/
theorem extendByZero_apply_of_notMem_range {f : ι → η} (g : ι → M) {b : η}
    (hb : b ∉ Set.range f) : extendByZero R M f g b = 0 :=
  Function.extend_apply' g (0 : η → M) b fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩

/-- **The extension by zero from a subtype**: the value at `b` is `g ⟨b, h⟩` if `b` satisfies the
predicate, and `0` otherwise. -/
@[simp]
theorem extendByZero_subtypeVal_apply {p : η → Prop} [DecidablePred p] (g : {x // p x} → M)
    (b : η) :
    extendByZero R M (Subtype.val : {x // p x} → η) g b = if h : p b then g ⟨b, h⟩ else 0 := by
  split_ifs with h
  · exact Function.extend_val_apply h
  · exact Function.extend_val_apply' h

variable (R M)

/-- For injective `f`, restricting the extension by zero along `f` gives back the function
(`LinearMap.funLeft_comp_extendByZero`). -/
theorem funLeft_comp_extendByZero {f : ι → η} (hf : f.Injective) :
    funLeft R M f ∘L extendByZero R M f = ContinuousLinearMap.id R (ι → M) :=
  ContinuousLinearMap.coe_injective (LinearMap.funLeft_comp_extendByZero R M hf)

end ContinuousLinearMap
