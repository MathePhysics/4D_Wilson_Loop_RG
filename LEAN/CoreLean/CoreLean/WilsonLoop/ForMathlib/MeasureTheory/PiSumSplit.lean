module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero

/-!
# Splitting the functions on `σ ⊕ κ`

For an equivalence `e : σ ⊕ κ ≃ β`, the functions on `β` are the pairs of their restrictions to
`σ` and to `κ` (through `e`).  This file builds that splitting in layers, each a composition of
`piCongrLeft` and `sumPiEquivProdPi`:

* `Equiv.piSumSplit e α : (β → α) ≃ (σ → α) × (κ → α)`, with its `simp` lemmas;
* `Homeomorph.piSumSplit`, `MeasurableEquiv.piSumSplit`, `ContinuousLinearEquiv.piSumSplit`, whose
  coercions are `Equiv.piSumSplit` (`coe_piSumSplit`, `coe_piSumSplit_symm`);
* `ContinuousLinearMap.piInr e R F`, the extension by zero of the functions on `κ`,
  `ContinuousLinearMap.extendByZero R F (e ∘ Sum.inr)` (`ContinuousLinearMap.coe_piInr`), which is
  the inclusion of the second factor in the splitting (`ContinuousLinearMap.piInr_eq`).

The splitting carries the product of copies of a measure on `β` to the product of the products on
`σ` and on `κ` (`MeasureTheory.measurePreserving_piSumSplit`,
`MeasureTheory.volume_measurePreserving_piSumSplit`).

## Implementation notes

These are Mathlib candidates, next to `Equiv.sumPiEquivProdPi` and its versions.  The name avoids
`Equiv.piSplitAt`, which splits off one coordinate.
-/

@[expose] public section

open MeasureTheory

variable {σ κ β : Type*} (e : σ ⊕ κ ≃ β)

/-! ### The equivalence -/

namespace Equiv

/-- **The splitting of the functions on `β ≃ σ ⊕ κ`** into their restrictions to `σ` and to
`κ`. -/
def piSumSplit (α : Type*) : (β → α) ≃ (σ → α) × (κ → α) :=
  (Equiv.piCongrLeft (fun _ ↦ α) e).symm.trans (Equiv.sumPiEquivProdPi fun _ ↦ α)

variable {e} {α : Type*}

@[simp]
theorem piSumSplit_apply_fst (V : β → α) (s : σ) : (piSumSplit e α V).1 s = V (e (.inl s)) :=
  rfl

@[simp]
theorem piSumSplit_apply_snd (V : β → α) (k : κ) : (piSumSplit e α V).2 k = V (e (.inr k)) :=
  rfl

@[simp]
theorem piSumSplit_symm_apply_inl (p : (σ → α) × (κ → α)) (s : σ) :
    (piSumSplit e α).symm p (e (.inl s)) = p.1 s :=
  congrFun (congrArg Prod.fst ((piSumSplit e α).apply_symm_apply p)) s

@[simp]
theorem piSumSplit_symm_apply_inr (p : (σ → α) × (κ → α)) (k : κ) :
    (piSumSplit e α).symm p (e (.inr k)) = p.2 k :=
  congrFun (congrArg Prod.snd ((piSumSplit e α).apply_symm_apply p)) k

end Equiv

/-! ### The homeomorphism -/

namespace Homeomorph

/-- **The splitting of the functions on `β ≃ σ ⊕ κ`** into their restrictions to `σ` and to `κ`,
a homeomorphism. -/
def piSumSplit (α : Type*) [TopologicalSpace α] : (β → α) ≃ₜ (σ → α) × (κ → α) :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ α) e).symm.trans
    (Homeomorph.sumPiEquivProdPi σ κ fun _ ↦ α)

variable {α : Type*} [TopologicalSpace α]

@[simp]
theorem coe_piSumSplit : ⇑(piSumSplit e α) = Equiv.piSumSplit e α :=
  rfl

@[simp]
theorem coe_piSumSplit_symm : ⇑(piSumSplit e α).symm = (Equiv.piSumSplit e α).symm :=
  rfl

end Homeomorph

/-- The splitting of the functions on `β ≃ σ ⊕ κ` is continuous. -/
theorem Equiv.continuous_piSumSplit {α : Type*} [TopologicalSpace α] :
    Continuous (Equiv.piSumSplit e α) :=
  (Homeomorph.piSumSplit e α).continuous

/-- The inverse of the splitting of the functions on `β ≃ σ ⊕ κ` is continuous. -/
theorem Equiv.continuous_piSumSplit_symm {α : Type*} [TopologicalSpace α] :
    Continuous (Equiv.piSumSplit e α).symm :=
  (Homeomorph.piSumSplit e α).symm.continuous

/-! ### The measurable equivalence -/

namespace MeasurableEquiv

/-- **The splitting of the functions on `β ≃ σ ⊕ κ`** into their restrictions to `σ` and to `κ`,
a measurable equivalence. -/
def piSumSplit (α : Type*) [MeasurableSpace α] : (β → α) ≃ᵐ (σ → α) × (κ → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ α)

variable {α : Type*} [MeasurableSpace α]

@[simp]
theorem coe_piSumSplit : ⇑(piSumSplit e α) = Equiv.piSumSplit e α :=
  rfl

@[simp]
theorem coe_piSumSplit_symm : ⇑(piSumSplit e α).symm = (Equiv.piSumSplit e α).symm :=
  rfl

end MeasurableEquiv

namespace MeasureTheory

variable [Fintype σ] [Fintype κ] [Fintype β] {α : Type*} [MeasurableSpace α]

/-- **The splitting of a product measure on `β ≃ σ ⊕ κ`**: the product of copies of `μ` on `β`
is carried to the product of the products on `σ` and on `κ`. -/
theorem measurePreserving_piSumSplit (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piSumSplit e α) (Measure.pi fun _ ↦ μ)
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) :=
  (measurePreserving_sumPiEquivProdPi fun _ ↦ μ).comp
    (measurePreserving_piCongrLeft (fun _ ↦ μ) e).symm

/-- **The splitting of the functions on `β ≃ σ ⊕ κ` preserves the volume**. -/
theorem volume_measurePreserving_piSumSplit {α : Type*} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (MeasurableEquiv.piSumSplit e α) volume volume :=
  measurePreserving_piSumSplit e volume

end MeasureTheory

/-! ### The continuous linear equivalence and the extension by zero -/

section Linear

variable (R F : Type*) [Semiring R] [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- **The splitting of the functions on `β ≃ σ ⊕ κ`** into their restrictions to `σ` and to `κ`,
a continuous linear equivalence. -/
def ContinuousLinearEquiv.piSumSplit : (β → F) ≃L[R] (σ → F) × (κ → F) :=
  (ContinuousLinearEquiv.piCongrLeft R (fun _ ↦ F) e).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi R σ κ fun _ ↦ F)

@[simp]
theorem ContinuousLinearEquiv.coe_piSumSplit :
    ⇑(ContinuousLinearEquiv.piSumSplit e R F) = Equiv.piSumSplit e F :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_piSumSplit_symm :
    ⇑(ContinuousLinearEquiv.piSumSplit e R F).symm = (Equiv.piSumSplit e F).symm :=
  rfl

/-- **The extension by zero of the functions on `κ`** to `β ≃ σ ⊕ κ`, a continuous linear map:
the extension by zero along `e ∘ Sum.inr` (`ContinuousLinearMap.coe_piInr`); in the splitting
`piSumSplit` it is the inclusion of the second factor (`ContinuousLinearMap.piInr_eq`). -/
noncomputable def ContinuousLinearMap.piInr : (κ → F) →L[R] (β → F) :=
  ContinuousLinearMap.extendByZero R F (e ∘ Sum.inr)

variable {e R F}

@[simp]
theorem ContinuousLinearMap.piInr_apply_inl (f : κ → F) (s : σ) :
    ContinuousLinearMap.piInr e R F f (e (.inl s)) = 0 :=
  ContinuousLinearMap.extendByZero_apply_of_notMem_range f fun ⟨_, hk⟩ ↦
    Sum.inr_ne_inl (e.injective hk)

@[simp]
theorem ContinuousLinearMap.piInr_apply_inr (f : κ → F) (k : κ) :
    ContinuousLinearMap.piInr e R F f (e (.inr k)) = f k :=
  ContinuousLinearMap.extendByZero_apply_apply (e.injective.comp Sum.inr_injective) f k

variable (e R F)

/-- The extension by zero `piInr` is `Function.ExtendByZero.linearMap` along `e ∘ Sum.inr`. -/
theorem ContinuousLinearMap.coe_piInr :
    (ContinuousLinearMap.piInr e R F : (κ → F) →ₗ[R] β → F) =
      Function.ExtendByZero.linearMap R F (e ∘ Sum.inr) :=
  rfl

/-- In the splitting `piSumSplit`, the extension by zero `piInr` is the inclusion of the second
factor. -/
theorem ContinuousLinearMap.piInr_eq :
    ContinuousLinearMap.piInr e R F =
      (ContinuousLinearEquiv.piSumSplit e R F).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr R (σ → F) (κ → F) := by
  ext f b
  obtain ⟨i, rfl⟩ := e.surjective b
  rcases i with s | k
  · simp [Equiv.piSumSplit_symm_apply_inl]
  · simp [Equiv.piSumSplit_symm_apply_inr]

/-- **The functions with the restriction `0` to `σ`** are the extensions by zero of their
restrictions to `κ`: `(piSumSplit e).symm (0, f) = piInr e f`. -/
@[simp]
theorem ContinuousLinearEquiv.piSumSplit_symm_zero (f : κ → F) :
    (ContinuousLinearEquiv.piSumSplit e R F).symm (0, f) = ContinuousLinearMap.piInr e R F f := by
  rw [ContinuousLinearMap.piInr_eq]
  rfl

end Linear
