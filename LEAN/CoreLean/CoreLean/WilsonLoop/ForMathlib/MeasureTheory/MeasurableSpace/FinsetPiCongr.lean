module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Families over equal finsets

For finsets `s = t` of an index type, `MeasurableEquiv.finsetPiCongr` is the measurable equivalence
of the families `s → E` with the families `t → E` which keeps every coordinate: Mathlib's
`MeasurableEquiv.piCongrLeft` along `Finset.equivOfEq`.

## Main statements

* `MeasurableEquiv.finsetPiCongr_apply`: the coordinates.
* `MeasurableEquiv.extendByZero_finsetPiCongr`: a family and its reindexing have the same extension
  by zero.
* `MeasurableEquiv.measurePreserving_finsetPiCongr`: for measures `F s` on `s → E` given for every
  finset, the reindexing carries `F s` to `F t`.
* `MeasurableEquiv.measurePreserving_piCongrRight`, `MeasurableEquiv.measurePreserving_prodCongr`:
  equivalences of the factors of a product.
-/

@[expose] public section

open MeasureTheory

namespace MeasurableEquiv

variable {ι E : Type*} [MeasurableSpace E] {s t : Finset ι}

variable (E) in
/-- **The families over equal finsets**, with the same coordinates.  It is irreducible, so that no
unification computes the bijection of the index types; use `finsetPiCongr_apply`. -/
@[irreducible]
def finsetPiCongr (h : s = t) : (s → E) ≃ᵐ (t → E) :=
  piCongrLeft (fun _ ↦ E) (Finset.equivOfEq h)

theorem finsetPiCongr_apply (h : s = t) (f : s → E) (i : t) :
    finsetPiCongr E h f i = f ⟨i, h ▸ i.2⟩ := by
  subst h
  unfold finsetPiCongr
  rfl

/-- The values of an equivalence which is a `finsetPiCongr`, with the equation as a hypothesis as in
`apply_of_eq_prodCongr`. -/
theorem apply_of_eq_finsetPiCongr {e : (s → E) ≃ᵐ (t → E)} {h : s = t} (he : e = finsetPiCongr E h)
    (f : s → E) (i : t) : e f i = f ⟨i, h ▸ i.2⟩ :=
  (congrArg (fun e ↦ e f i) he).trans (finsetPiCongr_apply h f i)

/-- A family and its reindexing have the same extension by zero. -/
theorem extendByZero_finsetPiCongr {R : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul R E] (h : s = t) (f : s → E) :
    ContinuousLinearMap.extendByZero R E Subtype.val (finsetPiCongr E h f) =
      ContinuousLinearMap.extendByZero R E Subtype.val f := by
  subst h
  unfold finsetPiCongr
  rfl

/-- **Measures which are given for every finset** are carried to each other by the reindexing. -/
theorem measurePreserving_finsetPiCongr (F : ∀ s : Finset ι, Measure (s → E)) (h : s = t) :
    MeasurePreserving (finsetPiCongr E h) (F s) (F t) := by
  subst h
  unfold finsetPiCongr
  exact MeasurePreserving.id _

/-- The family of measure-preserving equivalences of the factors preserves the product measure:
Mathlib's `MeasureTheory.measurePreserving_pi` for `MeasurableEquiv.piCongrRight`. -/
theorem measurePreserving_piCongrRight {κ : Type*} [Fintype κ] {α β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] {μ : ∀ i, Measure (α i)}
    {ν : ∀ i, Measure (β i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    {e : ∀ i, α i ≃ᵐ β i} (h : ∀ i, MeasurePreserving (e i) (μ i) (ν i)) :
    MeasurePreserving (piCongrRight e) (Measure.pi μ) (Measure.pi ν) :=
  measurePreserving_pi μ ν h

/-- The values of an equivalence which is a `prodCongr`.  The equation is a hypothesis so that a
defined equivalence `e` can be unfolded by `rfl` once, without unfolding `a` and `b`. -/
theorem apply_of_eq_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {e : α × γ ≃ᵐ β × δ} {a : α ≃ᵐ β} {b : γ ≃ᵐ δ}
    (h : e = prodCongr a b) (x : α × γ) : e x = (a x.1, b x.2) :=
  h ▸ rfl

/-- `MeasureTheory.MeasurePreserving.prod` for `MeasurableEquiv.prodCongr`. -/
theorem measurePreserving_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μa : Measure α} {μb : Measure β} {μc : Measure γ}
    {μd : Measure δ} [SFinite μa] [SFinite μc] {e : α ≃ᵐ β} {e' : γ ≃ᵐ δ}
    (h : MeasurePreserving e μa μb) (h' : MeasurePreserving e' μc μd) :
    MeasurePreserving (prodCongr e e') (μa.prod μc) (μb.prod μd) :=
  h.prod h'

end MeasurableEquiv
