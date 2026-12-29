module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCongr
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Reindexing and fibrewise measure-preserving equivalences preserve the product measure

For an equivalence `h₁ : ι ≃ ι'` of finite types and linear equivalences
`w b : φ (h₁.symm b) ≃ₗ[R] ψ b` which preserve the measures, the linear equivalence
`LinearEquiv.piCongr' h₁ w : B ↦ (b ↦ w b (B (h₁.symm b)))` preserves the product measures: the
reindexing does (`MeasureTheory.measurePreserving_piCongrLeft`), and so do the maps in each
coordinate (`MeasureTheory.measurePreserving_pi`).  In particular, when the weights are linear
isometries of finite-dimensional inner product spaces, it preserves the Lebesgue measure.  The
changes of variables of lattice gauge theory under the symmetries of the lattice are of this form.

## Main statements

* `LinearEquiv.measurePreserving_piCongr'`: `piCongr' h₁ w` maps `Measure.pi μ` to
  `Measure.pi ν` when each `w b` maps `μ (h₁.symm b)` to `ν b`.
* `LinearEquiv.volume_preserving_piCongr'`: the same for the volumes.
* `LinearIsometryEquiv.volume_preserving_piCongr'`: with isometric weights `piCongr'` preserves
  the volume.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/Pi.lean` (the first two) and
`Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean` (the isometric case).
-/

@[expose] public section

open MeasureTheory

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ : ι → Type*}
  {ψ : ι' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ b, AddCommMonoid (ψ b)]
  [∀ b, Module R (ψ b)]

/-- **Reindexing and fibrewise measure-preserving maps preserve the product measure**: if each
`w b` maps `μ (h₁.symm b)` to `ν b`, then `piCongr' h₁ w : B ↦ (b ↦ w b (B (h₁.symm b)))` maps
`Measure.pi μ` to `Measure.pi ν`. -/
theorem measurePreserving_piCongr' [∀ i, MeasurableSpace (φ i)] [∀ b, MeasurableSpace (ψ b)]
    (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) (μ : ∀ i, Measure (φ i))
    (ν : ∀ b, Measure (ψ b)) [∀ i, SigmaFinite (μ i)] [∀ b, SigmaFinite (ν b)]
    (hw : ∀ b, MeasurePreserving (w b) (μ (h₁.symm b)) (ν b)) :
    MeasurePreserving (piCongr' h₁ w) (Measure.pi μ) (Measure.pi ν) :=
  (measurePreserving_pi _ ν hw).comp (measurePreserving_piCongrLeft μ h₁.symm).symm

/-- **Reindexing and fibrewise volume-preserving maps preserve the volume** of the finite
product. -/
theorem volume_preserving_piCongr' [∀ i, MeasureSpace (φ i)] [∀ b, MeasureSpace (ψ b)]
    [∀ i, SigmaFinite (volume : Measure (φ i))] [∀ b, SigmaFinite (volume : Measure (ψ b))]
    (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) (hw : ∀ b, MeasurePreserving (w b)) :
    MeasurePreserving (piCongr' h₁ w) :=
  measurePreserving_piCongr' h₁ w _ _ hw

end LinearEquiv

namespace LinearIsometryEquiv

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ : ι → Type*} {ψ : ι' → Type*}
  [∀ i, NormedAddCommGroup (φ i)] [∀ i, InnerProductSpace ℝ (φ i)]
  [∀ i, FiniteDimensional ℝ (φ i)] [∀ i, MeasurableSpace (φ i)] [∀ i, BorelSpace (φ i)]
  [∀ b, NormedAddCommGroup (ψ b)] [∀ b, InnerProductSpace ℝ (ψ b)]
  [∀ b, FiniteDimensional ℝ (ψ b)] [∀ b, MeasurableSpace (ψ b)] [∀ b, BorelSpace (ψ b)]

/-- **Reindexing and fibrewise linear isometries preserve the volume**: for an equivalence
`h₁ : ι ≃ ι'` of finite types and linear isometries `w b` of finite-dimensional inner product
spaces, `B ↦ (b ↦ w b (B (h₁.symm b)))` preserves the Lebesgue measure
(`LinearIsometryEquiv.measurePreserving`). -/
theorem volume_preserving_piCongr' (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗᵢ[ℝ] ψ b) :
    MeasurePreserving (LinearEquiv.piCongr' h₁ fun b ↦ (w b).toLinearEquiv) :=
  LinearEquiv.volume_preserving_piCongr' h₁ _ fun b ↦ (w b).measurePreserving

end LinearIsometryEquiv
