module

public import CoreLean.WilsonLoop.Core.ConstructionROperation

/-!
# The properties of the construction, component by component

The properties of the integrals of a term of the construction (`ROperationData.IsConstruction`;
Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`, `thm:r-operation`(v))
are asked of each small and old component on which the operation acts, separately.  This file
states them for one integral (`ComponentIntegral.IsConstructionAt`) and assembles data of the
operation from integrals with these properties at each component (`ROperationData.ofSmallOld`).

## Main definitions

* `DensityTerm.ComponentForm.ComponentIntegral.IsConstructionAt`: the properties of the
  construction for the integral of one component.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.isConstruction_iff`: data of the operation have the
  properties of the construction iff the integrals of the components have them.
* `DensityTerm.ComponentForm.ROperationData.isConstruction_ofSmallOld`: data of the operation from
  integrals with these properties at the small and old components on which it acts have the
  properties of the construction.
* `DensityTerm.ComponentForm.HasROperationData.of_forall_exists`: so a term has integrals of the
  construction if each of these components has one.

## References

* Core, `lem:stage-coordinates`, `thm:r-operation`(v), `def:density`(iv).
-/

@[expose] public section

open MeasureTheory

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}

/-- **The properties of the construction at one component** `X` (Core, `lem:stage-coordinates`,
`thm:r-operation`(v)): the clauses of `ROperationData.IsConstruction` for the integral `K` of `X`,
for an operation which may act on the components `S` (see there). -/
structure ComponentIntegral.IsConstructionAt {X : t.label.largeComponents}
    (K : f.ComponentIntegral P X) (S : Finset (Finset (C.pi n t.label.ord_le).Idx))
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) : Prop where
  /-- `eq:stage-jacobian`, on a set which carries the integrand times `Π^Θ_X`. -/
  exists_isChangeOfVariables : ∃ A, K.IsChangeOfVariables A ∧ ∀ x, t.integrand x ≠ 0 →
    ∀ R, t.operationGaugeFactor P hL 𝔫 X R s x ≠ 0 → f.nearFields P X x ∈ A
  /-- `eq:preparatory-field` on the slab. -/
  isOverSlab : K.IsOverSlab
  /-- The masses are bounded. -/
  exists_mass_le : ∃ m : ℝ≥0, ∀ W, K.mass W ≤ m
  /-- Where the new test function does not vanish, neither does the mass, for almost every field
  near `X`. -/
  mass_ne_zero : ∀ (ρ : t.label.RChoice), ρ.TreatsSmallOld P.toOperationParams → ρ.treated ⊆ S →
    X.1 ∈ ρ.first →
      ∀ᵐ W ∂(Measure.pi fun _ : t.label.offBoxBonds P X ↦ haar G), ∀ V : GField G (C.cellNum n),
        GField.restrict (t.label.offBoxBonds P X) V = W →
          𝔫.toHistoryTests.labelTest (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) V ≠ 0 →
            K.mass W ≠ 0

/-- **The properties of the construction are those of the integrals of the components**: data of
the operation have them iff the integral of every small and old component in `S` has them. -/
theorem ROperationData.isConstruction_iff {D : f.ROperationData P} :
    D.IsConstruction S hL 𝔫 s ↔ ∀ X : t.label.largeComponents, X.1 ∈ S →
      t.label.IsSmallOld P.toOperationParams X → (D.integral X).IsConstructionAt S hL 𝔫 s := by
  refine ⟨fun h X hS hX ↦ ⟨h.exists_isChangeOfVariables X hS hX, h.isOverSlab X hS hX,
    h.exists_mass_le X hS hX, fun ρ hρ hρS hXρ ↦ h.mass_ne_zero ρ hρ hρS X hXρ⟩, fun h ↦ ?_⟩
  exact
    { exists_isChangeOfVariables := fun X hS hX ↦ (h X hS hX).exists_isChangeOfVariables
      isOverSlab := fun X hS hX ↦ (h X hS hX).isOverSlab
      exists_mass_le := fun X hS hX ↦ (h X hS hX).exists_mass_le
      mass_ne_zero := fun ρ hρ hρS X hXρ ↦
        (h X (hρS (ρ.first_subset hXρ)) (hρ X (ρ.first_subset hXρ))).mass_ne_zero ρ hρ hρS hXρ }

/-- **Data of the operation from integrals with the properties of the construction at the small
and old components on which it acts have the properties of the construction.** -/
theorem ROperationData.isConstruction_ofSmallOld
    {K : ∀ X : t.label.largeComponents,
      t.label.IsSmallOld P.toOperationParams X → f.ComponentIntegral P X}
    (hK : ∀ X hX, X.1 ∈ S → (K X hX).IsConstructionAt S hL 𝔫 s) (base : f.Fields) :
    (ROperationData.ofSmallOld f P K base).IsConstruction S hL 𝔫 s :=
  isConstruction_iff.2 fun X hS hX ↦ integral_ofSmallOld hX ▸ hK X hX hS

/-- **A term has integrals of the construction if each small and old component on which the
operation acts has one.** -/
theorem HasROperationData.of_forall_exists [Nonempty t.Field]
    (h : ∀ X : t.label.largeComponents, X.1 ∈ S → t.label.IsSmallOld P.toOperationParams X →
      ∃ K : f.ComponentIntegral P X, K.IsConstructionAt S hL 𝔫 s) :
    f.HasROperationData P S hL 𝔫 s := by
  classical
  refine ⟨ROperationData.ofSmallOld f P
    (fun X hX ↦ if hS : X.1 ∈ S then (h X hS hX).choose else default)
    (Classical.choice f.nonempty_fields), ROperationData.isConstruction_ofSmallOld
      (fun X hX hS ↦ ?_) _⟩
  rw [dite_eq_left hS]
  exact (h X hS hX).choose_spec

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
