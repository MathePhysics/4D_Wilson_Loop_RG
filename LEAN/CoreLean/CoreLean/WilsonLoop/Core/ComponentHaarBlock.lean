module

public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactor

/-!
# Haar distributed bonds among the fields of a component

In a term of a density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`(iv)) the measure `τ_X` of the fields of a component `X` of `Z_n` is built by the
earlier steps: a step `j → j + 1` puts into the component of `Z_{j+1}` which a bond of `V^{out}_j`
meets the Haar measure of that bond (the proof of `lem:step-term`), and the later steps and
operations keep these variables.  So the data `V_j` of the label on such bonds are Haar
distributed under `τ_X`, independently of the other fields of `X`.  The stages of an operation
(`def:r-operation`, `lem:stage-coordinates`) change exactly such variables into the coordinates
`(w, B)`, and they need the product structure to do so.

`DensityTerm.ComponentForm.HaarBlock f X κ bond` records it: a product factor
(`MeasureTheory.Measure.PiFactor`) of `τ_X` for the Haar measure, indexed by a finite type `κ`,
whose coordinate `k` is the datum of the label on the bond `bond k` at every field.

## Main definitions

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock`: Haar distributed data on a family of
  bonds among the fields of a component.
* `HaarBlock.empty`, `HaarBlock.reindex`, `HaarBlock.restrict`: the block without bonds, along an
  equivalence of the indices, and on a part of the bonds.

## Implementation notes

* **The bonds are indexed by an abstract finite type** `κ` with a map `bond` to the bonds of all
  the scales (`Scales.Bond`), not by a set of bonds: the blocks of a step are indexed by the
  variables of the new term, and their bonds lie in several scales.  When `G` is not trivial two
  coordinates of a block cannot read the same bond (two independent Haar variables are not equal
  almost surely), but the structure does not ask that `bond` be injective.
* **The data agree with the coordinates at every field**, not almost everywhere: this is so for the
  blocks which the step builds (`Core/StepHaarBlock.lean`), where both are the same variable.

## References

* Core, `def:density`(iv), the proof of `lem:step-term`, `def:component-measure`,
  `lem:stage-coordinates`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {t : CoreTerm C G n} (f : t.ComponentForm) (X : t.label.largeComponents)

/-- **Haar distributed data on a family of bonds among the fields of a component** `X` of `Z_n`
(Core, `def:density`(iv), the proof of `lem:step-term`): a product factor of the measure `τ_X` for
the Haar measure, indexed by `κ`, whose coordinate `k` is, at every field `x` of the term, the
datum of the label on the bond `bond k`.  So the data on these bonds are independent and Haar
distributed under `τ_X`, and independent of the other fields of `X`. -/
structure HaarBlock (κ : Type) [Fintype κ] (bond : κ → C.toScales.Bond) where
  /-- The product factor of `τ_X`. -/
  factor : (f.τ X).PiFactor.{0, 0} (haar G) κ
  /-- The coordinate `k` of the factor is the datum of the label on the bond `bond k`. -/
  data_eq : ∀ x k, (t.data x).toBond (bond k) = (factor.equiv ((f.split x).2 X)).1 k

namespace HaarBlock

variable {f X} {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The block without bonds.** -/
def empty : f.HaarBlock X PEmpty PEmpty.elim where
  factor := .empty (f.τ X) (haar G)
  data_eq _ k := k.elim

/-- **A block along an equivalence of the indices.** -/
def reindex (B : f.HaarBlock X κ bond) {κ' : Type} [Fintype κ'] (e : κ' ≃ κ) :
    f.HaarBlock X κ' (bond ∘ e) where
  factor := B.factor.reindex e.symm
  data_eq x k := by
    rw [Function.comp_apply, B.data_eq, ← Measure.PiFactor.reindex_equiv_apply_fst _ e.symm,
      Equiv.symm_apply_apply]

@[simp]
theorem reindex_factor_equiv_apply_fst (B : f.HaarBlock X κ bond) {κ' : Type} [Fintype κ']
    (e : κ' ≃ κ) (φ : f.Φ X) (k : κ') :
    ((B.reindex e).factor.equiv φ).1 k = (B.factor.equiv φ).1 (e k) := by
  conv_lhs => rw [← e.symm_apply_apply k]
  exact Measure.PiFactor.reindex_equiv_apply_fst _ e.symm φ (e k)

/-- **A block on a part of its bonds**: the others join the rest of the fields of `X`. -/
def restrict (B : f.HaarBlock X κ bond) (p : κ → Prop) [DecidablePred p] :
    f.HaarBlock X {k // p k} (fun k ↦ bond k) where
  factor := B.factor.restrict p
  data_eq x k := B.data_eq x k

@[simp]
theorem restrict_factor_equiv_apply_fst (B : f.HaarBlock X κ bond) (p : κ → Prop)
    [DecidablePred p] (φ : f.Φ X) (k : {k // p k}) :
    ((B.restrict p).factor.equiv φ).1 k = (B.factor.equiv φ).1 k :=
  rfl

/-- **The data on the bonds of a block are Haar distributed under `τ_X`, independently of the rest
of the fields of `X`.** -/
theorem measurePreserving_factor_equiv (B : f.HaarBlock X κ bond) :
    MeasurePreserving B.factor.equiv (f.τ X)
      ((Measure.pi fun _ : κ ↦ haar G).prod B.factor.restMeasure) :=
  B.factor.measurePreserving_equiv

end HaarBlock

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
