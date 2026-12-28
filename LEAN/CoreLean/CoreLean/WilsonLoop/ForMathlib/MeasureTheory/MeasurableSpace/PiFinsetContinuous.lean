module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariablesChain
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.FinsetPiCongr
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.PiFinsetDisjSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Chain
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The reindexings of finitely many variables are continuous

The measurable equivalences which reindex functions on finite index sets
(`MeasurableEquiv.piCongrLeft`, `MeasurableEquiv.sumPiEquivProdPi`, and those of this folder:
`MeasurableEquiv.piFinsetDisjSum`, `MeasurableEquiv.piFinsetMap`, `MeasurableEquiv.finsetPiCongr`,
`MeasurableEquiv.piFinsetUnionSplit`) are the underlying maps of homeomorphisms of the product
topologies (`Homeomorph.piCongrLeft`, `Homeomorph.sumPiEquivProdPi`,
`Homeomorph.piFinsetUnionSplit`).  This file records their continuity, and that of their inverses,
for the variables of the chains of changes of variables which carry both a σ-algebra and a
topology.

The continuity lemmas of the single reindexings are tagged `@[fun_prop]`.  The composites
`e₁.trans e₂` and the products `e.prodCongr e'` are `e₂ ∘ e₁` and `Prod.map e e'` by definition,
but the reindexings of the chains of changes of variables are declared at types only
definitionally equal to those of their factors, at which neither `MeasurableEquiv.coe_trans`
rewrites nor `Continuous.comp` elaborates; `MeasurableEquiv.continuous_trans` and its companions
compose the continuity at the level of the equivalences.

## Main statements

* `MeasurableEquiv.continuous_trans`, `MeasurableEquiv.continuous_prodCongr`, with the inverses:
  the composites and the products.
* `MeasurableEquiv.continuous_piCongrLeft`, `MeasurableEquiv.continuous_piFinsetDisjSum`,
  `MeasurableEquiv.continuous_piFinsetMap`, `MeasurableEquiv.continuous_finsetPiCongr`,
  `MeasurableEquiv.continuous_piFinsetUnionSplit`, with the inverses.
-/

@[expose] public section

namespace MeasurableEquiv

section Compositions

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
  [TopologicalSpace δ] {e₁ : α ≃ᵐ β} {e₂ : β ≃ᵐ γ}

/-- The composite of continuous measurable equivalences is continuous. -/
theorem continuous_trans (h₁ : Continuous e₁) (h₂ : Continuous e₂) : Continuous (e₁.trans e₂) :=
  h₂.comp h₁

/-- The inverse of a composite of measurable equivalences with continuous inverses is
continuous. -/
theorem continuous_trans_symm (h₁ : Continuous e₁.symm) (h₂ : Continuous e₂.symm) :
    Continuous (e₁.trans e₂).symm :=
  h₁.comp h₂

/-- The product of continuous measurable equivalences is continuous. -/
theorem continuous_prodCongr {e : α ≃ᵐ β} {e' : γ ≃ᵐ δ} (h : Continuous e) (h' : Continuous e') :
    Continuous (e.prodCongr e') :=
  h.prodMap h'

/-- The inverse of a product of measurable equivalences with continuous inverses is
continuous. -/
theorem continuous_prodCongr_symm {e : α ≃ᵐ β} {e' : γ ≃ᵐ δ} (h : Continuous e.symm)
    (h' : Continuous e'.symm) : Continuous (e.prodCongr e').symm :=
  h.prodMap h'

end Compositions

section PiCongrLeft

variable {δ δ' : Type*} (π : δ' → Type*) [∀ a, MeasurableSpace (π a)]
  [∀ a, TopologicalSpace (π a)] (f : δ ≃ δ')

@[fun_prop]
theorem continuous_piCongrLeft : Continuous (piCongrLeft π f) :=
  (Homeomorph.piCongrLeft (Y := π) f).continuous

@[fun_prop]
theorem continuous_piCongrLeft_symm : Continuous (piCongrLeft π f).symm :=
  (Homeomorph.piCongrLeft (Y := π) f).symm.continuous

end PiCongrLeft

section SumPi

variable {δ δ' : Type*} (α : δ ⊕ δ' → Type*) [∀ i, MeasurableSpace (α i)]
  [∀ i, TopologicalSpace (α i)]

@[fun_prop]
theorem continuous_sumPiEquivProdPi : Continuous (sumPiEquivProdPi α) :=
  (Homeomorph.sumPiEquivProdPi δ δ' α).continuous

@[fun_prop]
theorem continuous_sumPiEquivProdPi_symm : Continuous (sumPiEquivProdPi α).symm :=
  (Homeomorph.sumPiEquivProdPi δ δ' α).symm.continuous

end SumPi

section Finset

variable {κ κ' : Type*}

@[fun_prop]
theorem continuous_piFinsetDisjSum (α : κ ⊕ κ' → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] (s : Finset κ) (t : Finset κ') :
    Continuous (piFinsetDisjSum α s t) :=
  (continuous_sumPiEquivProdPi _).comp (continuous_piCongrLeft_symm _ _)

@[fun_prop]
theorem continuous_piFinsetDisjSum_symm (α : κ ⊕ κ' → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] (s : Finset κ) (t : Finset κ') :
    Continuous (piFinsetDisjSum α s t).symm := by
  unfold piFinsetDisjSum
  exact (continuous_piCongrLeft (fun i : s.disjSum t ↦ α i.1) (s.disjSumEquiv t)).comp
    (continuous_sumPiEquivProdPi_symm (fun i ↦ α ((s.disjSumEquiv t) i).1))

variable (β : κ' → Type*) [∀ i, MeasurableSpace (β i)] [∀ i, TopologicalSpace (β i)]
  (f : κ ↪ κ') (s : Finset κ)

@[fun_prop]
theorem continuous_piFinsetMap : Continuous (piFinsetMap β f s) :=
  continuous_piCongrLeft_symm _ _

@[fun_prop]
theorem continuous_piFinsetMap_symm : Continuous (piFinsetMap β f s).symm :=
  continuous_piCongrLeft _ _

@[fun_prop]
theorem continuous_finsetPiCongr {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {s t : Finset ι} (h : s = t) : Continuous (finsetPiCongr E h) := by
  unfold finsetPiCongr
  exact continuous_piCongrLeft _ _

@[fun_prop]
theorem continuous_finsetPiCongr_symm {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {s t : Finset ι} (h : s = t) : Continuous (finsetPiCongr E h).symm := by
  unfold finsetPiCongr
  exact continuous_piCongrLeft_symm _ _

end Finset

section UnionSplit

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, TopologicalSpace (α i)] {A P I : Finset ι}

@[fun_prop]
theorem continuous_piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    Continuous (MeasurableEquiv.piFinsetUnionSplit (α := α) hA hPI) :=
  (Homeomorph.piFinsetUnionSplit hA hPI).continuous

@[fun_prop]
theorem continuous_piFinsetUnionSplit_symm (hA : A = P ∪ I) (hPI : Disjoint P I) :
    Continuous (MeasurableEquiv.piFinsetUnionSplit (α := α) hA hPI).symm :=
  (Homeomorph.piFinsetUnionSplit hA hPI).symm.continuous

end UnionSplit

end MeasurableEquiv
