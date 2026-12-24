module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.Finpartition
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.FinpartitionOfIndexed
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.DomDomCongr

@[expose] public section

/-!
# Splitting a continuous multilinear map over the partitions of its variables

A continuous multilinear map `m` of variables `x i ∈ E i`, `i : ι`, *splits over the partitions
of its variables* if, for every set `S` of variables, there is a product `f_S` of the variables of
`S` with values in a space `F S`, and for every partition `𝔓` of the variables a continuous
multilinear map `J_𝔓` of the products of the parts, such that
`m x = J_𝔓((f_S(x|S))_{S ∈ 𝔓})` for every partition `𝔓` and every `x`.

The model is the tensor product: `F S = ⨂_{i ∈ S} E i`, `f_S` the tensor
product of the variables of `S`, `m` the tensor product of all the variables, and `J_𝔓` the
identification of `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i` with `⨂_i E i`.  The product of the variables in a
commutative normed algebra is another (`PartitionSplitting.mkPiAlgebra`).

A partition may be given by an indexed family of sets `b a`, `a : κ`, an indexed partition of the
variables (Mathlib's `IndexedPartition`), which is the form in which the partitions of the marks
arise from the marked polymers of the Balaban Core; the map `PartitionSplitting.glueOfIndexed` is
`J_𝔓` with its variables indexed by `κ`.

## Main definitions

* `ContinuousMultilinearMap.PartitionSplitting`: a splitting of `m` over the partitions of its
  variables.
* `ContinuousMultilinearMap.PartitionSplitting.glueOfIndexed`: `J_𝔓` for an indexed partition into
  the sets `b a`, `a : κ` (`Finpartition.ofIndexed`), with its variables indexed by `κ`;
  `ContinuousMultilinearMap.PartitionSplitting.glueAlong`: the same for the sets `b a`, `a ∈ 𝔐`, as
  a function of the finite set `𝔐`, with the junk value `0` if they are not an indexed partition.
* `ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra`: the product in a commutative normed
  algebra splits over every partition into the products over the parts.
* `ContinuousLinearMap.compPartitionSplitting`: a splitting of `L ∘ m` for a continuous linear
  map `L`; `ContinuousMultilinearMap.PartitionSplitting.ofEq`: a splitting
  of a map equal to `m`.  The tensor product of seminormed spaces splits, with isometries for
  the projective seminorms, and with it every continuous multilinear map of such spaces
  (`PartitionSplitting.tprodL`,
  `PartitionSplitting.ofPiTensorProduct`, in
  `ForMathlib/Analysis/Normed/Module/PiTensorProduct/PartitionSplitting.lean`).

## Main statements

* `ContinuousMultilinearMap.PartitionSplitting.apply_eq_glueOfIndexed`,
  `ContinuousMultilinearMap.PartitionSplitting.apply_eq_glueAlong`:
  `m x = J((f_{b a}(x|b a))_a)`.
* `ContinuousMultilinearMap.PartitionSplitting.mkPiAlgebra_glueAlong_apply`: in a commutative
  algebra, `J((y_a)_{a ∈ 𝔐}) = Π_{a ∈ 𝔐} y_a`.

## Implementation notes

* The structure has one map `glue 𝔓` for every partition `𝔓` of the variables, not only for one,
  because its users sum over partitions: in the Balaban Core the partition `(𝔊(M))_{M ∈ 𝔐}` of
  the marks runs with the family `𝔐` of marked polymers over the sum of `eq:marked-polymer-sum`.
* The partitions are `Finpartition (univ : Finset ι)`, which needs `[DecidableEq ι]` in the type of
  the structure.
* The target spaces `F S` are a parameter, with their instances, rather than a field.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii)
  ("the tensor product of the spaces of all the factors being identified with the product over
  the classes of the products over `𝔊(C)`") and (iv).
-/

open Finset

namespace ContinuousMultilinearMap

section Splitting

variable {R ι G : Type*} [Semiring R] [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)] [∀ i, TopologicalSpace (E i)] [AddCommMonoid G]
  [Module R G] [TopologicalSpace G]

/-- **A splitting of a continuous multilinear map over the partitions of its variables**: for
every set `S` of variables a continuous multilinear product `blockProd S` of the variables of `S`,
with values in `F S`, and for every partition `𝔓` of the variables a continuous multilinear map
`glue 𝔓` of the products of its parts, such that `m x = glue 𝔓 ((blockProd S (x|S))_{S ∈ 𝔓})`.
The model is the tensor product, `F S = ⨂_{i ∈ S} E i` and `glue 𝔓` the identification of
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i` with `⨂_i E i`. -/
structure PartitionSplitting (m : ContinuousMultilinearMap R E G) (F : Finset ι → Type*)
    [∀ S, AddCommMonoid (F S)] [∀ S, Module R (F S)] [∀ S, TopologicalSpace (F S)] where
  /-- The product of the variables of a set `S`. -/
  blockProd : ∀ S : Finset ι, ContinuousMultilinearMap R (fun i : S ↦ E i) (F S)
  /-- The map of the products of the parts of a partition. -/
  glue : ∀ 𝔓 : Finpartition (univ : Finset ι),
    ContinuousMultilinearMap R (fun S : 𝔓.parts ↦ F S) G
  /-- `m` is the map `glue 𝔓` of the products of the parts of every partition `𝔓`. -/
  apply_eq_glue : ∀ 𝔓 x, m x = glue 𝔓 fun S ↦ blockProd S fun i ↦ x i

namespace PartitionSplitting

variable {m : ContinuousMultilinearMap R E G} {F : Finset ι → Type*} [∀ S, AddCommMonoid (F S)]
  [∀ S, Module R (F S)] [∀ S, TopologicalSpace (F S)] (s : m.PartitionSplitting F)

section Indexed

variable {κ : Type*} [Fintype κ] {b : κ → Finset ι}

/-- **The map `J_𝔓` of an indexed partition**: for an indexed partition `P` of the variables into
the sets `b a`, `a : κ` (`IndexedPartition`), the map `glue 𝔓` of the partition `𝔓` into these sets
(`Finpartition.ofIndexed`), with its variables indexed by `κ`. -/
noncomputable def glueOfIndexed (P : IndexedPartition fun a ↦ (b a : Set ι)) :
    ContinuousMultilinearMap R (fun a ↦ F (b a)) G :=
  (s.glue (.ofIndexed P)).domDomCongr' (Finpartition.equivPartsOfIndexed P).symm

/-- **`m x = J((f_{b a}(x|b a))_a)`** for an indexed partition of the variables into the sets
`b a`: `PartitionSplitting.apply_eq_glue` with the parts indexed by `κ`. -/
theorem apply_eq_glueOfIndexed (P : IndexedPartition fun a ↦ (b a : Set ι)) (x : ∀ i, E i) :
    m x = s.glueOfIndexed P fun a ↦ s.blockProd (b a) fun i ↦ x i :=
  (s.apply_eq_glue _ x).trans (domDomCongr'_apply_comp_symm _ _ _).symm

/-- `glueOfIndexed` does not depend on the indexed partition, only on the sets `b a`. -/
theorem glueOfIndexed_congr (P P' : IndexedPartition fun a ↦ (b a : Set ι)) :
    s.glueOfIndexed P = s.glueOfIndexed P' :=
  rfl

end Indexed

section GlueAlong

variable {κ : Type*} (b : κ → Finset ι) (𝔐 : Finset κ)

open scoped Classical in
/-- **The map `J_𝔓` of a partition given by an indexed family**, as a function of the family:
`glueOfIndexed` if the sets `b a`, `a ∈ 𝔐`, form an indexed partition of the variables
(`IndexedPartition`: they are nonempty, pairwise disjoint and cover), and the junk value `0`
otherwise (`glueAlong_of_not`). -/
noncomputable def glueAlong : ContinuousMultilinearMap R (fun a : 𝔐 ↦ F (b a)) G :=
  if h : Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set ι)) then s.glueOfIndexed h.some
  else 0

variable {b 𝔐}

/-- For an indexed partition into the sets `b a`, `a ∈ 𝔐`, `glueAlong` is `glueOfIndexed`. -/
theorem glueAlong_eq_glueOfIndexed (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set ι)) :
    s.glueAlong b 𝔐 = s.glueOfIndexed P := by
  rw [glueAlong, dite_eq_left ⟨P⟩]
  exact s.glueOfIndexed_congr _ _

/-- **The junk value of `glueAlong`**: `0` if the sets `b a`, `a ∈ 𝔐`, are not an indexed
partition of the variables. -/
theorem glueAlong_of_not (h : ¬Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set ι))) :
    s.glueAlong b 𝔐 = 0 := by
  rw [glueAlong, dite_eq_right h]

/-- **`m x = J((f_{b a}(x|b a))_{a ∈ 𝔐})`** for an indexed partition of the variables into the sets
`b a`, `a ∈ 𝔐`: `PartitionSplitting.apply_eq_glue` with the parts indexed by `𝔐`. -/
theorem apply_eq_glueAlong (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set ι)) (x : ∀ i, E i) :
    m x = s.glueAlong b 𝔐 fun a ↦ s.blockProd (b a) fun i ↦ x i := by
  rw [s.glueAlong_eq_glueOfIndexed P]
  exact s.apply_eq_glueOfIndexed P x

end GlueAlong

section Comp

/-- **A splitting of a map equal to `m`**: the same products and maps of the parts. -/
@[simps]
def ofEq {m' : ContinuousMultilinearMap R E G} (h : m = m') : m'.PartitionSplitting F where
  blockProd := s.blockProd
  glue := s.glue
  apply_eq_glue := h ▸ s.apply_eq_glue

variable {G' : Type*} [AddCommMonoid G'] [Module R G'] [TopologicalSpace G']

/-- **A splitting of `L ∘ m`** for a continuous linear map `L`: the same products of the parts,
and the maps `L ∘ glue 𝔓` of the products of the parts. -/
@[simps]
def _root_.ContinuousLinearMap.compPartitionSplitting (L : G →L[R] G')
    (s : m.PartitionSplitting F) : (L.compContinuousMultilinearMap m).PartitionSplitting F where
  blockProd := s.blockProd
  glue 𝔓 := L.compContinuousMultilinearMap (s.glue 𝔓)
  apply_eq_glue 𝔓 x := congrArg L (s.apply_eq_glue 𝔓 x)

/-- `glueAlong` of `L ∘ m` is `L ∘ glueAlong`, at every family, a partition or not. -/
theorem _root_.ContinuousLinearMap.compPartitionSplitting_glueAlong (L : G →L[R] G')
    (s : m.PartitionSplitting F) {κ : Type*} (b : κ → Finset ι) (𝔐 : Finset κ) :
    (L.compPartitionSplitting s).glueAlong b 𝔐 =
      L.compContinuousMultilinearMap (s.glueAlong b 𝔐) := by
  by_cases h : Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set ι))
  · obtain ⟨P⟩ := h
    rw [glueAlong_eq_glueOfIndexed _ P, glueAlong_eq_glueOfIndexed _ P]
    rfl
  · rw [glueAlong_of_not _ h, glueAlong_of_not _ h]
    ext
    simp

end Comp

end PartitionSplitting

end Splitting

namespace PartitionSplitting

variable (𝕜 ι A : Type*) [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- **The product in a commutative normed algebra splits over every partition** into the products
over the parts: `Π_i x i = Π_{S ∈ 𝔓} Π_{i ∈ S} x i`. -/
@[simps]
noncomputable def mkPiAlgebra :
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι A).PartitionSplitting fun _ ↦ A where
  blockProd S := ContinuousMultilinearMap.mkPiAlgebra 𝕜 S A
  glue 𝔓 := ContinuousMultilinearMap.mkPiAlgebra 𝕜 𝔓.parts A
  apply_eq_glue 𝔓 x := by
    simp only [mkPiAlgebra_apply, prod_coe_sort _ fun i ↦ x i]
    rw [prod_coe_sort 𝔓.parts fun S ↦ ∏ i ∈ S, x i, 𝔓.prod_prod_parts]

variable {𝕜 ι A}

/-- **`glueOfIndexed` of the product in a commutative normed algebra is the product**
`Π_a y a`. -/
theorem mkPiAlgebra_glueOfIndexed_apply {κ : Type*} [Fintype κ] {b : κ → Finset ι}
    (P : IndexedPartition fun a ↦ (b a : Set ι)) (y : κ → A) :
    (mkPiAlgebra 𝕜 ι A).glueOfIndexed P y = ∏ a, y a := by
  simp only [glueOfIndexed, domDomCongr'_apply, mkPiAlgebra_glue, mkPiAlgebra_apply,
    Equiv.piCongrLeft'_symm_apply, eq_rec_constant]
  exact Equiv.prod_comp (Finpartition.equivPartsOfIndexed P).symm y

/-- **`glueAlong` of the product in a commutative normed algebra is the product**
`Π_{a ∈ 𝔐} y a`, for an indexed partition into the sets `b a`, `a ∈ 𝔐`. -/
theorem mkPiAlgebra_glueAlong_apply {κ : Type*} {b : κ → Finset ι} {𝔐 : Finset κ}
    (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set ι)) (y : 𝔐 → A) :
    (mkPiAlgebra 𝕜 ι A).glueAlong b 𝔐 y = ∏ a, y a := by
  rw [glueAlong_eq_glueOfIndexed _ P, mkPiAlgebra_glueOfIndexed_apply]

end PartitionSplitting

end ContinuousMultilinearMap
