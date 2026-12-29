module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Basic
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.PartitionSplitting

/-!
# Norms of the maps of a splitting over the partitions of the variables

For a splitting `s` of a continuous multilinear map of seminormed spaces over the partitions of
its variables (`ContinuousMultilinearMap.PartitionSplitting`), the map `J` of an indexed partition
(`PartitionSplitting.glueOfIndexed`) has the norm of the map `J_𝔓` of the partition
`𝔓` into its sets, and a bound on the norms of all the maps `J_𝔓` bounds the maps
`PartitionSplitting.glueAlong` of the indexed families, and their values:
`‖J((y_a)_{a ∈ 𝔐})‖ ≤ C Π_{a ∈ 𝔐} ‖y_a‖`.

## Main statements

* `ContinuousMultilinearMap.PartitionSplitting.norm_glueOfIndexed`: `‖J_P‖ = ‖J_{𝔓(P)}‖`.
* `ContinuousMultilinearMap.PartitionSplitting.norm_glueAlong_le`,
  `ContinuousMultilinearMap.PartitionSplitting.norm_glueAlong_apply_le`: if `‖J_𝔓‖ ≤ C` for
  every partition `𝔓`, then `‖J((y_a)_{a ∈ 𝔐})‖ ≤ C Π_{a ∈ 𝔐} ‖y_a‖`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:word-norm` and `eq:pre-grouping`: the words in
  which the tensors of the marked polymers are contracted are bounded by the products of their
  norms.
-/

@[expose] public section

open Finset

namespace ContinuousMultilinearMap.PartitionSplitting

variable {𝕜 ι G : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {m : ContinuousMultilinearMap 𝕜 E G} {F : Finset ι → Type*}
  [∀ S, SeminormedAddCommGroup (F S)] [∀ S, NormedSpace 𝕜 (F S)] (s : m.PartitionSplitting F)

/-- **The map of an indexed partition has the norm of the map of its partition**:
`‖J_P‖ = ‖J_𝔓‖` for the partition `𝔓` into the sets of `P` (`Finpartition.ofIndexed`). -/
@[simp]
theorem norm_glueOfIndexed {κ : Type*} [Fintype κ] {b : κ → Finset ι}
    (P : IndexedPartition fun a ↦ (b a : Set ι)) :
    ‖s.glueOfIndexed P‖ = ‖s.glue (.ofIndexed P)‖ :=
  norm_domDomCongr' _ _

variable {κ : Type*} {b : κ → Finset ι} {𝔐 : Finset κ} {C : ℝ}

/-- **A bound on the maps of all the partitions bounds the maps of the indexed families**: if
`‖J_𝔓‖ ≤ C` for every partition `𝔓`, then `‖J‖ ≤ C` for the map `glueAlong b 𝔐` of the sets
`b a`, `a ∈ 𝔐` (whose junk value is `0`; `0 ≤ C` since there is a partition). -/
theorem norm_glueAlong_le (h : ∀ 𝔓, ‖s.glue 𝔓‖ ≤ C) : ‖s.glueAlong b 𝔐‖ ≤ C := by
  by_cases hP : Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set ι))
  · rw [s.glueAlong_eq_glueOfIndexed hP.some, norm_glueOfIndexed]
    exact h _
  · rw [s.glueAlong_of_not hP, norm_zero]
    exact (norm_nonneg _).trans (h (Classical.arbitrary _))

/-- **`‖J((y_a)_{a ∈ 𝔐})‖ ≤ C Π_{a ∈ 𝔐} ‖y_a‖`** if `‖J_𝔓‖ ≤ C` for every partition `𝔓`. -/
theorem norm_glueAlong_apply_le (h : ∀ 𝔓, ‖s.glue 𝔓‖ ≤ C) (y : ∀ a : 𝔐, F (b a)) :
    ‖s.glueAlong b 𝔐 y‖ ≤ C * ∏ a, ‖y a‖ :=
  (s.glueAlong b 𝔐).le_of_opNorm_le (s.norm_glueAlong_le h) y

end ContinuousMultilinearMap.PartitionSplitting
