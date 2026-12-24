module

public import CoreLean.TacticBase
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: sums over the fibres of the last index

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the expansion of `R_C`
holds "by Lemma `walk-calculus`, the restrictions depending on the index `□` of the last factor only". The expansion
clause of `walk_calculus_T`(ii) is stated for restrictions independent of the index; it is applied on each fibre of the
last index, and the sums over the fibres are put together by `hasSum_of_fibres`: over a finite set of values of `g`,
`HasSum` on every fibre `{ι | g ι = q}` gives `HasSum` of the whole family, with the sum of the fibre sums (no
summability of the whole family is needed, since the outer sum is finite).
* `hasSum_of_fibres`. -/

namespace CoreLean
namespace WalkFamilies

/-- **`HasSum` from the fibres of a map to a finite type.** -/
theorem hasSum_of_fibres {I Q E : Type*} [Fintype Q] [DecidableEq Q] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (g : I → Q) (F : I → E) (a : Q → E)
    (h : ∀ q, HasSum (fun ι : {ι // g ι = q} => F ι.1) (a q)) :
    HasSum F (∑ q, a q) := by
  have h' : ∀ q ∈ (Finset.univ : Finset Q), HasSum (fun ι => if g ι = q then F ι else 0) (a q) := by
    intro q _
    have := (hasSum_subtype_iff_indicator (s := {ι | g ι = q}) (f := F)).1 (h q)
    convert this using 1
    funext ι
    by_cases hι : g ι = q
    · simp [Set.indicator, hι]
    · simp [Set.indicator, hι]
  have hs := hasSum_sum h'
  convert hs using 1
  funext ι
  simp [Finset.sum_ite_eq]

end WalkFamilies
end CoreLean
