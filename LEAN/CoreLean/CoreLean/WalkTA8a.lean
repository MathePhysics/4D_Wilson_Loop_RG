module

public import CoreLean.WalkW3
public import CoreLean.WalkTA6e

@[expose] public section

/-! # (W3) for the reversed walks of `G'^T`

BALABAN_CORE.tex, l. 9826. The first cube of the reversed walk of `(□₀, …, □_n)` is the last cube `□_n`
(`rev_first_getLast`). Reversing the sequence is injective, preserves the number of cubes, and maps the sequences with
last cube `□` to the sequences with first cube `□` (the adjacency is symmetric, `adj_symm`), so a finite set of
reversed walks with a given first cube has total number at most `2B` by the count for the walks
(`scalar_walk_majorant`, `scalar_walk_majorant_rev`). -/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldBlocks Finset

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The first cube of a reversed walk is the last cube of the sequence.** -/
lemma rev_first_getLast {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    (scalarWalkRev hD RW hwide q l hq hc).first = ((q :: l).getLast (List.cons_ne_nil q l), 0) := by
  have key : ∀ h : ((q :: l).map fun c => (c, 0)).reverse ≠ [],
      (((q :: l).map fun c => (c, 0)).reverse).head h = ((q :: l).getLast (List.cons_ne_nil q l), 0) := fun h => by
    rw [List.head_reverse, List.getLast_map]
  exact key _

/-- The reversal of a sequence of adjacent cubes from a cube of the domain. -/
def revJ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}) :
    {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} :=
  ⟨((j.1.1 :: j.1.2).reverse.head (by simp), (j.1.1 :: j.1.2).reverse.tail), by
    have hch : List.IsChain (scalarDirichletAdjacent hM hR hD) (j.1.1 :: j.1.2).reverse :=
      List.isChain_reverse.2 (j.2.2.imp fun _ _ h => adj_symm h)
    refine ⟨chain_forall (fun a b h => h.2.1) j.2.1 j.2.2 _ (List.mem_reverse.1 (List.head_mem _)), ?_⟩
    rwa [List.cons_head_tail]⟩

lemma revJ_fst {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}) :
    (revJ hD j).1.1 = (j.1.1 :: j.1.2).getLast (List.cons_ne_nil _ _) := by
  change (j.1.1 :: j.1.2).reverse.head _ = _
  rw [List.head_reverse]

lemma revJ_length {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}) :
    (revJ hD j).1.2.length = j.1.2.length := by
  change (j.1.1 :: j.1.2).reverse.tail.length = _
  simp

lemma revJ_injective {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) :
    Function.Injective (revJ hD) := by
  intro j₁ j₂ h
  have h1 : (revJ hD j₁).1 = (revJ hD j₂).1 := congrArg Subtype.val h
  have hr : (j₁.1.1 :: j₁.1.2).reverse = (j₂.1.1 :: j₂.1.2).reverse := by
    rw [← List.cons_head_tail (l := (j₁.1.1 :: j₁.1.2).reverse) (by simp),
      ← List.cons_head_tail (l := (j₂.1.1 :: j₂.1.2).reverse) (by simp)]
    exact List.cons_eq_cons.2 ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hl := List.reverse_injective hr
  exact Subtype.ext (Prod.ext (List.cons_eq_cons.1 hl).1 (List.cons_eq_cons.1 hl).2)

open Classical in
/-- **(W3) for the reversed walks of `G'^T`**: the walks with a given last cube. -/
theorem scalar_walk_majorant_rev {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N') {B C M : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM0 : 0 < M) (hcond : 2 * (N' : ℝ) * C ≤ M) (q : Cube S hM hR)
    (s : Finset {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
    (hs : ∀ j ∈ s, (j.1.1 :: j.1.2).getLast (List.cons_ne_nil _ _) = q) :
    ∑ j ∈ s, B * (C / M) ^ j.1.2.length ≤ 2 * B := by
  classical
  have he : ∑ j ∈ s, B * (C / M) ^ j.1.2.length = ∑ j ∈ s.image (revJ hD), B * (C / M) ^ j.1.2.length := by
    rw [Finset.sum_image fun j₁ _ j₂ _ h => revJ_injective hD h]
    exact Finset.sum_congr rfl fun j _ => by rw [revJ_length]
  rw [he]
  refine scalar_walk_majorant hD hN' hB hC hM0 hcond q _ fun j hj => ?_
  obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hj
  rw [revJ_fst]
  exact hs j₀ hj₀

open Classical in
/-- **(W3) for the family of the transposed walk terms**, in the form of the field `majorant` of `IsWalkFamily`. -/
theorem transposed_majorant {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N') {B C M : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM0 : 0 < M) (hcond : 2 * (N' : ℝ) * C ≤ M) (q : Cube S hM hR) (r : ℕ)
    (s : Finset {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
    (hs : ∀ j ∈ s, (scalarWalkRev hD RW hwide j.1.1 j.1.2 j.2.1 j.2.2).first = (q, r)) :
    ∑ j ∈ s, B * (C / M) ^ j.1.2.length ≤ 2 * B :=
  scalar_walk_majorant_rev hD hN' hB hC hM0 hcond q s fun j hj => by
    have h := hs j hj
    rw [rev_first_getLast] at h
    exact congrArg Prod.fst h

end CoreLean.WalkFamilies
