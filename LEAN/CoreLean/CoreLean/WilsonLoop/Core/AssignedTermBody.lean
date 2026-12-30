module

public import CoreLean.WilsonLoop.Core.AssignedTermShares

/-!
# Marked shares of a body expansion

Core, `def:wilson-part`, the end of the proof of `prop:r-local-terms`(iii),
`cor:assigned-terms`(i)–(iii). The distinguished passage is the body and the
corresponding member is a single marked cube. A path through the body may use
`416 R + 1` cubes, so the ordinary component estimate does not apply directly.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {R : ℕ} {N A X D Y : Finset (Fin 4 → ZMod m)}
  {σ : ℕ → Finset (Fin 4 → ZMod m)} {T : Fin 3 → Finset (Fin 4 → ZMod m)}
  {x : Fin 4 → ZMod m}

/-- The geometry in `prop:r-local-terms`(iii) for the expansion on a body.
`I` consists of the admitted inner sets, including the distinguished body.
`N` contains the inner cubes, and `A` consists of the cubes beside the sources. -/
structure AssignedBodyGeometry (N A X D : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) (R : ℕ) : Prop where
  marks : X.Nonempty
  subset : X ⊆ D
  outer : ∀ i < 3, σ i ⊆ D
  disjoint : ∀ i < 3, Disjoint (σ i) N
  gap : ∀ c ∈ A, ∀ d ∉ N, ¬Near (R - 2) c d
  passages : ∃ I : Finset (Finset (Fin 4 → ZMod m)),
    (∀ y ∈ D, (∃ i < 3, y ∈ σ i) ∨ ∃ B ∈ I, y ∈ B) ∧
    (∀ B ∈ I, ∀ B' ∈ I, ∀ y ∈ B, ∀ z ∈ B', Near 3 y z → B = B') ∧
    ∀ B ∈ I, ∀ y ∈ B, ∀ z ∈ B,
      (wallGraph (ZMod m)).ChainIn D (416 * R + 1) y z

/-- The number `q` with the inner set of the distinguished component replaced by
its body. -/
def assignedBodyCount (N A : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) : ℕ :=
  ∑ i ∈ range 3, (#(σ i) + ParamExp.joinNumber (wallGraph (ZMod m)) A N (σ i))

namespace AssignedBodyGeometry

variable (hg : AssignedBodyGeometry N A X D σ R)
  (ht : T ∈ assignedJoins N A σ)
  (hc : ((nearGraph m 3).induce (D : Set (Fin 4 → ZMod m))).Connected)

include ht in
private theorem assignedCluster {i : ℕ} (hi : i < 3)
    {P : Finset (Fin 4 → ZMod m)} (hp : P ∈ components (σ i ∪ assignedTriple T i)) :
    (P ∩ σ i).Nonempty ∧ (P ∩ A).Nonempty := by
  obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.1 ht).2 ⟨i, hi⟩
  rw [assignedTriple, dite_eq_left hi, components_eq_parts_componentsIn] at hp
  exact ParamExp.inter_nonempty_of_card_eq_joinNumber h₁ h₂ h₃ hp

include hg ht hc in
/-- The links connect the marked cube and the clusters. At each step along the
index domain we retain the last member and, in a passage, its point of entry. -/
theorem connected_assignedBody (hx : x ∈ X) :
    (((wallGraph (ZMod m)).linkGraph (enlargeIter 3 D) (416 * R + 120)).induce
      (pieceMembers {x} σ (assignedTriple T) 3 : Set (Finset (Fin 4 → ZMod m)))).Connected := by
  obtain ⟨I, hcover, hsep, hchain⟩ := hg.passages
  let M := pieceMembers {x} σ (assignedTriple T) 3
  let Γ := (wallGraph (ZMod m)).linkGraph (enlargeIter 3 D) (416 * R + 120)
  let reaches := fun P ↦ Γ.ReachableIn (M : Set _) {x} P
  let entry := fun y (P : Finset (Fin 4 → ZMod m)) ↦ y ∈ P ∨ ∃ B ∈ I, y ∈ B ∧ ∃ z ∈ B, ∃ p ∈ P, Near 3 z p
  have hroot : {x} ∈ M := mem_pieceMembers.2 (.inl rfl)
  have link : ∀ y ∈ D, ∀ P ∈ M, reaches P → entry y P → ∀ Q ∈ M, ∀ z ∈ Q,
      Near 3 y z → reaches Q := by
    intro y hy P hp hreach he Q hq z hz hyz
    by_cases heq : P = Q
    · exact heq ▸ hreach
    refine hreach.trans (SimpleGraph.Adj.reachableIn
      (SimpleGraph.linkGraph_adj_iff_chainIn.2 ⟨heq, ?_⟩) hp hq)
    rcases he with h | ⟨B, hb, hyb, u, hu, p, hp', hup⟩
    · exact ⟨y, h, z, hz, (hyz.chainIn hy).mono subset_rfl (by omega)⟩
    have path := hchain B hb u hu y hyb
    obtain ⟨_, hl, hu', _⟩ := path
    have huD := hl.subset hu'
    have mid := (hchain B hb u hu y hyb).mono (subset_enlargeIter 3 D) le_rfl
    exact ⟨p, hp', z, hz, (((hup.chainIn huD).symm.trans mid).trans (hyz.chainIn hy)).mono
      subset_rfl (by omega)⟩
  have hall : ∀ y ∈ D, ∃ P ∈ M, reaches P ∧ entry y P := by
    intro y hy
    have hr := (SimpleGraph.connected_induce_iff_reachableIn.1 hc).2 x (hg.subset hx) y hy
    clear hy
    induction hr with
    | refl => exact ⟨{x}, hroot, .rfl, .inl (mem_singleton_self _)⟩
    | @tail y z _ hyz ih =>
      obtain ⟨P, hp, hr, he⟩ := ih
      obtain ⟨hadj, hy, hz⟩ := hyz
      have hn := (nearGraph_adj.1 hadj).2
      rcases hcover z hz with ⟨i, hi, hzi⟩ | ⟨B, hb, hzb⟩
      · have hzu : z ∈ σ i ∪ assignedTriple T i := mem_union_left _ hzi
        have hq : component (σ i ∪ assignedTriple T i) z ∈ M :=
          mem_pieceMembers.2 (.inr ⟨i, hi, mem_components.2 ⟨z, hzu, rfl⟩⟩)
        exact ⟨_, hq, link y hy P hp hr he _ hq z (self_mem_component hzu) hn,
          .inl (self_mem_component hzu)⟩
      · refine ⟨P, hp, hr, .inr ⟨B, hb, hzb, ?_⟩⟩
        rcases he with h | ⟨B', hb', hyb', he⟩
        · exact ⟨z, hzb, y, h, hn.symm⟩
        exact hsep B' hb' B hb y hyb' z hzb hn ▸ he
  have all : ∀ Q ∈ M, reaches Q := by
    intro Q hq
    rcases mem_pieceMembers.1 hq with rfl | ⟨i, hi, hqi⟩
    · exact .rfl
    obtain ⟨y, hy⟩ := (assignedCluster ht hi hqi).1
    have hd := hg.outer i hi (mem_inter.1 hy).2
    obtain ⟨P, hp, hr, he⟩ := hall y hd
    exact link y hd P hp hr he Q hq y (mem_inter.1 hy).1 (near_refl _ _)
  exact SimpleGraph.connected_induce_iff_reachableIn.2
    ⟨⟨_, hroot⟩, fun P hp Q hq ↦ (all P hp).symm.trans (all Q hq)⟩

include hg ht hc in
theorem assignedBody_linkings (hx : x ∈ X) :
    let M := pieceMembers {x} σ (assignedTriple T) 3
    let L := (wallGraph (ZMod m)).linkings (enlargeIter 3 D) (416 * R + 120) M
    L.Nonempty ∧ ∀ Λ ∈ L, #Λ ≤ #M - 1 := by
  refine SimpleGraph.linkings_nonempty_and_card_le (fun P hp ↦ ?_)
    (hg.connected_assignedBody ht hc hx)
  rcases mem_pieceMembers.1 hp with rfl | ⟨_, _, h⟩
  · exact isConn_singleton _
  exact isConn_of_mem_components h

include hg hc in
/-- Marking first and then averaging twice preserves the value of the body piece. -/
theorem sum_assignedBody (hne : (assignedJoins N A σ).Nonempty) :
    ∑ Y ∈ domains m, assignedBody N A X D σ R Y = 1 := by
  refine sum_assignedMean hg.marks fun x hx ↦ sum_assignedPiece hne fun T ht ↦ ?_
  exact ⟨(hg.assignedBody_linkings ht hc hx).1,
    fun _ hl ↦ mem_domains.2 (SimpleGraph.mem_linkings.1 hl).1.connected⟩


include hg ht in
theorem assignedBody_clusters :
    let U := fun i ↦ σ i ∪ assignedTriple T i
    (∑ i ∈ range 3, #(U i)) = assignedBodyCount N A σ ∧
      (R - 1) * (∑ i ∈ range 3, #(components (U i))) ≤ assignedBodyCount N A σ := by
  intro U
  have he : (∑ i ∈ range 3, #(U i)) = assignedBodyCount N A σ := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    obtain ⟨h₁, _, h₃⟩ := (mem_filter.1 ht).2 ⟨i, hi'⟩
    unfold U
    rw [assignedTriple, dite_eq_left hi', card_union_of_disjoint
      ((hg.disjoint i hi').mono_right h₁), h₃]
  refine ⟨he, ?_⟩
  rw [← he, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_card_components (U i), mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun P hp ↦ ?_
  obtain ⟨⟨s, hs⟩, z, hz⟩ := assignedCluster ht (mem_range.1 hi) hp
  rw [mem_inter] at hs hz
  have hn := (isConn_of_mem_components hp).near_card_sub_one hz.1 hs.1
  by_contra! hsmall
  exact hg.gap z hz.2 s (disjoint_left.1 (hg.disjoint i (mem_range.1 hi)) hs.2)
    (hn.mono (by omega))

include hg hc in
/-- The marked cube is in `Y`, and a linking adds at most `419 q` cubes to the
mark and the clusters. This bound uses `R ≥ 180`, below the threshold of the core. -/
theorem card_of_assignedBody (hR : 180 ≤ R) (hy : assignedBody N A X D σ R Y ≠ 0) :
    IsConn Y ∧ (X ∩ Y).Nonempty ∧ #Y ≤ 1 + 420 * assignedBodyCount N A σ ∧
      (∀ i < 3, σ i ⊆ Y) ∧ (∀ i < 3, (σ i).Nonempty → R - 1 ≤ assignedBodyCount N A σ) := by
  obtain ⟨x, hx, hx'⟩ := exists_of_assignedMean_ne_zero hy
  obtain ⟨T, ht, Λ, hΛ, rfl⟩ := exists_of_assignedPiece_ne_zero hx'
  let M := pieceMembers {x} σ (assignedTriple T) 3
  let U := fun i ↦ σ i ∪ assignedTriple T i
  let l := ∑ i ∈ range 3, #(components (U i))
  let q := assignedBodyCount N A σ
  obtain ⟨hu, hq⟩ := hg.assignedBody_clusters ht
  have hm : #M ≤ l + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1)
  have hl : #Λ ≤ l := (hg.assignedBody_linkings ht hc hx).2 Λ hΛ |>.trans
    (Nat.sub_le_iff_le_add.2 hm)
  have hs := (SimpleGraph.mem_linkings.1 hΛ).1
  have hroot : {x} ∈ M := mem_pieceMembers.2 (.inl rfl)
  refine ⟨hs.connected, ⟨x, mem_inter.2 ⟨hx, SimpleGraph.subset_linkedUnion hroot
    (mem_singleton_self _)⟩⟩, ?_, ?_, ?_⟩
  · have hmem : M.biUnion id ⊆ insert x ((range 3).biUnion U) := by
      intro y hy
      obtain ⟨P, hp, hy⟩ := mem_biUnion.1 hy
      rcases mem_pieceMembers.1 hp with rfl | ⟨i, hi, h⟩
      · exact mem_insert.2 (.inl (mem_singleton.1 hy))
      exact mem_insert.2 (.inr (mem_biUnion.2 ⟨i, mem_range.2 hi, subset_of_mem_components h hy⟩))
    have h₁ : #(M.biUnion id) ≤ q + 1 := (card_le_card hmem).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans_eq hu) 1))
    have h₂ : #(Λ.biUnion id) ≤ 419 * q := by
      calc
        _ ≤ ∑ L ∈ Λ, #L := card_biUnion_le
        _ ≤ ∑ _L ∈ Λ, (416 * R + 120) := sum_le_sum fun L hL ↦ by
          obtain ⟨_, _, _, _, he⟩ := hs.isLink L hL
          exact he.card_le
        _ = (416 * R + 120) * #Λ := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ (419 * (R - 1)) * l := Nat.mul_le_mul (by omega) hl
        _ ≤ 419 * q := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hq
    exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (by unfold q; omega))
  · intro i hi y hy
    have h : y ∈ U i := mem_union_left _ hy
    exact SimpleGraph.subset_linkedUnion (mem_pieceMembers.2 (.inr
      ⟨i, hi, mem_components.2 ⟨y, h, rfl⟩⟩)) (self_mem_component h)
  · intro i hi hne
    obtain ⟨y, hy⟩ := hne
    have hh : y ∈ U i := mem_union_left _ hy
    have hp : 1 ≤ l := (card_pos.2 (show (components (U i)).Nonempty from
      ⟨_, mem_components.2 ⟨y, hh, rfl⟩⟩)).trans_le
        (single_le_sum (f := fun j ↦ #(components (U j))) (fun _ _ ↦ Nat.zero_le _)
          (mem_range.2 hi))
    exact (Nat.le_mul_of_pos_right (R - 1) hp).trans hq

end AssignedBodyGeometry

end CoreLean.WilsonLoop.Cubes

end
