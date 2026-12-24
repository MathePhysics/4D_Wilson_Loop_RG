/-
The connected components of a union of cubes of a grid (`def:localisation` of BALABAN_CORE.tex), as finite sets of cubes.

* `comp X c`: the component of the cube `c` in `X`; `comps X`: the components of `X`.
* `dRel X D = Σ_i d(X^i; D ∩ X^i)`, the linear size of a union `X` relative to `D`, the sum over the components `X^i` of `X`.
* `comps_union`: the components of the union of two sets which share neither a cube nor a wall.
-/
module

public import CoreLean.ContractedCoarse
public import CoreLean.ClusterGrid

@[expose] public section

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace Contracted.Grid

variable {g : Grid}

/-- `c'` is joined to `c` by cubes of `X`, consecutive ones with a common wall. -/
def Reach (X : Finset g.Idx) : g.Idx → g.Idx → Prop :=
  Relation.ReflTransGen fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ u ∈ X ∧ v ∈ X

lemma Reach.symm {X : Finset g.Idx} {a b : g.Idx} (h : Reach X a b) : Reach X b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single ⟨hs.1.symm, hs.2.2, hs.2.1⟩).trans ih

lemma Reach.mono {X Y : Finset g.Idx} (hXY : X ⊆ Y) {a b : g.Idx} (h : Reach X a b) : Reach Y a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail ⟨hs.1, hXY hs.2.1, hXY hs.2.2⟩

/-- The component of the cube `c` in `X`. -/
def comp (X : Finset g.Idx) (c : g.Idx) : Finset g.Idx := X.filter (Reach X c)

/-- **The connected components of `X`.** -/
def comps (X : Finset g.Idx) : Finset (Finset g.Idx) := X.image (comp X)

lemma comp_subset (X : Finset g.Idx) (c : g.Idx) : comp X c ⊆ X := Finset.filter_subset _ _

lemma mem_comp_self {X : Finset g.Idx} {c : g.Idx} (hc : c ∈ X) : c ∈ comp X c :=
  Finset.mem_filter.2 ⟨hc, Relation.ReflTransGen.refl⟩

lemma comp_eq {X : Finset g.Idx} {a b : g.Idx} (h : Reach X a b) : comp X b = comp X a :=
  Finset.filter_congr fun _ _ => ⟨fun h' => Relation.ReflTransGen.trans h h', fun h' => Relation.ReflTransGen.trans h.symm h'⟩

lemma reach_comp {X : Finset g.Idx} {c a b : g.Idx} (ha : a ∈ comp X c) (h : Reach X a b) :
    Reach (comp X c) a b ∧ b ∈ comp X c := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, ha⟩
  | tail _ hs ih =>
    have hb := Finset.mem_filter.2 ⟨hs.2.2, (Finset.mem_filter.1 ih.2).2.tail hs⟩
    exact ⟨ih.1.tail ⟨hs.1, ih.2, hb⟩, hb⟩

lemma conn_comp {X : Finset g.Idx} {c : g.Idx} (hc : c ∈ X) : g.Conn (comp X c) :=
  conn_iff.2 ⟨⟨c, mem_comp_self hc⟩, fun _ ha _ hb =>
    (reach_comp ha (Relation.ReflTransGen.trans (Finset.mem_filter.1 ha).2.symm (Finset.mem_filter.1 hb).2)).1⟩

lemma mem_comps {X C : Finset g.Idx} : C ∈ comps X ↔ ∃ c ∈ X, comp X c = C := Finset.mem_image

lemma comps_conn {X C : Finset g.Idx} (hC : C ∈ comps X) : g.Conn C := by
  obtain ⟨c, hc, rfl⟩ := mem_comps.1 hC; exact conn_comp hc

lemma comps_sub {X C : Finset g.Idx} (hC : C ∈ comps X) : C ⊆ X := by
  obtain ⟨c, hc, rfl⟩ := mem_comps.1 hC; exact comp_subset X c

lemma comp_mem_comps {X : Finset g.Idx} {c : g.Idx} (hc : c ∈ X) : comp X c ∈ comps X := mem_comps.2 ⟨c, hc, rfl⟩

lemma comps_eq {X C : Finset g.Idx} (hC : C ∈ comps X) {a : g.Idx} (ha : a ∈ C) : C = comp X a := by
  obtain ⟨c, hc, rfl⟩ := mem_comps.1 hC
  exact (comp_eq (Finset.mem_filter.1 ha).2).symm

lemma comps_disjoint {X C C' : Finset g.Idx} (hC : C ∈ comps X) (hC' : C' ∈ comps X) (h : C ≠ C') : Disjoint C C' :=
  Finset.disjoint_left.2 fun _ ha ha' => h ((comps_eq hC ha).trans (comps_eq hC' ha').symm)

lemma biUnion_comps (X : Finset g.Idx) : (comps X).biUnion id = X := by
  ext c
  refine ⟨fun h => ?_, fun h => Finset.mem_biUnion.2 ⟨_, comp_mem_comps h, mem_comp_self h⟩⟩
  obtain ⟨C, hC, hc⟩ := Finset.mem_biUnion.1 h
  exact comps_sub hC hc

/-- The sum over the components of the sums over their cubes. -/
lemma sum_comps {M : Type*} [AddCommMonoid M] (X : Finset g.Idx) (f : g.Idx → M) :
    ∑ C ∈ comps X, ∑ c ∈ C, f c = ∑ c ∈ X, f c := by
  conv_rhs => rw [← biUnion_comps X]
  exact (Finset.sum_biUnion (t := id) fun C hC C' hC' h => comps_disjoint hC hC' h).symm

lemma card_comps (X T : Finset g.Idx) (hT : T ⊆ X) : ∑ C ∈ comps X, ((T ∩ C).card : ℝ) = T.card := by
  have h : ∀ C : Finset g.Idx, ((T ∩ C).card : ℝ) = ∑ c ∈ C, if c ∈ T then (1 : ℝ) else 0 := fun C => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm, Finset.filter_mem_eq_inter]
  simp only [h]
  rw [sum_comps, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hT]

/-- A connected subset of `X` lies in the component of each of its cubes. -/
lemma conn_sub_comp {X Y : Finset g.Idx} (hY : g.Conn Y) (hYX : Y ⊆ X) {a : g.Idx} (ha : a ∈ Y) : Y ⊆ comp X a :=
  fun b hb => Finset.mem_filter.2 ⟨hYX hb, Reach.mono hYX ((conn_iff.1 hY).2 a ha b hb)⟩

lemma exists_comps {X Y : Finset g.Idx} (hY : g.Conn Y) (hYX : Y ⊆ X) : ∃ C ∈ comps X, Y ⊆ C := by
  obtain ⟨a, ha⟩ := Conn.nonempty hY
  exact ⟨_, comp_mem_comps (hYX ha), conn_sub_comp hY hYX ha⟩

/-- Two connected subsets of `X` which share a cube or a wall lie in the same component. -/
lemma comps_same {X Y Y' C : Finset g.Idx} (hY' : g.Conn Y') (hY'X : Y' ⊆ X) (hC : C ∈ comps X)
    (hYC : Y ⊆ C) (h : PolymerGrid.NotSim Y Y') : Y' ⊆ C := by
  obtain ⟨c, hc, c', hc', h⟩ := h
  have h1 : comp X c' = C := by
    rw [comps_eq hC (hYC hc)]
    rcases h with h | h
    · rw [h]
    · exact comp_eq (Relation.ReflTransGen.single ⟨h, comps_sub hC (hYC hc), hY'X hc'⟩)
  rw [← h1]
  exact conn_sub_comp hY' hY'X hc'

lemma comps_of_conn {X : Finset g.Idx} (hX : g.Conn X) : comps X = {X} := by
  have h : ∀ c ∈ X, comp X c = X := fun c hc =>
    Finset.Subset.antisymm (comp_subset X c) (conn_sub_comp hX (Finset.Subset.refl X) hc)
  ext C
  rw [Finset.mem_singleton, mem_comps]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact h c hc
  · rintro rfl
    obtain ⟨c, hc⟩ := Conn.nonempty hX
    exact ⟨c, hc, h c hc⟩

@[simp] lemma comps_empty : comps (∅ : Finset g.Idx) = ∅ := Finset.image_empty _

lemma comp_union_left {X Y : Finset g.Idx} (h : ¬ PolymerGrid.NotSim X Y) {a : g.Idx} (ha : a ∈ X) :
    comp (X ∪ Y) a = comp X a := by
  have key : ∀ b, Reach (X ∪ Y) a b → Reach X a b ∧ b ∈ X := fun b hb => by
    induction hb with
    | refl => exact ⟨Relation.ReflTransGen.refl, ha⟩
    | tail _ hs ih =>
      have hb : _ ∈ X := (Finset.mem_union.1 hs.2.2).resolve_right fun hY => h ⟨_, ih.2, _, hY, Or.inr hs.1⟩
      exact ⟨ih.1.tail ⟨hs.1, ih.2, hb⟩, hb⟩
  ext b
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have := key b (Finset.mem_filter.1 hb).2
    exact Finset.mem_filter.2 ⟨this.2, this.1⟩
  · have := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ this.1, this.2.mono Finset.subset_union_left⟩

/-- **The components of the union of two sets which share neither a cube nor a wall.** -/
lemma comps_union {X Y : Finset g.Idx} (h : ¬ PolymerGrid.NotSim X Y) : comps (X ∪ Y) = comps X ∪ comps Y := by
  have h' : ¬ PolymerGrid.NotSim Y X := fun hn => h (PolymerGrid.notSim_symm hn)
  unfold comps
  rw [Finset.image_union]
  congr 1
  · exact Finset.image_congr fun a ha => comp_union_left h ha
  · refine Finset.image_congr fun a ha => ?_
    show comp (X ∪ Y) a = comp Y a
    rw [Finset.union_comm]
    exact comp_union_left h' ha

/-- **The linear size of `X` relative to `D`** (`def:localisation`(iii)), the sum over the components of `X`. -/
def dRel (X D : Finset g.Idx) : ℝ := ∑ C ∈ comps X, g.d C (D ∩ C)

lemma dRel_nonneg (X D : Finset g.Idx) : 0 ≤ dRel X D := Finset.sum_nonneg fun C _ => d_nonneg C _

lemma dRel_conn {X : Finset g.Idx} (hX : g.Conn X) {D : Finset g.Idx} (hD : D ⊆ X) : dRel X D = g.d X D := by
  unfold dRel
  rw [comps_of_conn hX, Finset.sum_singleton, Finset.inter_eq_left.2 hD]

/-- `lem:contracted-geometry`(v), summed over the components. -/
theorem card_le_dRel {X D : Finset g.Idx} (hD : D ⊆ X) (hc : ∀ C ∈ comps X, (D ∩ C).Nonempty) :
    (X.card : ℝ) ≤ 81 * D.card + 324 * dRel X D := by
  rw [← card_comps X X (Finset.Subset.refl X), ← card_comps X D hD, Finset.mul_sum]
  unfold dRel
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C hC => ?_
  rw [Finset.inter_eq_right.2 (comps_sub hC)]
  exact contracted_v (comps_conn hC) Finset.inter_subset_right (hc C hC)

end Contracted.Grid
end CoreLean

end
