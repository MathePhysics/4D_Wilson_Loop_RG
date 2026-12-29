module

public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.ConditionedActivities
public import CoreLean.WilsonLoop.Core.ResummedTermUnion
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# The pairs `(Z, Z₀)` of a union of separated parts — `lem:fluctuation-identity`(iii)

The proof of the Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`)
splits the activity `𝖧(Z) = Σ_{Z₀} 𝖧(Z, Z₀)` of `def:fluctuation-activities`(v) over the linked
classes `Cⁱ` of `Z`: "let `Zⁱ₀` be the union of the components of `Z₀` in `Cⁱ`, each of which lies
in one component of `Z` by the second fact; `Zⁱ₀` is nonempty, because every component of `Z`
contains a component of `Z'₀`, and `Z₀ = ⋃ᵢ Zⁱ₀` and `Z'₀ = ⋃ᵢ (Zⁱ₀)'` with `(Zⁱ₀)' ⊂ Cⁱ`.
Conversely every family of nonempty unions `Zⁱ₀ ⊂ Cⁱ` for which `Cⁱ` is as in
`def:fluctuation-activities`(v) arises in this way."  This file proves this for two parts
`Z = Z₁ ∪ Z₂` of the coarser grid which share no cube and no wall, on the grids alone, and the
"second fact" for the domains and the bonds of a cube geometry whose domains and bonds are
connected.

## Main definitions

* `CubeGrid.centredPart g G Z₀ X`: the cubes `q` of `Z₀` whose centre `{q}'` lies in `X`; for
  `Z'₀ ⊆ Z₁ ∪ Z₂` these are the Core's `Z¹₀`, `Z²₀`.

## Main statements

* `CubeGrid.isConn_activityCentre`: the centre `Z'₀` of a connected union is connected.
* `IsActivityPair.union`, `IsActivityPair.centredPart`, `sum_activityPairs_union`: **the pairs of
  `Z₁ ∪ Z₂` are the unions of the pairs of `Z₁` and of `Z₂`**, as an identity of sums.
* `activity_union_of_activityTerm`: **`𝖧(Z₁ ∪ Z₂) = J(𝖧₁(Z₁), 𝖧₂(Z₂))`** for any families
  `f(Z₀; ·)` whose terms `𝖧(Z, Z₀)` factorise.
* `Cubes.componentsMeet_iff_wallGraph`: for `Y ⊆ X`, `Cubes.ComponentsMeet X Y` is
  `SimpleGraph.ComponentsMeet` in the graph of the walls (`Cubes.ComponentsMeet.wallGraph`: the
  forward direction holds without `Y ⊆ X`).
* `IsActivityPair.exists_activityCentre_singleton_subset`: a cube of a separated part of `Z` is
  linked in the part to the centre of a cube of `Z₀` centred in the part.
* `FluctuationGeometry.IsConnected.isSeparated`: unions of cubes centred in separated parts are
  separated for a connected geometry (`FluctuationGeometry.IsConnected`,
  `Core/ActivitySumGeometry.lean`; `FluctuationGeometry.IsSeparated`): the Core's second fact.

## Implementation notes

* **The grids are nested**, `g.side ∣ G.side`, so that the centre `{q}'` of a cube is a connected
  union of cubes of `G` (`CubeGrid.IsConn.cover`).  Every cube `q` of a union `Z₀` with
  `Z'₀ ⊆ Z₁ ∪ Z₂` then has its centre in one of the parts, and the Core's `Zⁱ₀`, the union of the
  components of `Z₀` in `Cⁱ`, is `CubeGrid.centredPart g G Z₀ Zᵢ`.
* **The parts are separated in the graph of the walls** (`SimpleGraph.Separated`): this is what
  the unions of linked classes of `Z` are (`Cubes.separated_of_mem_parts_linkedClasses`), and the
  only property of them which the pairs use.

## References

* Core, `lem:fluctuation-identity`(iii) (the proof, "Two facts on components" and "(iii)"),
  `def:fluctuation-activities`(iii),(v).
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The centres of the cubes -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **`Z'₀` is the union of the centres `{q}'` of the cubes `q` of `Z₀`.** -/
theorem mem_activityCentre_iff_exists_singleton {Z₀ : Finset g.Idx} {c : G.Idx} :
    c ∈ activityCentre g G Z₀ ↔ ∃ q ∈ Z₀, c ∈ activityCentre g G {q} := by
  have h := activityCentre_biUnion g G Z₀ singleton
  rw [biUnion_singleton_eq_self] at h
  rw [h, mem_biUnion]

/-- The cubes of `G` which contain a cube of `Z₀` lie in `Z'₀`. -/
theorem cover_subset_activityCentre (Z₀ : Finset g.Idx) : cover g G Z₀ ⊆ activityCentre g G Z₀ :=
  cover_mono (Cubes.subset_enlargeIter 3 Z₀)

/-- The cube of `G` which contains `q` lies in `{q}'`. -/
theorem parent_mem_activityCentre_singleton (q : g.Idx) :
    parent g G q ∈ activityCentre g G {q} :=
  cover_subset_activityCentre {q} (mem_cover.2 ⟨q, mem_singleton_self q, rfl⟩)

/-- The centre `{q}'` of a cube is nonempty: it contains the cube of `G` which contains `q`. -/
theorem activityCentre_singleton_nonempty (q : g.Idx) : (activityCentre g G {q}).Nonempty :=
  ⟨_, parent_mem_activityCentre_singleton q⟩

/-- **The centre `Z'₀` is nonempty iff `Z₀` is**: it contains the cubes of `G` which contain a
cube of `Z₀`, and `∅' = ∅`. -/
theorem activityCentre_nonempty_iff {Z₀ : Finset g.Idx} :
    (activityCentre g G Z₀).Nonempty ↔ Z₀.Nonempty := by
  refine ⟨fun h ↦ nonempty_iff_ne_empty.2 ?_, fun h ↦
    (h.image _).mono (cover_subset_activityCentre Z₀)⟩
  rintro rfl
  simp [activityCentre, cover, Function.iterate_fixed Cubes.enlarge_empty, Cubes.enlargeIter] at h

/-- **The centre `Z'₀` of a connected union of cubes is connected**, for nested grids. -/
theorem isConn_activityCentre (hg : g.side ∣ G.side) {Z₀ : Finset g.Idx} (h : Cubes.IsConn Z₀) :
    Cubes.IsConn (activityCentre g G Z₀) :=
  h.cover_enlargeIter hg 3

variable {X Y : Finset G.Idx}

/-- **The centre of a connected union in two separated parts lies in one of them**, for nested
grids. -/
theorem activityCentre_subset_or_subset (hg : g.side ∣ G.side)
    (hXY : (wallGraph (ZMod G.num)).Separated (X : Set G.Idx) Y) {W : Finset g.Idx}
    (hW : Cubes.IsConn W) (h : activityCentre g G W ⊆ X ∪ Y) :
    activityCentre g G W ⊆ X ∨ activityCentre g G W ⊆ Y := by
  simpa only [coe_subset] using
    hXY.subset_or_subset (isConn_activityCentre hg hW) (by simpa only [← coe_union, coe_subset])

/-- A cube whose centre lies in `X` is not centred in a part disjoint from `X`. -/
theorem not_activityCentre_singleton_subset (hXY : Disjoint X Y) {q : g.Idx}
    (hX : activityCentre g G {q} ⊆ X) : ¬activityCentre g G {q} ⊆ Y := fun hY ↦ by
  obtain ⟨c, hc⟩ := activityCentre_singleton_nonempty (G := G) q
  exact disjoint_left.1 hXY (hX hc) (hY hc)

variable (g G) in
/-- **The cubes of `Z₀` centred in `X`** (Core, the proof of `lem:fluctuation-identity`(iii): "let
`Zⁱ₀` be the union of the components of `Z₀` in `Cⁱ`"): the cubes `q` of `Z₀` whose centre `{q}'`
lies in `X`.  For `Z'₀` in a union of separated parts every cube of `Z₀` is centred in one of them
(`centredPart_union_centredPart`). -/
def centredPart (Z₀ : Finset g.Idx) (X : Finset G.Idx) : Finset g.Idx :=
  {q ∈ Z₀ | activityCentre g G {q} ⊆ X}

variable {Z₀ a b : Finset g.Idx} {q : g.Idx}

theorem mem_centredPart : q ∈ centredPart g G Z₀ X ↔ q ∈ Z₀ ∧ activityCentre g G {q} ⊆ X :=
  mem_filter

theorem centredPart_subset : centredPart g G Z₀ X ⊆ Z₀ :=
  filter_subset _ _

/-- The centre of the cubes of `Z₀` centred in `X` lies in `X`. -/
theorem activityCentre_centredPart_subset : activityCentre g G (centredPart g G Z₀ X) ⊆ X :=
  fun _ hc ↦ by
    obtain ⟨q, hq, hc⟩ := mem_activityCentre_iff_exists_singleton.1 hc
    exact (mem_centredPart.1 hq).2 hc

/-- **For `Z'₀ ⊆ X ∪ Y` with `X`, `Y` separated, every cube of `Z₀` is centred in `X` or in `Y`**
(Core, the proof of `lem:fluctuation-identity`(iii): "`Z₀ = ⋃ᵢ Zⁱ₀`"). -/
theorem centredPart_union_centredPart (hg : g.side ∣ G.side)
    (hXY : (wallGraph (ZMod G.num)).Separated (X : Set G.Idx) Y)
    (h : activityCentre g G Z₀ ⊆ X ∪ Y) : centredPart g G Z₀ X ∪ centredPart g G Z₀ Y = Z₀ := by
  refine (union_subset centredPart_subset centredPart_subset).antisymm fun q hq ↦ ?_
  rcases activityCentre_subset_or_subset hg hXY (Cubes.isConn_singleton q)
    ((activityCentre_mono (singleton_subset_iff.2 hq)).trans h) with hX | hY
  exacts [mem_union_left _ (mem_centredPart.2 ⟨hq, hX⟩),
    mem_union_right _ (mem_centredPart.2 ⟨hq, hY⟩)]

/-- **A union of cubes centred in `X` and one centred in a disjoint `Y` are recovered from their
union** (Core, the proof of `lem:fluctuation-identity`(iii): "conversely every family of nonempty
unions `Zⁱ₀ ⊂ Cⁱ` arises in this way"). -/
theorem centredPart_union_of_subset (hXY : Disjoint X Y) (ha : activityCentre g G a ⊆ X)
    (hb : activityCentre g G b ⊆ Y) : centredPart g G (a ∪ b) X = a := by
  ext q
  simp only [mem_centredPart, mem_union]
  refine ⟨fun ⟨hq, hqX⟩ ↦ hq.resolve_right fun hqb ↦ not_activityCentre_singleton_subset hXY hqX
    ((activityCentre_mono (singleton_subset_iff.2 hqb)).trans hb), fun hq ↦
    ⟨Or.inl hq, (activityCentre_mono (singleton_subset_iff.2 hq)).trans ha⟩⟩

/-- **A connected union of cubes of `a ∪ b`, `a` and `b` centred in separated parts, lies in `a` or
in `b`.** -/
theorem subset_or_subset_of_activityCentre_subset (hg : g.side ∣ G.side)
    (hXY : (wallGraph (ZMod G.num)).Separated (X : Set G.Idx) Y)
    (ha : activityCentre g G a ⊆ X) (hb : activityCentre g G b ⊆ Y)
    {W : Finset g.Idx} (hW : Cubes.IsConn W) (hWab : W ⊆ a ∪ b) : W ⊆ a ∨ W ⊆ b := by
  have hd := disjoint_coe.1 hXY.disjoint
  have hWZ : activityCentre g G W ⊆ X ∪ Y :=
    (activityCentre_mono hWab).trans (activityCentre_union a b ▸ union_subset_union ha hb)
  -- a cube of `W` in the other part would have its centre in both parts
  have hq : ∀ {U V : Finset G.Idx} {c d : Finset g.Idx}, Disjoint U V →
      activityCentre g G W ⊆ U → activityCentre g G d ⊆ V → W ⊆ c ∪ d →
      W ⊆ c := fun hUV hWU hdV hWcd q hqW ↦ (mem_union.1 (hWcd hqW)).resolve_right fun hqd ↦
    not_activityCentre_singleton_subset hUV
      ((activityCentre_mono (singleton_subset_iff.2 hqW)).trans hWU)
      ((activityCentre_mono (singleton_subset_iff.2 hqd)).trans hdV)
  exact (activityCentre_subset_or_subset hg hXY hW hWZ).imp (fun h ↦ hq hd h hb hWab)
    fun h ↦ hq hd.symm h ha (union_comm a b ▸ hWab)

/-- **A union `W` of cubes whose cubes of `G` lie in `X` has no cube centred in a part disjoint
from `X`**, for instance a set `D_G` (Core, the proof of `lem:fluctuation-identity`(iii): "a set
`D_G ⊂ Z₀` lies in one linked class `Cⁱ`"). -/
theorem disjoint_of_cover_subset_of_activityCentre_subset {W : Finset g.Idx}
    (hW : cover g G W ⊆ X) (hXY : Disjoint X Y) (hb : activityCentre g G b ⊆ Y) : Disjoint W b :=
  disjoint_left.2 fun q hqW hqb ↦ disjoint_left.1 hXY (hW (mem_cover.2 ⟨q, hqW, rfl⟩))
    (hb (activityCentre_mono (singleton_subset_iff.2 hqb)
      (parent_mem_activityCentre_singleton q)))

end CubeGrid

/-! ### The pairs of the empty union -/

section Empty

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- The union `Z` of a pair `(Z, Z₀)` is nonempty: it contains the centre `Z'₀ ≠ ∅`. -/
theorem IsActivityPair.nonempty_left {Z : Finset G.Idx} {Z₀ : Finset g.Idx}
    (h : IsActivityPair g G Z Z₀) : Z.Nonempty :=
  (CubeGrid.activityCentre_nonempty_iff.2 h.nonempty).mono h.activityCentre_subset

/-- **The empty union has no pairs** `(∅, Z₀)`. -/
@[simp]
theorem activityPairs_empty : activityPairs g G ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ (mem_activityPairs.1 h).nonempty_left.ne_empty rfl

/-- **`𝖧(∅) = 0`**: the empty union has no pairs (Core, `def:fluctuation-activities`(v), where
the activities are those of the nonempty unions). -/
@[simp]
theorem activity_empty (f : Finset g.Idx → (G.Idx → ℂ) → E') : activity g G f ∅ = 0 :=
  activity_eq_zero fun _ h ↦ absurd h.nonempty_left (by simp)

end Empty

/-! ### The pairs `(Z, Z₀)` of a union of separated parts -/

namespace Cubes

variable {N : ℕ} {X X' Y Y' : Finset (Fin 4 → ZMod N)}

/-- **`Cubes.ComponentsMeet` in the graph of the walls**: for `Y ⊆ X`, every component of `X`
contains a component of `Y` (Core, `def:fluctuation-activities`(v)) iff every component of `X`
meets `Y` (`SimpleGraph.ComponentsMeet`). -/
theorem componentsMeet_iff_wallGraph (hYX : Y ⊆ X) :
    ComponentsMeet X Y ↔ (wallGraph (ZMod N)).ComponentsMeet X Y := by
  rw [ComponentsMeet, components_eq_parts_componentsIn, components_eq_parts_componentsIn,
    SimpleGraph.componentsMeet_iff_exists_subset hYX]

/-- **`Cubes.ComponentsMeet` gives `SimpleGraph.ComponentsMeet` in the graph of the walls**, without
`Y ⊆ X`: a component of `X` which contains a component of `Y` meets `Y`. -/
theorem ComponentsMeet.wallGraph (h : ComponentsMeet X Y) :
    (wallGraph (ZMod N)).ComponentsMeet X Y := by
  rw [ComponentsMeet, components_eq_parts_componentsIn, components_eq_parts_componentsIn] at h
  exact SimpleGraph.componentsMeet_of_forall_exists_subset h

/-- **Every component of `X ∪ X'` contains one of `Y ∪ Y'`** if every component of `X` contains one
of `Y ⊆ X` and every component of `X'` one of `Y' ⊆ X'`. -/
theorem ComponentsMeet.union (h : ComponentsMeet X Y) (h' : ComponentsMeet X' Y') (hY : Y ⊆ X)
    (hY' : Y' ⊆ X') : ComponentsMeet (X ∪ X') (Y ∪ Y') := by
  refine (componentsMeet_iff (union_subset_union hY hY')).2 fun c hc ↦ ?_
  rcases mem_union.1 hc with hc | hc
  · obtain ⟨c', hc', hl⟩ := (componentsMeet_iff hY).1 h c hc
    exact ⟨c', mem_union_left _ hc', hl.mono subset_union_left⟩
  · obtain ⟨c', hc', hl⟩ := (componentsMeet_iff hY').1 h' c hc
    exact ⟨c', mem_union_right _ hc', hl.mono subset_union_right⟩

/-- A chain of cubes of `X ∪ X'`, `X` and `X'` separated, which starts in `X` stays in `X`. -/
theorem Linked.of_union_of_separated {c c' : Fin 4 → ZMod N} (h : Linked (X ∪ X') c c')
    (hX : (wallGraph (ZMod N)).Separated (X : Set (Fin 4 → ZMod N)) X') (hc : c ∈ X) :
    Linked X c c' :=
  (ReachableIn.mono (Γ := wallGraph (ZMod N)) h le_rfl
    (coe_union X X').subset).of_union_of_separated hX hc

end Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z₁ Z₂ : Finset G.Idx} {Z₀ a b : Finset g.Idx}

/-- **A cube of a part `X` of `X ∪ Y` is linked in `X` to the centre of a cube of `Z₀` centred in
`X`**, for a pair `(X ∪ Y, Z₀)`, `X` and `Y` separated, and nested grids (Core, the proof of
`lem:fluctuation-identity`(iii): "every component of `Z` contains a component of `Z'₀`", and the
centres of the cubes of `Z₀` are connected): a cube `c ∈ X` is linked in `X ∪ Y`, hence in `X`, to a
cube `c'` of `Z'₀`, which lies in the centre `{q}'` of a cube `q` of `Z₀`; `{q}'` is connected, lies
in `X ∪ Y` and contains `c' ∈ X`, so it lies in `X`. -/
theorem IsActivityPair.exists_activityCentre_singleton_subset (hg : g.side ∣ G.side)
    {X Y : Finset G.Idx} (hXY : (wallGraph (ZMod G.num)).Separated (X : Set G.Idx) Y)
    (h : IsActivityPair g G (X ∪ Y) Z₀) {c : G.Idx} (hc : c ∈ X) :
    ∃ q ∈ Z₀, CubeGrid.activityCentre g G {q} ⊆ X ∧
      ∃ c' ∈ CubeGrid.activityCentre g G {q}, Cubes.Linked X c c' := by
  obtain ⟨c', hc', hl⟩ :=
    (Cubes.componentsMeet_iff h.activityCentre_subset).1 h.componentsMeet c (mem_union_left _ hc)
  have hlX := hl.of_union_of_separated hXY hc
  obtain ⟨q, hq, hcq⟩ := CubeGrid.mem_activityCentre_iff_exists_singleton.1 hc'
  refine ⟨q, hq, ?_, c', hcq, hlX⟩
  exact (CubeGrid.activityCentre_subset_or_subset hg hXY (Cubes.isConn_singleton q)
    ((CubeGrid.activityCentre_mono (singleton_subset_iff.2 hq)).trans
      h.activityCentre_subset)).resolve_right
    fun hY ↦ disjoint_left.1 (disjoint_coe.1 hXY.disjoint) (hlX.mem hc) (hY hcq)

/-- **A union of pairs of two parts is a pair of their union** (Core, the proof of
`lem:fluctuation-identity`(iii)). -/
theorem IsActivityPair.union (ha : IsActivityPair g G Z₁ a) (hb : IsActivityPair g G Z₂ b) :
    IsActivityPair g G (Z₁ ∪ Z₂) (a ∪ b) := by
  refine ⟨ha.nonempty.mono subset_union_left, ?_, ?_⟩ <;> rw [CubeGrid.activityCentre_union]
  · exact union_subset_union ha.activityCentre_subset hb.activityCentre_subset
  · exact ha.componentsMeet.union hb.componentsMeet ha.activityCentre_subset
      hb.activityCentre_subset

/-- **The cubes of a pair of `Z₁ ∪ Z₂` centred in `Z₁` form a pair of `Z₁`**, for separated parts,
`Z₁` nonempty and nested grids (Core, the proof of `lem:fluctuation-identity`(iii): "`Zⁱ₀` is
nonempty, because every component of `Z` contains a component of `Z'₀`"). -/
theorem IsActivityPair.centredPart (hg : g.side ∣ G.side)
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂) (hZ₁ : Z₁.Nonempty)
    (h : IsActivityPair g G (Z₁ ∪ Z₂) Z₀) :
    IsActivityPair g G Z₁ (CubeGrid.centredPart g G Z₀ Z₁) := by
  have key : ∀ c ∈ Z₁, ∃ c' ∈ CubeGrid.activityCentre g G (CubeGrid.centredPart g G Z₀ Z₁),
      Cubes.Linked Z₁ c c' := fun c hc ↦ by
    obtain ⟨q, hq, hq₁, c', hcq, hl⟩ := h.exists_activityCentre_singleton_subset hg hZ hc
    exact ⟨c', CubeGrid.activityCentre_mono
      (singleton_subset_iff.2 (CubeGrid.mem_centredPart.2 ⟨hq, hq₁⟩)) hcq, hl⟩
  obtain ⟨c, hc⟩ := hZ₁
  obtain ⟨c', hc', -⟩ := key c hc
  obtain ⟨q, hq, -⟩ := CubeGrid.mem_activityCentre_iff_exists_singleton.1 hc'
  exact ⟨⟨q, hq⟩, CubeGrid.activityCentre_centredPart_subset,
    (Cubes.componentsMeet_iff CubeGrid.activityCentre_centredPart_subset).2 key⟩

/-- **The pairs of `Z₁ ∪ Z₂` are the unions of the pairs of `Z₁` and of `Z₂`** (Core, the proof of
`lem:fluctuation-identity`(iii): "summing over `Z₀`, that is, over the families `(Zⁱ₀)`"), as an
identity of sums, for nonempty separated parts and nested grids: `Z₀ ↦ (Z¹₀, Z²₀)`, the cubes of
`Z₀` centred in each part, is a bijection from the pairs of the union onto the pairs of pairs of
the parts, with the inverse `(Z¹₀, Z²₀) ↦ Z¹₀ ∪ Z²₀`. -/
theorem sum_activityPairs_union (hg : g.side ∣ G.side)
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂) (hZ₁ : Z₁.Nonempty)
    (hZ₂ : Z₂.Nonempty) {M : Type*} [AddCommMonoid M] (φ : Finset g.Idx → M) :
    ∑ Z₀ ∈ activityPairs g G (Z₁ ∪ Z₂), φ Z₀ =
      ∑ a ∈ activityPairs g G Z₁, ∑ b ∈ activityPairs g G Z₂, φ (a ∪ b) := by
  have hd := disjoint_coe.1 hZ.disjoint
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p ↦ p.1 ∪ p.2)
    (fun Z₀ ↦ (CubeGrid.centredPart g G Z₀ Z₁, CubeGrid.centredPart g G Z₀ Z₂)) ?_ ?_ ?_ ?_
    fun _ _ ↦ rfl
  · rintro ⟨a, b⟩ hp
    simp only [mem_product, mem_activityPairs] at hp ⊢
    exact hp.1.union hp.2
  · intro Z₀ hZ₀
    simp only [mem_product, mem_activityPairs] at hZ₀ ⊢
    exact ⟨hZ₀.centredPart hg hZ hZ₁, (union_comm Z₁ Z₂ ▸ hZ₀).centredPart hg hZ.symm hZ₂⟩
  · rintro ⟨a, b⟩ hp
    simp only [mem_product, mem_activityPairs] at hp
    refine Prod.ext (CubeGrid.centredPart_union_of_subset hd hp.1.activityCentre_subset
      hp.2.activityCentre_subset) ?_
    simpa only [union_comm a b] using
      CubeGrid.centredPart_union_of_subset hd.symm hp.2.activityCentre_subset
        hp.1.activityCentre_subset
  · intro Z₀ hZ₀
    rw [mem_activityPairs] at hZ₀
    exact CubeGrid.centredPart_union_centredPart hg hZ hZ₀.activityCentre_subset

/-- **`𝖧(Z₁ ∪ Z₂) = J(𝖧₁(Z₁), 𝖧₂(Z₂))` from the factorisation of the terms** (Core, the proof of
`lem:fluctuation-identity`(iii)): for nonempty parts `Z₁`, `Z₂` which share no cube and no wall,
nested grids, families `f`, `f₁`, `f₂` of functions of the parameters and a continuous bilinear
`J`, if `𝖧(Z₁ ∪ Z₂, Z¹₀ ∪ Z²₀) = J(𝖧₁(Z₁, Z¹₀), 𝖧₂(Z₂, Z²₀))` for all pairs `(Zᵢ, Zⁱ₀)`, then
`𝖧(Z₁ ∪ Z₂) = J(𝖧₁(Z₁), 𝖧₂(Z₂))`. -/
theorem activity_union_of_activityTerm {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (J : E₁ →L[ℂ] E₂ →L[ℂ] E) (hg : g.side ∣ G.side)
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂) (hZ₁ : Z₁.Nonempty)
    (hZ₂ : Z₂.Nonempty) {f : Finset g.Idx → (G.Idx → ℂ) → E}
    {f₁ : Finset g.Idx → (G.Idx → ℂ) → E₁} {f₂ : Finset g.Idx → (G.Idx → ℂ) → E₂}
    (h : ∀ a b, IsActivityPair g G Z₁ a → IsActivityPair g G Z₂ b →
      activityTerm g G f (Z₁ ∪ Z₂) (a ∪ b) =
        J (activityTerm g G f₁ Z₁ a) (activityTerm g G f₂ Z₂ b)) :
    activity g G f (Z₁ ∪ Z₂) = J (activity g G f₁ Z₁) (activity g G f₂ Z₂) := by
  rw [activity_def, sum_activityPairs_union hg hZ hZ₁ hZ₂, activity_def, activity_def]
  rw [map_sum J, sum_apply]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [map_sum]
  exact sum_congr rfl fun b hb ↦ h a b (mem_activityPairs.1 ha) (mem_activityPairs.1 hb)

/-! ### The second fact on components -/

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} {K : FluctuationGeometry T ι 𝔊 g.Idx}

/-- **Unions of cubes centred in separated parts are separated** in a connected geometry (Core,
the second fact of the proof of `lem:fluctuation-identity`: "a domain `Y ∈ 𝐃` is connected and
lies in one `Zⁱ₀`, a bond of `P` has both ends in one `Zⁱ₀`"), for nested grids. -/
theorem IsConnected.isSeparated (hK : K.IsConnected) (hg : g.side ∣ G.side)
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂)
    (ha : CubeGrid.activityCentre g G a ⊆ Z₁) (hb : CubeGrid.activityCentre g G b ⊆ Z₂) :
    K.IsSeparated a b where
  disjoint := disjoint_left.2 fun _ hqa hqb ↦ CubeGrid.not_activityCentre_singleton_subset
    (disjoint_coe.1 hZ.disjoint)
    ((CubeGrid.activityCentre_mono (singleton_subset_iff.2 hqa)).trans ha)
    ((CubeGrid.activityCentre_mono (singleton_subset_iff.2 hqb)).trans hb)
  domainCubes_subset y :=
    CubeGrid.subset_or_subset_of_activityCentre_subset hg hZ ha hb (hK.isConn_domainCubes y)
  endCubes_subset b' :=
    CubeGrid.subset_or_subset_of_activityCentre_subset hg hZ ha hb (hK.isConn_endCubes b')

end FluctuationGeometry

end CoreLean.WilsonLoop
