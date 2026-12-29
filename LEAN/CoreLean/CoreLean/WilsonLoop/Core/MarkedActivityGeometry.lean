module

public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.MarkedFamilies

/-!
# The geometry of the activity of a marked polymer — `eq:marked-activity-geometry`

The proof of the Core's `lem:marked-activity` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds
the activity `𝖧_{𝔊'}(M)` of a marked polymer `M` of `π_{n+1}` by a sum over the pairs `(𝐃, P)`
with `Z'₀ ⊆ M`, `Z₀ = Z₀(𝐃, P) ⊇ D = D^#(𝔊')`, and pays for the decay in the linear size
`d' = d_{n+1}(M; D')` of `M` relative to `D'`, the smallest union of cubes of `π_{n+1}` which
contains `D^{∼3}`.  Its geometric steps are:

* "The linear size of `M`", `eq:marked-activity-geometry`:
  `d' ≤ ⅔ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 410 #P + 3 #σ + 15 m_D`, `σ` the cubes of `M \ Z'₀` and
  `m_D` the number of the components of `D`;
* the count `#(Z₀) ≤ 2⁹ ∑_{Y ∈ 𝐃}(1 + d_n(Y)) + L⁴ #(D') + 32 #P` of "The sum";
* "each component `Mⁱ` of `M` contains cubes of `D'`" (for the members of a family of marked
  polymers; see below), which with `lem:contracted-geometry`(v)
  (`CubeGrid.card_le_linSizeRel_of_forall_components`) gives `#(M) ≤ 81 #(D') + 324 d'`; for the
  patched step, the count of the components of `M` which miss `D'` by the domains and the bonds
  of a pair.

This file proves them, for unions of cubes of nested grids and for the cube geometry
`FluctuationGeometry` of the data on a grid.

## Main statements

* `CubeGrid.linSizeRel_activityCentre_le_of_activityCentre_subset`: the general form of
  `eq:marked-activity-geometry`, for any union `M` of cubes (not necessarily connected), any
  `D ⊆ Z₀` and any family of connected sets, with the counts left as they are.
* `FluctuationGeometry.IsGridGeometry.linSizeRel_activityCentre_markedUnion_le`:
  `eq:marked-activity-geometry`, with the Core's constants, for `D' = (D^#)'₀`.
* `CubeGrid.card_le_card_activityCentre`: `#(X) ≤ L⁴ #(X'₀)`.
* `FluctuationGeometry.IsGridGeometry.card_pairUnion_le_add_card_activityCentre`:
  `#(Z₀) ≤ 2⁹ ∑_{Y ∈ 𝐃}(1 + d_n(Y)) + L⁴ #(D') + 2 #P`.
* `Cubes.IsMarkedPolymer.inter_biUnion_marksIn_nonempty`,
  `Cubes.IsMarkedFamily.inter_biUnion_marksIn_nonempty`: every component of a marked polymer meets
  the sets `D_G ⊆ M`, when every set `D_G` with cubes in `M` lies in `M`, as for the members of a
  family of marked polymers (`Cubes.IsMarkedFamily.subset_of_inter_nonempty`);
  `Cubes.not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty`: not for every marked polymer.
* `FluctuationGeometry.IsConnected.card_filter_components_disjoint_le`: at most `#𝐃 + #P`
  components of `M` miss `D'`, for a pair `(𝐃, P)` with `Z'₀ ⊆ M` every component of `M` meeting
  `Z'₀`: the patched "The sum" of `lem:marked-activity`.
* `FluctuationGeometry.IsProper.inter_activityCentre_nonempty`,
  `FluctuationGeometry.IsProper.inter_activityCentre_nonempty_of_isMarkedFamily`: every component
  of such a marked polymer `M` meets `D' = (D^#(𝔊(M)))'₀`.

## Implementation notes

* **`D'`** is `CubeGrid.activityCentre g G D`: `CubeGrid.activityCentre` is the smallest union of
  cubes of the coarser grid which contains `D^{∼3}` (`CubeGrid.activityCentre_subset_iff`).
* **The constants.**  The counts `eq:activity-sum-counts` give `#(Z₀ \ Y₀) ≤ 2 #P` on a grid where
  the Core has `32 #P`, so that the proof gives `50 #P` in the place of `410 #P`; the statement
  keeps the Core's `410`.  The step `(iii)` for `l = 3` gives `½ d_n(Z^c) + 10` for a component
  `Z^c` of `Z₀` without cubes of `D` (the Core: `⅔ d_n(Z^c) + 10`).
* **The components of `M` meet `D'`.**  The Core argues that "the components of a linked class are
  linked through sets `D_G ⊂ D`".  This uses that every set `D_G` with cubes in `M` lies in `M`,
  which holds for the marked polymers of `eq:marked-polymer-sum` (a set `D_G` has cubes only in
  the member `M` with `G ∈ 𝔊(M)`) but not for every union of cubes which is a single linked class:
  the hypothesis is explicit in `Cubes.IsMarkedPolymer.inter_biUnion_marksIn_nonempty`, and
  `Cubes.not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty` is a marked polymer of
  `(ℤ / 10 ℤ)⁴`, two cubes linked through a set `D_{G₁}` which is not inside it, whose second
  component misses the only set `D_{G₂} ⊆ M`.  The statement of `lem:marked-activity` is not
  shown false by it: the gap is in the step `W ≤ #(D') + d'` of its proof, which the summation
  `IsActivitySetting.norm_activity_pairSum_le_marked` patches with
  `IsConnected.card_filter_components_disjoint_le`.

## References

* Core, `lem:marked-activity` (its proof, "The linear size of `M`" and "The sum"),
  `eq:marked-activity-geometry`, `lem:contracted-geometry`, `lem:cube-count`,
  `lem:fluctuation-identity` (marked polymers), `eq:marked-polymer-sum`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### The linear size of a marked polymer relative to `D'` -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The linear size of a union `M` relative to `D'`** (Core, the proof of `lem:marked-activity`,
"The linear size of `M`", before the counts): for nested grids of the ratio `L ≥ 49`, a union `M`
of cubes of the coarser grid `G` (a marked polymer of `π_{n+1}`, not necessarily connected), a
union `Z₀` of cubes of `g` (`π_n`) with `Z'₀ ⊆ M`, a union `D ⊆ Z₀` of cubes, and connected sets
`A y ⊆ Z₀`, `y ∈ 𝒟`, with `Y₀ = ⋃_{y ∈ 𝒟} A y ∪ D`,
`d_G(M; D') ≤ ⅔ ∑_{y ∈ 𝒟} d_g(A y) + 2 #𝒟 + 2 m_D + 12 #(Z₀ \ Y₀) + 10 m_Z + 3 (m_Z - m_M) +
3 #σ`, where `m_D`, `m_Z` and `m_M` are the numbers of the components of `D`, `Z₀` and `M`, and
`σ` is the set of the cubes of `M \ Z'₀`.  With the counts `eq:activity-sum-counts` it gives
`eq:marked-activity-geometry`
(`FluctuationGeometry.IsGridGeometry.linSizeRel_activityCentre_markedUnion_le`). -/
theorem linSizeRel_activityCentre_le_of_activityCentre_subset (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {M : Finset G.Idx} {Z₀ D : Finset g.Idx}
    (hZ₀M : activityCentre g G Z₀ ⊆ M) (hDZ₀ : D ⊆ Z₀) {ι : Type*} (𝒟 : Finset ι)
    (A : ι → Finset g.Idx) (hA : ∀ y ∈ 𝒟, IsConn (A y)) (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀) :
    G.linSizeRel M (activityCentre g G D) ≤ 2 / 3 * ∑ y ∈ 𝒟, g.linSize (A y) + 2 * #𝒟 +
      2 * #(components D) + 12 * #(Z₀ \ (𝒟.biUnion A ∪ D)) + 10 * #(components Z₀) +
      3 * ((#(components Z₀) : ℝ) - #(components M)) + 3 * #(M \ activityCentre g G Z₀) := by
  -- `lem:contracted-geometry`(iv) for `M` and the sets `(Z^c)'_3`
  have h4 := linSizeRel_activityCentre_le_sum_components h hZ₀M hDZ₀
  -- `lem:contracted-geometry`(iii) for `l = 3`, with and without cubes of `D`
  have h3 : ∑ C ∈ components Z₀,
      G.linSizeRel (activityCentre g G C) (activityCentre g G (D ∩ C)) ≤
        2 / 3 * ∑ C ∈ components Z₀, g.linSizeRel C D + 10 * #(components Z₀) := by
    rw [mul_sum, mul_comm (10 : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun C hC ↦ ?_
    have hCc := isConn_of_mem_components hC
    rw [← linSizeRel_inter_right_self C D]
    rcases (D ∩ C).eq_empty_or_nonempty with hDC | hDC
    · rw [hDC, activityCentre_empty, linSizeRel_empty_right, linSizeRel_empty_right]
      linarith [linSize_activityCentre_le h hL hCc, linSize_nonneg (g := g) C]
    · linarith [linSizeRel_activityCentre_activityCentre_le h hL hCc inter_subset_right hDC]
  have hcomp := sum_linSizeRel_components_le 𝒟 A hA hAZ₀ hDZ₀
  linarith

variable (g G) in
/-- **`#(X) ≤ L⁴ #(X'₀)`**: `X ⊆ X'₀`, whose cubes contain `L⁴` cubes of `g` each (Core, the proof
of `lem:marked-activity`, "The sum": "`D ⊂ D'` consists of at most `L⁴ #(D')` cubes of
`π_n`"). -/
theorem card_le_card_activityCentre (h : g.side ∣ G.side) (X : Finset g.Idx) :
    #X ≤ #(activityCentre g G X) * (G.side / g.side) ^ 4 :=
  (card_le_card (subset_refine_activityCentre X)).trans_eq (card_refine h _)

end CubeGrid

/-! ### The components of a marked polymer -/

namespace Cubes

variable {m : ℕ} {𝔊 : Type*} [Fintype 𝔊] {D : 𝔊 → Finset (Fin 4 → ZMod m)}
  {M C : Finset (Fin 4 → ZMod m)}

/-- **Every component of a marked polymer meets the sets `D_G ⊆ M`** (Core, the proof of
`lem:marked-activity`, "The sum": "the components of a linked class being linked through sets
`D_G ⊂ D`"), when every set `D_G` with cubes in `M` lies in `M` and the sets `D_G` are nonempty:
a path in `M` from a cube of a component `C` to a cube of a set `D_G ⊆ M` leaves `C`, if at all,
along a set `D_{G'}` with cubes in `C`, and `D_{G'} ⊆ M`. -/
theorem IsMarkedPolymer.inter_biUnion_marksIn_nonempty (hM : IsMarkedPolymer D M)
    (hD : ∀ x, (D x ∩ M).Nonempty → D x ⊆ M) (hne : ∀ x, (D x).Nonempty)
    (hC : C ∈ components M) : (C ∩ (marksIn D M).biUnion D).Nonempty := by
  classical
  obtain ⟨c, hcM, rfl⟩ := mem_components.1 hC
  obtain ⟨x, hx⟩ := hM.2
  obtain ⟨d, hd⟩ := hne x
  have hreach := (SimpleGraph.connected_induce_iff_reachableIn.1 hM.1).2 c hcM d (hx hd)
  -- along a path from `c`, either the path stays in the component of `c` or this component meets
  -- a set `D_G ⊆ M`
  have key : ∀ b, (linkGraph D).ReachableIn (M : Set (Fin 4 → ZMod m)) c b →
      b ∈ component M c ∨ (component M c ∩ (marksIn D M).biUnion D).Nonempty := by
    intro b hb
    induction hb with
    | refl => exact Or.inl (self_mem_component hcM)
    | @tail b b' _ hbb' ih =>
      obtain ⟨hadj, hbM, hb'M⟩ := hbb'
      refine ih.elim (fun hb ↦ ?_) Or.inr
      rcases (SimpleGraph.sup_adj _ _ _ _).1 hadj with hw | hs
      · exact Or.inl (mem_component.2 ⟨hb'M, (mem_component.1 hb).2.tail ⟨hw, hbM, hb'M⟩⟩)
      · obtain ⟨-, y, hby, -⟩ := SimpleGraph.fromSets_adj.1 hs
        exact Or.inr ⟨b, mem_inter.2 ⟨hb, mem_biUnion.2
          ⟨y, mem_marksIn.2 (hD y ⟨b, mem_inter.2 ⟨hby, hbM⟩⟩), hby⟩⟩⟩
  exact (key d hreach).elim
    (fun hdc ↦ ⟨d, mem_inter.2 ⟨hdc, mem_biUnion.2 ⟨x, mem_marksIn.2 hx, hd⟩⟩⟩) id

variable {𝔐 : Finset (Finset (Fin 4 → ZMod m))}

/-- **A set `D_G` with a cube in a member `M` of a family of marked polymers lies in `M`** (Core,
the proof of `lem:fluctuation-identity`(iv): "a set `D_G` has cubes only in the member `M` with
`G ∈ 𝔊(M)`, members sharing no cube"). -/
theorem IsMarkedFamily.subset_of_inter_nonempty (h𝔐 : IsMarkedFamily D 𝔐) (hM : M ∈ 𝔐) {x : 𝔊}
    (hx : (D x ∩ M).Nonempty) : D x ⊆ M := by
  obtain ⟨M', ⟨hM', hxM'⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
  have hDM' := mem_marksIn.1 hxM'
  by_cases hMM' : M' = M
  · exact hMM' ▸ hDM'
  · obtain ⟨c, hc⟩ := hx
    exact absurd (mem_inter.1 hc).2 (disjoint_left.1
      (disjoint_coe.1 (h𝔐.pairwise_separated hM' hM hMM').disjoint) (hDM' (mem_inter.1 hc).1))

/-- **Every component of a member `M` of a family of marked polymers meets the sets `D_G ⊆ M`**
(Core, the proof of `lem:marked-activity`, "The sum"), the sets `D_G` being nonempty. -/
theorem IsMarkedFamily.inter_biUnion_marksIn_nonempty (h𝔐 : IsMarkedFamily D 𝔐)
    (hne : ∀ x, (D x).Nonempty) (hM : M ∈ 𝔐) (hC : C ∈ components M) :
    (C ∩ (marksIn D M).biUnion D).Nonempty :=
  (h𝔐.isMarkedPolymer M hM).inter_biUnion_marksIn_nonempty
    (fun _ ↦ h𝔐.subset_of_inter_nonempty hM) hne hC

/-! ### The hypothesis on the sets `D_G` cannot be dropped -/

/- The cubes `a = 0`, `b = 5 e₀` and `c = 2 e₀` of `(ℤ / 10 ℤ)⁴`. -/
def cxA : Fin 4 → ZMod 10 := 0
def cxB : Fin 4 → ZMod 10 := Pi.single 0 5
def cxC : Fin 4 → ZMod 10 := Pi.single 0 2

/-- **A marked polymer with a component which meets no set `D_G ⊆ M`**: the hypothesis of
`IsMarkedPolymer.inter_biUnion_marksIn_nonempty` that every set `D_G` with cubes in `M` lies in `M`
cannot be dropped, and the Core's "the components of a linked class being linked through sets
`D_G ⊂ D`" (the proof of `lem:marked-activity`, "The sum") fails for a marked polymer as defined
in `lem:fluctuation-identity`.  Take `M = {a, b}` with `a = 0` and `b = 5 e₀`, which share no
wall, `D_{G₁} = {a, b, c}` with `c = 2 e₀ ∉ M`, which links them, and `D_{G₂} = {a}`.  Then `M` is
a single linked class with `𝔊(M) = {G₂}`, and its component `{b}` misses `D_{G₂}`. -/
theorem not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty :
    ¬∀ (D : Fin 2 → Finset (Fin 4 → ZMod 10)) (M C : Finset (Fin 4 → ZMod 10)),
      IsMarkedPolymer D M → (∀ x, (D x).Nonempty) → C ∈ components M →
        (C ∩ (marksIn D M).biUnion D).Nonempty := by
  intro hall
  set D : Fin 2 → Finset (Fin 4 → ZMod 10) := ![{cxA, cxB, cxC}, {cxA}]
  set M : Finset (Fin 4 → ZMod 10) := {cxA, cxB}
  have hab : cxA ≠ cxB := by decide
  have hnadj : ¬(wallGraph (ZMod 10)).Adj cxB cxA := by
    rintro ⟨-, p, hp⟩
    revert hp
    decide +revert
  have hMD : M ⊆ D 0 := by decide
  have hM : IsMarkedPolymer D M := by
    refine ⟨SimpleGraph.connected_induce_iff_reachableIn.2 ⟨⟨cxA, by simp [M]⟩,
      fun u hu v hv ↦ ?_⟩, 1, by decide⟩
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.ReachableIn.refl u
    · exact Relation.ReflTransGen.single ⟨(SimpleGraph.sup_adj _ _ _ _).2 (Or.inr
        (SimpleGraph.fromSets_adj.2 ⟨huv, 0, hMD hu, hMD hv⟩)), hu, hv⟩
  -- the component of `b` is `{b}`: `a` does not share a wall with `b`
  have hlink : ∀ v, Linked M cxB v → v = cxB := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨hadj, -, hw⟩ := hst
      subst ih
      rcases mem_insert.1 hw with rfl | hw
      · exact absurd hadj hnadj
      · exact mem_singleton.1 hw
  obtain ⟨c, hc⟩ := hall D M (component M cxB) hM (by simp [Fin.forall_fin_two, D])
    (mem_components.2 ⟨cxB, by simp [M], rfl⟩)
  obtain ⟨hcC, hcU⟩ := mem_inter.1 hc
  obtain ⟨x, hx, hcx⟩ := mem_biUnion.1 hcU
  have hcB := hlink c (mem_component.1 hcC).2
  subst hcB
  fin_cases x
  · exact absurd (mem_marksIn.1 hx) (by decide)
  · exact absurd hcx (by decide)

end Cubes

/-! ### The cube geometry of the data on a grid -/

namespace FluctuationGeometry

open Cubes

variable {T ι 𝔊 : Type*} [Fintype 𝔊] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {M C : Finset G.Idx}

/-- **Every component of a marked polymer meets `D'`** (Core, the proof of `lem:marked-activity`,
"The sum": "each component `Mⁱ` of `M` contains cubes of `D'`"): for a proper geometry on a grid
`g` (`π_n`) nested in a grid `G` (`π_{n+1}`), a marked polymer `M` of `G`, linked by the sets
`D_G` on the coarser grid, every set `D_G` with cubes in `M` lying in `M`, `𝔊' = 𝔊(M)` and
`D = D^#(𝔊')`, every component of `M` meets `D'`. -/
theorem IsProper.inter_activityCentre_nonempty (hK : K.IsProper)
    (hM : IsMarkedPolymer (K.markedCover g G) M)
    (hD : ∀ x, (K.markedCover g G x ∩ M).Nonempty → K.markedCover g G x ⊆ M)
    (hC : C ∈ components M) :
    (C ∩ CubeGrid.activityCentre g G (K.markedUnion (marksIn (K.markedCover g G) M))).Nonempty := by
  obtain ⟨c, hc⟩ := hM.inter_biUnion_marksIn_nonempty hD hK.markedCover_nonempty hC
  obtain ⟨hcC, hcU⟩ := mem_inter.1 hc
  obtain ⟨x, hx, hcx⟩ := mem_biUnion.1 hcU
  exact ⟨c, mem_inter.2 ⟨hcC, CubeGrid.cover_mono
    ((markedCubes_subset_markedUnion hx).trans (subset_enlargeIter 3 _)) hcx⟩⟩

/-- **Every component of a member `M` of a family of marked polymers meets `D'`** (Core, the
proof of `lem:marked-activity`, "The sum"), `D = D^#(𝔊(M))`, for a proper geometry. -/
theorem IsProper.inter_activityCentre_nonempty_of_isMarkedFamily (hK : K.IsProper)
    {𝔐 : Finset (Finset G.Idx)} (h𝔐 : IsMarkedFamily (K.markedCover g G) 𝔐) (hM : M ∈ 𝔐)
    (hC : C ∈ components M) :
    (C ∩ CubeGrid.activityCentre g G (K.markedUnion (marksIn (K.markedCover g G) M))).Nonempty :=
  hK.inter_activityCentre_nonempty (h𝔐.isMarkedPolymer M hM)
    (fun _ ↦ h𝔐.subset_of_inter_nonempty hM) hC

/-- **The components of `M` which miss `D'` are reached by the domains and the bonds of a pair**
(the count of the patched "The sum" of `lem:marked-activity`): for a pair `(𝐃, P)` with
`Z'₀ ⊆ M`, `Z₀ = Z₀(𝐃, P)`, every component of `M` meeting `Z'₀`, at most `#𝐃 + #P` components of
`M` miss `D' = (D^#)'₀`.  A component which misses `D'` meets `Y'₀` for a domain `Y ∈ 𝐃` or the set
`(b)'₀` of the cubes of the ends of a bond `b ∈ P`, as `Z'₀` is the union of these sets and of `D'`;
each of them is connected (`IsConnected`, `lem:contracted-geometry`(iii)) and lies in `M`, so it
meets a single component of `M`.  The count is per bond, by the Core's "every bond of `Z₀` joins
two points of one component of `Z₀`" (the proof of `lem:fluctuation-identity`), where the Core's
counts in "The linear size of `M`" go by the ends of the bonds (`2 #P`). -/
theorem IsConnected.card_filter_components_disjoint_le (hK : K.IsConnected) (h : g.side ∣ G.side)
    {𝒟 : Finset ι} {B : Finset T}
    (hZ₀M : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) ⊆ M)
    (hmeet : ∀ C ∈ components M, (C ∩ CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)).Nonempty) :
    #{C ∈ components M | Disjoint C (CubeGrid.activityCentre g G (K.markedUnion univ))} ≤
      #𝒟 + #B := by
  classical
  set A := fun y ↦ CubeGrid.activityCentre g G (K.domainCubes y)
  set A' := fun b ↦ CubeGrid.activityCentre g G (K.endCubes b)
  have hcentre : CubeGrid.activityCentre g G (K.pairUnion 𝒟 B) =
      𝒟.biUnion A ∪ CubeGrid.activityCentre g G (K.markedUnion univ) ∪ B.biUnion A' := by
    rw [pairUnion, baseUnion, CubeGrid.activityCentre_union, CubeGrid.activityCentre_union,
      CubeGrid.activityCentre_biUnion, CubeGrid.activityCentre_biUnion]
  have hsub : ∀ X ⊆ K.pairUnion 𝒟 B, CubeGrid.activityCentre g G X ⊆ M :=
    fun X hX ↦ (CubeGrid.activityCentre_mono hX).trans hZ₀M
  calc #{C ∈ components M | Disjoint C (CubeGrid.activityCentre g G (K.markedUnion univ))}
      ≤ #({C ∈ components M | (C ∩ 𝒟.biUnion A).Nonempty} ∪
          {C ∈ components M | (C ∩ B.biUnion A').Nonempty}) := by
        refine card_le_card fun C hC ↦ ?_
        obtain ⟨hC, hCD⟩ := mem_filter.1 hC
        obtain ⟨c, hc⟩ := hmeet C hC
        obtain ⟨hcC, hc⟩ := mem_inter.1 hc
        rw [hcentre, mem_union, mem_union] at hc
        rcases hc with (hc | hc) | hc
        · exact mem_union_left _ (mem_filter.2 ⟨hC, c, mem_inter.2 ⟨hcC, hc⟩⟩)
        · exact absurd hc (disjoint_left.1 hCD hcC)
        · exact mem_union_right _ (mem_filter.2 ⟨hC, c, mem_inter.2 ⟨hcC, hc⟩⟩)
    _ ≤ _ := card_union_le _ _
    _ ≤ #𝒟 + #B := add_le_add
        (card_filter_components_inter_biUnion_le 𝒟
          (fun y _ ↦ (hK.isConn_domainCubes y).cover_enlargeIter h 3)
          fun y hy ↦ hsub _ ((subset_biUnion_of_mem _ hy).trans
            ((subset_union_left).trans (baseUnion_subset_pairUnion 𝒟 B))))
        (card_filter_components_inter_biUnion_le B
          (fun b _ ↦ (hK.isConn_endCubes b).cover_enlargeIter h 3)
          fun b hb ↦ hsub _ ((subset_biUnion_of_mem _ hb).trans subset_union_right))

namespace IsGridGeometry

variable (hK : IsGridGeometry g K)
include hK

/-- **The cubes of `Z₀(𝐃, P)` with marked factors** (Core, the proof of `lem:marked-activity`,
"The sum"): `#(Z₀) ≤ 2⁹ ∑_{Y ∈ 𝐃}(1 + d_n(Y)) + L⁴ #(D') + 2 #P`, `D' = (D^#)'₀`, by
`lem:cube-count` and `eq:activity-sum-counts` (the Core: `32 #P`). -/
theorem card_pairUnion_le_add_card_activityCentre (h : g.side ∣ G.side) (𝒟 : Finset ι)
    (B : Finset T) :
    (#(K.pairUnion 𝒟 B) : ℝ) ≤ 2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) +
      ((G.side / g.side : ℕ) : ℝ) ^ 4 * #(CubeGrid.activityCentre g G (K.markedUnion univ)) +
      2 * #B := by
  have hD : (#(K.markedUnion univ) : ℝ) ≤
      ((G.side / g.side : ℕ) : ℝ) ^ 4 * #(CubeGrid.activityCentre g G (K.markedUnion univ)) := by
    rw [mul_comm]
    exact_mod_cast CubeGrid.card_le_card_activityCentre g G h _
  linarith [hK.card_pairUnion_le_add_card_markedUnion 𝒟 B]

/-- **`eq:marked-activity-geometry`** (Core, the proof of `lem:marked-activity`, "The linear size
of `M`"): for data on a grid `g` (the Core's `π_n`), nested in a grid `G` (`π_{n+1}`) of the ratio
`L ≥ 49`, a union `M` of cubes of `G` (a marked polymer, not necessarily connected) and a pair
`(𝐃, P)` with `Z'₀ ⊆ M`, `Z₀ = Z₀(𝐃, P)`, and with `D = D^#`, `m_D` its number of components and
`D' = (D)'₀`,
`d_{n+1}(M; D') ≤ ⅔ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 410 #P + 3 #σ + 15 m_D`, `σ` the set of the cubes
of `M \ Z'₀`.  On a grid the proof gives `50` in the place of `410`
(`CubeGrid.linSizeRel_activityCentre_le_of_activityCentre_subset` and the counts).  For the data
with the marked factors of `𝔊' = 𝔊(M)` only, `D^# = D^#(𝔊')`. -/
theorem linSizeRel_activityCentre_markedUnion_le (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {M : Finset G.Idx} (𝒟 : Finset ι) (P : Finset T)
    (hZ₀M : CubeGrid.activityCentre g G (K.pairUnion 𝒟 P) ⊆ M) :
    G.linSizeRel M (CubeGrid.activityCentre g G (K.markedUnion univ)) ≤
      2 / 3 * ∑ y ∈ 𝒟, K.size y + 15 * #𝒟 + 410 * #P +
        3 * #(M \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 P)) +
        15 * #(components (K.markedUnion univ)) := by
  classical
  have hgeom := CubeGrid.linSizeRel_activityCentre_le_of_activityCentre_subset h hL hZ₀M
    (markedUnion_subset_pairUnion 𝒟 P) 𝒟 K.domainCubes (fun y _ ↦ hK.isConn_domainCubes y)
    fun y hy ↦ (domainCubes_subset_baseUnion hy).trans (baseUnion_subset_pairUnion 𝒟 P)
  have hY₀ : 𝒟.biUnion K.domainCubes ∪ K.markedUnion univ = K.baseUnion 𝒟 := rfl
  rw [hY₀] at hgeom
  have hcount₁ : (#(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) : ℝ) ≤ 2 * #P := by
    exact_mod_cast hK.card_pairUnion_sdiff_baseUnion_le 𝒟 P
  have hcount₂ : (#(components (K.pairUnion 𝒟 P)) : ℝ) ≤
      #𝒟 + #(components (K.markedUnion univ)) + 2 * #P := by
    exact_mod_cast hK.card_components_pairUnion_le 𝒟 P
  have hsize : ∑ y ∈ 𝒟, g.linSize (K.domainCubes y) ≤ ∑ y ∈ 𝒟, K.size y :=
    sum_le_sum fun y _ ↦ hK.linSize_domainCubes_le y
  have hM : (0 : ℝ) ≤ #(components M) := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  linarith

end IsGridGeometry

end FluctuationGeometry

end CoreLean.WilsonLoop
