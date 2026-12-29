module

public import CoreLean.WilsonLoop.Core.DensityExpansion
public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.TouchConnectedParts

/-!
# The component of the region of large fields at a site — `def:density`(iv)

Core `def:density`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`) attaches the fields of a term
of the order `n` other than the Haar distributed ones to the connected components of the region
`Z_n` of large fields.  This file gives the component of `Z_n` at a site, and places connected
unions of cubes and bonds in the components.

## Main definitions

* `Label.compAt ℓ x`: the component of `Z_n` which contains the site `x` (empty off `Z_n`).
* `Label.touchingPart ℓ S`: the union of the components of `Z_n` which meet a set `S` of sites.
* `Label.bondComponent ℓ hj b`: the component of `Z_n` which a bond of `T^{(j)}`, `j ≤ n`, meets
  (empty for a bond with no end in `Z_n`).

## Main statements

For a label of the order `n`:

* `Label.compAt_mem_largeComponents_iff`, `Label.compAt_eq_empty_iff`: it is a component
  for `x ∈ Z_n`, and empty for the other sites;
* `Label.compAt_eq_iff`: it is the only component of `Z_n` which contains `x`; so two
  components with a common site are equal (`Label.eq_of_mem_unionSites_of_mem_largeComponents`);
* `Label.compAt_eq_of_isTouchConn`, `Label.existsUnique_mem_largeComponents_of_isTouchConn`
  and their forms `…_of_isConn` for connected unions: a touch-connected
  union of cubes of a finer grid in `Z_n` lies in exactly one component; so do the ends of a bond of
  `T^{(j)}`, `j ≤ n`, with both ends in `Z_n` (`Label.compAt_eq_of_mem_bondsWithin`);
* `Label.exists_mem_largeComponents_of_mem_bondsMeeting_Z`,
  `Label.eq_of_mem_bondsMeeting_largeComponents`: a bond of `T^{(j)}`, `j ≤ n`, with an end in
  `Z_n` meets exactly one component; `Label.not_disjoint_unionSites_of_mem_bondsMeeting`: a
  component and a part of `Z_n` which one bond meets have a common site;
* `Label.touchingPart_eq_biUnion`: `Label.touchingPart` is the union of the components of the sites;
  `Label.touchingPart_eq_iff`: it is a component iff the set meets this component and has no site in
  the others;
* `Label.bondComponent_eq_iff`, `Label.bondComponent_mem_largeComponents_iff`,
  `Label.bondComponent_eq_empty_iff`: `Label.bondComponent` is the component which the bond meets,
  and it is empty for a bond with no end in `Z_n`;
* `Label.exists_mem_largeComponents_of_notMem_haarBonds`: a bond which is not Haar distributed
  meets a component.

## Implementation notes

* The components of `Z_n` are those of `Label.largeComponents`: the cubes of a component are joined
  by chains in which consecutive cubes touch (`Cubes.touchComponents`; Core,
  `def:component-weight`(ii)).  The Core is not consistent here: `def:density`(iv) speaks of the
  connected components of `Z_n`, and `def:localisation`(i) calls a union connected when its cubes
  are joined by chains of cubes which share a wall.  We follow `def:component-weight`(ii), whose
  `Z_{n+1}` is the region of large fields of the next label (a tentative entry of the deviation
  ledger).  A connected union of cubes lies in one component either way
  (`Label.compAt_eq_of_isConn`), and the two ends of a bond lie in cells which share a wall.
* `Label.touchingPart` is `SimpleGraph.touchingPart` in the graph of the touching cubes, read at
  sites.  It is a union, and so needs no choice of a site of `S`: when the sites of `S` in `Z_n` lie
  in one component, as for a bond or a component of `Z_j`, `j ≤ n`, it is that component
  (`Label.touchingPart_eq_iff`).
* `Cubes.component_eq_iff` and `Cubes.component_eq_empty` belong next to `Cubes.component_eq_of_mem`
  in `Core/LinearSize.lean`; they are kept here because of the downstream count of that file.

## References

* Core, `def:density`(iv), `def:localisation`(i), `def:step-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The component of a cube -/

namespace Cubes

variable {m : ℕ} {X Y : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}

/-- The component of a cube which is not in the union is empty. -/
theorem component_eq_empty (h : c ∉ X) : component X c = ∅ :=
  eq_empty_of_forall_notMem fun _ hd ↦ h ((mem_component.1 hd).2.symm.mem (mem_component.1 hd).1)

/-- **A component is the component of a cube iff it contains the cube.** -/
theorem component_eq_iff (hY : Y ∈ components X) : component X c = Y ↔ c ∈ Y := by
  obtain ⟨d, hd, rfl⟩ := mem_components.1 hY
  refine ⟨fun h ↦ ?_, component_eq_of_mem⟩
  have hdc : d ∈ component X c := h ▸ self_mem_component hd
  exact h ▸ self_mem_component ((mem_component.1 hdc).2.symm.mem (mem_component.1 hdc).1)

/-- **The cubes of a part which is connected through walls have the same component** of cubes
touching. -/
theorem IsConn.touchComponent_eq [NeZero m] (hY : IsConn Y) (h : Y ⊆ X) {d : Fin 4 → ZMod m}
    (hc : c ∈ Y) (hd : d ∈ Y) : touchComponent X c = touchComponent X d :=
  touchComponent_eq_of_mem (mem_touchComponent.2 ⟨h hc, Relation.ReflTransGen.mono
    (fun _ _ hab ↦ ⟨touch_of_adj hab.1, h hab.2.1, h hab.2.2⟩) _ _ (hY.linked hd hc)⟩)

end Cubes

/-! ### The component of a site -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The component of `Z_n` which contains the site `x`** (Core, `def:density`(iv)), as a union of
cubes of `π_n`; it is empty for `x ∉ Z_n`. -/
noncomputable def compAt (x : Site C.size) : Finset (C.pi n ℓ.ord_le).Idx :=
  touchComponent (ℓ.largeCubes n ℓ.ord_le) ((C.pi n ℓ.ord_le).cubeOf x)

variable {ℓ}

/-- The cube of a site of `Z_n` is a cube of `Z_n`. -/
theorem cubeOf_mem_largeCubes {x : Site C.size} (hx : x ∈ ℓ.Z n) :
    (C.pi n ℓ.ord_le).cubeOf x ∈ ℓ.largeCubes n ℓ.ord_le :=
  mem_largeCubes _ |>.2 ((ℓ.isUnion_Z le_rfl) x hx)

/-- The cube of `π_n` which contains a site `x` is in `Z_n` iff `x` is. -/
theorem cubeOf_mem_largeCubes_iff {x : Site C.size} :
    (C.pi n ℓ.ord_le).cubeOf x ∈ ℓ.largeCubes n ℓ.ord_le ↔ x ∈ ℓ.Z n :=
  ⟨fun h ↦ (mem_largeCubes _).1 h (mem_sites.2 rfl), cubeOf_mem_largeCubes⟩

/-- **The component of a site of `Z_n` is a component of `Z_n`.** -/
theorem compAt_mem_largeComponents {x : Site C.size} (hx : x ∈ ℓ.Z n) :
    ℓ.compAt x ∈ ℓ.largeComponents :=
  mem_touchComponents.2 ⟨_, cubeOf_mem_largeCubes hx, rfl⟩

/-- **A site of `Z_n` lies in its component.** -/
theorem mem_unionSites_compAt {x : Site C.size} (hx : x ∈ ℓ.Z n) :
    x ∈ (C.pi n ℓ.ord_le).unionSites (ℓ.compAt x) :=
  mem_unionSites.2 (self_mem_touchComponent (cubeOf_mem_largeCubes hx))

/-- **The component of a site is empty iff the site is not in `Z_n`.** -/
theorem compAt_eq_empty_iff {x : Site C.size} : ℓ.compAt x = ∅ ↔ x ∉ ℓ.Z n :=
  ⟨fun h hx ↦ (nonempty_of_mem_largeComponents (compAt_mem_largeComponents hx)).ne_empty h,
    fun h ↦ touchComponent_eq_empty (mt cubeOf_mem_largeCubes_iff.1 h)⟩

/-- **The component of a site is a component of `Z_n` iff the site is in `Z_n`.** -/
theorem compAt_mem_largeComponents_iff {x : Site C.size} :
    ℓ.compAt x ∈ ℓ.largeComponents ↔ x ∈ ℓ.Z n :=
  ⟨fun h ↦ not_not.1 fun hx ↦
    (nonempty_of_mem_largeComponents h).ne_empty (compAt_eq_empty_iff.2 hx),
    compAt_mem_largeComponents⟩

/-- **A component of `Z_n` is the component of a site iff it contains the site**
(`Cubes.touchComponent_eq_iff`). -/
theorem compAt_eq_iff {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents)
    {x : Site C.size} : ℓ.compAt x = X ↔ x ∈ (C.pi n ℓ.ord_le).unionSites X :=
  (touchComponent_eq_iff hX).trans mem_unionSites.symm

/-- Two components of `Z_n` which contain a common site are equal. -/
theorem eq_of_mem_unionSites_of_mem_largeComponents {X Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) (hY : Y ∈ ℓ.largeComponents) {x : Site C.size}
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) : X = Y :=
  ((compAt_eq_iff hX).2 hxX).symm.trans ((compAt_eq_iff hY).2 hxY)

/-- **A component of `Z_n` is touch-connected** (`Cubes.isTouchConn_of_mem_touchComponents`). -/
theorem isTouchConn_of_mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) : IsTouchConn X :=
  isTouchConn_of_mem_touchComponents hX

/-- **A touch-connected union of cubes of a finer grid in `Z_n` lies in one component of `Z_n`**:
its cover by cubes of `π_n` is touch-connected (`Cubes.IsTouchConn.cover`). -/
theorem compAt_eq_of_isTouchConn {g : CubeGrid C.size} (hg : g.side ∣ (C.pi n ℓ.ord_le).side)
    {Y : Finset g.Idx} (hY : IsTouchConn Y) (hYZ : g.unionSites Y ⊆ ℓ.Z n) {x y : Site C.size}
    (hx : x ∈ g.unionSites Y) (hy : y ∈ g.unionSites Y) : ℓ.compAt x = ℓ.compAt y := by
  have hsub : cover g (C.pi n ℓ.ord_le) Y ⊆ ℓ.largeCubes n ℓ.ord_le := by
    rw [cover_subset_iff_unionSites hg, largeCubes, (ℓ.isUnion_Z le_rfl).unionSites_inner]
    exact hYZ
  have hmem {z : Site C.size} (hz : z ∈ g.unionSites Y) :
      (C.pi n ℓ.ord_le).cubeOf z ∈ cover g (C.pi n ℓ.ord_le) Y :=
    mem_unionSites.1 (unionSites_subset_cover hg Y hz)
  exact (touchComponent_eq_of_mem
    ((hY.cover hg).subset_touchComponent hsub (hmem hx) (hmem hy))).symm

/-- **A connected union of cubes of a finer grid in `Z_n` lies in one component of `Z_n`**
(`compAt_eq_of_isTouchConn`). -/
theorem compAt_eq_of_isConn {g : CubeGrid C.size} (hg : g.side ∣ (C.pi n ℓ.ord_le).side)
    {Y : Finset g.Idx} (hY : IsConn Y) (hYZ : g.unionSites Y ⊆ ℓ.Z n) {x y : Site C.size}
    (hx : x ∈ g.unionSites Y) (hy : y ∈ g.unionSites Y) : ℓ.compAt x = ℓ.compAt y :=
  compAt_eq_of_isTouchConn hg hY.isTouchConn hYZ hx hy

/-- **A touch-connected union of cubes of a finer grid in `Z_n` lies in exactly one component of
`Z_n`** (`compAt_eq_of_isTouchConn`). -/
theorem existsUnique_mem_largeComponents_of_isTouchConn {g : CubeGrid C.size}
    (hg : g.side ∣ (C.pi n ℓ.ord_le).side) {Y : Finset g.Idx} (hY : IsTouchConn Y)
    (hYZ : g.unionSites Y ⊆ ℓ.Z n) :
    ∃! X, X ∈ ℓ.largeComponents ∧ g.unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨x, hx⟩ := unionSites_nonempty.2 hY.nonempty
  have hX := compAt_mem_largeComponents (hYZ hx)
  exact ⟨_, ⟨hX, fun y hy ↦
      (compAt_eq_iff hX).1 (compAt_eq_of_isTouchConn hg hY hYZ hy hx)⟩,
    fun X' hX' ↦ ((compAt_eq_iff hX'.1).2 (hX'.2 hx)).symm⟩

/-- **A connected union of cubes of a finer grid in `Z_n` lies in exactly one component of `Z_n`**
(`existsUnique_mem_largeComponents_of_isTouchConn`). -/
theorem existsUnique_mem_largeComponents_of_isConn {g : CubeGrid C.size}
    (hg : g.side ∣ (C.pi n ℓ.ord_le).side) {Y : Finset g.Idx} (hY : IsConn Y)
    (hYZ : g.unionSites Y ⊆ ℓ.Z n) :
    ∃! X, X ∈ ℓ.largeComponents ∧ g.unionSites Y ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  existsUnique_mem_largeComponents_of_isTouchConn hg hY.isTouchConn hYZ

/-- **The centres of a cube of a finer grid and of its neighbour in a direction, both in `Z_n`, lie
in one component of `Z_n`**: the two cubes share a wall. -/
theorem compAt_centre_add_unit {g : CubeGrid C.size} (hg : g.side ∣ (C.pi n ℓ.ord_le).side)
    {c : g.Idx} {μ : Fin 4} (h₁ : g.centre c ∈ ℓ.Z n) (h₂ : g.centre (c + unit _ μ) ∈ ℓ.Z n) :
    ℓ.compAt (g.centre (c + unit _ μ)) = ℓ.compAt (g.centre c) := by
  have hZ : g.IsUnion (ℓ.Z n) := (ℓ.isUnion_Z le_rfl).of_dvd hg
  refine compAt_eq_of_isConn hg (isConn_pair_add_unit c μ) (fun x hx ↦ ?_)
    (mem_unionSites.2 (by simp)) (mem_unionSites.2 (by simp))
  rcases mem_insert.1 (mem_unionSites.1 hx) with h | h
  · exact (hZ.centre_mem_iff _).1 h₁ (mem_sites.2 h)
  · exact (hZ.centre_mem_iff _).1 h₂ (mem_sites.2 (mem_singleton.1 h))

/-- **The ends of a bond of `T^{(j)}`, `j ≤ n`, with both ends in `Z_n` lie in one component of
`Z_n`** (`compAt_centre_add_unit`). -/
theorem compAt_eq_of_mem_bondsWithin {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j (hj.trans ℓ.ord_le) (ℓ.Z n)) :
    ℓ.compAt ((C.cells j (hj.trans ℓ.ord_le)).centre (b.2 + unit _ b.1)) =
      ℓ.compAt ((C.cells j (hj.trans ℓ.ord_le)).centre b.2) :=
  compAt_centre_add_unit (C.grid_side_dvd _ _ (by omega)) (Scales.mem_bondsWithin.1 hb).1
    (Scales.mem_bondsWithin.1 hb).2

/-- **A bond with both ends in `Z_n` which meets a component has both ends in it.** -/
theorem mem_bondsWithin_unionSites_of_mem_largeComponents {j : ℕ} (hj : j ≤ n)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents)
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ C.bondsWithin j (hj.trans ℓ.ord_le) (ℓ.Z n))
    (hbX : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∈ C.bondsWithin j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) := by
  have h := compAt_eq_of_mem_bondsWithin hj hb
  rw [Scales.mem_bondsMeeting, ← compAt_eq_iff hX, ← compAt_eq_iff hX, h, or_self]
    at hbX
  rw [Scales.mem_bondsWithin, ← compAt_eq_iff hX, ← compAt_eq_iff hX, h, and_self]
  exact hbX

/-- **A bond with an end in `Z_n` meets a component of `Z_n`**, since the components cover `Z_n`
(`exists_mem_largeComponents_of_mem_Z`). -/
theorem exists_mem_largeComponents_of_mem_bondsMeeting_Z {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ C.bondsMeeting j hj (ℓ.Z n)) :
    ∃ X ∈ ℓ.largeComponents, b ∈ C.bondsMeeting j hj ((C.pi n ℓ.ord_le).unionSites X) := by
  rcases Scales.mem_bondsMeeting.1 hb with h | h <;>
    obtain ⟨X, hX, h⟩ := ℓ.exists_mem_largeComponents_of_mem_Z h
  exacts [⟨X, hX, Scales.mem_bondsMeeting.2 (.inl h)⟩, ⟨X, hX, Scales.mem_bondsMeeting.2 (.inr h)⟩]

/-- **A component of `Z_n` and a part `T` of `Z_n` which one bond of `T^{(j)}`, `j ≤ n`, meets have
a common site**: if the bond has an end in each, both ends are in `Z_n`, and
`mem_bondsWithin_unionSites_of_mem_largeComponents` applies. -/
theorem not_disjoint_unionSites_of_mem_bondsMeeting {j : ℕ} (hj : j ≤ n)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {T : Finset (Site C.size)}
    (hT : T ⊆ ℓ.Z n) {b : Fin 4 × Site (C.cellNum j)}
    (hbX : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X))
    (hbT : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) T) :
    ¬Disjoint ((C.pi n ℓ.ord_le).unionSites X) T := by
  have hin (hb : b ∈ C.bondsWithin j (hj.trans ℓ.ord_le) (ℓ.Z n)) :=
    Scales.mem_bondsWithin.1 (mem_bondsWithin_unionSites_of_mem_largeComponents hj hX hb hbX)
  have hXZ := unionSites_subset_Z_of_mem_largeComponents hX
  refine not_disjoint_iff.2 ?_
  rcases Scales.mem_bondsMeeting.1 hbX with h | h <;>
    rcases Scales.mem_bondsMeeting.1 hbT with h' | h'
  exacts [⟨_, h, h'⟩, ⟨_, (hin (Scales.mem_bondsWithin.2 ⟨hXZ h, hT h'⟩)).2, h'⟩,
    ⟨_, (hin (Scales.mem_bondsWithin.2 ⟨hT h', hXZ h⟩)).1, h'⟩, ⟨_, h, h'⟩]

/-- **A bond of `T^{(j)}`, `j ≤ n`, meets at most one component of `Z_n`**
(`not_disjoint_unionSites_of_mem_bondsMeeting`). -/
theorem eq_of_mem_bondsMeeting_largeComponents {j : ℕ} (hj : j ≤ n)
    {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) (hY : Y ∈ ℓ.largeComponents)
    {b : Fin 4 × Site (C.cellNum j)}
    (hbX : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X))
    (hbY : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y)) : X = Y := by
  obtain ⟨x, h, h'⟩ := not_disjoint_iff.1 (not_disjoint_unionSites_of_mem_bondsMeeting hj hX
    (unionSites_subset_Z_of_mem_largeComponents hY) hbX hbY)
  exact eq_of_mem_unionSites_of_mem_largeComponents hX hY h h'

/-- **A bond of `T^{(n)}` which is not Haar distributed meets a component of `Z_n`** (Core,
`def:density`(iv)), the only one which it meets (`eq_of_mem_bondsMeeting_largeComponents`).  So it
is a bond of one component (`Label.componentBonds`). -/
theorem exists_mem_largeComponents_of_notMem_haarBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ ℓ.haarBonds) :
    ∃ Y ∈ ℓ.largeComponents, b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y) :=
  exists_mem_largeComponents_of_mem_bondsMeeting_Z (mem_bondsMeeting_Z_of_notMem_haarBonds hb)

/-! ### The component of a bond and of a connected union of cubes -/

variable (ℓ) in
/-- **The union of the components of `Z_n` which meet a set `S` of sites** (Core,
`def:density`(iv)), as a union of cubes of `π_n`: the part of the cubes of `Z_n`, in the graph of
the touching cubes, which touches the cubes containing a site of `S` (`SimpleGraph.touchingPart`).
If the sites of `S` in `Z_n` lie in one component, it is that component (`touchingPart_eq_iff`). -/
noncomputable def touchingPart (S : Finset (Site C.size)) : Finset (C.pi n ℓ.ord_le).Idx :=
  (touchGraph _).touchingPart (ℓ.largeCubes n ℓ.ord_le) (S.image (C.pi n ℓ.ord_le).cubeOf)

section TouchingPart

variable {S S' : Finset (Site C.size)}

/-- The part of `Z_n` touching a set of sites is the union of the components of its sites. -/
theorem touchingPart_eq_biUnion : ℓ.touchingPart S = S.biUnion ℓ.compAt := by
  ext d
  simp only [touchingPart, SimpleGraph.mem_touchingPart, ← touchComponent_eq_part,
    not_disjoint_iff, mem_image, mem_biUnion, compAt]
  constructor
  · rintro ⟨hd, _, ha, x, hx, rfl⟩
    exact ⟨x, hx, touchComponent_eq_of_mem ha ▸ self_mem_touchComponent hd⟩
  · rintro ⟨x, hx, h⟩
    have hc : (C.pi n ℓ.ord_le).cubeOf x ∈ ℓ.largeCubes n ℓ.ord_le :=
      not_not.1 fun hc ↦ by simp [touchComponent_eq_empty hc] at h
    exact ⟨touchComponent_subset _ _ h, _,
      touchComponent_eq_of_mem h ▸ self_mem_touchComponent hc, x, hx, rfl⟩

/-- The part touching `S` grows with `S`. -/
theorem touchingPart_mono (h : S ⊆ S') : ℓ.touchingPart S ⊆ ℓ.touchingPart S' :=
  SimpleGraph.touchingPart_mono (image_subset_image h)

/-- The part touching `S ∪ S'` is the union of the parts touching `S` and `S'`. -/
theorem touchingPart_union : ℓ.touchingPart (S ∪ S') = ℓ.touchingPart S ∪ ℓ.touchingPart S' := by
  rw [touchingPart, image_union, SimpleGraph.touchingPart_union]
  rfl

/-- **Nothing of `Z_n` touches `S` iff `S` has no site in `Z_n`.** -/
theorem touchingPart_eq_empty_iff : ℓ.touchingPart S = ∅ ↔ Disjoint S (ℓ.Z n) := by
  rw [touchingPart, SimpleGraph.touchingPart_eq_empty_iff, disjoint_right, forall_mem_image,
    disjoint_left]
  exact forall₂_congr fun _ _ ↦ not_congr cubeOf_mem_largeCubes_iff

/-- **A component of `Z_n` is the part touching a set of sites iff the set meets it and the sites of
the set in `Z_n` lie in it.** -/
theorem touchingPart_eq_iff {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) :
    ℓ.touchingPart S = X ↔ (∃ x ∈ S, x ∈ (C.pi n ℓ.ord_le).unionSites X) ∧
      ∀ x ∈ S, x ∈ ℓ.Z n → x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  rw [touchingPart_eq_biUnion]
  refine ⟨fun h ↦ ?_, fun ⟨⟨x, hx, hxX⟩, hS⟩ ↦ subset_antisymm (biUnion_subset.2 fun y hy ↦ ?_)
    (((compAt_eq_iff hX).2 hxX).symm.subset.trans (subset_biUnion_of_mem _ hx))⟩
  · have key : ∀ x ∈ S, x ∈ ℓ.Z n → x ∈ (C.pi n ℓ.ord_le).unionSites X := fun x hx hxZ ↦
      unionSites_mono (h ▸ subset_biUnion_of_mem ℓ.compAt hx) (mem_unionSites_compAt hxZ)
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents hX
    obtain ⟨x, hx, hcx⟩ := mem_biUnion.1 (h ▸ hc)
    exact ⟨⟨x, hx, key x hx (not_not.1 fun h' ↦ by simp [compAt_eq_empty_iff.2 h'] at hcx)⟩,
      key⟩
  · by_cases hyZ : y ∈ ℓ.Z n
    · exact ((compAt_eq_iff hX).2 (hS y hy hyZ)).subset
    · exact (compAt_eq_empty_iff.2 hyZ).subset.trans (empty_subset _)

end TouchingPart

variable (ℓ) in
/-- **The component of `Z_n` which a bond of `T^{(j)}` meets** (Core, `def:density`(iv)), for
`j ≤ n`: the union of the components of its two ends, which are the same component if both ends are
in `Z_n`; it is empty if no end is.  See `bondComponent_eq_iff`. -/
noncomputable def bondComponent {j : ℕ} (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j)) :
    Finset (C.pi n ℓ.ord_le).Idx :=
  ℓ.touchingPart {(C.cells j hj).centre b.2, (C.cells j hj).centre (b.2 + unit _ b.1)}

/-- **A component of `Z_n` is the component of a bond of `T^{(j)}`, `j ≤ n`, iff the bond meets
it.** -/
theorem bondComponent_eq_iff {j : ℕ} (hj : j ≤ n) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) {b : Fin 4 × Site (C.cellNum j)} :
    ℓ.bondComponent (hj.trans ℓ.ord_le) b = X ↔
      b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) := by
  rw [bondComponent, touchingPart_eq_iff hX]
  refine ⟨fun ⟨⟨x, hx, hxX⟩, _⟩ ↦ Scales.mem_bondsMeeting.2 ?_, fun hb ↦ ⟨?_, fun x hx hxZ ↦ ?_⟩⟩
  · rcases mem_insert.1 hx with rfl | hx
    exacts [.inl hxX, .inr (mem_singleton.1 hx ▸ hxX)]
  · rcases Scales.mem_bondsMeeting.1 hb with h | h
    exacts [⟨_, by simp, h⟩, ⟨_, by simp, h⟩]
  · rw [eq_of_mem_bondsMeeting_largeComponents hj hX (compAt_mem_largeComponents hxZ) hb
      (Scales.mem_bondsMeeting.2 ?_)]
    · exact mem_unionSites_compAt hxZ
    · rcases mem_insert.1 hx with rfl | hx
      · exact .inl (mem_unionSites_compAt hxZ)
      · rw [← mem_singleton.1 hx]
        exact .inr (mem_unionSites_compAt hxZ)

/-- **The component of a bond with an end in `Z_n` is a component of `Z_n`.** -/
theorem bondComponent_mem_largeComponents {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) (ℓ.Z n)) :
    ℓ.bondComponent (hj.trans ℓ.ord_le) b ∈ ℓ.largeComponents := by
  obtain ⟨X, hX, hbX⟩ := exists_mem_largeComponents_of_mem_bondsMeeting_Z hb
  rwa [(bondComponent_eq_iff hj hX).2 hbX]

/-- **The component of a bond is empty iff the bond has no end in `Z_n`.** -/
theorem bondComponent_eq_empty_iff {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)} :
    ℓ.bondComponent hj b = ∅ ↔ b ∉ C.bondsMeeting j hj (ℓ.Z n) := by
  simp [bondComponent, touchingPart_eq_empty_iff, Scales.mem_bondsMeeting]

/-- **The component of a bond is a component of `Z_n` iff the bond has an end in `Z_n`.** -/
theorem bondComponent_mem_largeComponents_iff {j : ℕ} (hj : j ≤ n)
    {b : Fin 4 × Site (C.cellNum j)} :
    ℓ.bondComponent (hj.trans ℓ.ord_le) b ∈ ℓ.largeComponents ↔
      b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) (ℓ.Z n) :=
  ⟨fun h ↦ not_not.1 fun hb ↦
    (nonempty_of_mem_largeComponents h).ne_empty ((bondComponent_eq_empty_iff _).2 hb),
    bondComponent_mem_largeComponents hj⟩

end Label

end WilsonLoop

end CoreLean
