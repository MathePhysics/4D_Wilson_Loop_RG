module

public import CoreLean.ContractedCoarse
public import CoreLean.WilsonLoop.Core.Localisation

@[expose] public section

/-!
# Connected components and the linear size of a union of cubes

`CoreLean` formalises the grids of the torus as real cubes (`CoreLean.Contracted.Grid`,
`ContractedGrid.lean`), with the touching relation, the enlargement `tilde`, connectedness, and
the linear size `d(X; D)` of `eq:contracted-size` (Core, `def:localisation`(iii)),
together with `lem:cube-count` and `lem:contracted-geometry`.  This file connects the
combinatorial definitions of `CoreLean.WilsonLoop.Core.Localisation` with them and completes the
definition of the linear size for unions which are not connected.

## The definition of the Core

`def:localisation`(iii): for a connected union `X` of cubes of a grid of side `s` and a
union `D ⊆ X` of cubes, `d(X; D) = s⁻¹ inf |G \ D|`, the infimum over the finite unions `G ⊆ X` of
segments and points which meet every cube of `X` and for which `G ∪ D` is connected; for a union
`X` with the connected components `X^i`, `d(X; D) = ∑_i d(X^i; D ∩ X^i)`; and `d(X) = d(X; ∅)`.

`CoreLean.Contracted.Grid.d` is the infimum for one union, which is the Core's `d(X; D)` when `X`
is connected.  For a union which is not connected, `G ∪ D` can still be connected (for instance
through a corner common to two cubes which share no wall), so the sum over the components is not
the infimum over the whole union; `CoreLean.WilsonLoop.CubeGrid.linSizeRel` is the sum over the
components, as in the Core.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.idxGrid`: a `CoreLean.Contracted.Grid` with the cube indices
  `(ℤ / m ℤ)⁴`, used to transport the touching relation and connectedness.
* `CoreLean.WilsonLoop.Cubes.component`, `CoreLean.WilsonLoop.Cubes.components`: the connected
  components of a union of cubes, for the relation of sharing a wall.
* `CoreLean.WilsonLoop.CubeGrid.toContracted`: a grid of cubes on the fine lattice as a grid of
  the torus `(ℝ / n ℤ)⁴` (in units of the fine spacing).
* `CoreLean.WilsonLoop.CubeGrid.linSizeRel`, `CoreLean.WilsonLoop.CubeGrid.linSize`: `d(X; D)` and
  `d(X)`.

## Main results

* `CoreLean.WilsonLoop.Cubes.touch_iff_grid_touch`, `CoreLean.WilsonLoop.Cubes.enlarge_eq_tilde`:
  the two descriptions of touching cubes and of `X^∼` agree, so that touching cubes have a point
  in common (`CoreLean.Contracted.Grid.touch_inter`) and cubes which do not touch are at a
  distance of at least the side (`CoreLean.Contracted.Grid.far_of_not_touch`).
* `CoreLean.WilsonLoop.Cubes.IsConn.enlarge`, `CoreLean.WilsonLoop.Cubes.IsConn.enlargeIter`:
  enlargements of connected unions are connected.
* `CoreLean.WilsonLoop.Cubes.isConn_component`, `CoreLean.WilsonLoop.Cubes.biUnion_components`,
  `CoreLean.WilsonLoop.Cubes.components_eq_singleton`: the components are connected, cover the
  union, and a connected union is its only component.
* `CoreLean.WilsonLoop.CubeGrid.linSizeRel_of_isConn`: for a connected union the linear size is
  the infimum `CoreLean.Contracted.Grid.d` of `CoreLean`; `CubeGrid.linSize_eq_size`: it is then
  upstream's `CoreLean.size` of `lem:cube-count`.
* `CoreLean.Contracted.Grid.d_congr_grid`: the linear size of a grid depends only on the side of its
  cubes and their number per direction.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- A grid of the torus with the cube indices `(ℤ / m ℤ)⁴`: the side `1` on the torus
`(ℝ / m ℤ)⁴`.  The touching relation and connectedness of `CoreLean.Contracted.Grid` depend only
on the indices. -/
abbrev idxGrid (m : ℕ) [NeZero m] : Contracted.Grid := ⟨1, m, 1, m, one_pos, rfl, inferInstance⟩

variable {X Y : Finset (Fin 4 → ZMod m)} {a b c c' : Fin 4 → ZMod m}

/-- `Touch` is the touching relation of `CoreLean.Contracted.Grid`. -/
theorem touch_iff_grid_touch :
    Touch c c' ↔ Contracted.Grid.Touch (g := idxGrid m) c c' := by
  rw [Contracted.Grid.touch_iff_int]
  constructor
  · intro h
    refine ⟨fun μ => (c' μ - c μ).valMinAbs, fun μ => ?_, funext fun μ => ?_⟩
    · rw [← Int.natCast_natAbs]; exact_mod_cast near_iff'.1 h μ
    · simp [ZMod.coe_valMinAbs]
  · rintro ⟨δ, hδ, rfl⟩
    refine near_iff'.2 fun μ => ?_
    simp only [Pi.add_apply, add_sub_cancel_left]
    refine (cd_intCast_le _).trans ?_
    have := hδ μ
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this

/-- `enlarge` is `CoreLean.Contracted.Grid.tilde`. -/
theorem enlarge_eq_tilde (X : Finset (Fin 4 → ZMod m)) :
    enlarge X = Contracted.Grid.tilde (g := idxGrid m) X := by
  ext c'
  simp [Contracted.Grid.tilde, touch_iff_grid_touch]

/-- `IsConn` is the connectedness `CoreLean.Contracted.Grid.Conn`. -/
theorem isConn_iff_conn : IsConn X ↔ (idxGrid m).Conn X := Iff.rfl

/-- The enlargement of a connected union is connected. -/
theorem IsConn.enlarge (h : IsConn X) : IsConn (enlarge X) := by
  rw [enlarge_eq_tilde]
  exact Contracted.Grid.conn_tilde h

theorem IsConn.enlargeIter (h : IsConn X) (k : ℕ) : IsConn (enlargeIter k X) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [enlargeIter_succ]; exact ih.enlarge

/-! ### Connected components -/

/-- `a` and `b` are joined by a chain of cubes of `X` in which consecutive cubes share a wall. -/
def Linked (X : Finset (Fin 4 → ZMod m)) (a b : Fin 4 → ZMod m) : Prop :=
  Relation.ReflTransGen (fun u v => (wallGraph (ZMod m)).Adj u v ∧ u ∈ X ∧ v ∈ X) a b

omit [NeZero m] in
theorem Linked.symm (h : Linked X a b) : Linked X b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

omit [NeZero m] in
theorem Linked.trans (h : Linked X a b) (h' : Linked X b c) : Linked X a c :=
  Relation.ReflTransGen.trans h h'

omit [NeZero m] in
/-- A chain of cubes of `X` is a chain of cubes of any larger union. -/
theorem Linked.mono (h : Linked X a b) (hXY : X ⊆ Y) : Linked Y a b :=
  Relation.ReflTransGen.mono (fun _ _ huv ↦ ⟨huv.1, hXY huv.2.1, hXY huv.2.2⟩) _ _ h

omit [NeZero m] in
theorem Linked.mem (h : Linked X a b) (ha : a ∈ X) : b ∈ X := by
  induction h with
  | refl => exact ha
  | tail _ hst _ => exact hst.2.2

open Classical in
/-- The connected component of the cube `c` in the union `X`. -/
noncomputable def component (X : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    Finset (Fin 4 → ZMod m) :=
  X.filter (Linked X c)

open Classical in
/-- The connected components of a union of cubes (Core, `def:localisation`(iii)). -/
noncomputable def components (X : Finset (Fin 4 → ZMod m)) : Finset (Finset (Fin 4 → ZMod m)) :=
  X.image (component X)

omit [NeZero m] in
theorem mem_component : c' ∈ component X c ↔ c' ∈ X ∧ Linked X c c' := by
  classical
  simp [component]

omit [NeZero m] in
theorem component_subset (X : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    component X c ⊆ X := fun _ h => (mem_component.1 h).1

omit [NeZero m] in
theorem self_mem_component (hc : c ∈ X) : c ∈ component X c :=
  mem_component.2 ⟨hc, Relation.ReflTransGen.refl⟩

omit [NeZero m] in
theorem mem_components : Y ∈ components X ↔ ∃ c ∈ X, component X c = Y := by
  classical
  simp [components]

omit [NeZero m] in
theorem component_eq_of_mem (h : c' ∈ component X c) : component X c' = component X c := by
  obtain ⟨-, hcc'⟩ := mem_component.1 h
  ext d
  simp only [mem_component]
  exact ⟨fun ⟨hd, h'⟩ => ⟨hd, hcc'.trans h'⟩, fun ⟨hd, h'⟩ => ⟨hd, hcc'.symm.trans h'⟩⟩

omit [NeZero m] in
/-- A chain in `X` from `c` stays in the component of `c`. -/
private theorem linked_component (h : Linked X c c') :
    Linked (component X c) c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d hcb hbd ih =>
    refine ih.tail ⟨hbd.1, mem_component.2 ⟨hbd.2.1, hcb⟩, mem_component.2 ⟨hbd.2.2, hcb.tail hbd⟩⟩

/-- The components are connected. -/
theorem isConn_component (hc : c ∈ X) : IsConn (component X c) := by
  rw [isConn_iff_conn, Contracted.Grid.conn_iff]
  refine ⟨⟨c, self_mem_component hc⟩, fun a ha b hb => ?_⟩
  have h1 := linked_component (mem_component.1 ha).2
  have h2 := linked_component (mem_component.1 hb).2
  exact (Linked.symm h1).trans h2

theorem isConn_of_mem_components (hY : Y ∈ components X) : IsConn Y := by
  obtain ⟨c, hc, rfl⟩ := mem_components.1 hY
  exact isConn_component hc

omit [NeZero m] in
/-- The components cover the union. -/
theorem biUnion_components (X : Finset (Fin 4 → ZMod m)) :
    (components X).biUnion id = X := by
  ext c
  simp only [mem_biUnion, id, mem_components]
  constructor
  · rintro ⟨_, ⟨d, -, rfl⟩, hc⟩
    exact component_subset X d hc
  · intro hc
    exact ⟨_, ⟨c, hc, rfl⟩, self_mem_component hc⟩

omit [NeZero m] in
/-- Distinct components are disjoint. -/
theorem disjoint_of_mem_components {Y Y' : Finset (Fin 4 → ZMod m)} (hY : Y ∈ components X)
    (hY' : Y' ∈ components X) (h : Y ≠ Y') : Disjoint Y Y' := by
  obtain ⟨c, -, rfl⟩ := mem_components.1 hY
  obtain ⟨c', -, rfl⟩ := mem_components.1 hY'
  refine Finset.disjoint_left.2 fun d hd hd' => h ?_
  rw [← component_eq_of_mem hd, ← component_eq_of_mem hd']

/-- A connected union is its only component. -/
theorem components_eq_singleton (h : IsConn X) : components X = {X} := by
  have hX := (isConn_iff_conn.1 h)
  rw [Contracted.Grid.conn_iff] at hX
  obtain ⟨⟨c0, hc0⟩, hlink⟩ := hX
  have hcomp : ∀ c ∈ X, component X c = X := fun c hc =>
    Subset.antisymm (component_subset X c) fun d hd => mem_component.2 ⟨hd, hlink c hc d hd⟩
  ext Y
  simp only [mem_components, mem_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hcomp c hc
  · rintro rfl
    exact ⟨c0, hc0, hcomp c0 hc0⟩

/-! ### The components for the relation of touching -/

section TouchComponents

variable {X Y Y' : Finset (Fin 4 → ZMod m)} {c c' : Fin 4 → ZMod m}

open Classical in
/-- **The component of a cube for the relation of touching** (Core, `def:component-weight`(ii)): the cubes of `X` which are joined to `c` by a chain of
cubes of `X` in which consecutive cubes touch.  (`Cubes.component` joins cubes by common walls.) -/
noncomputable def touchComponent (X : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) : Finset (Fin 4 → ZMod m) :=
  X.filter (Relation.ReflTransGen (fun u v => Touch u v ∧ u ∈ X ∧ v ∈ X) c)

omit [NeZero m] in
theorem mem_touchComponent : c' ∈ touchComponent X c ↔ c' ∈ X ∧ Relation.ReflTransGen (fun u v => Touch u v ∧ u ∈ X ∧ v ∈ X) c c' := by
  classical exact Finset.mem_filter

theorem touchComponent_subset (X : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) : touchComponent X c ⊆ X :=
  fun _ h => (mem_touchComponent.1 h).1

theorem self_mem_touchComponent (hc : c ∈ X) : c ∈ touchComponent X c :=
  mem_touchComponent.2 ⟨hc, Relation.ReflTransGen.refl⟩

/-- Touching cubes of `X` have the same component. -/
theorem touchComponent_eq (hc : c ∈ X) (hc' : c' ∈ X) (h : Touch c c') : touchComponent X c' = touchComponent X c := by
  ext d
  rw [mem_touchComponent, mem_touchComponent]
  exact and_congr Iff.rfl ⟨fun h1 => Relation.ReflTransGen.head ⟨h, hc, hc'⟩ h1, fun h1 => Relation.ReflTransGen.head ⟨Near.symm h, hc', hc⟩ h1⟩

/-- The component of a cube is the component of each of its cubes. -/
theorem touchComponent_eq_of_mem (h : c' ∈ touchComponent X c) : touchComponent X c' = touchComponent X c := by
  obtain ⟨-, h1⟩ := mem_touchComponent.1 h
  induction h1 with
  | refl => rfl
  | tail h2 h3 ih => exact (touchComponent_eq h3.2.1 h3.2.2 h3.1).trans (ih (mem_touchComponent.2 ⟨h3.2.1, h2⟩))

open Classical in
/-- **The components of a union of cubes for the relation of touching**: the connected components of the union of the closed cubes. -/
noncomputable def touchComponents (X : Finset (Fin 4 → ZMod m)) : Finset (Finset (Fin 4 → ZMod m)) := X.image (touchComponent X)

omit [NeZero m] in
theorem mem_touchComponents : Y ∈ touchComponents X ↔ ∃ c ∈ X, touchComponent X c = Y := by
  classical exact Finset.mem_image

theorem subset_of_mem_touchComponents (h : Y ∈ touchComponents X) : Y ⊆ X := by
  obtain ⟨c, -, rfl⟩ := mem_touchComponents.1 h
  exact touchComponent_subset X c

theorem nonempty_of_mem_touchComponents (h : Y ∈ touchComponents X) : Y.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := mem_touchComponents.1 h
  exact ⟨c, self_mem_touchComponent hc⟩

/-- A component is the component of each of its cubes. -/
theorem touchComponent_eq_of_mem_touchComponents (h : Y ∈ touchComponents X) (hc : c ∈ Y) : touchComponent X c = Y := by
  obtain ⟨d, -, rfl⟩ := mem_touchComponents.1 h
  exact touchComponent_eq_of_mem hc

/-- Distinct components are disjoint. -/
theorem disjoint_of_mem_touchComponents (hY : Y ∈ touchComponents X) (hY' : Y' ∈ touchComponents X) (h : Y ≠ Y') : Disjoint Y Y' :=
  Finset.disjoint_left.2 fun _ hd hd' => h ((touchComponent_eq_of_mem_touchComponents hY hd).symm.trans (touchComponent_eq_of_mem_touchComponents hY' hd'))

/-- No cube of a component touches a cube of another component. -/
theorem not_touch_of_mem_touchComponents (hY : Y ∈ touchComponents X) (hY' : Y' ∈ touchComponents X) (h : Y ≠ Y') (hc : c ∈ Y) (hc' : c' ∈ Y') :
    ¬ Touch c c' := fun h1 =>
  h ((touchComponent_eq_of_mem_touchComponents hY hc).symm.trans
    ((touchComponent_eq (subset_of_mem_touchComponents hY hc) (subset_of_mem_touchComponents hY' hc') h1).symm.trans
      (touchComponent_eq_of_mem_touchComponents hY' hc')))

end TouchComponents

end Cubes

/-! ### The linear size -/

/-- The linear size of `CoreLean.Contracted.Grid.d` written with the period `p = s N` of the
torus `(ℝ / s N ℤ)⁴` in the place of the pair `(s, N)`: the definition unfolded, with the cubes
of side `a` centred at the points `a c`.  It mirrors `CoreLean.Contracted.Grid.d`
(`ContractedGrid.lean:581`, with `cost`, `Adm`, `seg` and `ball` there) and is used only to see
that `d` depends on `(s, N)` through `s N` (`CoreLean.Contracted.Grid.d_congr_grid`). -/
noncomputable def dOfPeriod (p a : ℝ) {m : ℕ} (X D : Finset (Fin 4 → ZMod m)) : ℝ :=
  let ball : (Fin 4 → ZMod m) → Set (Fin 4 → AddCircle p) := fun c ↦
    Metric.closedBall (fun ν ↦ ((a * ((c ν).val : ℝ) : ℝ) : AddCircle p)) (a / 2)
  let seg : Contracted.Seg → Set (Fin 4 → AddCircle p) := fun σ ↦
    (fun θ : ℝ ↦ fun ν ↦ (((σ.1 + θ • σ.2) ν : ℝ) : AddCircle p)) '' Set.Icc 0 1
  a⁻¹ * sInf ((fun S : Finset Contracted.Seg ↦ ∑ σ ∈ S, CoreLean.eu σ.2 *
      (MeasureTheory.volume {θ ∈ Set.Icc (0 : ℝ) 1 |
        (fun ν ↦ (((σ.1 + θ • σ.2) ν : ℝ) : AddCircle p)) ∉ ⋃ c ∈ D, ball c}).toReal) ''
    {S | (∀ σ ∈ S, seg σ ⊆ ⋃ c ∈ X, ball c) ∧ (∀ c ∈ X, ∃ σ ∈ S, (seg σ ∩ ball c).Nonempty) ∧
      IsPreconnected ((⋃ σ ∈ S, seg σ) ∪ ⋃ c ∈ D, ball c)})

/-- **The linear size of a grid depends only on the side of its cubes**: two grids
`(s, N, a, m)` and `(s', N', a', m)` of the tori `(ℝ / s N ℤ)⁴` and `(ℝ / s' N' ℤ)⁴` with the same
number `m` of cubes per direction and the same side `a = a'` have the same
`CoreLean.Contracted.Grid.d`; the periods agree, `s N = a m = s' N'`. -/
theorem _root_.CoreLean.Contracted.Grid.d_congr_grid {s s' : ℝ} {N N' m : ℕ} {a a' : ℝ}
    {ha : 0 < a} {ha' : 0 < a'} {hP : a * m = s * N} {hP' : a' * m = s' * N'}
    {hm hm' : NeZero m} (e : a = a') (X D : Finset (Fin 4 → ZMod m)) :
    (⟨s, N, a, m, ha, hP, hm⟩ : Contracted.Grid).d X D =
      (⟨s', N', a', m, ha', hP', hm'⟩ : Contracted.Grid).d X D := by
  subst e
  change dOfPeriod (s * N) a X D = dOfPeriod (s' * N') a X D
  rw [← hP, ← hP']

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- The grid as a grid of the torus `(ℝ / n ℤ)⁴`, the torus of the Core in units of the fine
spacing: the closed cubes of side `side` centred at the points `side * c`. -/
abbrev toContracted : Contracted.Grid where
  s := 1
  N := n
  a := g.side
  n := g.num
  ha := by exact_mod_cast g.side_pos
  hP := by rw [one_mul]; exact_mod_cast g.side_mul_num
  hn := inferInstance

/-- The linear size `d(X; D)` of a union `X` of cubes relative to a union `D` (Core,
`def:localisation`(iii), `eq:contracted-size`): the sum over the connected components `X^i` of
`X` of the infimum `CoreLean.Contracted.Grid.d (X^i) (D ∩ X^i)`. -/
noncomputable def linSizeRel (X D : Finset g.Idx) : ℝ :=
  ∑ Y ∈ Cubes.components X, g.toContracted.d Y (D ∩ Y)

/-- The linear size `d(X) = d(X; ∅)`. -/
noncomputable def linSize (X : Finset g.Idx) : ℝ := g.linSizeRel X ∅

variable {g}

theorem linSizeRel_nonneg (X D : Finset g.Idx) : 0 ≤ g.linSizeRel X D :=
  sum_nonneg fun _ _ => Contracted.Grid.d_nonneg _ _

theorem linSize_nonneg (X : Finset g.Idx) : 0 ≤ g.linSize X := linSizeRel_nonneg X ∅

/-- For a connected union the linear size is the infimum of `eq:contracted-size`. -/
theorem linSizeRel_of_isConn {X : Finset g.Idx} (hX : Cubes.IsConn X) (D : Finset g.Idx) :
    g.linSizeRel X D = g.toContracted.d X (D ∩ X) := by
  rw [linSizeRel, Cubes.components_eq_singleton hX, sum_singleton]

theorem linSize_of_isConn {X : Finset g.Idx} (hX : Cubes.IsConn X) :
    g.linSize X = g.toContracted.d X ∅ := by
  rw [linSize, linSizeRel_of_isConn hX, empty_inter]

variable (g) in
/-- **The linear size of the Core is upstream's** on the connected unions:
`d(X) = CoreLean.size s N X` for the grid of side `s` with `N` cubes per direction
(`lem:cube-count`). -/
theorem linSize_eq_size {X : Finset g.Idx} (hX : Cubes.IsConn X) :
    g.linSize X = size g.side g.num X := by
  rw [linSize_of_isConn hX, ← Contracted.Grid.d_empty_eq_size _ _ (by exact_mod_cast g.side_pos)]
  exact Contracted.Grid.d_congr_grid rfl X ∅

end CubeGrid

end WilsonLoop

end CoreLean
