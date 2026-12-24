module

public import CoreLean.WilsonLoop.Core.LatticeTransport

@[expose] public section

/-!
# The symmetries of nested grids

A symmetry `h(c) = O c + t` of the lattice of the cubes of a grid `g` of the torus lifts to the
symmetry `x ↦ O x + side · t` of the fine lattice (`CubeGrid.liftSymm`,
`Core/LatticeTransport.lean`): the isometries of the torus which preserve the grid.  This file
proves that the lift is an injective group homomorphism, and that the lifts through nested grids
agree: a symmetry of the lattice of the cubes of a coarser grid `G` is also a symmetry of the
lattice of the cubes of every grid `g` whose side divides that of `G` (`CubeGrid.refineSymm`),
with the same lift to the fine lattice.  For the lattices `T^{(j)}` of the Core (`Scales.cells`)
this says that a symmetry of `T^{(p)}` lifted to the fine lattice, `x ↦ O x + L^p t`, is a
symmetry of every `T^{(j)}`, `j ≤ p`: the cells of every scale `j ≤ p` are centred at the
multiples of `L^j`, which the lift preserves (Core `lem:average`(iv): "the blocks are centred,
`L` being odd, so that `θ` maps blocks to blocks").

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.liftSymmHom`: the lift as a group homomorphism.
* `CoreLean.WilsonLoop.CubeGrid.refineSymm g G h`: a symmetry `h` of the lattice of the cubes of
  the coarser grid `G` as a symmetry of the lattice of the cubes of `g`.

## Main statements

* `CubeGrid.liftSymm_mul`, `CubeGrid.liftSymm_one`, `CubeGrid.liftSymm_inv`,
  `CubeGrid.liftSymm_injective`: the lift is an injective homomorphism.
* `CubeGrid.centre_cubeOf_centre`: the centre of a cube of the coarser grid is the centre of its
  cube of the finer one.
* `CubeGrid.liftSymm_refineSymm`: `g.liftSymm (refineSymm g G h) = G.liftSymm h`;
  `CubeGrid.refineSymm_mul`, `refineSymm_refineSymm`, `refineSymm_self`: its algebra;
  `CubeGrid.parent_refineSymm_site`: the refined symmetry maps the cubes of `g` in a cube `Q` of
  `G` to those in `hQ`.

## References

* Core `def:lattices`, `def:grids` (the remark after it: the grids are nested), `lem:average`(iv),
  `def:grid-maps`(iii), `prop:polarisation`(ii); [WL], the paragraph before `cor:symmetries`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

namespace CubeGrid

variable (g : CubeGrid n)

/-! ### The lift is a homomorphism -/

/-- The lift of the identity is the identity (Core `def:grid-maps`(iii)). -/
@[simp]
theorem liftSymm_one : g.liftSymm 1 = 1 := by
  ext μ
  · rfl
  · rfl
  · simp [liftSymm, centre, blockCtr_zero]

variable [NeZero n]

/-- **The lift of a composition is the composition of the lifts** (Core `def:grid-maps`(iii)). -/
theorem liftSymm_mul (h k : LatticeSymm g.num) :
    g.liftSymm (h * k) = g.liftSymm h * g.liftSymm k := by
  ext μ
  · rfl
  · rfl
  · exact congrFun (centre_site h k.shift) μ

/-- **The lift as a group homomorphism** `LatticeSymm g.num →* LatticeSymm n` (Core
`def:grid-maps`(iii): the isometries of the torus which preserve the grid). -/
def liftSymmHom : LatticeSymm g.num →* LatticeSymm n :=
  MonoidHom.mk' g.liftSymm g.liftSymm_mul

@[simp] theorem liftSymmHom_apply (h : LatticeSymm g.num) : g.liftSymmHom h = g.liftSymm h := rfl

/-- The lift of the inverse is the inverse of the lift (Core `def:grid-maps`(iii)). -/
@[simp]
theorem liftSymm_inv (h : LatticeSymm g.num) : g.liftSymm h⁻¹ = (g.liftSymm h)⁻¹ :=
  map_inv g.liftSymmHom h

/-- **The lift is injective**: distinct cubes have distinct centres (Core `def:grids`). -/
theorem liftSymm_injective : Function.Injective g.liftSymm := by
  intro h k hhk
  have hp := congrArg LatticeSymm.perm hhk
  have hs := congrArg LatticeSymm.sign hhk
  have ht := congrArg LatticeSymm.shift hhk
  simp only [liftSymm_perm, liftSymm_sign, liftSymm_shift, centre_inj] at hp hs ht
  exact LatticeSymm.ext hp hs ht

@[simp]
theorem liftSymm_inj {h k : LatticeSymm g.num} : g.liftSymm h = g.liftSymm k ↔ h = k :=
  g.liftSymm_injective.eq_iff

/-! ### Nested grids -/

variable {g} {G : CubeGrid n}

/-- **The centre of a cube of the coarser grid is the centre of its cube of the finer one**: its
coordinates are multiples of the side of the coarser grid, hence of that of the finer one (Core,
the remark after `def:grids`: the grids are nested). -/
theorem centre_cubeOf_centre (hd : g.side ∣ G.side) (c : G.Idx) :
    g.centre (g.cubeOf (G.centre c)) = G.centre c := by
  refine centre_cubeOf_eq_self_iff.2 fun μ ↦ ?_
  obtain ⟨t, ht⟩ := hd
  exact Blocks.IsMul.of_mul (l := t) (ht ▸ isMul_centre c μ)

variable (g G)

/-- **A symmetry of the lattice of the cubes of a coarser grid `G` as a symmetry of the lattice of
the cubes of `g`**: the same signed permutation, and the shift by the cube of `g` of the centre of
the cube `h.shift` of `G`.  When the side of `g` divides that of `G` it has the same lift to the
fine lattice (`liftSymm_refineSymm`): an isometry of the torus which preserves `G` preserves `g`.
For the cells of the scales (`Scales.cells`) it is the symmetry of `T^{(j)}` induced by a symmetry
of `T^{(p)}`, `j ≤ p`. -/
def refineSymm (h : LatticeSymm G.num) : LatticeSymm g.num :=
  ⟨h.perm, h.sign, g.cubeOf (G.centre h.shift)⟩

variable {g G} (h k : LatticeSymm G.num)

omit [NeZero n] in
@[simp] theorem refineSymm_perm : (refineSymm g G h).perm = h.perm := rfl

omit [NeZero n] in
@[simp] theorem refineSymm_sign : (refineSymm g G h).sign = h.sign := rfl

omit [NeZero n] in
@[simp] theorem refineSymm_shift : (refineSymm g G h).shift = g.cubeOf (G.centre h.shift) := rfl

/-- **The refined symmetry has the same lift**: `x ↦ O x + side_G · t` is the lift of the refined
symmetry through `g` (Core `lem:average`(iv): the blocks are centred, so a symmetry of a coarser
lattice maps the blocks of a finer one to blocks). -/
@[simp]
theorem liftSymm_refineSymm (hd : g.side ∣ G.side) :
    g.liftSymm (refineSymm g G h) = G.liftSymm h := by
  ext μ
  · rfl
  · rfl
  · rw [liftSymm_shift, refineSymm_shift, centre_cubeOf_centre hd, liftSymm_shift]

/-- A grid refines itself trivially (Core `def:grids`). -/
@[simp]
theorem refineSymm_self (h : LatticeSymm g.num) : refineSymm g g h = h := by
  ext μ
  · rfl
  · rfl
  · rw [refineSymm_shift, cubeOf_centre]

/-- The refinement of a composition is the composition of the refinements (Core `def:grids`). -/
theorem refineSymm_mul (hd : g.side ∣ G.side) :
    refineSymm g G (h * k) = refineSymm g G h * refineSymm g G k :=
  g.liftSymm_injective <| by simp only [liftSymm_mul, liftSymm_refineSymm _ hd]

@[simp]
theorem refineSymm_one (hd : g.side ∣ G.side) : refineSymm g G 1 = 1 :=
  g.liftSymm_injective <| by simp only [liftSymm_one, liftSymm_refineSymm _ hd]

theorem refineSymm_inv (hd : g.side ∣ G.side) : refineSymm g G h⁻¹ = (refineSymm g G h)⁻¹ :=
  g.liftSymm_injective <| by simp only [liftSymm_inv, liftSymm_refineSymm _ hd]

/-- Refining in two steps is refining in one (Core, the remark after `def:grids`). -/
theorem refineSymm_refineSymm {g' : CubeGrid n} (hd : g.side ∣ g'.side)
    (hd' : g'.side ∣ G.side) :
    refineSymm g g' (refineSymm g' G h) = refineSymm g G h :=
  g.liftSymm_injective <| by
    rw [liftSymm_refineSymm _ hd, liftSymm_refineSymm _ hd', liftSymm_refineSymm _ (hd.trans hd')]

/-- **The refined symmetry maps the cubes of `g` in the cube `Q` of `G` to the cubes of `g` in the
cube `hQ`**: the parent of the image of a cube is the image of its parent (Core `lem:average`(iv):
`B^1(θy) = θB^1(y)`). -/
theorem parent_refineSymm_site (hd : g.side ∣ G.side) (c : g.Idx) :
    parent g G ((refineSymm g G h).site c) = h.site (parent g G c) := by
  rw [← cubeOf_centre_eq_parent hd, ← cubeOf_centre_eq_parent hd, centre_site,
    liftSymm_refineSymm _ hd, cubeOf_liftSymm_site]

end CubeGrid

end WilsonLoop

end CoreLean
