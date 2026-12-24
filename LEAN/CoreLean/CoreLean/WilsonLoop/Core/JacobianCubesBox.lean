module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CoverBoxHull
public import CoreLean.WilsonLoop.Core.JacobianLevelLocality

@[expose] public section

/-!
# The ball about a bond in `X_c`, and its box of the covering space

For a bond `c` of `T^{(n+1)}` the set `X_c` of `lem:pair-terms` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is the union of the cubes of `π_{n+1}` which contain a
point within the `ℓ^∞`-distance `M a_n` of `c_-` (`CubeGrid.jacobianCubes`).  The proof of
`lem:pair-terms`(i) uses two facts about it: the fine sites within `M a_n` of `c_-` lie in `X_c`,
and they lift into a box of the covering space whose image lies in `X_c`, on which the condition
(i) of `def:pair-space` gives the real part a small gauge.  The box is the Core's construction in
the proof of `lem:space-admissible` ("The units"): the union `□'` of the cubes of the preimage of
`π_{n+1}` which meet the lift, with sides of at most `2 M a_{n+1}` and image in `X_c`, not
necessarily mapped injectively to the torus.  Here it is the cube hull (`CoverBox.cubeHull`) of
the lift of the ball, and the sites of the ball lift into it (`liftNear`).

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.jacobianBox C hn c`: the box of the covering space of the cubes
  of the preimage of `π_{n+1}` which meet the lift of the ball of radius `M a_n` about `c_-`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.mem_unionSites_jacobianCubes_of_dinf_le`: the fine sites within
  `M a_n` of `c_-` lie in `X_c`.
* `CoreLean.WilsonLoop.CubeSystem.isUnionOfCubes_jacobianBox`,
  `CoreLean.WilsonLoop.CubeSystem.side_jacobianBox_le`,
  `CoreLean.WilsonLoop.CubeSystem.ofs_zero_mem_of_mem_jacobianBox`,
  `CoreLean.WilsonLoop.CubeSystem.liftNear_mem_jacobianBox`: the box is a union of cubes of the
  preimage of `π_{n+1}`, of a side of at most `2 M a_{n+1}`, its image lies in `X_c`, and the
  sites within `M a_n` of `c_-` lift into it.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.hasGaugeOn_jacobianBox`: the real part of a
  representative of a pair of the space of a set containing `X_c`, at the scale `n + 1`, has a gauge
  on the box with the bound `2 M B_r α₀` (`def:pair-space`(i)).

## References

* Core, `lem:pair-terms`, `lem:space-admissible`, `def:pair-space`(i), `def:lattices`,
  `def:grids`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks LatticePaths

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ}

/-- **The fine sites within `M a_n` of `c_-` lie in `X_c`** (Core, `lem:pair-terms`: `X_c` is the
union of the cubes of `π_{n+1}` which contain a point within the distance `M a_n` of `c_-`): a fine
site `x` within the `ℓ^∞`-distance `M L^n` of the centre of the cell of `c_-` lies in a cell of
`T^{(n)}` whose point is within `M` of `L c_-`. -/
theorem mem_unionSites_jacobianCubes_of_dinf_le (hn : n + 1 ≤ C.k)
    (c : Fin 4 × Site (C.cellNum (n + 1))) {x : Site C.size}
    (hx : dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n) :
    x ∈ (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) := by
  have e := C.L_mul_cellNum_succ (j := n) (by omega)
  -- the centre of the cell of `c_-` is the centre of the cell of `L c_-` of order `n`
  have hc : (C.cells n (by omega)).centre ((scaleSite C.L c.2).cast e) =
      (C.cells (n + 1) hn).centre c.2 :=
    (congrArg _ (Site.cast_eq_natCast_val e _)).trans (centre_scaleSite n hn c.2)
  rw [← hc] at hx
  -- the point `z` of `T^{(n)}` of the cell of `x`
  obtain ⟨z, hz⟩ : ∃ z : Site (C.cellNum n), (C.cells n (by omega)).cubeOf x = z := ⟨_, rfl⟩
  have hxz : dinf ((C.cells n (by omega)).centre z) x ≤ (C.L ^ n - 1) / 2 := by
    rw [dinf_comm, ← hz]
    exact mem_siteBox.1 ((C.cells n (by omega)).sites_subset_siteBox _
      ((C.cells n (by omega)).mem_sites_cubeOf x))
  -- `L^n |z - L c_-|_∞ ≤ (L^n - 1)/2 + M L^n`, so `|z - L c_-|_∞ ≤ M`
  have hd : C.L ^ n * dinf z ((scaleSite C.L c.2).cast e) ≤ (C.L ^ n - 1) / 2 + C.M * C.L ^ n :=
    (Scales.dinf_centre_cells (S := C.toScales) (by omega) z _).symm.le.trans
      ((dinf_triangle _ x _).trans (add_le_add hxz hx))
  have hM : dinf z ((scaleSite C.L c.2).cast e) ≤ C.M := by
    by_contra hlt
    have h1 := Nat.mul_le_mul_left (C.L ^ n) (Nat.succ_le_of_lt (not_le.1 hlt))
    have h2 : 0 < C.L ^ n := pow_pos C.L_pos n
    rw [Nat.mul_succ, mul_comm (C.L ^ n) C.M] at h1
    omega
  -- the cube of `X_c` of the point `z` read on the lattice `L T^{(n+1)}`
  have hw : (C.levelGrid n hn).cubeOf (z.cast e.symm) ∈
      (C.levelGrid n hn).jacobianCubes C.L C.M c := by
    refine CubeGrid.cubeOf_mem_ballCubes ?_
    rwa [← dinf_cast e, Site.cast_cast_symm]
  have hcen := (C.centre_cells_mem_unionSites_iff hn _ (z.cast e.symm)).2
    (CubeGrid.mem_unionSites.2 hw)
  rw [Site.cast_cast_symm] at hcen
  exact C.isUnion_cells_unionSites_pi hn _ _ hcen
    (by subst hz; rw [CubeGrid.cubeOf_centre]; exact (C.cells n (by omega)).mem_sites_cubeOf x)

/-! ### The box of the covering space -/

variable (C) in
/-- **The box of the covering space about a bond** `c` of `T^{(n+1)}` (Core, the box `□'` of the
proof of `lem:space-admissible`, "The units", used in the proof of `lem:pair-terms`(i)): the cube
hull, for the preimage of `π_{n+1}`, of the box of the points of `ℤ⁴` within `M L^n` of the lift
of the centre of the cell of `c_-`.  The lift of the ball of radius `M a_n` about `c_-`, hence of
`□̃⁹`, lies in the box (`liftNear_mem_jacobianBox`), and the image of the box lies in `X_c`
(`ofs_zero_mem_of_mem_jacobianBox`); the box has sides of at most `2 M a_{n+1}`
(`side_jacobianBox_le`), and need not be mapped injectively to the torus. -/
def jacobianBox (hn : n + 1 ≤ C.k) (c : Fin 4 × Site (C.cellNum (n + 1))) : CoverBox :=
  CoverBox.cubeHull (C.pi (n + 1) hn).side
    (fun ν ↦ ((C.cells (n + 1) hn).centre c.2 ν).val - (C.M * C.L ^ n : ℕ))
    (fun ν ↦ ((C.cells (n + 1) hn).centre c.2 ν).val + (C.M * C.L ^ n : ℕ))

variable {hn : n + 1 ≤ C.k} {c : Fin 4 × Site (C.cellNum (n + 1))}

/-- The box about a bond is a union of cubes of the preimage of `π_{n+1}`. -/
theorem isUnionOfCubes_jacobianBox :
    (C.jacobianBox hn c).IsUnionOfCubes (C.L ^ (C.eM + (n + 1))) :=
  CoverBox.isUnionOfCubes_cubeHull

/-- **The box about a bond has sides of at most `2 M a_{n+1}`** (Core, `lem:space-admissible`,
"The units": an interval shorter than `M a_{n+1}` meets at most two intervals of the grid): the
ball of radius `M a_n` is shorter than the side `L M a_n` of the cubes of `π_{n+1}`, `L ≥ 3`. -/
theorem side_jacobianBox_le : (C.jacobianBox hn c).side ≤ 2 * C.L ^ (C.eM + (n + 1)) := by
  refine CoverBox.side_cubeHull_le (C.pi (n + 1) hn).side_pos fun ν ↦ ?_
  have hσ : (C.pi (n + 1) hn).side = C.M * C.L ^ n * C.L := by
    rw [pi_side, pow_succ, mul_assoc]
  have h3 := C.three_le_L
  have hpos : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have : 2 * (C.M * C.L ^ n) < C.M * C.L ^ n * C.L := by nlinarith
  rw [hσ]
  push_cast
  linarith [show (2 * (C.M * C.L ^ n) : ℤ) < C.M * C.L ^ n * C.L by exact_mod_cast this]

/-- **The image of the box about a bond lies in `X_c`** (Core, `lem:space-admissible`, "The
units": the image of `□'` lies in the domain, a union of cubes of `π_{n+1}`): each cube of the box
meets the lift of the ball of radius `M a_n` about `c_-`, whose image lies in `X_c`
(`mem_unionSites_jacobianCubes_of_dinf_le`). -/
theorem ofs_zero_mem_of_mem_jacobianBox {z : Fin 4 → ℤ} (hz : z ∈ (C.jacobianBox hn c).sites) :
    ofs 0 z ∈ (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) := by
  have hX := @mem_unionSites_jacobianCubes_of_dinf_le C n hn c
  simp only [jacobianBox] at hz
  generalize (C.cells (n + 1) hn).centre c.2 = y at hz hX
  obtain ⟨w, hw, hwz⟩ := CoverBox.exists_mem_arcIdx_eq_of_mem_cubeHull
    (C.pi (n + 1) hn).side_pos (fun ν ↦ by omega) hz
  -- the image of `w` lies within `M L^n` of `c_-`, hence in `X_c`
  have hw' := hX (x := ofs 0 w) <| dinf_le_iff.2 fun ν ↦ by
    have hy : y ν = (((y ν).val : ℤ) : ZMod C.size) := by simp
    rw [show ofs 0 w ν = (w ν : ZMod C.size) by simp [ofs], hy, ← Int.cast_sub]
    refine (cd_intCast_le _).trans ?_
    have := hw ν
    omega
  -- `z` and `w` lie in the same cubes of `π_{n+1}`
  have hcube : (C.pi (n + 1) hn).cubeOf (ofs 0 z) = (C.pi (n + 1) hn).cubeOf (ofs 0 w) :=
    funext fun ν ↦ by
      simp only [CubeGrid.cubeOf, ofs, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [blockIdx_intCast (C.pi (n + 1) hn).side_mul_num (C.pi (n + 1) hn).odd_side,
        blockIdx_intCast (C.pi (n + 1) hn).side_mul_num (C.pi (n + 1) hn).odd_side, hwz ν]
  have h := CubeGrid.mem_unionSites.1 hw'
  rw [← hcube] at h
  exact CubeGrid.mem_unionSites.2 h

/-- **The sites within `M a_n` of `c_-` lift into the box about the bond** (`liftNear`). -/
theorem liftNear_mem_jacobianBox {x : Site C.size}
    (hx : dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n) :
    liftNear ((C.cells (n + 1) hn).centre c.2) x ∈ (C.jacobianBox hn c).sites := by
  refine CoverBox.subset_sites_cubeHull (C.pi (n + 1) hn).side_pos fun ν ↦ ?_
  have hc : (cd (x ν - (C.cells (n + 1) hn).centre c.2 ν) : ℤ) ≤ (C.M * C.L ^ n : ℕ) := by
    exact_mod_cast (cd_le_dinf _ _ ν).trans hx
  have h := abs_le.1 ((abs_liftNear_sub ((C.cells (n + 1) hn).centre c.2) x ν).le.trans hc)
  constructor <;> linarith [h.1, h.2]

end CubeSystem

/-- **The real part of a pair has a gauge on the box about a bond** (Core, the proof of
`lem:space-admissible`, "The real part", used in the proof of `lem:pair-terms`(i)): for a
representative `e^{i a₀ A'} U` of a pair of the space of a set `X ⊇ X_c` at the scale `n + 1`, the
condition (i) of `def:pair-space` on the box `□'` about `c`, of side `s_{□'} ≤ 2 M a_{n+1}`, gives
a gauge `U^v = e^{i a₀ A}` on its bonds with `a_{n+1} ‖A‖, a_{n+1}² ‖∇_{id} A‖ ≤ 2 M B_r α₀`. -/
theorem IsPairSpaceConfigRep.hasGaugeOn_jacobianBox {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    {n : ℕ} {hn : n + 1 ≤ C.k} {c : Fin 4 × Site (C.cellNum (n + 1))} {X : Finset (Site C.size)}
    {Br α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}
    (hq : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A') (hBr : 0 ≤ Br) (h₀ : 0 ≤ α₀)
    (hX : (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X) :
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig (C.jacobianBox hn c).sites
      (C.spacing (n + 1)) (2 * C.M * Br * α₀) := by
  have hs : 2 * C.L ^ (C.eM + (n + 1)) ≤ 20 * C.L * C.M * C.L ^ (n + 1) := by
    calc 2 * C.L ^ (C.eM + (n + 1)) ≤ 20 * C.L * C.L ^ (C.eM + (n + 1)) :=
          Nat.mul_le_mul_right _ (by have := C.L_pos; omega)
      _ = _ := by rw [CubeSystem.M]; ring
  refine (hq.box (C.jacobianBox hn c) CubeSystem.isUnionOfCubes_jacobianBox
    (CubeSystem.side_jacobianBox_le.trans hs)
    fun z hz ↦ hX (CubeSystem.ofs_zero_mem_of_mem_jacobianBox hz)).mono_const ?_
  -- `s_{□'} a₀ / a_{n+1} = s_{□'} / L^{n+1} ≤ 2 L^{e_M} = 2 M`
  have hL : (0 : ℝ) < (C.L : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast C.L_pos) _
  have hside : ((C.jacobianBox hn c).side : ℝ) ≤ 2 * C.M * (C.L : ℝ) ^ (n + 1) := by
    rw [CubeSystem.M, Nat.cast_pow, mul_assoc, ← pow_add]
    exact_mod_cast CubeSystem.side_jacobianBox_le
  have h : ((C.jacobianBox hn c).side : ℝ) * C.spacing 0 / C.spacing (n + 1) ≤ 2 * C.M := by
    rw [C.spacing_eq_pow_mul (n + 1), mul_div_mul_right _ _ (C.spacing_pos 0).ne',
      div_le_iff₀ hL]
    exact hside
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hBr) h₀

end WilsonLoop

end CoreLean
