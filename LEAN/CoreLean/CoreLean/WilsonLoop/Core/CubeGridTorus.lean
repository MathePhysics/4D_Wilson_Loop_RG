module

public import CoreLean.WilsonLoop.Core.Grid
public import CoreLean.WilsonLoop.Core.WalkParameterBound

@[expose] public section

/-!
# The cubes of a grid of the fine lattice as the cubes of a grid of the torus

A grid of cubes `g : CubeGrid N` of the fine lattice `(ℤ/N)⁴` (Core, `def:grids`), with
`N = 2L^{m + k}` sites per side, is also a grid of the torus `(ℝ/ℓ_𝕋ℤ)⁴`, `ℓ_𝕋 = 2L^m`, once the
sites are placed at the points `xη` (`Lattices.emb`, `η = L^{-k}`): its cubes are the closed cubes
of side `side · η` centred at the points `side · c · η`.  Upstream's `ParamWalks.Grid` (the setting
of `lem:parameter-walks` in `CoreLean/ParameterWalks.lean`) describes such a grid by its half-open
cells `{z | ⌊z_ν / M⌋ ≡ c_ν mod K}`; after the translation by half a cube
(`ParamWalks.Grid.halfShift`), the cube of `g` containing a site `x` is the cell of the grid of the
torus containing `xη`.  This file sets up the correspondence, so that the counts of
`lem:parameter-walks` apply to the cubes of `g`.

## Main definitions

* `CubeGrid.toParamGrid g hL hN`: the grid of the torus of `K = num` cubes of side
  `M = side · η` in each direction.

## Main statements

* `CubeGrid.emb_centre`: the centre of the cube `c` is the point `(c_ν side η)_ν` of the torus;
  `CubeGrid.emb_centre_apply`: with any integer representative of `c_ν`;
  `CubeGrid.emb_centre_add_single`: the centre of the neighbour across a wall.
* `CubeGrid.idx_emb_add_halfShift`: the cube of `g` containing `x` is the cell of the grid of the
  torus containing `xη + M/2`.

## Implementation notes

`ParamWalks.Grid.coe_intCast_mul_M_eq`, that the points `t M` of the lattice of a grid depend on
`t` modulo `K` only, and `ParamWalks.dω_anti`, that the distance `d_ω` along a chain of sets
decreases as the sets grow, are extensions of upstream's `CoreLean/ParameterWalks.lean` used with
this correspondence.

## References

* Core, `def:grids`, `lem:parameter-walks`.
-/

noncomputable section

namespace CoreLean

open Lattices

namespace ParamWalks

/-- **The distance along a chain of sets decreases as the sets grow** (Core, `lem:parameter-walks`:
`d_ω(y, y')` is an infimum over the points `z_l ∈ C_l`). -/
theorem dω_anti {p : ℝ} (w : Tor p → Tor p → ENNReal) {C C' : ℕ → Set (Tor p)} {m : ℕ}
    (h : ∀ l ≤ m, C l ⊆ C' l) (y y' : Tor p) : dω w C' m y y' ≤ dω w C m y y' :=
  iInf_mono fun _ ↦ iInf_mono' fun hz ↦ ⟨fun l hl ↦ h l hl (hz l hl), le_rfl⟩

namespace Grid

variable {p : ℝ} (G : Grid p)

/-- **The points `t M` of the lattice of a grid depend on `t` modulo `K` only**: the torus has the
side `p = K M`. -/
theorem coe_intCast_mul_M_eq {t t' : ℤ} (h : (t : ZMod G.K) = t') :
    (((t : ℝ) * G.M : ℝ) : AddCircle p) = (((t' : ℝ) * G.M : ℝ) : AddCircle p) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul, AddCircle.coe_eq_zero_iff]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have hd' : (t : ℝ) - t' = G.K * d := by exact_mod_cast hd
  refine ⟨d, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination (d : ℝ) * G.side - G.M * hd'

end Grid

end ParamWalks

namespace WilsonLoop.CubeGrid

variable {N L k m : ℕ} [NeZero N] (g : CubeGrid N) (hL : 0 < L) (hN : N = 2 * L ^ (m + k))

/-- **A grid of cubes of the fine lattice as a grid of the torus** (Core, `def:grids`): with the
sites `x` placed at the points `xη` of the torus `(ℝ/ℓ_𝕋ℤ)⁴`, `ℓ_𝕋 = 2L^m = Nη`, the grid of
`num` cubes of side `side · η` in each direction. -/
def toParamGrid : ParamWalks.Grid (ellT L m) where
  K := g.num
  M := g.side * eta L k
  M_pos := mul_pos (by exact_mod_cast g.side_pos) (eta_pos hL)
  side := by
    have h : (N : ℝ) = g.side * g.num := by exact_mod_cast g.side_mul_num.symm
    rw [ellT_eq_N hL hN, h]
    ring

@[simp]
theorem toParamGrid_K : (g.toParamGrid hL hN).K = g.num := rfl

@[simp]
theorem toParamGrid_M : (g.toParamGrid hL hN).M = g.side * eta L k := rfl

/-- **The centre of a cube on the torus**: the centre `side · c` of the cube `c` is placed at the
point `(c_ν side η)_ν`. -/
theorem emb_centre (c : g.Idx) :
    emb L k m (g.centre c) =
      fun ν ↦ ((((c ν).val : ℝ) * (g.side * eta L k) : ℝ) : AddCircle (ellT L m)) := by
  funext ν
  have hlt : g.side * (c ν).val < N := by
    calc g.side * (c ν).val < g.side * g.num :=
          Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) g.side_pos
      _ = N := g.side_mul_num
  simp only [emb, centre, blockCtr, ZMod.val_natCast_of_lt hlt]
  push_cast
  ring_nf

/-- The centre of a cube on the torus, as a point of the lattice of the grid of the torus. -/
theorem emb_centre_eq_intCast_mul (c : g.Idx) :
    emb L k m (g.centre c) =
      fun ν ↦ ((((c ν).val : ℤ) : ℝ) * (g.toParamGrid hL hN).M : AddCircle (ellT L m)) := by
  rw [emb_centre, toParamGrid_M]
  simp only [Int.cast_natCast]

include hL hN in
/-- **A coordinate of the centre of a cube on the torus**: `t · side · η` for any integer
representative `t` of the index `c_ν`. -/
theorem emb_centre_apply (c : g.Idx) (ν : Fin 4) {t : ℤ} (ht : (t : ZMod g.num) = c ν) :
    emb L k m (g.centre c) ν = (((t : ℝ) * (g.side * eta L k) : ℝ) : AddCircle (ellT L m)) := by
  rw [g.emb_centre_eq_intCast_mul hL hN]
  refine (g.toParamGrid hL hN).coe_intCast_mul_M_eq ?_
  rw [toParamGrid_K, ht, Int.cast_natCast, ZMod.natCast_zmod_val]

include hL hN in
/-- **The centre of the neighbour across a wall**: the cube `c + e_μ` has its centre at the centre
of `c` moved by `side · η` in the direction `μ` (Core, `def:grids`). -/
theorem emb_centre_add_single (c : g.Idx) (μ : Fin 4) :
    emb L k m (g.centre (c + Pi.single μ 1)) =
      emb L k m (g.centre c) + Pi.single μ ((g.side * eta L k : ℝ) : AddCircle (ellT L m)) := by
  funext ν
  rw [Pi.add_apply, g.emb_centre_apply hL hN c ν (t := (c ν).val) (by simp)]
  by_cases hν : ν = μ
  · subst hν
    rw [g.emb_centre_apply hL hN _ ν (t := (c ν).val + 1) (by simp), Pi.single_eq_same,
      ← AddCircle.coe_add]
    push_cast
    ring_nf
  · rw [g.emb_centre_apply hL hN _ ν (t := (c ν).val) (by simp [Pi.single_eq_of_ne hν]),
      Pi.single_eq_of_ne hν, add_zero]

/-- **The cube of `g` containing a site is the cell of the grid of the torus containing its
point**, translated by half a cube: `⌊(x_ν η + M/2)/M⌋ ≡ (cubeOf x)_ν mod num`. -/
@[simp]
theorem idx_emb_add_halfShift (x : Site N) :
    (g.toParamGrid hL hN).idx (emb L k m x + (g.toParamGrid hL hN).halfShift) = g.cubeOf x := by
  set G := g.toParamGrid hL hN
  have hc : emb L k m (g.centre (g.cubeOf x)) ∈ Lat (ellT L m) G.M := fun ν ↦ by
    rw [g.emb_centre_eq_intCast_mul hL hN]
    exact ⟨_, rfl⟩
  have hz : ∀ ν, ‖emb L k m x ν - emb L k m (g.centre (g.cubeOf x)) ν‖ < G.M / 2 := fun ν ↦ by
    have hcd : Blocks.cd (x ν - g.centre (g.cubeOf x) ν) ≤ (g.side - 1) / 2 :=
      (cd_sub_blockCtr_le_iff_eq g.side_mul_num g.odd_side _ _).2 rfl
    rw [← Pi.sub_apply, emb_sub_apply, norm_emb_coord hL hN, toParamGrid_M]
    have h2 : (2 * Blocks.cd (x ν - g.centre (g.cubeOf x) ν) : ℝ) < g.side := by
      have := g.side_pos
      exact_mod_cast (by omega : 2 * Blocks.cd (x ν - g.centre (g.cubeOf x) ν) < g.side)
    have := eta_pos (k := k) hL
    nlinarith
  rw [G.idx_add_halfShift hc hz, g.emb_centre_eq_intCast_mul hL hN,
    ParamWalks.Grid.cellIdx_coe]
  funext ν
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

end WilsonLoop.CubeGrid

end CoreLean
