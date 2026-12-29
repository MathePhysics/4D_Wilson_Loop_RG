module

public import CoreLean.NearPartition
public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The partition of unity of the base points — `eq:base-point-partition`

The counterterm of a scale `j` is a multiple of the action, divided among the base points
`z ∈ T^{(j)}` by the functions
`h_z(x) = ∏_μ max {1 - |x_μ - z_μ| / a_j, 0}` on the sites `x` of the finest lattice, whose sum over
`z` is one (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:base-point-partition`).
Upstream's `CoreLean.hBase` is this function for a point `z` of `T^{(j)}` as a site of the finest
lattice.  This file gives it for the centres of the cubes of any grid, indexed by the cubes; for the
grid of the cells of `T^{(j)}` the two agree (`CubeSystem.hat_cells`).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.hat`: the function `h_z`.

## Main statements

* `CubeGrid.hat_eq_prod_hatW`, `CubeSystem.hat_cells`: the comparison with upstream's
  `CoreLean.Blocks.hatW` and `CoreLean.hBase`.
* `CubeGrid.sum_hat`: `∑_z h_z = 1`, from upstream's `CoreLean.Blocks.hat_sum_one`.
* `CubeGrid.hat_eq_zero`: `h_z` vanishes at the distance of a side from `z`.
* `CubeGrid.weightedAction_eq_sum_hat`: `A(φ, U) = ∑_z A(φ h_z, U)`, upstream's
  `CoreLean.action_eq_sum` with a weight `φ`.

## Implementation notes

* **Small tori.**  For a grid with a single cube the sum is not one: the distance on the torus is
  less than the side everywhere.  The statements ask for two cubes in each direction.

## References

* Core, `eq:base-point-partition`, `def:lower-cells`, `def:density`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

noncomputable section

/-- **The hats of the side `s` about the centres of the arcs of a circle add up to one**, for at
least two arcs: the centres are the multiples of `s`, over which `Blocks.hat_sum_one` sums. -/
theorem sum_hatW_sub_blockCtr {n m : ℕ} [NeZero n] [NeZero m] {s : ℕ} (h : s * m = n) (hs : Odd s)
    (hm : 2 ≤ m) (v : ZMod n) : ∑ u : ZMod m, hatW s (v - blockCtr s u) = 1 := by
  classical
  rw [← hat_sum_one hs.pos (Dvd.intro m h) (h ▸ mul_comm s m ▸ Nat.mul_le_mul_right s hm) v]
  exact sum_bij' (fun u _ ↦ blockCtr s u) (fun t _ ↦ blockIdx s m t)
    (fun u _ ↦ mem_filter.2 ⟨mem_univ _, isMul_blockCtr s u⟩) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ blockIdx_blockCtr h hs u)
    (fun t ht ↦ (blockCtr_blockIdx_eq_self_iff h hs).2 (mem_filter.1 ht).2) fun _ _ ↦ rfl

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **The function `h_z`** of the base point `z` (Core, `eq:base-point-partition`), for the centres
of the cubes of a grid of the side `s`: `h_z(x) = ∏_μ max {1 - |x_μ - z_μ| / s, 0}`. -/
def hat (z : g.Idx) (x : Site n) : ℝ :=
  ∏ μ, max (1 - (cd (x μ - g.centre z μ) : ℝ) / g.side) 0

variable {g} {z : g.Idx} {x : Site n}

omit [NeZero n] in
/-- `h_z` is the product of upstream's weights `Blocks.hatW` of the coordinates. -/
theorem hat_eq_prod_hatW (z : g.Idx) (x : Site n) :
    g.hat z x = ∏ μ, hatW g.side (x μ - g.centre z μ) :=
  rfl

omit [NeZero n] in
theorem hat_nonneg (z : g.Idx) (x : Site n) : 0 ≤ g.hat z x :=
  prod_nonneg fun _ _ ↦ le_max_right _ _

omit [NeZero n] in
theorem hat_le_one (z : g.Idx) (x : Site n) : g.hat z x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ le_max_right _ _) fun _ _ ↦
    max_le (sub_le_self _ (by positivity)) zero_le_one

omit [NeZero n] in
/-- `h_z` vanishes at the sites whose distance from `z` is at least the side. -/
theorem hat_eq_zero (h : g.side ≤ dinf x (g.centre z)) : g.hat z x = 0 := by
  obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun μ ↦ cd (x μ - g.centre z μ)
  refine prod_eq_zero (mem_univ μ) (max_eq_right (sub_nonpos.2 ?_))
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  rw [one_le_div₀ hs]
  exact_mod_cast h.trans hμ.le

omit [NeZero n] in
/-- The support of `h_z` lies in the cube of the side `2 s` about `z`. -/
theorem dinf_lt_of_hat_ne_zero (h : g.hat z x ≠ 0) : dinf x (g.centre z) < g.side :=
  not_le.1 fun hle ↦ h (hat_eq_zero hle)

/-- **The functions `h_z` are a partition of unity** (Core, after `eq:base-point-partition`), for at
least two cubes in each direction. -/
theorem sum_hat (hg : 2 ≤ g.num) (x : Site n) : ∑ z, g.hat z x = 1 := by
  simp only [hat_eq_prod_hatW, centre]
  rw [← Fintype.prod_sum fun μ (u : ZMod g.num) ↦ hatW g.side (x μ - (blockCtr g.side u : ZMod n))]
  exact prod_eq_one fun μ _ ↦ sum_hatW_sub_blockCtr g.side_mul_num g.odd_side hg (x μ)

/-- **The action is divided among the base points**: `A(φ, U) = ∑_z A(φ h_z, U)` (Core, the text
after `def:lower-cells`), for every weight `φ`; for `φ = 1` and the points of `T^{(j)}` it is
upstream's `CoreLean.action_eq_sum`. -/
theorem weightedAction_eq_sum_hat {N : ℕ} (hg : 2 ≤ g.num) (φ : Site n → ℝ) (U : Config N n) :
    weightedAction φ U = ∑ z, weightedAction (φ * g.hat z) U := by
  have hφ : φ = ∑ z, φ * g.hat z := by
    ext x
    simp only [Finset.sum_apply, Pi.mul_apply, ← mul_sum, sum_hat hg, mul_one]
  conv_lhs => rw [hφ]
  exact map_sum (AddMonoidHom.mk' (fun w ↦ weightedAction w U) fun w w' ↦
    weightedAction_add w w' U) _ _

end CubeGrid

/-- **For the cells of `T^{(j)}` the function `h_z` is upstream's `hBase`** at the point `z` of
`T^{(j)}`. -/
theorem CubeSystem.hat_cells (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k) (z : (C.cells j hj).Idx) :
    (C.cells j hj).hat z = hBase C.L j ((C.cells j hj).centre z) := by
  funext x
  have hs : ((C.cells j hj).side : ℝ) = (C.L : ℝ) ^ j := by
    rw [← Nat.cast_pow]
    rfl
  simp only [CubeGrid.hat, hBase, hs]

end

end CoreLean.WilsonLoop
