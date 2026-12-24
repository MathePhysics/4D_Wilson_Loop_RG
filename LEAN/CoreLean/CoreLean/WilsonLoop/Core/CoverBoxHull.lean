module

public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.PairSpace

@[expose] public section

/-!
# The cube hull of a box of the covering space

The boxes of `def:pair-space`(i) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) are boxes of
the covering space `ℤ⁴` of the torus which are unions of cubes of the preimage of a grid
(`CoverBox`, `CoverBox.IsUnionOfCubes`).  To use the gauges of (i) on a set of the torus, one
lifts the set to `ℤ⁴` (`liftNear`) and covers the lift by such a box, as in the Core's proof of
`lem:space-admissible` ("The units": the union of the cubes of the preimage of `π_{n+1}` which
meet the lift).  This file constructs the box: the **cube hull** of a box `[a, b]` of `ℤ⁴`, the
smallest box which is a union of cubes of the preimage of the grid of side `σ` and contains
`[a, b]`, of a side of at most `2σ` when the sides of `[a, b]` are less than `σ`.

The cubes of the preimage of a grid of side `σ` are the sets of the points with the same indices
`arcIdx σ` (`CoverBox.mem_coverCube_iff_arcIdx`).

## Main definitions

* `CoreLean.WilsonLoop.CoverBox.cubeHull σ a b`: the cube hull of the box `[a, b]`.

## Main statements

* `CoreLean.WilsonLoop.CoverBox.mem_coverCube_iff_arcIdx`: the cubes of the preimage of the grid
  are the sets of the points with a given index.
* `CoreLean.WilsonLoop.CoverBox.mem_sites_cubeHull`, `CoverBox.isUnionOfCubes_cubeHull`,
  `CoverBox.subset_sites_cubeHull`, `CoverBox.sites_cubeHull_subset`: the cube hull is the
  smallest union of cubes containing `[a, b]`.
* `CoreLean.WilsonLoop.CoverBox.side_cubeHull_le`,
  `CoreLean.WilsonLoop.CoverBox.exists_mem_arcIdx_eq_of_mem_cubeHull`: it has sides of at most
  `2σ`, and each of its points has the indices of a point of `[a, b]`.

## References

* Core, `def:pair-space`(i), `lem:space-admissible`, `def:grids`.
-/

namespace CoreLean

namespace WilsonLoop

/-! ### The cube hull of a box -/

namespace CoverBox

/-- **The cube hull of the box `[a, b]` of `ℤ⁴`** for the grid of side `σ`: the box of the cubes of
the preimage of the grid whose indices lie between those of `a` and `b` in each direction.  It is
the smallest union of cubes of the grid which contains `[a, b]`: it contains `[a, b]`
(`subset_sites_cubeHull`), and every union of cubes which contains `[a, b]` contains it
(`sites_cubeHull_subset`). -/
def cubeHull (σ : ℕ) (a b : Fin 4 → ℤ) : CoverBox where
  corner ν := σ * arcIdx σ (a ν) - ((σ : ℤ) - 1) / 2
  len ν := σ * (arcIdx σ (b ν) - arcIdx σ (a ν) + 1).toNat

variable {σ : ℕ} {a b : Fin 4 → ℤ}

/-- **The cube `u` of the preimage of the grid of side `σ` is the set of the points of index `u`**,
for an odd side `σ`. -/
theorem mem_coverCube_iff_arcIdx (hσ : Odd σ) {u z : Fin 4 → ℤ} :
    z ∈ coverCube σ u ↔ ∀ ν, arcIdx σ (z ν) = u ν :=
  forall_congr' fun _ ↦ (arcIdx_eq_iff hσ).symm

/-- **The points of the cube hull** are the points whose indices lie between those of `a` and `b`
in each direction. -/
theorem mem_sites_cubeHull (hσ : 0 < σ) {z : Fin 4 → ℤ} :
    z ∈ (cubeHull σ a b).sites ↔
      ∀ ν, arcIdx σ (a ν) ≤ arcIdx σ (z ν) ∧ arcIdx σ (z ν) ≤ arcIdx σ (b ν) := by
  rw [mem_sites]
  refine forall_congr' fun ν ↦ ?_
  rw [le_arcIdx_iff hσ, arcIdx_le_iff hσ]
  simp only [cubeHull]
  have hσ' : (0 : ℤ) < σ := by exact_mod_cast hσ
  rcases le_or_gt 0 (arcIdx σ (b ν) - arcIdx σ (a ν) + 1) with h0 | h0
  · rw [Nat.cast_mul, Int.toNat_of_nonneg h0]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · rw [Int.toNat_of_nonpos h0.le, mul_zero, Nat.cast_zero, add_zero]
    constructor <;> rintro ⟨h1, h2⟩
    · exact absurd h2 (not_lt.2 h1)
    · exfalso
      nlinarith [mul_le_mul_of_nonneg_left (show arcIdx σ (b ν) + 1 ≤ arcIdx σ (a ν) by omega)
        hσ'.le]

/-- The cube hull is a union of cubes of the preimage of the grid of side `σ`. -/
theorem isUnionOfCubes_cubeHull : (cubeHull σ a b).IsUnionOfCubes σ := fun ν ↦
  ⟨⟨arcIdx σ (a ν), by simp [cubeHull]⟩, dvd_mul_right _ _⟩

/-- **The cube hull contains the box `[a, b]`.** -/
theorem subset_sites_cubeHull (hσ : 0 < σ) {z : Fin 4 → ℤ} (hz : ∀ ν, a ν ≤ z ν ∧ z ν ≤ b ν) :
    z ∈ (cubeHull σ a b).sites :=
  (mem_sites_cubeHull hσ).2 fun ν ↦ ⟨arcIdx_mono (hz ν).1, arcIdx_mono (hz ν).2⟩

/-- **The cube hull of a box of sides less than `σ` has sides of at most `2σ`.** -/
theorem side_cubeHull_le (hσ : 0 < σ) (hab : ∀ ν, b ν < a ν + σ) : (cubeHull σ a b).side ≤ 2 * σ :=
  Finset.sup_le fun ν _ ↦ by
    have := arcIdx_le_arcIdx_add_one hσ (hab ν)
    simp only [cubeHull]
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left σ (by omega)

/-- **Each cube of the cube hull meets `[a, b]`**: every point of the cube hull has the index of a
point of `[a, b]` in each direction (the point of `[a, b]` nearest to it). -/
theorem exists_mem_arcIdx_eq_of_mem_cubeHull (hσ : 0 < σ) (hab : ∀ ν, a ν ≤ b ν)
    {z : Fin 4 → ℤ} (hz : z ∈ (cubeHull σ a b).sites) :
    ∃ w : Fin 4 → ℤ, (∀ ν, a ν ≤ w ν ∧ w ν ≤ b ν) ∧ ∀ ν, arcIdx σ (w ν) = arcIdx σ (z ν) := by
  rw [mem_sites_cubeHull hσ] at hz
  refine ⟨fun ν ↦ max (a ν) (min (b ν) (z ν)), fun ν ↦ ⟨le_max_left _ _,
    max_le (hab ν) (min_le_left _ _)⟩, fun ν ↦ ?_⟩
  dsimp only
  rcases le_total (z ν) (a ν) with h | h
  · rw [max_eq_left (min_le_of_right_le h)]
    exact le_antisymm (hz ν).1 (arcIdx_mono h)
  · rcases le_total (z ν) (b ν) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (hab ν)]
      exact le_antisymm (arcIdx_mono h') (hz ν).2

/-- **The cube hull is the smallest union of cubes containing `[a, b]`**: a box which is a union
of cubes of the preimage of the grid of odd side `σ` and contains `[a, b]` contains the cube hull,
since each cube of the hull meets `[a, b]`. -/
theorem sites_cubeHull_subset (hσ : Odd σ) (hab : ∀ ν, a ν ≤ b ν) {B : CoverBox}
    (hB : B.IsUnionOfCubes σ) (hsub : ∀ z : Fin 4 → ℤ, (∀ ν, a ν ≤ z ν ∧ z ν ≤ b ν) → z ∈ B.sites) :
    (cubeHull σ a b).sites ⊆ B.sites := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := exists_mem_arcIdx_eq_of_mem_cubeHull hσ.pos hab hz
  exact hB.coverCube_subset hσ ⟨w, (mem_coverCube_iff_arcIdx hσ).2 hwz, hsub w hw⟩
    ((mem_coverCube_iff_arcIdx hσ).2 fun _ ↦ rfl)

end CoverBox

end WilsonLoop

end CoreLean
