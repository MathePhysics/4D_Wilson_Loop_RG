module

public import CoreLean.GridDG1

@[expose] public section

/-! # `lem:derived-grid-maps`, DG3: the domains of the minimal sequences under a grid map

* A cube of an odd grid lies in a union `A` of cubes of an odd grid iff the fine sites within `h` of its centre lie in
  `A` (`cell_sub_iff`); so the conditions defining the cubes of `Ω_l(Z)` are conditions on the fine balls about their
  centres (`cond_le_iff`, `cond_lt_iff`).
* A grid map carries the fine balls about the sites of `X` in a set `A ⊂ X` onto those about their images in `τ(A)`
  (`GridMap.ball_iff`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField

section Gen

variable {S : SeqDom} {h hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}

/-- **The first condition of `Ω_1`**: the cube lies in `Z` at a distance of at least `Da₀` from `Zᶜ`, `D ≥ 1`, iff the
fine ball of the radius `h + D` about its centre lies in `Z`. -/
theorem cond_le_iff (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {D : ℕ} (hD : 1 ≤ D) :
    (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c ⊆ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C ∧
      ((cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ.Nonempty →
        (D : ℝ) * SequenceAverages.a0 S ≤ setDist (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ
          (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c))) ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + D →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  rw [cell_sub_iff hC hc, le_setDist_iff hC hc hD]
  exact ⟨fun h' => h'.2, fun h' => ⟨fun y hy => h' y (by omega), h'⟩⟩

/-- **The condition of `Ω_{l+1}`**: the cube lies in `Ω` at a distance greater than `da₀` from `Ωᶜ` iff the fine ball
of the radius `h + d + 1` about its centre lies in `Ω`. -/
theorem cond_lt_iff (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    (d : ℕ) :
    (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c ⊆ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C ∧
      ((cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ.Nonempty →
        (d : ℝ) * SequenceAverages.a0 S < setDist (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ
          (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c))) ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + (d + 1) →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  rw [cell_sub_iff hC hc, lt_setDist_iff hC hc d]
  exact ⟨fun h' => h'.2, fun h' => ⟨fun y hy => h' y (by omega), h'⟩⟩

end Gen

end GridMaps
end CoreLean
