module

public import CoreLean.P3B14a
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2b: points near a union of cubes lie in its neighbourhood

A point of the torus at a distance less than `s` from a point of a union `Y` of cubes of the grid of side `s` lies in a
cube touching a cube of `Y` (`lat_near_touch`), hence in `Y^∼`.
* `mem_tilde_of_near`. -/

open Set

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

theorem mem_tilde_of_near {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y : Set Torus} (hY : IsCubeUnion S s Y) {x y : Torus} (hy : y ∈ Y) (hxy : dist x y < s) :
    x ∈ tilde S s Y := by
  obtain ⟨C, hCL, rfl⟩ := hY
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hcG : c ∈ gridCentres S s (cubesOf S s C) :=
    ⟨hCL hc, fun z hz => mem_iUnion₂.2 ⟨c, hc, hz⟩⟩
  obtain ⟨c', hc'L, hxc'⟩ := cells_cover (p := ellT S.L S.mT) hs x
  have hnorm : ‖c' - c‖ < 2 * s := by
    have h1 : ‖x - c'‖ ≤ s / 2 := mem_cell.1 hxc'
    have h2 : ‖y - c‖ ≤ s / 2 := mem_cell.1 hyc
    have h3 : ‖x - y‖ < s := by rwa [← dist_eq_norm]
    calc ‖c' - c‖ = ‖-(x - c') + (x - y) + (y - c)‖ := by congr 1; abel
      _ ≤ ‖-(x - c')‖ + ‖x - y‖ + ‖y - c‖ := norm_add₃_le
      _ < 2 * s := by rw [norm_neg]; linarith
  have hT := lat_near_touch S hs hM hp (hCL hc) hc'L hnorm
  exact Or.inr (mem_iUnion₂.2 ⟨c', ⟨hc'L, c, hcG, hT⟩, hxc'⟩)

end CoreLean.RetainedSmallField

end
