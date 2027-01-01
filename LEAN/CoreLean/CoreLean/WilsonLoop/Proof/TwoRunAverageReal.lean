module

import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.TwoRunCubes
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# Averaging boxes of the retained parameter field

In the proof of Supplement `prop:two-run-parameter-fields`, one inserts the average
`Y(𝓗^B)` into the linearising equation of run A before computing the residual
`eq:parameter-residual`. The box inclusion here supplies the curvature hypothesis for
the reality of the average in `TwoRunStep.exists_averagedField_mem_lie`.

## Main statements

* `SeqDom.IsLocalShift.boxR_subset_preimage_enlargement` puts a bond or plaquette
  rectangle in the fine enlargement of any set containing its first corner.
* `TwoRunStep.IsParameter.boxR_subset_preimage_Y` places the whole box of a bond
  starting in `Z^A(σ)` in the region where the curvature hypothesis holds.

## Implementation notes

The box lies within `2a₀` of the first endpoint. The enlargement of `Z^B(σ)` contains
all sites of run B within `4a₀` of `Z^A(σ)`, even though its radius is expressed in the
spacings of run B.

## References

* Supplement `def:two-run-step`, `lem:moved-average`(i), `eq:moved-average-field`,
  `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RegularAverages
  WalkLocal

/-! ### Boxes in the fine lattice of a local shift -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- Every site in the rectangle of a coarse plaquette lies within `2a₀` of its first
corner in the torus. Taking the two directions equal gives the rectangle of a bond
in Supplement `lem:moved-average`(i). -/
theorem dist_le_of_mem_boxR
    {y : Site (nn (hS A) A.mT (A.k + 1) 1)} {μ ν : Fin 4}
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : z ∈ boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ ν)) :
    dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 2 * a0 A := by
  -- The coordinate bounds still control the torus distance across a periodic boundary.
  have hd : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1 := by
    refine LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun i ↦ ?_
    simp only [loD, hiD]
    split <;> omega
  have hL : 3 * hS A + 1 ≤ 2 * A.L := by
    have := L_eq A
    omega
  rw [← sh.ef_up]
  refine (WalkFamilies.dist_ef_eq (S := sh.fine) z _).trans_le ?_
  rw [← L_mul_a0_fine (s := sh), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd.trans hL) (a0_pos sh.fine).le

variable {Z : Set (Tor (ellT A.L A.mT))}

/-- The enlargement of `Z` in run B includes the closed ball of radius `4a₀` around
each point of `Z`, where `a₀` is the spacing of run A (Supplement `def:two-run-step`).
The next scale in run B is at least scale one, whose spacing is `a₀`. -/
theorem mem_enlargement_of_dist {p q : Tor (ellT A.L A.mT)} (hp : p ∈ Z)
    (hq : dist q p ≤ 4 * a0 A) :
    q ∈ retainedTripleSetEnlargement (S := sh.fine) Z := by
  refine ⟨p, hp, hq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [← L_mul_a0_fine (s := sh)]
  exact L_mul_a0_fine_le_sp _

/-- **The full rectangle is in the enlargement** (Supplement `lem:moved-average`(i)).
This applies to the box of a bond when `μ = ν` and of a plaquette otherwise. It needs
only membership of its first corner in `Z`, with no condition on the other corners. -/
theorem boxR_subset_preimage_enlargement (μ ν : Fin 4)
    (y : Site (nn (hS A) A.mT (A.k + 1) 1))
    (hy : A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) ∈ Z) :
    boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ ν) ⊆
      sh.fine.ef ⁻¹' retainedTripleSetEnlargement (S := sh.fine) Z := by
  intro z hz
  refine sh.mem_enlargement_of_dist hy ((sh.dist_le_of_mem_boxR hz).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (a0_pos A).le

end Lattices.SeqDom.IsLocalShift

/-! ### The averaging region of a step -/

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

section Region

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The averaging box lies in the region of run B** (Supplement `lem:moved-average`(i)
in `prop:two-run-parameter-fields`). Only the first endpoint of the bond of run A
needs to belong to `Z^A(σ)`. -/
theorem IsParameter.boxR_subset_preimage_Y (hs : T.IsParameter Yc σ s)
    (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1))
    (hy : T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ T.zA Yc σ) :
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
      T.shift.fine.ef ⁻¹' T.Y := by
  have hbox := T.shift.boxR_subset_preimage_enlargement μ μ y (T.zA_subset_zB hs hy)
  exact fun _ hz ↦ hs.mem_of_mem_enlargement (hbox hz)

end Region

end WilsonLoop.TwoRunStep

end CoreLean
