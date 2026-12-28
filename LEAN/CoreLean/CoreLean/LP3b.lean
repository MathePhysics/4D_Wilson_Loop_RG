module

public import CoreLean.P3B14a
public import CoreLean.LPV1a
public import CoreLean.P3B24c
public import CoreLean.LP3a

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3b: the chains in the axial gauge

* `near_tildeNeg_two`: a point within `s/2` of a point of `Y^{∼−2}` lies in `Y^{∼−1}` (the cube of the point touches a cube
  of `Y^{∼−2}`, and `(Y^{∼−2})^∼ ⊆ Y^{∼−1}`).
* `chainTransport_one_of_axial`: if `V` agrees on the bonds of a determining block with a configuration `U'` in the axial
  gauge, the mean transports of the averages of `V` along the chain of a site of the block are `id`, and so is their
  product `W(y, x)` (`averaged_transport_congr_on_determining_block`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedChainTransport RetainedInteriorAveragesStep RetainedInteriorParentChain RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

section Geometry

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **A point within `s/2` of `Y^{∼−2}` lies in `Y^{∼−1}`.** -/
theorem near_tildeNeg_two {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y : Set Torus} {x y : Torus} (hx : x ∈ tildeNeg S s 2 Y) (hxy : dist y x ≤ s / 2) :
    y ∈ tildeNeg S s 1 Y := by
  refine tilde_tildeNeg_two S hs hM hp Y ?_
  obtain ⟨c, ⟨hcL, hcG⟩, hxc⟩ := mem_iUnion₂.1 hx
  have hcGrid : c ∈ gridCentres S s (tildeNeg S s 2 Y) :=
    ⟨hcL, fun z hz => mem_iUnion₂.2 ⟨c, ⟨hcL, hcG⟩, hz⟩⟩
  obtain ⟨c', hc'L, hyc'⟩ := cells_cover (p := ellT S.L S.mT) hs y
  have h1 : ‖c' - y‖ ≤ s / 2 := by rw [norm_sub_rev]; exact mem_cell.1 hyc'
  have h2 : ‖y - x‖ ≤ s / 2 := by rw [← dist_eq_norm]; exact hxy
  have h3 : ‖x - c‖ ≤ s / 2 := mem_cell.1 hxc
  have hnorm : ‖c' - c‖ < 2 * s := by
    have e : c' - c = (c' - y) + (y - x) + (x - c) := by abel
    rw [e]
    calc ‖(c' - y) + (y - x) + (x - c)‖ ≤ ‖c' - y‖ + ‖y - x‖ + ‖x - c‖ := norm_add₃_le
      _ ≤ s / 2 + s / 2 + s / 2 := by linarith only [h1, h2, h3]
      _ < 2 * s := by linarith only [hs]
  exact Or.inr (mem_iUnion₂.2 ⟨c', ⟨hc'L, c, hcGrid, lat_near_touch S hs hM hp hcL hc'L hnorm⟩, hyc'⟩)

end Geometry

local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- **The chain of a site of a block in the axial gauge.** -/
theorem chainTransport_one_of_axial (S : SeqDom) (V U' : Cfg[S]) (p : BPt S) (hAx : IsAxialGauge S U')
    (hAg : AgreesOnDeterminingBlock S p 0 V U') (x : Fine[S]) (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    ∀ r (hr : 0 + r ≤ p.val.1), chainTransport S .mean V 0 x r (hr.trans p.property.1) = 1 := by
  have hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := fun j hj =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (level_size S (hj.trans_le p.property.1))
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hlt : 0 + r < p.val.1 := by omega
    have hz : levelPoint S (0 + r) (chainSite S 0 x r) ∈ S.Δy p.val :=
      chainSite_mem_block S p 0 x hx r hlt.le
    have hpar := parent_mem_determining_block S p hlt _ hz
    simp only [chainTransport]
    rw [ih hlt.le, mul_one, averaged_transport_congr_on_determining_block S .mean p hSize hAg hlt _ hpar]
    exact hAx p (0 + r) hlt _ hpar _

end RetainedSmallField
end CoreLean

end
