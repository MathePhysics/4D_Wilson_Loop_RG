import CoreLean.LIIi

/-! # `lem:layer-pair`(ii), LIIj: `k̄` agrees with `k` on the determining set

A point `y` of `T^{(j)}` outside `Ω_{j+1}` is a point of the determining set (of the layer `sc(y) ≤ j`), the centre of its
own block; so `k̄(y) = k(y)`. The ends of a layer bond are such points, hence the data transformed by `k̄` are those
transformed by `k` (the core: "the transformation `k̄` agreeing with `k` on `𝐁`").
* `blockConst_layer_point`, `gaugeLayerData_blockConst`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem cell_self' (S : SeqDom) (j : ℕ) (x : Tor (ellT S.L S.mT)) :
    x ∈ Δ S.L S.k S.mT j x := by
  rw [Δ, mem_cell, sub_self, norm_zero]
  exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)

/-- **`k̄(y) = k(y)` at a point of `T^{(j)}` outside `Ω_{j+1}`.** -/
theorem blockConst_layer_point (T : SeqDom) (k : Site (SequenceAverages.N0 T) → Matˣ) {j : ℕ} (hjk : j ≤ T.k)
    {y : Tor (ellT T.L T.mT)} (hy : y ∈ T.TL j) (hnot : y ∉ T.Ω (j + 1)) :
    blockConst T k (crd T 0 y) = k (crd T 0 y) := by
  set x := crd T 0 y with hxdef
  have hy0 : y ∈ T.TL 0 := SFBounds.T_zero_of_mem T hy
  have hex : T.ef x = y := LayerBump.ef_crd0 T hy0
  set j0 := T.toDomSeq.sc x with hj0def
  have hj0 : j0 ≤ j := by
    by_contra h
    apply hnot
    have hmem : x ∈ T.toDomSeq.Ω (j + 1) := (T.toDomSeq.mem_iff x (j + 1)).2 (by omega)
    rw [← hex]; exact hmem
  have hΩ : y ∈ T.Ω j0 := by rw [← hex]; exact T.ef_mem_sc x
  have hTL : y ∈ T.TL j0 := SignedPerm.TL_anti T hj0 hy
  have hnot0 : y ∉ T.Ω (j0 + 1) := by
    rw [← hex]; exact T.toDomSeq.not_mem_sc_succ x
  have hdet : (j0, y) ∈ T.detSet := ⟨hj0.trans hjk, ⟨⟨hΩ, hTL⟩, hnot0⟩⟩
  have hp : T.ef x ∈ T.Δy (j0, y) := by
    rw [hex]; exact T.mem_Δy.mpr ⟨cell_self' T j0 y, hy0⟩
  unfold blockConst
  rw [determiningBlockOfFine_eq T x ⟨(j0, y), hdet⟩ hp]

/-- **The data transformed by `k̄` are those transformed by `k`.** -/
theorem gaugeLayerData_blockConst (T : SeqDom) (V : LBond T → Matˣ) (k : Site (SequenceAverages.N0 T) → Matˣ) :
    gaugeLayerData T V (blockConst T k) = gaugeLayerData T V k := by
  funext c
  have hjk : c.scale ≤ T.k := c.property.1
  have h1 : blockConst T k (crd T 0 c.val.2.1) = k (crd T 0 c.val.2.1) :=
    blockConst_layer_point T k hjk c.property.2.1 c.property.2.2.2.1
  have hb : T.bend c.scale c.val.2.1 c.val.2.2 ∉ T.Ω (c.scale + 1) := by
    rw [SFBounds.bend_eq_step]; exact c.property.2.2.2.2
  have h2 : blockConst T k (crd T 0 (T.bend c.scale c.val.2.1 c.val.2.2)) =
      k (crd T 0 (T.bend c.scale c.val.2.1 c.val.2.2)) :=
    blockConst_layer_point T k hjk (T.bend_mem c.property.2.1 c.val.2.2) hb
  simp only [gaugeLayerData, h1, h2]

end RetainedSmallField
end CoreLean

end
