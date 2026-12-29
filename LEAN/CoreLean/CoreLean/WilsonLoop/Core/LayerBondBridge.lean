module

public import CoreLean.RetainedLandauGaugeData
public import CoreLean.WilsonLoop.Core.LocalAverages
public import CoreLean.WilsonLoop.Core.GridCentresTorus
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.TorusLatticesPatches

/-!
# The bonds of the layers and the data on them — `layerBonds ≃ LBond`, `Data.toLayer`

The positive bonds of the layers `Γ_j` of a sequence of domains (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after `def:sequence`) carry the data `V` of
the variational problem (`def:regular-fields`(ii), `def:regular-data`).  We index them by the
scale `j ≤ k` and a pair `(μ, y)`, `y` a point of `T^{(j)}` read on the lattice with
`S.cellNum j` points per side (`CoreLean.WilsonLoop.DomainSeq.layerBonds`); upstream indexes them
by triples `(j, y, μ)`, `y` a point of the torus (`CoreLean.SequenceIndex.LBond`), and its data
are functions `LBond S → GL(N, ℂ)` (`CoreLean.RetainedGauge.layerData`,
`CoreLean.RetainedVariational.DataFibre`).  This file identifies the two indexings for the
sequence `D.toSeqDom` (`Core/SeqDomBridge.lean`) and the data on them.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.toLBond`: a bond of a layer of `D` as a bond of the layers of
  `D.toSeqDom`.
* `CoreLean.WilsonLoop.DomainSeq.lbondSite`: the first end of a bond of the layers of
  `D.toSeqDom`, as a point of `T^{(j)}` on our lattice.
* `CoreLean.WilsonLoop.DomainSeq.layerBondEquiv`: the bonds of the layers of `D`, with their
  scales, are the bonds of the layers of `D.toSeqDom`.
* `CoreLean.WilsonLoop.DomainSeq.bptSite`: a point of the determining set `𝐁` of `D.toSeqDom`,
  as a point of `T^{(j)}` on our lattice.
* `CoreLean.WilsonLoop.Data.toLayer`: our data (a field on every lattice `T^{(j)}`) restricted to
  the bonds of the layers, as upstream's data `LBond → GL(N, ℂ)`.

## Main statements

* `CoreLean.WilsonLoop.Scales.emb_centre_add_unit`: the ends of the bond `(μ, y)` of `T^{(j)}` are
  the points `y` and `y + a_j e_μ` of the torus.
* `CoreLean.WilsonLoop.DomainSeq.crd_emb_centre`: upstream's coordinates `crd` of a point of
  `T^{(j)}` are its coordinates on our lattice, transported along `cellNum = nn`.
* `CoreLean.WilsonLoop.DomainSeq.isLayerBond_iff`: the layer bonds of the two models agree.
* `CoreLean.WilsonLoop.DomainSeq.centre_bptSite_mem`: the points of `𝐁` of `D.toSeqDom` are
  points of the layers `Γ_j` of `D`.
* `CoreLean.WilsonLoop.Data.toLayer_toLBond`: `V.toLayer` at the bond `(μ, y)` of `Γ_j` is
  `V_j(μ, y)`.
* `CoreLean.WilsonLoop.DomainSeq.layerData_toLBond`: on the domain of the averages read by the
  constraints, upstream's `layerData` at a bond of a layer is our average `M^j(U)` there;
  `layerData_mem`: on the torus it takes its values in `G`.
* `CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff`: upstream's retained layer
  bonds (`BlockFormDirichlet.retainedLayerBonds`) of a support `W` are the bonds of the layers
  with both ends in `W`.
* `CoreLean.WilsonLoop.DomainSeq.layerData_eq_toLayer_iff`: on that domain (for `W = 𝕋`), the
  constraints `M^j(U)(c) = V(c)` of `𝔙(V)` at all the bonds of the layers say that upstream's
  `layerData` of `U` is `V.toLayer`; `layerData_eq_toLayer_averages`: `layerData` of `U` is
  `Data.averages hr U` read on these bonds.

The additions to upstream which this file uses, `CoreLean.Lattices.coe_val_mul_eta` (a coordinate
of the torus from any integer representative) and `CoreLean.SequenceIndex.step_eq_single`
(`a_j e_μ = Pi.single μ a_j`), are in `Core/TorusLatticesPatches.lean`.

## Implementation notes

Our `Data G S` is a field on every lattice `T^{(j)}` (`CoreLean.WilsonLoop.Data`); only its
values on the bonds of the layers enter the problem, and `Data.toLayer` keeps exactly those, so it
is not injective.  Upstream's data are the Core's data (functions on the bonds of `𝐁`'s layers).
The fine configurations of upstream are `(U.cast D.size_eq_N0).toConfig`
(`CoreLean.WilsonLoop.GField.cast`, `CoreLean.WilsonLoop.GField.toConfig_cast`).

## References

* Core, `def:sequence` and the remark after it, `def:regular-fields`(ii), `def:average`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The points of `T^{(j)}` on the torus -/

namespace Scales

variable {S : Scales} {j : ℕ}

/-- The fine site of a point `y` of `T^{(j)}` has the coordinates `L^j y_ν`. -/
theorem val_centre_cells (hj : j ≤ S.k) (y : Site (S.cellNum j)) (ν : Fin 4) :
    ((S.cells j hj).centre y ν).val = S.L ^ j * (y ν).val := by
  change (blockCtr (S.L ^ j) (y ν) : ZMod S.size).val = _
  rw [blockCtr, ZMod.val_natCast, Nat.mod_eq_of_lt]
  calc S.L ^ j * (y ν).val < S.L ^ j * S.cellNum j :=
        Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos S.L_pos j)
    _ = S.size := S.L_pow_mul_cellNum (by omega)

/-- A coordinate of the point of the torus of a point `y` of `T^{(j)}`: `L^j t a₀ = t a_j` for any
integer representative `t` of `y_ν`. -/
theorem emb_centre_apply (hj : j ≤ S.k) (y : Site (S.cellNum j)) (ν : Fin 4) {t : ℤ}
    (ht : (t : ZMod (S.cellNum j)) = y ν) :
    S.emb ((S.cells j hj).centre y) ν =
      (((t : ℝ) * sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) :=
  emb_grid_centre_apply _ y ν ht

/-- **The ends of a bond of `T^{(j)}` on the torus**: the bond `(μ, y)` from `y` to `y + e_μ` of
the lattice `T^{(j)}` has the ends `y` and `y + a_j e_μ` on the torus. -/
theorem emb_centre_add_unit (hj : j ≤ S.k) (y : Site (S.cellNum j)) (μ : Fin 4) :
    S.emb ((S.cells j hj).centre (y + unit _ μ)) =
      S.emb ((S.cells j hj).centre y) +
        Pi.single μ ((sp S.L S.k j : ℝ) : AddCircle (ellT S.L S.mT)) :=
  emb_grid_centre_add_single _ y μ

end Scales

/-! ### The bonds of the layers -/

namespace DomainSeq

open Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- Upstream's `hS` of `D.toSeqDom` is `Scales.blockRadius`. -/
@[simp] theorem hS_toSeqDom : hS D.toSeqDom = S.blockRadius := rfl

/-- Upstream's fine lattice of `D.toSeqDom` is `nn h m_𝕋 k 0`, `h = Scales.blockRadius`. -/
theorem N0_toSeqDom : SequenceAverages.N0 D.toSeqDom = nn S.blockRadius S.mT S.k 0 := rfl

/-- Upstream's coordinates of a point `x a₀` of the torus at the scale `j`
(`CoreLean.SequenceAverages.crd`): the coordinates of `x` divided by `L^j`. -/
theorem crd_emb (j : ℕ) (x : Site S.size) :
    crd D.toSeqDom j (S.emb x) =
      fun ν ↦ (((x ν).val / S.L ^ j : ℕ) : ZMod (nn S.blockRadius S.mT S.k j)) := by
  have hinv : Function.invFun (Lattices.emb (N := SequenceAverages.N0 D.toSeqDom) S.L S.k S.mT)
      (S.emb x) = x.cast D.size_eq_N0 := by
    have := Function.leftInverse_invFun (emb_injective (L := S.L) (k := S.k) (m := S.mT) S.L_pos
      (N0_eq D.toSeqDom)) (x.cast D.size_eq_N0)
    rwa [emb_cast] at this
  funext ν
  simp only [crd, toSeqDom_L, toSeqDom_k, toSeqDom_mT, hinv, Site.val_cast_apply]
  rfl

/-- **Upstream's coordinates of a point of `T^{(j)}`** (`CoreLean.SequenceAverages.crd`) are its
coordinates on our lattice `T^{(j)}`, transported along `cellNum = nn`. -/
theorem crd_emb_centre {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    crd D.toSeqDom j (S.emb ((S.cells j hj).centre y)) = y.cast (cellNum_eq_nn hj) := by
  have hv := val_centre_cells hj y
  generalize (S.cells j hj).centre y = x at hv ⊢
  rw [crd_emb, Site.cast_eq_natCast_val]
  funext ν
  rw [hv ν, Nat.mul_div_cancel_left _ (pow_pos S.L_pos j)]

/-- **A point of `T^{(j)}` of the torus is the centre of the cell of its coordinates**. -/
theorem emb_centre_crd {j : ℕ} (hj : j ≤ S.k) {y : Tor (ellT S.L S.mT)}
    (hy : y ∈ T S.L S.k S.mT j) :
    S.emb ((S.cells j hj).centre
      ((crd D.toSeqDom j y).cast (cellNum_eq_nn hj).symm : Site (S.cellNum j))) = y := by
  have hy0 : y ∈ T S.L S.k S.mT 0 :=
    lat_subset (natCast_pow_mul_sp S.L S.k j 0).symm hy
  obtain ⟨x, rfl⟩ : y ∈ Set.range S.emb := S.range_emb.symm ▸ hy0
  obtain ⟨z, hz⟩ : ∃ z : Site (S.cellNum j), (S.cells j hj).centre z = x :=
    ⟨_, CubeGrid.centre_cubeOf_eq_self_iff.2 (emb_mem_T_iff.1 hy)⟩
  have h := D.crd_emb_centre hj z
  rw [hz] at h
  rw [h, Site.cast_cast, Site.cast_rfl]
  exact congrArg S.emb hz

/-- **The layer bonds of the two models agree**: the triple `(j, y, μ)` of the point `y` of
`T^{(j)}` is a positive bond of the layer `Γ_j` of `D.toSeqDom` (upstream's
`CoreLean.SequenceIndex.IsLayerBond`) if and only if `(μ, y)` is a bond of the layer `Γ_j` of `D`
(the remark after `def:sequence`). -/
theorem isLayerBond_iff {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) :
    IsLayerBond D.toSeqDom (j, S.emb ((S.cells j hj).centre b.2), b.1) ↔
      b ∈ D.layerBonds j hj := by
  -- the sum in the torus of `D.toSeqDom`, as in `IsLayerBond` (`SeqDomBridge.lean`, notes)
  have hstep : HAdd.hAdd (α := Tor (ellT D.toSeqDom.L D.toSeqDom.mT))
      (β := Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (S.emb ((S.cells j hj).centre b.2))
        (step D.toSeqDom j b.1) = S.emb ((S.cells j hj).centre (b.2 + unit _ b.1)) := by
    rw [step_eq_single]
    exact (emb_centre_add_unit hj b.2 b.1).symm
  have hT : S.emb ((S.cells j hj).centre b.2) ∈ D.toSeqDom.TL j :=
    emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)
  rw [mem_layerBonds]
  generalize (S.cells j hj).centre b.2 = c₁ at hstep hT ⊢
  generalize (S.cells j hj).centre (b.2 + unit _ b.1) = c₂ at hstep ⊢
  simp only [IsLayerBond, hstep, emb_mem_toSeqDom_Ω]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hj, hT, h⟩⟩

/-- A bond `(μ, y)` of the layer `Γ_j` of `D` as the bond `(j, y, μ)` of the layers of
`D.toSeqDom` (upstream's `CoreLean.SequenceIndex.LBond`). -/
def toLBond {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    LBond D.toSeqDom :=
  ⟨(j, S.emb ((S.cells j hj).centre b.2), b.1), (D.isLayerBond_iff hj b).2 hb⟩

@[simp]
theorem toLBond_scale {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) : (D.toLBond hj b hb).scale = j :=
  rfl

@[simp]
theorem toLBond_val {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) :
    (D.toLBond hj b hb).val = (j, S.emb ((S.cells j hj).centre b.2), b.1) :=
  rfl

/-- The first end of a bond of the layers of `D.toSeqDom`, as a point of the lattice `T^{(j)}`
of `S`, `j` its scale. -/
def lbondSite (c : LBond D.toSeqDom) : Site (S.cellNum c.scale) :=
  (crd D.toSeqDom c.scale c.1.2.1).cast (cellNum_eq_nn c.2.1).symm

/-- The first end of a bond of the layers of `D.toSeqDom` is the centre of the cell of
`lbondSite`. -/
theorem emb_centre_lbondSite (c : LBond D.toSeqDom) :
    S.emb ((S.cells c.scale c.2.1).centre (D.lbondSite c)) = c.1.2.1 :=
  D.emb_centre_crd c.2.1 c.2.2.1

/-- The bond `(μ, y)` of `T^{(j)}` of a bond of the layers of `D.toSeqDom` is a bond of the layer
`Γ_j` of `D`. -/
theorem mem_layerBonds_lbondSite (c : LBond D.toSeqDom) :
    (c.1.2.2, D.lbondSite c) ∈ D.layerBonds c.scale c.2.1 :=
  (D.isLayerBond_iff c.2.1 _).1 (by
    convert c.2 using 1
    exact Prod.ext rfl (Prod.ext (D.emb_centre_lbondSite c) rfl))

@[simp]
theorem lbondSite_toLBond {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) : D.lbondSite (D.toLBond hj b hb) = b.2 := by
  change (crd D.toSeqDom j (S.emb ((S.cells j hj).centre b.2))).cast (cellNum_eq_nn hj).symm = b.2
  rw [D.crd_emb_centre hj, Site.cast_cast, Site.cast_rfl]

/-- The bonds of the layers of `D`, with their scales: the pairs of a scale `j ≤ k` and a bond of
the layer `Γ_j`. -/
abbrev LayerBond := (j : Fin (S.k + 1)) × D.layerBonds j (Fin.is_le j)

/-- **The bonds of the layers of `D` are those of `D.toSeqDom`** (upstream's
`CoreLean.SequenceIndex.LBond`). -/
def layerBondEquiv : D.LayerBond ≃ LBond D.toSeqDom where
  toFun b := D.toLBond (Fin.is_le b.1) b.2.1 b.2.2
  invFun c := ⟨⟨c.scale, Nat.lt_succ_of_le c.2.1⟩, ⟨_, D.mem_layerBonds_lbondSite c⟩⟩
  left_inv := by
    rintro ⟨j, b, hb⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl (D.lbondSite_toLBond _ b hb))))
  right_inv c := Subtype.ext (Prod.ext rfl (Prod.ext (D.emb_centre_lbondSite c) rfl))

@[simp]
theorem layerBondEquiv_apply (b : D.LayerBond) :
    D.layerBondEquiv b = D.toLBond (Fin.is_le b.1) b.2.1 b.2.2 :=
  rfl

/-! ### The points of `𝐁` -/

/-- A point of the determining set `𝐁` of `D.toSeqDom` (upstream's
`CoreLean.SequenceIndex.BPt`), as a point of the lattice `T^{(j)}` of `S`, `j` its scale. -/
def bptSite (y : BPt D.toSeqDom) : Site (S.cellNum y.1.1) :=
  (crd D.toSeqDom y.1.1 y.1.2).cast (cellNum_eq_nn y.2.1).symm

/-- A point of `𝐁` of `D.toSeqDom` is the centre of the cell of `bptSite`. -/
theorem emb_centre_bptSite (y : BPt D.toSeqDom) :
    S.emb ((S.cells y.1.1 y.2.1).centre (D.bptSite y)) = y.1.2 :=
  D.emb_centre_crd y.2.1 y.2.2.1.2

/-- Upstream's coordinates of a point of `𝐁` are those of `bptSite`, transported along
`cellNum = nn`. -/
theorem crd_eq_cast_bptSite (y : BPt D.toSeqDom) :
    crd D.toSeqDom y.1.1 y.1.2 = (D.bptSite y).cast (cellNum_eq_nn y.2.1) :=
  (Site.cast_cast_symm _ _).symm

/-- **The points of `𝐁` of the two models agree**: the point of `T^{(j)}` of a point of `𝐁` of
`D.toSeqDom` of scale `j` is a point of the layer `Γ_j = Ω_j^{(j)} \ Ω_{j+1}` of `D`. -/
theorem centre_bptSite_mem (y : BPt D.toSeqDom) :
    (S.cells y.1.1 y.2.1).centre (D.bptSite y) ∈ D.Ω y.1.1 \ D.Ω (y.1.1 + 1) := by
  have hy := y.2.2
  rw [SeqDom.Γ, ← D.emb_centre_bptSite y] at hy
  exact Finset.mem_sdiff.2 ⟨D.emb_mem_toSeqDom_Ω.1 hy.1.1, fun h ↦ hy.2 (D.emb_mem_toSeqDom_Ω.2 h)⟩

/-! ### The retained layer bonds of a support -/

variable {D} in
/-- **Upstream's retained layer bonds of a support** are the bonds of the layers with both ends
in it: the bond `(j, y, μ)` of the layers of `D.toSeqDom` of a bond `(μ, y)` of `Γ_j` lies in
`retainedLayerBonds` of the points of the transported support `W` if and only if both ends of
`(μ, y)` lie in `W` (Core, `def:support`(ii)). -/
theorem toLBond_mem_retainedLayerBonds_iff {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.toLBond hj b hb ∈ BlockFormDirichlet.retainedLayerBonds D.toSeqDom
        (D.toSeqDom.ef '' (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) ↔
      (S.cells j hj).centre b.2 ∈ W ∧ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W := by
  have hbend : D.toSeqDom.bend j (S.emb ((S.cells j hj).centre b.2)) b.1 =
      S.emb ((S.cells j hj).centre (b.2 + unit _ b.1)) :=
    (emb_centre_add_unit hj b.2 b.1).symm
  have hW : D.toSeqDom.ef '' (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) =
      S.emb '' (W : Set (Site S.size)) := D.ef_image_cast
  change S.emb ((S.cells j hj).centre b.2) ∈ D.toSeqDom.ef '' _ ∧
    D.toSeqDom.bend j (S.emb ((S.cells j hj).centre b.2)) b.1 ∈ D.toSeqDom.ef '' _ ↔ _
  rw [hbend, hW]
  exact and_congr S.emb_injective.mem_set_image S.emb_injective.mem_set_image

end DomainSeq

/-! ### The data on the bonds of the layers -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) [NeZero R]

/-- **Data as upstream's data on the bonds of the layers**: the values of `V` on the bonds of the
layers of `D`, as a function on upstream's `CoreLean.SequenceIndex.LBond D.toSeqDom` (Core,
`def:regular-fields`(ii): the data of `𝔙(V)` are given on the bonds of the layers). -/
def toLayer (V : Data G S) (c : LBond D.toSeqDom) : GLN :=
  V c.scale c.1.2.2 (D.lbondSite c)

/-- `V.toLayer` at the bond `(μ, y)` of the layer `Γ_j` is `V_j(μ, y)`. -/
@[simp]
theorem toLayer_toLBond (V : Data G S) {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) : V.toLayer D (D.toLBond hj b hb) = V j b.1 b.2 := by
  rw [toLayer, D.lbondSite_toLBond]
  rfl

/-- The data on the bonds of the layers take their values in `G`. -/
theorem toLayer_mem (V : Data G S) (c : LBond D.toSeqDom) : V.toLayer D c ∈ G.carrier :=
  (V _ _ _).2

end Data

/-! ### Upstream's `layerData` of a fine field -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {W : Finset (Site S.size)}

/-- **Upstream's `layerData` is our average at the bonds of the layers**: for a fine field in the
domain of the averages read by the constraints on `W` and a bond of a layer `Γ_j` with both ends in
`W`, upstream's `CoreLean.RetainedGauge.layerData` (the holomorphic average `Mpow`) at the bond is
our average `M^j(U)` there (Core, `def:average`, `def:regular-fields`(ii)). -/
theorem layerData_toLBond {U : GField G S.size} (hU : U ∈ layerAvgDomain hr D W) {j : ℕ}
    (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hb₁ : (S.cells j hj).centre b.2 ∈ W) (hb₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W) :
    RetainedGauge.layerData D.toSeqDom (U.cast D.size_eq_N0).toConfig (D.toLBond hj b hb) =
      fieldAverage S hr j hj U b.1 b.2 := by
  rw [fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain hr hU hj hb hb₁ hb₂,
    RetainedGauge.layerData, RetainedGauge.averaged]
  simp only [toLBond_scale, toLBond_val]
  rw [D.crd_emb_centre hj]
  rfl

/-- **Upstream's `layerData` of a field takes its values in `G`**: on the domain of the averages
read by the constraints on the torus, upstream's data `CoreLean.RetainedGauge.layerData` of a fine
field at every bond of the layers is our average `M^j(U)` there (`layerData_toLBond`), a field with
values in `G` (Core, `def:average`, `def:regular-fields`(ii)).  Upstream's counterparts read the
field through its charts: `RetainedGauge.layerData_mem_of_chart`
(`RetainedLandauConstraintDataBound.lean`) and
`RetainedVariational.retained_supported_background_layer_data_group`
(`RetainedSupportMovedMinimiserUniform.lean`). -/
theorem layerData_mem {U : GField G S.size} (hU : U ∈ layerAvgDomain hr D Finset.univ)
    (c : LBond D.toSeqDom) :
    RetainedGauge.layerData D.toSeqDom (U.cast D.size_eq_N0).toConfig c ∈ G.carrier := by
  obtain ⟨b, rfl⟩ := D.layerBondEquiv.surjective c
  rw [layerBondEquiv_apply,
    layerData_toLBond hr hU _ _ (Finset.mem_univ _) (Finset.mem_univ _)]
  exact (fieldAverage S hr _ _ U _ _).2

/-- **The constraints of `𝔙(V)` are upstream's `layerData = V.toLayer`**: on the domain of the
averages read by the constraints on the torus, a fine field satisfies the constraints
`M^j(U)(c) = V(c)` at every bond of every layer (Core, `def:regular-fields`(ii)) if and only if
upstream's `CoreLean.RetainedGauge.layerData` of its configuration is `V.toLayer`. -/
theorem layerData_eq_toLayer_iff {U : GField G S.size}
    (hU : U ∈ layerAvgDomain hr D Finset.univ) {V : Data G S} :
    RetainedGauge.layerData D.toSeqDom (U.cast D.size_eq_N0).toConfig = V.toLayer D ↔
      ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
        fieldAverage S hr j hj U b.1 b.2 = V j b.1 b.2 := by
  rw [funext_iff, ← D.layerBondEquiv.forall_congr_right]
  simp only [Sigma.forall, Subtype.forall, layerBondEquiv_apply,
    layerData_toLBond hr hU _ _ (Finset.mem_univ _) (Finset.mem_univ _), Data.toLayer_toLBond,
    Subtype.coe_inj]
  exact ⟨fun h j hj b hb ↦ h ⟨j, Nat.lt_succ_of_le hj⟩ b hb, fun h j b hb ↦ h j _ b hb⟩

/-- **Upstream's data of a field are its averages**: on the domain of the averages of the layers,
upstream's `RetainedGauge.layerData` of the configuration of `V` is `Data.averages hr V` read on
the bonds of the layers (`layerData_eq_toLayer_iff`). -/
theorem layerData_eq_toLayer_averages {V : GField G S.size}
    (hV : V ∈ layerAvgDomain hr D Finset.univ) :
    RetainedGauge.layerData D.toSeqDom (V.cast D.size_eq_N0).toConfig =
      (Data.averages hr V).toLayer D :=
  (D.layerData_eq_toLayer_iff hr hV).2 fun j hj b _ ↦ by rw [Data.averages_apply_of_le hr _ hj]

end DomainSeq

end WilsonLoop

end CoreLean
