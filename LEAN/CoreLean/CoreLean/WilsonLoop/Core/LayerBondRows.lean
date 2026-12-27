module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic

/-!
# The first ends of the bonds of the layers, and the rows of a field of one layer

API for the bonds of the layers of a sequence of domains read on the lattices `T^{(j)}` of the
scales (`DomainSeq.lbondSite`) and for upstream's rows of a field of `𝔤` on one lattice `T^{(j)}`
(`DomainSeq.lieRows`, `DomainSeq.layerRows`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.crd_eq_cast_lbondSite`: upstream's coordinates `crd` of the first
  end of a bond of the layers are the transported `lbondSite`.
* `CoreLean.WilsonLoop.DomainSeq.lieRows_single_apply_mk`,
  `CoreLean.WilsonLoop.DomainSeq.lieRows_single_apply_of_ne`: the rows of a field of the layer `j`
  are its values on the bonds of the scale `j`, and `0` on the others.

## Implementation notes

`crd_eq_cast_lbondSite` and the rows lemmas belong next to `lbondSite` (`Core/LayerBondBridge.lean`)
and `lieRows` (`Core/BackgroundFieldAnalytic.lean`); both files are in the import closure of
upstream's library, so they are stated here to spare a rebuild of it.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R) (hG : G.LieInput)

/-- Upstream's coordinates `crd` of the first end of a bond of the layers of `D.toSeqDom`, on the
lattice of its scale, are the point `lbondSite` of `T^{(j)}`, transported. -/
theorem crd_eq_cast_lbondSite (c : LBond D.toSeqDom) :
    crd D.toSeqDom c.scale c.1.2.1 = (D.lbondSite c).cast (Scales.cellNum_eq_nn c.2.1) :=
  (Site.cast_cast_symm _ _).symm

/-- The row of a field `B` of the layer `j` at a bond `(y, μ)` of the scale `j` is `B` at the
bond `(μ, y)` of `T^{(j)}`, read through upstream's coordinates `crd`. -/
theorem lieRows_single_apply_mk {j : ℕ} (B : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    {y : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} {μ : Fin 4}
    (hc : IsLayerBond D.toSeqDom (j, y, μ)) :
    D.lieRows hG (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B)
        (⟨(j, y, μ), hc⟩ : LBond D.toSeqDom) =
      LieSpace.val (B (μ, (crd D.toSeqDom j y).cast (Scales.cellNum_eq_nn hc.1).symm)) := by
  change LieSpace.val (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B j
    (μ, D.lbondSite ⟨(j, y, μ), hc⟩)) = _
  rw [Pi.single_eq_same, show crd D.toSeqDom j y = _ from D.crd_eq_cast_lbondSite ⟨(j, y, μ), hc⟩]
  exact congrArg (fun x ↦ LieSpace.val (B (μ, x))) (Site.cast_cast_symm _ _).symm

/-- The row of a field of the layer `j` at a bond of another scale is `0`. -/
theorem lieRows_single_apply_of_ne {j : ℕ} (B : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    {c : LBond D.toSeqDom} (hc : c.scale ≠ j) :
    D.lieRows hG (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B) c = 0 := by
  rw [lieRows_apply, Pi.single_eq_of_ne hc]
  rfl

end DomainSeq

end WilsonLoop

end CoreLean
