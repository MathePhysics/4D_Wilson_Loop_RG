module

public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.MinimiserAtReferenceCentre
public import CoreLean.WilsonLoop.Core.MinimiserDataCurve
public import CoreLean.WilsonLoop.Core.PairData
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The minimiser, its data and its operators on the two lattices

The statements on the minimiser of a localised sequence are made on the fine lattice of the scales,
those on its operators on the lattice of the operators and for a smaller block size.  This file
translates between them.

## Main statements

* `CoreLean.WalkLocal.continuationPairData_retainedBaseReblock_iff`: the pair data do not read the
  block size.
* `CoreLean.WilsonLoop.DomainSeq.toLayer_gauge_cellGauge_apply`: the transform of data by the values
  of a gauge transformation at the points of the determining set.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_eq_gaugedConfig`: the minimiser as a gauged
  move on the lattice of the operators.
* `CoreLean.WilsonLoop.DomainSeq.bc_eq_of_mem_Δy`: the sites of a determining block have one point.

## References

* Core `lem:complex-minimisers`, `def:sequence`, `def:chain-pair`(ii), `lem:stage-invariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SequenceAverages SequenceIndex RetainedVariational

/-- **The operators of `lem:continuation-independence` do not read the block size.** -/
theorem continuationPairData_retainedBaseReblock_iff {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {S : SeqDom} {hG : G.LieInput} {m : ℕ} (hm : m ≤ S.mM) (hcells : RetainedBaseCells S m)
    {Ω : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {J : Form1 N (SequenceAverages.N0 S)} :
    RetainedContinuationPairData (S := retainedBaseReblock S m hm hcells) hG Ω V J ↔
      RetainedContinuationPairData (S := S) hG Ω V J := by
  have e₂ := congrFun (congrFun (congrFun (dirichletG1Operator_retainedBaseReblock (N := N) S hm
    hcells hG) Ω) V) J
  have e₃ := congrFun (congrFun (congrFun (dirichletG1_retainedBaseReblock (N := N) S hm
    hcells hG) Ω) V) J
  have e₁ := retainedNestedDirichletPairData_retainedBaseReblock_iff S hm hcells hG (ΩD := Ω)
    (U := V) (J := J)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rw [e₂] at h₂
    rw [e₃] at h₃
    exact ⟨e₁.1 h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨e₁.2 h₁, ?_, ?_⟩
    · rw [e₂]; exact h₂
    · rw [e₃]; exact h₃

end CoreLean.WalkLocal

namespace CoreLean.WilsonLoop.DomainSeq

open SequenceIndex RetainedVariational SmallFieldBlocks BlockFormDirichlet PairConcrete

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The transform of data by the values of a gauge transformation at the points of the determining
set** (Core, `lem:stage-invariance`(i)), on the bonds of the layers in a set `W` of sites: the ends of
such a bond are points of the determining set. -/
theorem toLayer_gauge_cellGauge_apply (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V V' : ComplexData N S) {g g' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hg : ∀ x ∈ W, g' x = g x) {c : LBond D.toSeqDom}
    (hc : c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W)) :
    (V.gauge (D.cellGauge g)).toLayer D c = gaugeLayerData D.toSeqDom
      ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V').toLayer D)
      (fun x ↦ g' (x.cast D.size_eq_N0.symm)) c := by
  have hW := mem_retainedLayerBonds_toTorus_iff.1 hc
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hW
  obtain ⟨-, h₃, h₄⟩ := D.mem_layerBonds.1 (D.mem_layerBonds_lbondSite c)
  rw [← ComplexData.toLayer_gauge_apply]
  refine ((congrFun (congrFun (ComplexData.gauge_apply_of_le V (D.cellGauge g) c.2.1) c.1.2.2)
    (D.lbondSite c))).trans (Eq.trans ?_ (congrFun (congrFun (ComplexData.gauge_apply_of_le
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V') g' c.2.1) c.1.2.2)
      (D.lbondSite c)).symm)
  have hp := ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W) (W := V)
    (W' := V') (b := (c.1.2.2, D.lbondSite c)) c.2.1 hW
  have e₁ : D.cellGauge g ((S.cells c.scale c.2.1).centre (D.lbondSite c)) =
      g' ((S.cells c.scale c.2.1).centre (D.lbondSite c)) :=
    (cellGauge_centre_of_notMem g c.2.1 h₃).trans (hg _ h₁).symm
  have e₂ : D.cellGauge g ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
      g' ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) :=
    (cellGauge_centre_of_notMem g c.2.1 h₄).trans (hg _ h₂).symm
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) e₁ hp.symm) (congrArg (·⁻¹) e₂)

/-- **The minimiser at complex data is a gauged move on the lattice of the operators** (Core,
`def:chain-pair`(ii), `def:gauged-move`). -/
theorem complexAxialMinimiser_eq_gaugedConfig [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ}
    {V₀ : WilsonLoop.Data G S} {F : GField G S.size}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ F ρ B₆)
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) (μ : Fin 4)
    (x : Site S.size) :
    D.complexAxialMinimiser hG W V₀ F ρ B₆ V μ x =
      gaugedConfig D.toSeqDom (F.toConfig.cast D.size_eq_N0) (aC D.toSeqDom •
        D.cutBackgroundField hG W V₀ F ρ B₆ (WilsonLoop.layerRows V (V₀.toLayer D))) μ
        (x.cast D.size_eq_N0) := by
  have e := congrFun (congrFun (cast_complexAxialMinimiser (D := D) (hG := hG) (W := W) (V₀ := V₀)
    (U₀ := F) (ρ := ρ) (B₆ := B₆) V) μ) (x.cast D.size_eq_N0)
  rw [Config.cast_apply_cast] at e
  rw [cutBackgroundField_eq h hV]
  exact e

/-- **The sites of a determining block have one point of the determining set** (Core, `eq:cells`). -/
theorem bc_eq_of_mem_Δy (D : DomainSeq S e he R) (p : BPt D.toSeqDom) {x y : Site S.size}
    (hx : D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val)
    (hy : D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) :
    bc D.toDomSeq y = bc D.toDomSeq x := by
  obtain ⟨hxs, -⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hx
  obtain ⟨hys, -⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hy
  have hx' := (D.ef_mem_Δy_iff_cubeOf_eq p x).1 hx
  have hy' := (D.ef_mem_Δy_iff_cubeOf_eq p y).1 hy
  have key (z : Site S.size) (j : ℕ) (hj : j ≤ S.k) (hz : D.toDomSeq.sc z = j) :
      bc D.toDomSeq z = (S.cells j hj).centre ((S.cells j hj).cubeOf z) := by
    subst hz
    exact D.bc_toDomSeq_eq_centre_cubeOf z
  rw [key x p.val.1 p.2.1 hxs, key y p.val.1 p.2.1 hys, hx', hy']

end CoreLean.WilsonLoop.DomainSeq
