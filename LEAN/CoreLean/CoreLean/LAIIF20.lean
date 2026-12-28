module

public import CoreLean.LAVgCongr
public import CoreLean.LAZGeom
public import CoreLean.GridDG34
public import CoreLean.LAA2Final

@[expose] public section

/-! # The admissibility of corresponding quadruples on `Y^{∼−2}`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, and `lem:domain-pair-admissible`: the critical
quadruple of `Y` is admissible for the domains `𝔔_X` on `Y^{∼−2}`. For quadruples which correspond on `X̂` (`QuadCorr`),
the admissibility on `Y^{∼−2}` is carried to `τ(Y)^{∼−2}`: `Y^{∼−2}` lies in the cells of `Y`, whose fine sites lie in
`X̂` (`mem_of_dist_tildeNeg`, `ySites_X`), its image is `τ(Y)^{∼−2}` (`tildeNeg_fine_map`, with the cells of `Y` and of
`τ(Y)` corresponding, `cells_image`), and `admissible_push` carries the admissibility for corresponding families of
domains (`QXT_corr`) (`admissible_tildeNeg_push`).
* `admissible_tildeNeg_push`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The admissibility on `Y^{∼−2}` is carried** (see the module documentation). -/
theorem admissible_tildeNeg_push (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (G.S.mM + G.n))
    (hR2 : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T)
    (hR2' : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T')
    {RW : ℕ} {ccube cE γ βp : ℝ} {RX : ℕ}
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) Φ Φ')
    (hadm : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) Φ) :
    WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) Φ' := by
  have hYX := ySites_X hR.marg11
  have hpos : 0 < piSide (S := G.T) G.S.mM G.n := by
    rw [piSide_eq_a0]; have := CoreLean.SequenceAverages.a0_pos G.T; have := pow_pos G.T.Lpos (G.S.mM + G.n); positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (G.S.mM + G.n)) := by have := G.T.Lpos; positivity
  have hp := ellT_eq_piSide G.T hmn
  have hA : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X :=
    fun x hx => hYX (mem_of_dist_tildeNeg G.T hpos hM hp hx (by rw [sub_self, norm_zero]; positivity))
  have h := G.admissible_push
    (QXT_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL G.hk GG ccube cE RX γ βp)
    hA hsmw hsmw' hadm (hΦ.eqOn_sub hA subset_rfl)
  -- the image of `Y^{∼−2}` is `τ(Y)^{∼−2}`
  have hC : (↑Y : Set (Tor (ellT G.T.L G.T.mT))) ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) :=
    fun c hc => hR.lat c hc
  have hcells := cells_image hmM hmn hR.lat hR.deepP hsmP hsmP'
  have hside' : piSide (S := G.T') G.S'.mM G.n = piSide (S := G.T') G.S.mM G.n := by rw [hmM]
  have hC' : (↑(Y.image G.cellMap) : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆
      Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    exact G.cellMap_lat hvd hdN hdN' (hR.lat d hd) (hR.good d hd).2
  have hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) ↑(Y.image G.cellMap) =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) ↑Y) := by
    have e := hcells.symm
    rw [hside'] at e
    exact e
  have hAA' := G.tildeNeg_fine_map hZo hmn hmn' hvd hC hC' hYX hZZ 2 hR2 hR2'
  have hgoal : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) := by
    have e1 : centreYc G.S G.n G.mw G.hmw G.hC Y = cubesOf G.T (piSide (S := G.T) G.S.mM G.n) ↑Y := rfl
    rw [e1, hAA']
    unfold centreYc
    rw [hside']
    rfl
  rw [hgoal]
  exact h

end WGrid
end GridMaps
end CoreLean
