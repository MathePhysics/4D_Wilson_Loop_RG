module

public import CoreLean.WalkSupport
public import CoreLean.LP4y
public import CoreLean.GridDG31
public import CoreLean.GridDG3
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # The geometry of the cubes of the fourth term

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair", for a step cube with
`□₀ ⊂ Y^{∼−2}`, with the operations of `π_n` (in the walk sequence `T` of the step, whose torus and grid are those of
the sequence `S`):
* `tildeNeg_two_sub_walk`: `Y^{∼−2} ⊂ Y` (`tildeNeg_subset`, `Y^{∼−2} ⊂ Y^{∼−1}`);
* `interior_of_tildeNeg_two_walk`: the bonds of a set in `Y^{∼−2}` are interior bonds of `Y` (`interior_of_tildeNeg_two`),
  so the currents of the two critical pairs are transforms of each other there.
* `CritRegion`: the relations of two critical pairs of a domain hold on a set `Y_p`, which is `Y` for a domain in one layer
  and `Y ∩ W` for a domain in the layers, `W` the support of the step. The fourth term reads the pairs on the enlargements
  of the cubes of the walks in `Y^{∼−2}` and on the cubes `□₀ ⊂ Y^{∼−2}` of the step; `CritRegion` says that these lie in
  `Y_p` (`critRegion_self`, `critRegion_support`).
* `tildeNeg_two_sub_walk`, `interior_of_tildeNeg_two_walk`, `CritRegion`, `critRegion_self`, `critRegion_support`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y^{∼−2} ⊂ Y`** with the operations of `π_n`. -/
theorem tildeNeg_two_sub_walk (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Y : Set (Tor (ellT (TT).L (TT).mT))) :
    RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Y ⊆ Y := by
  have hs : 0 < piSide (S := TT) S.mM n := piSide_pos S.mM n
  have hK : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + n)) := by have := (TT).Lpos; positivity
  have hp := GridMaps.ellT_eq_piSide (TT) hmn
  exact (RetainedSmallField.cubeCompl_anti (TT) (RetainedSmallField.tildeIter_mono (TT) _ _ (by norm_num))).trans
    (RetainedSmallField.tildeNeg_subset (TT) hs hK (by exact_mod_cast hp) Y)

/-- **The bonds of a set in `Y^{∼−2}` are interior bonds of `Y`**, in the walk sequence of the step. -/
theorem interior_of_tildeNeg_two_walk (hn : n ≤ S.k) (hmM : 1 ≤ S.mM) {X Y : Set (Tor (ellT S.L S.mT))}
    (hX : X ⊆ RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 Y)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ) :
    RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x :=
  RetainedSmallField.interior_of_tildeNeg_two S hn hmM Y μ x ⟨hX hx.1, hX hx.2⟩

/-- **The set `Y_p ⊂ Y` contains what the fourth term reads in `Y^{∼−2}`** (see the module documentation). -/
structure CritRegion {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) (RW : ℕ)
    (Yc Yp : Set (Tor (ellT (TT).L (TT).mT))) : Prop where
  walk : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
    enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Yc →
    enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' Yp
  cube : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
    RetainedSmallField.cube0 S m k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Yc →
    RetainedSmallField.cube0 S m k.1 ⊆ Yp ∧
    ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Yp) μ x

/-- The set `Y` itself, for a domain in one layer. -/
theorem critRegion_self {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) (RW : ℕ) (hn : n ≤ S.k)
    (hmM : 1 ≤ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Yc : Set (Tor (ellT (TT).L (TT).mT))) :
    CritRegion S n mw hmw' hC hD RW Yc Yc where
  walk _ _ _ _ h := h.trans fun _ hx => tildeNeg_two_sub_walk S n mw hmw' hC hmn Yc hx
  cube m k h := ⟨h.trans (tildeNeg_two_sub_walk S n mw hmw' hC hmn Yc), fun μ x hx =>
    interior_of_tildeNeg_two_walk S n hn hmM (by rw [GridMaps.gridSide_eq_piSide]; exact h) μ x hx⟩

/-- `Y ∩ W` is a support of the pairs of `Y`, for a set `W` which contains the points within `Ma₁` of `Ω₁`. -/
theorem layerSupport_inter {W : Set (Site (SequenceAverages.N0 S))} (hWn : RetainedSmallField.SupportNear S W)
    (Yc : Set (Tor (ellT S.L S.mT))) : RetainedSmallField.LayerSupport S Yc (Yc ∩ latSupport S W) :=
  ⟨Set.inter_subset_left, fun _ hx v hv hd => ⟨hx, fun y hy => hWn y v hv (by rw [hy]; exact hd)⟩⟩

/-- The set `Y ∩ W`, for a support `W` of the step. -/
theorem critRegion_support {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) {RW : ℕ} (hn : n ≤ S.k)
    (hmM : 1 ≤ S.mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k) {W : Set (Site (SequenceAverages.N0 S))}
    (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : RetainedSmallField.SupportNear S W)
    (Yc : Set (Tor (ellT (TT).L (TT).mT))) :
    CritRegion S n mw hmw' hC hD RW Yc (Yc ∩ latSupport S W) where
  walk _ _ hq hr h := fun _ hx =>
    ⟨tildeNeg_two_sub_walk S n mw hmw' hC hmn Yc (h hx), ef_mem_latSupport.2 (hWs.enl_subset hq hr hx)⟩
  cube m k h := by
    have hmk : (m : ℕ) ≤ S.k := (Nat.lt_succ_iff.1 m.2).trans hn
    have hΩ1 : RetainedSmallField.cube0 S m k.1 ⊆ S.Ω 1 :=
      ((RetainedSmallField.tildeIter_mono S _ _ (show 5 ≤ 8 by norm_num)).trans k.2).trans
        (S.Ω_anti (Nat.succ_le_succ (Nat.zero_le m)))
    have hnear : ∀ z y : Site (SequenceAverages.N0 S), S.ef y ∈ RetainedSmallField.cube0 S m k.1 →
        dist (S.ef z) (S.ef y) ≤ a0 S → z ∈ W := fun z y hy hd => hWn z _ (hΩ1 hy) (hd.trans (RetainedSmallField.a0_le_side_one S))
    have hself : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef y) ≤ a0 S := fun y => by
      rw [dist_self]; exact (a0_pos S).le
    refine ⟨fun p hp => ⟨tildeNeg_two_sub_walk S n mw hmw' hC hmn Yc (h hp), fun x hx =>
      hnear x x (hx ▸ hp) (hself x)⟩, fun μ x hx => ?_⟩
    exact interior_inter_latSupport (interior_of_tildeNeg_two_walk S n hn hmM
      (by rw [GridMaps.gridSide_eq_piSide]; exact h) μ x hx) (fun z => hnear z x hx.1) fun z => hnear z _ hx.2

end RetainedUnit
end CoreLean
