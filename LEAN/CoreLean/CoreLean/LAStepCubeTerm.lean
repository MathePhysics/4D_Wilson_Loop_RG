module

public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.RemRowsGauge
public import CoreLean.RemUnions
public import CoreLean.LAStepSigma
public import CoreLean.LACellEquiv
public import CoreLean.LALevelTransport

@[expose] public section

/-! # The term of a step cube under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): for a cube `□` of the step with `Y_c(□) ⊆ Y` and its image `□'`
(`Y_c(□') = cellMap '' Y_c(□)`), the cube terms `t_□(Y \ Y_c(□); B)` and `t_{□'}(τ(Y) \ Y_c(□'); τ_*B)` agree
(`stepTerm_transport`): the cells of `Y \ Y_c(□)` and of its image are parameters of the two cubes (`sub_stepSigma0`), the
reach predicates of the lifts correspond (`step_reach_iff`), and the terms of the lifts agree by `step_term_transport`
along the bijection of the lifts (`stepLiftEquiv`), given the relation of the cube functions on an open polydisc of a
radius `R > 1` (from `cubeFQ_transport` at each parameter) and their analyticity there.
* `stepSigEquiv`, `stepLiftEquiv`, `stepTerm_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal WalkLocal ParamExp

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  {Y : Finset (Tor (ellT G.T.L G.T.mT))}
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
  (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
  (hkY : stepCellsW G.S G.n G.mw G.hmw G.hC k ⊆ Y)
  (hk' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' = (stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap)

include hY hkY hk' in
/-- **The cells of `Y \ Y_c(□)` and of its image.** -/
def stepSigEquiv : {c // c ∈ Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k} ≃
    {c' // c' ∈ Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'} :=
  (G.cellEquivL (m := G.S.mM) (n := G.n) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)
      (fun c hc => hY c (Finset.mem_sdiff.1 hc).1)).trans
    (Equiv.subtypeEquivRight fun c' => by
      show c' ∈ (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap ↔
        c' ∈ Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'
      rw [hk', image_sdiff_good (fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2) hkY])

include hmM hvd hdN hdN' hY hkY hk' in
/-- **The bijection of the lifts of `Y \ Y_c(□)` and of its image.** -/
def stepLiftEquiv : liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) ≃
    liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
      (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k') :=
  liftEquiv (sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1)
    (sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2)
    (stepSigEquiv hY k k' hkY hk')

include hmM hvd hdN hdN' hY hkY hk' in
/-- **The terms of a step cube and of its image agree** (see the module documentation). -/
theorem stepTerm_transport (hG : GG.LieInput) {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (a₃ a₅ : ℝ)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {R : ℝ} (hR : 1 < R)
    (han : ∀ v ∈ openPoly R, AnalyticAt ℂ
      (cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k
        (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))
        cset bset rM g Φ B ∘ extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) v)
    (han' : ∀ v ∈ openPoly R, AnalyticAt ℂ
      (cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' k'
        (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))
        cset' bset' rM g Φ' (G.transportNL B) ∘ extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))) v)
    (hrel : ∀ v ∈ openPoly R,
      cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' k'
        (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))
        cset' bset' rM g Φ' (G.transportNL B)
        (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))
          (v ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm)) =
      cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k
        (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))
        cset bset rM g Φ B (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) v)) :
    cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' : Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')).toList
        (fun σ' A => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' k' σ'
          cset' bset' rM g Φ' A)
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k') (G.transportNL B) =
      cubeTQ (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T) G.S.mM G.n
          (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set (Tor (ellT G.T.L G.T.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)).toList
        (fun σ' A => cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A)
        (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) B := by
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]
    exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  refine cubeTQ_transport _ _ _ _ _ _ _ _ _ _ _ _ (iff_of_true hσ' hσ) (fun _ _ => ?_) (fun _ _ _ => ?_)
  · exact step_reach_iff hmM hmn hmn' hvd hdN hdN' hP hP' hY k k' hkY hk'
  · exact step_term_transport hR _ _ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk')
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) _ _
      (fun s => cubeFQ_dep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)
      (fun s => cubeFQ_dep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) han han' hrel

end WGrid
end GridMaps
end CoreLean
