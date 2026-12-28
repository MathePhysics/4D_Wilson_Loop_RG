module

public import CoreLean.LAField
public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.RemRowsGauge
public import CoreLean.RemUnions
public import CoreLean.LAStepSigma
public import CoreLean.LACellEquiv
public import CoreLean.LAPotTransport
public import CoreLean.LALevelTransport

@[expose] public section

/-! # The parameter cells and the reach predicates of a centre under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the constituents `𝔠` with the centres `C ⊆ Y` have the parameter
cubes `σ₀(𝔠)`, the cubes of `π_n` not in `Y_𝔠 = ⋃ C` (`centreSigma0`). As for the step cubes, the cells of `Y \ C` are
parameters (`sub_centreSigma0`), and the reach predicates of the lifts of `Y \ C` and of its image correspond
(`centre_reach_iff`, from `reach_map_iff`); the terms `consTQ` of a centre and of its image agree along the bijection of
the lifts (`centreLiftEquiv`, `consTerm_transport`), given the relation of the constituent functions on an open polydisc,
which holds at each parameter when the fields are carried and the functions of the constituents agree at carried forms
(`consFQ_transport`).
* `sub_centreSigma0`, `centre_reach_iff`, `centreSigEquiv`, `centreLiftEquiv`, `consFQ_dep`, `consTerm_transport`,
  `consFQ_transport`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal WalkLocal WalkBridge

/-- **The cells of `Y` outside a centre `C` of cells of the lattice are parameters of `C`.** -/
lemma sub_centreSigma0 (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    (C : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)))
    (hCL : ∀ c ∈ C, c ∈ Lat (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)
      (piSide (S := walkSeq S n mw hmw' hC) S.mM n))
    {Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)
      (piSide (S := walkSeq S n mw hmw' hC) S.mM n)) :
    Y \ C ⊆ centreSigma0 S n mw hmw' hC hmn C := by
  intro c hc
  obtain ⟨hcY, hcn⟩ := Finset.mem_sdiff.1 hc
  refine Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 (hYL c hcY), ?_⟩
  rw [centreYc, cell_sub_union_iff hmn (hYL c hcY) hCL]
  exact hcn

namespace WGrid

variable {G : WGrid}

/-- **The reach predicates of the lifts of `Y \ C` and of its image correspond.** -/
theorem centre_reach_iff (hmM : G.S'.mM = G.S.mM)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (C : Finset (Tor (ellT G.T.L G.T.mT))) (hkY : C ⊆ Y) :
    (∀ c ∈ liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ (C.image G.cellMap)),
      c.val ∈ reachCells (S := G.T') G.S'.mM G.n ((C.image G.cellMap) : Set _)
        (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ (C.image G.cellMap))) : Set _)) ↔
    (∀ c ∈ liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C),
      c.val ∈ reachCells (S := G.T) G.S.mM G.n (C : Set _)
        (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Set _)) := by
  have hgood : ∀ c ∈ Y, GoodCell c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun c hc => (hY c hc).1
  have hYL' : ∀ c ∈ Y.image G.cellMap, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]
    exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun c hc => hYL c (hkY hc)) hYL
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
    (fun c hc => hYL' c (Finset.image_subset_image hkY hc)) hYL'
  rw [finT_liftF hσ, finT_liftF hσ', forall_liftF hσ, forall_liftF hσ', image_sdiff_good hgood hkY,
    Finset.forall_mem_image]
  refine forall₂_congr fun c hc => ?_
  have hcY : c ∈ Y := (Finset.mem_sdiff.1 hc).1
  have hside : piSide (S := G.T) G.S.mM G.n = (((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ)) * SequenceAverages.a0 G.T :=
    piSide_eq_a0 G.T _ _
  have hside' : piSide (S := G.T') G.S'.mM G.n = (((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ)) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0 G.T' _ _, hmM, show G.T'.L = G.S.L from G.hL]
  show (∃ c₀ ∈ ((Finset.image G.cellMap C : Finset _) : Set _),
      Relation.ReflTransGen (StepIn (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n)
        (((Finset.image G.cellMap C : Finset _) : Set _) ∪
          ((Finset.image G.cellMap (Y \ C) : Finset _) : Set _))) c₀ (G.cellMap c)) ↔
    (∃ c₀ ∈ ((C : Finset _) : Set _),
      Relation.ReflTransGen (StepIn (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)
        (((C : Finset _) : Set _) ∪
          ((Y \ C : Finset _) : Set _))) c₀ c)
  rw [hside, hside', Finset.coe_image, Finset.coe_image]
  refine reach_map_iff (fun d hd => ?_) (hgood c hcY) _ hP hP'
  rcases hd with hd | hd
  · exact hgood d (hkY hd)
  · exact hgood d (Finset.mem_sdiff.1 hd).1

variable {N : ℕ} [NeZero N] {GG : GaugeGroup N}

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  {Y : Finset (Tor (ellT G.T.L G.T.mT))}
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
  (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)

include hY hCY in
/-- **The cells of `Y \ C` and of its image.** -/
def centreSigEquiv : {c // c ∈ Y \ C} ≃ {c' // c' ∈ Y.image G.cellMap \ C.image G.cellMap} :=
  (G.cellEquivL (m := G.S.mM) (n := G.n) (Y \ C) (fun c hc => hY c (Finset.mem_sdiff.1 hc).1)).trans
    (Equiv.subtypeEquivRight fun c' => by
      show c' ∈ (Y \ C).image G.cellMap ↔ c' ∈ Y.image G.cellMap \ C.image G.cellMap
      rw [image_sdiff_good (fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2) hCY])

include hmM hvd hdN hdN' hY hCY in
/-- **The bijection of the lifts of `Y \ C` and of its image.** -/
def centreLiftEquiv : liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) ≃
    liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap) :=
  liftEquiv (sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1)
    (sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
      (fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        rw [hmM]
        exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
      fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        rw [hmM]
        exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2)
    (centreSigEquiv hY C hCY)

end WGrid

/-- **The constituent function of a lift depends on the parameters of the lift only.** -/
lemma consFQ_dep {N : ℕ} [NeZero N] {GG : GaugeGroup N} (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ (WalkFamilies.walkSeq S n mw hmw' hC).mM}
    {hR : 12 * (WalkFamilies.walkSeq S n mw hmw' hC).L ≤ (WalkFamilies.walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} (hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw' hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {RW : ℕ} {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))) →L[ℂ]
          Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (a₃ a₅ : ℝ) (hG : GG.LieInput)
    (hmn : S.mM + n ≤ (WalkFamilies.walkSeq S n mw hmw' hC).mT + (WalkFamilies.walkSeq S n mw hmw' hC).k)
    (C : Finset (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N)
    (K : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) → ℂ)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)) (A : Form1 N (MultiscaleAverages.nn (hS S) S.mT S.k n))
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) :
    consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ' A s =
      consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ' A
        (ParamExp.extendSig σ' (ParamExp.restrSig σ' s)) := by
  unfold consFQ fieldQ
  rw [restrLift_extendSig]

namespace WGrid

variable {G : WGrid}

variable {N : ℕ} [NeZero N] {GG : GaugeGroup N}

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  {Y : Finset (Tor (ellT G.T.L G.T.mT))}
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
  (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)

include hmM hvd hdN hdN' hY hCY in
/-- **The constituent terms of a centre and of its image agree** (as `stepTerm_transport`). -/
theorem consTerm_transport (hG : GG.LieInput) {RW : ℕ}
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
    (K : Form1 N (SequenceAverages.N0 G.T) → ℂ) (K' : Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {R : ℝ} (hR : 1 < R)
    (han : ∀ v ∈ ParamExp.openPoly R, AnalyticAt ℂ
      (consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K
        (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) B ∘
          ParamExp.extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))) v)
    (han' : ∀ v ∈ ParamExp.openPoly R, AnalyticAt ℂ
      (consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' (C.image G.cellMap)
        cset' bset' rM g Φ' K'
        (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)) (G.transportNL B) ∘
          ParamExp.extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))) v)
    (hrel : ∀ v ∈ ParamExp.openPoly R,
      consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' (C.image G.cellMap)
        cset' bset' rM g Φ' K'
        (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)) (G.transportNL B)
        (ParamExp.extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (v ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm)) =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K
        (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) B
        (ParamExp.extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) v)) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' (C.image G.cellMap)
        cset' bset' rM g Φ' K' (Y.image G.cellMap \ C.image G.cellMap) (G.transportNL B) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K (Y \ C) B := by
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  unfold consTQ
  refine cubeTQ_transport _ _ _ _ _ _ _ _ _ _ _ _ (iff_of_true hσ' hσ) (fun _ _ => ?_) (fun _ _ _ => ?_)
  · exact centre_reach_iff hmM hmn hmn' hvd hdN hdN' hP hP' hY C hCY
  · exact ParamExp.step_term_transport hR _ _ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY)
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) _ _
      (fun s => consFQ_dep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s)
      (fun s => consFQ_dep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) han han' hrel

/-- **The constituent function of the image of a lift at `τ_*B` is that of the lift at `B`**, when the fields of the
parameters are carried (`hPF₁`, `hPF₀`), the data at the rows are carried (`hrows`, `hrows₀`), and the functions of the
constituents agree at carried forms (`hK`: `KAction_carried`, `KDirect_carried`). -/
theorem consFQ_transport (hG : GG.LieInput) {RW : ℕ}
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
    (a₃ a₅ : ℝ) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (C : Finset (Tor (ellT G.T.L G.T.mT))) (C' : Finset (Tor (ellT G.T'.L G.T'.mT)))
    (σ' : Finset (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C))
    (σ''' : Finset (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' C'))
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (K : Form1 N (SequenceAverages.N0 G.T) → ℂ) (K' : Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (s : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C → ℂ) (s' : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' C' → ℂ)
    (hZX : G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ') ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) =
      G.T'.ef ⁻¹' ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
    (hPF₁ : paramField hG G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''') ωH' KH' ω0' K0' ωT' KT' a₃ a₅
        (extendParam (finT σ''') (restrLift σ''' s')) Φ'
        (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
          (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
            (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))) =
      spaceMap hG hZX hZZ (paramField hG G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ') ωH KH ω0 K0 ωT KT
        a₃ a₅ (extendParam (finT σ') (restrLift σ' s)) Φ
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))))
    (hPF₀ : paramField hG G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''') ωH' KH' ω0' K0' ωT' KT' a₃ a₅
        (extendParam (finT σ''') (restrLift σ''' s')) Φ'
        (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
          (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
            (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ))) =
      spaceMap hG hZX hZZ (paramField hG G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ') ωH KH ω0 K0 ωT KT
        a₃ a₅ (extendParam (finT σ') (restrLift σ' s)) Φ
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ))))
    (hrows : rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)))
    (hrows₀ : rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (0 : LBond G.T' → Matrix (Fin N) (Fin N) ℂ) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ)))
    (hK : ∀ H H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) H H' →
      K' H' = K H) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' C' cset' bset' rM g Φ' K' σ'''
        (G.transportNL B) s' =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ' B s := by
  unfold consFQ fieldQ
  rw [hrows, hrows₀, hPF₁, hPF₀]
  exact hK _ _ ((carried_spaceMap hG hZX hZZ _).sub (carried_spaceMap hG hZX hZZ _))

end WGrid
end GridMaps
end CoreLean
