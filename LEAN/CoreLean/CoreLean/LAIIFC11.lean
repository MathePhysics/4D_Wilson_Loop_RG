module

public import CoreLean.BGT1
public import CoreLean.LAA2StepIII
public import CoreLean.LAFieldQBounds
public import CoreLean.LAA2Final

@[expose] public section

/-! # The hypotheses `hKan₁`, `hKan₁'` of `VpairQ_grid_crit3`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy" and the grid maps: `hKan₁` and `hKan₁'` of
`VpairQ_grid_crit3` from the holomorphy of the functions of the constituents of the first kind at the fields of the lifts
in each setting (`consKfP_analyticAt_F12`, at `S`, `Y` with the representative of the space of `Z`, and at `S'`, `τ(Y)`
with its transport) and the bounds of the rows (`h𝔟K`, `h𝔟K'`, `rowsBounds_grid`). In the second setting the constituent
`consMap 𝔠` lies in `F₁₂'(τ(Y))` with the images of the centres (`consMap_fwd`), and it is not of the second kind
(`termMap` carries triples to triples) (`hKan₁_grid`).
* `hKan₁_grid`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`hKan₁`, `hKan₁'` of `VpairQ_grid_crit3`** (see the module documentation). -/
theorem hKan₁_grid (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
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
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n)
    (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S))
    (T' : Finset (OldTerm G.S'))
    (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S)
    (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S)
    (E' : ℕ → TermFamily (N := N) G.S')
    (β β' : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq')
    (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {c₄ κ κ' Bc a₅ κp c₁₂ : ℝ}
    -- the holomorphy at the fields of the lifts in the first setting (`consKfP_analyticAt_F12` at `S`, `Y`)
    (hF1 : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ (Cc : Finset (Tor (ellT G.T.L G.T.mT))), consCc G.S G.n G.mw G.hmw G.hC hmn k = Cc →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC Cc)
          (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y \ Cc)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC Cc)
          (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y \ Cc))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂ →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
        (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn Cc
          (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p))
    -- the holomorphy at the fields of the lifts in the second setting (`consKfP_analyticAt_F12` at `S'`, `τ(Y)`)
    (hF2 : ∀ k (hk : k ∈ F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)),
      (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ (Cc : Finset (Tor (ellT G.T'.L G.T'.mT))), consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k = Cc →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' Cc)
          (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y.image G.cellMap \ Cc)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' Cc)
          (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y.image G.cellMap \ Cc))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂ →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
          (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k)
        (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG
          hmn' Cc (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y.image G.cellMap \ Cc)) cset' bset' rM g
          (Quad.move U' v') (G.transportNL A) p))
    -- the bounds of the rows (`rowsBounds_grid`)
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟K' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂) :
    (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p)) ∧
    (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p)) := by
  refine ⟨fun k hk hnp p hp => hF1 k hk hnp _ rfl (h𝔟K k hk) p hp, fun k hk hnp p hp => ?_⟩
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  obtain ⟨hk', hcc⟩ := consMap_fwd hmM hvd hdN hdN' hmn hab' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') h3s hmn'
    hR OD OD' hNt T T' hT hT' hk
  -- the image of a constituent of the first kind is of the first kind
  have hnp' : ∀ j z i, consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k ≠
      Sum.inl (OldTerm.pair j z, i) := by
    intro j' z' i' he
    rcases k with ⟨τ, i⟩ | c
    · cases τ with
      | triple j X z => exact absurd he (by simp [consMap, termMap])
      | pair j z => exact hnp j z i rfl
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  exact hF2 _ hk' hnp' _ hcc (h𝔟K' k hk) p hp

end WGrid
end GridMaps
end CoreLean
