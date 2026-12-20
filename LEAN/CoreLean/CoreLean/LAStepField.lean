import CoreLean.LAStepSigma
import CoreLean.LAStepTerms
import CoreLean.LAParamFieldTransport
import CoreLean.LAPhiBoxTransport
import CoreLean.LAPotTransport
import CoreLean.LAStepZeta
import CoreLean.LALevelTransport
import CoreLean.LAJacTransport
import CoreLean.LARowsTransport

/-! # The cube functions of a lift and of its image

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "the functions `Φ_□(ℋ(s|_{σ'}; 𝔟)|_{Y_c(□)})` are formed from
the operators, the data, and the functions `ζ_□` ..., and they are carried". If the fields of the parameters of a lift
and of its image are carried (`hPF₁`, `hPF₀`: `ℋ'(s'; τ_*𝔟) = τ_*ℋ(s; 𝔟)`, from `paramField_transport`), the data at the
rows are carried (`hrows`, `hrows₀`), the regions `⋃ □_i` of the cube and of its image correspond on `X̂`, the
configurations agree on the boxes of the radius `4` about `𝐞⁻¹Z` (`BoxAgree4`), and the functions `ζ_□` agree near
`𝐞⁻¹Z` (from `stepZeta_map`), then the cube functions agree (`cubeFQ_transport`: `formP_carried`, `carried_spaceMap`,
`phiBox_carried`). The data at the rows are carried when the coarse sites of the rows of the scale `n` are deep in
`X̂` (`rowsQ_rows_transport`, from `rowsQ_lbMap` and `bprime_at`; `rowsOf_transport`, `rowsOf_zero_transport`).
* `cubeFQ_transport`, `rowsOf_transport`, `rowsQ_rows_transport`, `rowsOf_zero_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal WalkLocal

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The cube function of the image of a lift at `τ_*B` is the cube function of the lift at `B`.** -/
theorem cubeFQ_transport (hG : GG.LieInput) {RW : ℕ}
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
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
    (σ' : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k))
    (σ''' : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k'))
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (s : stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k → ℂ) (s' : stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' → ℂ)
    (hZX : G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ') ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) =
      G.T'.ef ⁻¹' ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
    (hPF₁ : paramField hG G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''') ωH' KH' ω0' K0' ωT' KT' a₃ a₅
        (extendParam (finT σ''') (restrLift σ''' s')) Φ'
        (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
          (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
            (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))) =
      spaceMap hG hZX hZZ (paramField hG G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ') ωH KH ω0 K0 ωT KT
        a₃ a₅ (extendParam (finT σ') (restrLift σ' s)) Φ
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))))
    (hPF₀ : paramField hG G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''') ωH' KH' ω0' K0' ωT' KT' a₃ a₅
        (extendParam (finT σ''') (restrLift σ''' s')) Φ'
        (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
          (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) 0)) =
      spaceMap hG hZX hZZ (paramField hG G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ') ωH KH ω0 K0 ωT KT
        a₃ a₅ (extendParam (finT σ') (restrLift σ' s)) Φ
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) 0)))
    (hrows : rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)))
    (hrows₀ : rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (0 : LBond G.T' → Matrix (Fin N) (Fin N) ℂ) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ)))
    (hReg : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S' G.n) G.n k',
        cell (StepCubes.stepSide (oldSeq G.S' G.n) G.n) c) ↔
      G.T.ef x ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S G.n) G.n k, cell (StepCubes.stepSide (oldSeq G.S G.n) G.n) c))
    (hbox : BoxAgree4 G (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) Φ.U Φ'.U)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'),
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) →
        StepCubes.stepZeta (oldSeq G.S' G.n) G.n k' (G.τ.map (ofs z v)) = StepCubes.stepZeta (oldSeq G.S G.n) G.n k (ofs z v))
    (ha0 : SequenceAverages.a0 (oldSeq G.S' G.n) = SequenceAverages.a0 (oldSeq G.S G.n)) :
    cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' k' σ''' cset' bset' rM g Φ'
        (G.transportNL B) s' =
      cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ B s := by
  unfold cubeFQ
  rw [hrows, hrows₀, hPF₁, hPF₀, ha0]
  congr 1
  · exact phiBox_carried _ hZX hbox (formP_carried (carried_spaceMap hG hZX hZZ _) _ _ hReg) _ _ hζ
  · exact phiBox_carried _ hZX hbox (formP_carried (carried_spaceMap hG hZX hZZ _) _ _ hReg) _ _ hζ

/-- **Data related at corresponding rows are carried by `zRowMap`.** -/
lemma rowsOf_transport {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (𝔟 : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (𝔟' : LBond G.T' → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ c : retainedTripleSetRows (S := G.T) Z, 𝔟' (G.lbMap c.val (initialFine_row_mem hZX c)) = 𝔟 c.val) :
    rowsOf (S := G.T') Z' 𝔟' = zRowMap (Z' := Z') (rowsOf (S := G.T) Z 𝔟) := by
  funext c'
  obtain ⟨c, hc⟩ := rows_surj hZX hZZ c'
  rw [zRowMap_apply hZX _ c c' hc]
  show 𝔟' c'.val = 𝔟 c.val
  rw [← hc]
  exact h c

/-- **The data `rowsQ` at the rows of `Z` are carried** when the coarse sites of the rows of the scale `n` have their
boxes of the radius `D ≥ 17h + 4` in `X̂` and the configurations agree on the boxes of the radius `radL_n(16h + 4)`. -/
theorem rowsQ_rows_transport (hG : GG.LieInput) {Z : Set (Tor (ellT G.T.L G.T.mT))}
    {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hdeep : ∀ c : retainedTripleSetRows (S := G.T) Z, c.val.scale = G.n →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.val.1.2.1) v) ∈ G.X) ∧
      AgreeOn Φ.U Φ'.U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.val.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.val.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    rowsOf (S := G.T') Z' (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) =
      zRowMap (Z' := Z') (rowsOf (S := G.T) Z (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)) := by
  refine rowsOf_transport hZX hZZ _ _ fun c => ?_
  refine rowsQ_lbMap hG cset bset cset' bset' rM g Φ Φ' B (G.transportNL B) c.val _ fun hsc => ?_
  obtain ⟨hz, hA⟩ := hdeep c hsc
  set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) := crd G.T G.n c.val.1.2.1 with hzdef
  have hST : hS G.T = hS G.S := rfl
  have hb := WGrid.bprime_at cset bset cset' bset' hbset hcset hsN hsN' rM g Φ.U Φ'.U hRn hRn' (z := z) 0 D hz hsD
    hsD' (by omega) (by rw [Nat.zero_add]; exact hA) B 0 (fun i => by simp) c.val.1.2.2
  exact (congrArg (fun w => BprimeW cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k Φ'.U G.n)
    ((g : ℂ) • G.transportNL B) c.val.1.2.2 w) (GridMaps.ofs_zero (G.τn z))).symm.trans (hb.trans
      (congrArg (fun w => BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n) ((g : ℂ) • B) c.val.1.2.2 w)
        (GridMaps.ofs_zero _)))

/-- The zero data are carried. -/
lemma rowsOf_zero_transport {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') :
    rowsOf (S := G.T') Z' (0 : LBond G.T' → Matrix (Fin N) (Fin N) ℂ) =
      zRowMap (Z' := Z') (rowsOf (S := G.T) Z (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ)) :=
  rowsOf_transport hZX hZZ _ _ fun _ => rfl

end WGrid
end GridMaps
end CoreLean
