module

public import CoreLean.RemCubeTermLocal
public import CoreLean.LAStepEquiv
public import CoreLean.LAA2ConsTerm

@[expose] public section

/-! # The cube terms of `𝐕_g` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the cube terms of `𝐕_g(Y)` of
`lem:remainder-local` are formed, as the terms of the constituents, from the functions of the parameters of the lifts of
`Y ∖ Y_c(□)`, the cube functions `Φ_□(ℋ(s; 𝔟)|_{Y_c(□)})`, and "the cubes of the step whose centres lie in `Z` with their
base sites, their functions `ζ^{(n)}_□`" are carried. For a cube `□` of the step with its cells in `Y` and the cube `□'`
whose cells are their images, the function of the lift of `Y ∖ Y_c(□)` at a point `v` of the polydisc of the radius
`e^{κ_p}` and that of the image lift at `v ∘ e⁻¹` (`stepLiftEquiv`) agree (`cubeFQ_lift`): `cubeFQ_centre`, with the
operators carried (`paramOps_lift`, the parameters agreeing at corresponding cells by `extendParam_stepLift_corr`), the
regions `⋃ □_i` corresponding on `X̂` (`centre_corr`), the functions `ζ_□` corresponding near `Z(σ)` (`stepZeta_map` at
the corner cell), and the other inputs as for the constituents (`consFQ_lift`). Both functions of the parameters are
holomorphic on the polydisc (`cubeFQ_analyticAt_s`), so the cube terms of `□` at `B` and of the image cube
`stepFwd □` at `τ_*B` agree (`stepTerm_grid`, by `stepTerm_transport`): the hypothesis `hstep` of `VgQ_transport`.
* `cubeFQ_lift`, `stepTerm_grid`, `cubeFQ_liftR`, `stepTerm_gridR` (the quadruples corresponding on a region `R` about the
  cells of `Y`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The functions of the lift of `Y ∖ Y_c(□)` of a cube of the step and of its image agree** (see the module
documentation). -/
theorem cubeFQ_lift (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (h3 : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T.L G.T.mT ∧ 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T'.L G.T'.mT)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
    (hkY : stepCellsW G.S G.n G.mw G.hmw G.hC k ⊆ Y)
    (hk' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' = (stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap)
    (hkc : ∀ ν, G.cellMap (c0 k) ν =
      ((stepSide (oldSeq G.S' G.n) G.n * ((k' ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)))
    (w : (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) → ℂ) (hw : w ∈ openPoly (Real.exp κp))
    (hin : G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v)
      (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
      (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
      (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')))
      (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm))))) :
    cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' k' (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) cset' bset' rM g (Quad.move U' v') (G.transportNL B) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm)) =
      cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn k
        (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) cset bset rM g (Quad.move U v) B (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w) := by
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hgY : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' (Y := Y.image G.cellMap) fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL' : finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) = (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))).image G.cellMap := by
    rw [finT_liftF hσ', finT_liftF hσ, hk', image_sdiff_good hgY hkY]
  have hYX := ySites_X hmarg
  have hZX := zSigma_X (G := G) hkY hLY hYX
  have hZZ := zSigma_image hmM hmn hkY hLY hY hdeep hsmP hsmP' hYX hk' hL'
  have hZY : ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆
      ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    zSigma_sub_cells G.hD G.S.mM G.n hkY hLY
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hw' : ∀ i, ‖(w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm) i‖ < Real.exp κp := fun i => hw _
  obtain ⟨⟨β, θ, γ', C₇, D₁, D₁', hFP, hFP'⟩, hsH, hs0, hsT, hB₁, hB₀, hf⟩ := hin
  have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) : Finset _) : Set _) ⊆
      paramCubes (S := G.T') G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hops := paramOps_lift hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw hkY hLY hY hdeep hsmP hsmP' hYX
    hk' hL' hZX hZZ (hPF _) (hPF' _) hσP hσP' U v hv hs U' v' hv' hs' hadmQ hadmQ' hadm𝔔
    (hΦ.eqOn_sub hYX subset_rfl) _ _ (norm_restrLift_extendSig_lt _ hR0 hw) (norm_restrLift_extendSig_lt _ hR0 hw')
    (fun c hcL hcX => extendParam_stepLift_corr hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk' w hcL hcX) hsH hs0 hsT
  -- the regions of the two cubes correspond on `X̂`
  have hReg : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S' G.n) G.n k',
      cell (StepCubes.stepSide (oldSeq G.S' G.n) G.n) c) ↔
      G.T.ef x ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S G.n) G.n k,
        cell (StepCubes.stepSide (oldSeq G.S G.n) G.n) c) := by
    intro x hx
    have h := centre_corr hmM (C := stepCellsW G.S G.n G.mw G.hmw G.hC k) (fun c hc => hY c (hkY hc)) x hx
    rw [← hk'] at h
    rw [hmM] at h
    rw [stepSide_eq_piSide hmM, stepSide_eq_piSide₁]
    exact h
  -- the functions `ζ_□` correspond near `Z(σ)`
  have hζ : ∀ z ∈ G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _),
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ 1) →
        StepCubes.stepZeta (oldSeq G.S' G.n) G.n k' (G.τ.map (ofs z u)) =
          StepCubes.stepZeta (oldSeq G.S G.n) G.n k (ofs z u) := by
    intro z hz u hu
    have h8 := (G.eight_lt_N0).1
    have hP : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    have hzu : ofs z u ∈ G.X := hmarg z (hZY hz) _ fun i => by
      rw [vma_ofs_sub z u (fun j => by have := hu j; omega) i]
      linarith only [hu i, hP]
    obtain ⟨hc0L, hc0X⟩ := hY _ (hkY (c0_mem k))
    exact stepZeta_map hmM k k' (c₀ := c0 k) hc0L (fun ν => rfl) hkc hc0X h3.1 h3.2 hzu
  have ha0 : SequenceAverages.a0 (oldSeq G.S' G.n) = SequenceAverages.a0 (oldSeq G.S G.n) := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  refine cubeFQ_centre hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' k k' _ _
    cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') B _ _ hZX hZZ hFP hFP' ha₅ h4
    (hΦ.qBox4 hmarg hZY) (rows_cubeOK (zSigma_cubes G.hD G.S.mM G.n hkY hLY) hmarg
      (fun z hz μ _ => (hΦ.1 z hz).1 μ) hΦ.2) hops hB₁ hB₀ hf ?_ hReg (hΦ.qBox4 hmarg hZY).box hζ ha0
  exact rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g _ _ hRn hRn' D hD hsD hsD'
    (fun c hsc => hrowsY c.val (hZY c.prop) hsc) B

/-- **`cubeFQ_lift` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about
the fine sites of the cells of `Y` (`hRY`). -/
theorem cubeFQ_liftR (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (h3 : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T.L G.T.mT ∧ 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T'.L G.T'.mT)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
    (hkY : stepCellsW G.S G.n G.mw G.hmw G.hC k ⊆ Y)
    (hk' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' = (stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap)
    (hkc : ∀ ν, G.cellMap (c0 k) ν =
      ((stepSide (oldSeq G.S' G.n) G.n * ((k' ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)))
    (w : (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) → ℂ) (hw : w ∈ openPoly (Real.exp κp))
    (hin : G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v)
      (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
      (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
      (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')))
      (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm))))) :
    cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' k' (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) cset' bset' rM g (Quad.move U' v') (G.transportNL B) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm)) =
      cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn k
        (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) cset bset rM g (Quad.move U v) B (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w) := by
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hgY : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' (Y := Y.image G.cellMap) fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL' : finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) = (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))).image G.cellMap := by
    rw [finT_liftF hσ', finT_liftF hσ, hk', image_sdiff_good hgY hkY]
  have hYX := ySites_X hmarg
  have hZX := zSigma_X (G := G) hkY hLY hYX
  have hZZ := zSigma_image hmM hmn hkY hLY hY hdeep hsmP hsmP' hYX hk' hL'
  have hZY : ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆
      ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    zSigma_sub_cells G.hD G.S.mM G.n hkY hLY
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hw' : ∀ i, ‖(w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk').symm) i‖ < Real.exp κp := fun i => hw _
  obtain ⟨⟨β, θ, γ', C₇, D₁, D₁', hFP, hFP'⟩, hsH, hs0, hsT, hB₁, hB₀, hf⟩ := hin
  have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) : Finset _) : Set _) ⊆
      paramCubes (S := G.T') G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hYXR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X ∩ R := fun x hx =>
    ⟨hYX hx, by have := hRY x hx 0 (fun i => by simp); rwa [ofs_zero] at this⟩
  have hops := paramOps_lift hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw hkY hLY hY hdeep hsmP hsmP' hYX
    hk' hL' hZX hZZ (hPF _) (hPF' _) hσP hσP' U v hv hs U' v' hv' hs' hadmQ hadmQ' hadm𝔔
    (hΦ.eqOn_sub hYXR subset_rfl) _ _ (norm_restrLift_extendSig_lt _ hR0 hw) (norm_restrLift_extendSig_lt _ hR0 hw')
    (fun c hcL hcX => extendParam_stepLift_corr hmM hmn hmn' hvd hdN hdN' hY k k' hkY hk' w hcL hcX) hsH hs0 hsT
  -- the regions of the two cubes correspond on `X̂`
  have hReg : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S' G.n) G.n k',
      cell (StepCubes.stepSide (oldSeq G.S' G.n) G.n) c) ↔
      G.T.ef x ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S G.n) G.n k,
        cell (StepCubes.stepSide (oldSeq G.S G.n) G.n) c) := by
    intro x hx
    have h := centre_corr hmM (C := stepCellsW G.S G.n G.mw G.hmw G.hC k) (fun c hc => hY c (hkY hc)) x hx
    rw [← hk'] at h
    rw [hmM] at h
    rw [stepSide_eq_piSide hmM, stepSide_eq_piSide₁]
    exact h
  -- the functions `ζ_□` correspond near `Z(σ)`
  have hζ : ∀ z ∈ G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _),
      ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ 1) →
        StepCubes.stepZeta (oldSeq G.S' G.n) G.n k' (G.τ.map (ofs z u)) =
          StepCubes.stepZeta (oldSeq G.S G.n) G.n k (ofs z u) := by
    intro z hz u hu
    have h8 := (G.eight_lt_N0).1
    have hP : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    have hzu : ofs z u ∈ G.X := hmarg z (hZY hz) _ fun i => by
      rw [vma_ofs_sub z u (fun j => by have := hu j; omega) i]
      linarith only [hu i, hP]
    obtain ⟨hc0L, hc0X⟩ := hY _ (hkY (c0_mem k))
    exact stepZeta_map hmM k k' (c₀ := c0 k) hc0L (fun ν => rfl) hkc hc0X h3.1 h3.2 hzu
  have ha0 : SequenceAverages.a0 (oldSeq G.S' G.n) = SequenceAverages.a0 (oldSeq G.S G.n) := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  refine cubeFQ_centre hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' k k' _ _
    cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') B _ _ hZX hZZ hFP hFP' ha₅ h4
    (hΦ.qBox4 hmarg hZY (fun x hx w hw => hRY x (hZY hx) w hw)) (rows_cubeOK (zSigma_cubes G.hD G.S.mM G.n hkY hLY) hmarg
      (fun z hz μ _ => (hΦ.1 z hz).1 μ) hΦ.2) hops hB₁ hB₀ hf ?_ hReg (hΦ.qBox4 hmarg hZY (fun x hx w hw => hRY x (hZY hx) w hw)).box hζ ha0
  exact rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g _ _ hRn hRn' D hD hsD hsD'
    (fun c hsc => hrowsY c.val (hZY c.prop) hsc) B

/-- **The cube terms of a cube of the step and of its image agree** (see the module documentation): the hypothesis
`hstep` of `VgQ_transport`. -/
theorem stepTerm_grid (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (h3 : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T.L G.T.mT ∧ 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T'.L G.T'.mT)
    (hm : G.n ≤ G.S.k) (hsm2 : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm2' : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
      (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
      (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))))
      (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)).symm))))) :
    cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk) : Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT'
          (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) σ' cset' bset' rM g (Quad.move U' v') A')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (G.transportNL B) =
      cubeTQ (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T) G.S.mM G.n
          (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set (Tor (ellT G.T.L G.T.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)).toList
        (fun σ' A' => cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT
          (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A')
        (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) B := by
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) (Y := Y.image G.cellMap) fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hk'Y : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk) ⊆ Y.image G.cellMap := by
    unfold stepCellsW
    rw [(stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)]; exact Finset.image_subset_image hk
  have hL'Y : finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) : Finset _) : Set _) ⊆
      paramCubes (S := G.T') G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hk hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n hk'Y hL'Y)
  refine stepTerm_transport hmM hmn hmn' hvd hdN hdN' hY k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk) hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') B hsmP hsmP' (Real.one_lt_exp_iff.2 hκ)
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (cubeFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn k (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) hσP cset bset rM g U v hv hs hadm B h𝔟
      _ (norm_extendSig_lt (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) hR0 hw)).comp (extendSig_analyticAt (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)
  · exact (cubeFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL B) h𝔟' _ (norm_extendSig_lt (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) hR0 hw)).comp (extendSig_analyticAt (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) w)
  · exact cubeFQ_lift hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hdeep hsmP hsmP' hmarg hrowsY hadmQ hadmQ' hadm𝔔 h3 B k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)
      (fun ν => stepFwd_spec hmM hm hvd hdN hdN' Y hY k hk ν) w hw (hin w hw)

/-- **`stepTerm_grid` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4`
about the fine sites of the cells of `Y` (`hRY`). -/
theorem stepTerm_gridR (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ z : Site (SequenceAverages.N0 G.T),
        (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (h3 : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T.L G.T.mT ∧ 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T'.L G.T'.mT)
    (hm : G.n ≤ G.S.k) (hsm2 : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm2' : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
      (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
      (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))))
      (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hY k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)).symm))))) :
    cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk) : Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT'
          (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) σ' cset' bset' rM g (Quad.move U' v') A')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) (G.transportNL B) =
      cubeTQ (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T) G.S.mM G.n
          (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set (Tor (ellT G.T.L G.T.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)).toList
        (fun σ' A' => cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT
          (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A')
        (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) B := by
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k fun c hc => (hY c hc).1
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) (Y := Y.image G.cellMap) fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hk'Y : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk) ⊆ Y.image G.cellMap := by
    unfold stepCellsW
    rw [(stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)]; exact Finset.image_subset_image hk
  have hL'Y : finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) : Finset _) : Set _) ⊆
      paramCubes (S := G.T') G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk)) := by
    intro c hc
    have := finT_sub _ hc
    simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_setOf_eq] using this
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hk hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n hk'Y hL'Y)
  refine stepTerm_transport hmM hmn hmn' hvd hdN hdN' hY k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk) hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') B hsmP hsmP' (Real.one_lt_exp_iff.2 hκ)
    (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (cubeFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn k (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) hσP cset bset rM g U v hv hs hadm B h𝔟
      _ (norm_extendSig_lt (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) hR0 hw)).comp (extendSig_analyticAt (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)
  · exact (cubeFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk) (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL B) h𝔟' _ (norm_extendSig_lt (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) hR0 hw)).comp (extendSig_analyticAt (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hY k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hY k hk))) w)
  · exact cubeFQ_liftR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hdeep hsmP hsmP' hmarg hrowsY hRY hadmQ hadmQ' hadm𝔔 h3 B k (stepFwd hmM hvd hdN hdN' Y hY k hk) hk (stepFwd_cells hmM hm hvd hdN hdN' hsm2 hsm2' Y hY k hk)
      (fun ν => stepFwd_spec hmM hm hvd hdN hdN' Y hY k hk ν) w hw (hin w hw)

end WGrid
end GridMaps
end CoreLean
