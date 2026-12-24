module

public import CoreLean.LAIIF6
public import CoreLean.LAIIF13

@[expose] public section

/-! # The fourth term under a grid map, with the identity of the functions of the cubes at the fields of the lifts

`fourth_grid2` with `consTerm_F3_at`: the identity of the functions of corresponding cubes (`hK3`) is asked only at the
fields `𝓗(s)` of the lifts, at the parameters `s` of the polydisc of the radius `e^{κ_p}`, and at the forms carried
from them (see `LAIIF13`).
* `fourth_grid3`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`fourth_grid2` at the fields of the lifts** (see the module documentation). -/
theorem fourth_grid3 (hG : GG.LieInput)
    {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type}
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
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ}
    (ha₅ : 0 < a₅)
    (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ}
    {RX : ℕ}
    {c₁₂ C₁₉ : ℝ}
    (hκ : 0 < κp)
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
    (D : ℕ)
    (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v)
    (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v')
    (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (Kf3 : ConsIdx G.S G.n → Form1 N (SequenceAverages.N0 G.T) → ℂ)
    (Kf3' : ConsIdx G.S' G.n → Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hK3 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), ∀ H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
          (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) w)) H' →
      Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' = Kf3 k (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) w)))
    (h𝔟 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ (Kf3 k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' (YRegion.mono hR (enl_sub hmn hY₀)).good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    ∑ Y₀' ∈ (lat_piSide_finite (S := G.T') hmn').toFinset.powerset.filter
        (fun Y₀' => enl2Cells G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀' = Y.image G.cellMap),
      ∑ i' ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀',
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' i') cset' bset' rM g
          (Quad.move U' v') (Kf3' i') (Y₀' \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' i') (G.transportNL A) =
    ∑ Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y),
      ∑ i ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀,
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn i) cset bset rM g
          (Quad.move U v) (Kf3 i) (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn i) A := by
  have hcells : ∀ {Y₀ : Finset (Tor (ellT G.T.L G.T.mT))}, Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y) →
      (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun hY₀ => by
    have h := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn _ (Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1)
    rwa [(Finset.mem_filter.1 hY₀).2] at h
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm, hP0]
    exact_mod_cast h
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm', hP0]
    exact_mod_cast h
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => (hw i).trans (by linarith only [hP0])
  have hcells' : ∀ {Y₀ : Finset (Tor (ellT G.T.L G.T.mT))}, Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y) →
      (⋃ c ∈ Y₀.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) ⊆
        tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) :=
    fun hY₀ => by
      have hm := (enlEquiv hmM hmn hmn' hvd hdN hdN' hsm3 hsm3' Y hR.lat hreg ⟨_, hY₀⟩).2
      rw [enlEquiv_val] at hm
      have h := centre_sub_tildeNeg_enl2 G.S' G.n G.mw G.hmw' G.hC' hmn' _ (Finset.mem_powerset.1 (Finset.mem_filter.1 hm).1)
      rwa [(Finset.mem_filter.1 hm).2] at h
  have hcellsY : ∀ {Y₀ : Finset (Tor (ellT G.T.L G.T.mT))}, Y₀ ⊆ Y →
      (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    fun hY₀ => Set.biUnion_subset_biUnion_left fun c hc => hY₀ hc
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  exact fourth_sum_transport_enl hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR
    (fun i σ => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn i) cset bset rM g
      (Quad.move U v) (Kf3 i) σ A)
    (fun i' σ => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' i') cset' bset' rM g
      (Quad.move U' v') (Kf3' i') σ (G.transportNL A))
    fun Y₀ hY₀ i hi =>
      consTerm_F3_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw ha₅
        h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
        (hΦ.mono_set (hcells hY₀)) (YRegion.mono hR (enl_sub hmn hY₀)) (fun c hc => hrowsY c (hcellsY (enl_sub hmn hY₀) hc)) (admissible_mono hadmQ (Set.preimage_mono
        (hcells hY₀))) (admissible_mono hadmQ' (Set.preimage_mono (hcells' hY₀))) (admissible_mono hadm𝔔
        (Set.preimage_mono (hcells hY₀))) hMs hMs' hsm hsm' Kf3 Kf3' A hi (hK3 Y₀ hY₀ i hi) (h𝔟 Y₀ hY₀ i hi) (h𝔟'
        Y₀ hY₀ i hi) (hKan Y₀ hY₀ i hi) (hKan' Y₀ hY₀ i hi) (hin Y₀ hY₀ i hi)

end WGrid
end GridMaps
end CoreLean
