module

public import CoreLean.LAA2Final
public import CoreLean.LAIIF6
public import CoreLean.LAIIFC1
public import CoreLean.LAIIFC13

@[expose] public section

/-! # The hypotheses `hin`, `hinK`, `hinS` of `VpairQ_grid_crit3`

BALABAN_CORE.tex, `prop:parameter-field` and the proof of `prop:localised-action`(ii): the inputs of the lifts
(`LiftInputs`) at every lift of the three kinds of constituents, from the inputs of each setting (`pf_lift_half` at `S`
and at `S'`, with one set of constants), the conclusions `PFConclusions` of the first setting, and the bounds of the rows
(`h𝔟`, `h𝔟K`, `h𝔟S`, `rowsBounds_grid`) (`liftInputs_at`). At every lift the cells `σ` lie in `σ₀ ⊂ π_n ∖ Y_c`
(`centreSigma0_coe`, `finT_sub`), the parameters lie in the polydisc (`norm_restrLift_extendSig_lt`), and the quadruples
are admissible on `Y(σ)`: on the cells of `Y` for the first two kinds, on the cells of `Y₀ ⊂ Y^{∼−2}` for the third
(`ySigma_sub_cells`, `centre_sub_tildeNeg_enl2`), and in the second setting on the cells of `τ(Y)`, `τ(Y₀)`
(`admissible_cells_push`, `enlEquiv`, `stepFwd_cells`) (`hin_grid`).
* `hin_grid`, `hin_gridR`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`hin`, `hinK`, `hinS` of `VpairQ_grid_crit3`** (see the module documentation). -/
theorem hin_grid (hG : GG.LieInput)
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
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ}
    {κp βp Bp δ θ ccube cE γ : ℝ}
    {RX : ℕ}
    {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (rM g : ℝ)
    (hc₁₂ : 0 < c₁₂)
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
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (OD : OldTermData G.S G.n)
    (T : Finset (OldTerm G.S))
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))}
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (UY : Config N (SequenceAverages.N0 G.T))
    (vY : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hvY : LieCQuad GG vY)
    (hsY : ∀ μ ν x, vY.2.1 μ ν x = -vY.2.1 ν μ x)
    (UY' : Config N (SequenceAverages.N0 G.T'))
    (vY' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hvY' : LieCQuad GG vY')
    (hsY' : ∀ μ ν x, vY'.2.1 μ ν x = -vY'.2.1 ν μ x)
    (hΦY : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY) (Quad.move UY' vY'))
    (hadmQY : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (h𝔟 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    {β₂ θ₂ γ₂ C₇ : ℝ}
    -- the fixed points and the summability in the first setting (`pf_lift_half` at `S`)
    (hH1 : ∀ (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))),
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ paramCubes (S := G.T) G.S.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T)) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T) G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      (∃ D, RetainedTripleSetFixedPointsAtD (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
          ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωH ι) •
        KH ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ω0 ι) •
        K0 ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))),
        Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωT ι) • KT ι (Quad.move U₁ v₁) (0, 0, g.val)))
    -- the fixed points in the second setting (`pf_lift_half` at `S'`)
    (hH2 : ∀ (Yc : Set (Tor (ellT G.T'.L G.T'.mT))) (σ : Finset (Tor (ellT G.T'.L G.T'.mT))),
      (σ : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆ paramCubes (S := G.T') G.S'.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T')) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
        Form1 N (SequenceAverages.N0 G.T'))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T') G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      ∃ D', RetainedTripleSetFixedPointsAtD (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
          Yc ωH' KH' ω0' K0' ωT' KT' (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D') :
    (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move UY vY) (Quad.move UY' vY') AT (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' (YRegion.mono hR (enl_sub hmn hY₀)).good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) ∧
    (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) ∧
    (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) := by
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hadm2 := admissible_cells_push hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadmQ
  refine ⟨fun Y₀ hY₀ k hk w hw => ?_, fun k hk w hw => ?_, fun k hk B hB w hw => ?_⟩
  · -- the third kind: the critical quadruple, admissible on the cells of `Y₀ ⊂ Y^{∼−2}`
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    have hσY := (finT_liftF_sub (T := G.T)
      (σ₀ := centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
      (σ := Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
      rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
      exact fun c hc => finT_sub _ hc
    have hadm := admissible_mono hadmQY ((ySigma_sub_cells (T := G.T) G.S.mM G.n hCY₀ hσY).trans hcells)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    -- the second setting
    have hR₀ := YRegion.mono hR (enl_sub hmn hY₀)
    have hadm2Y := admissible_cells_push hmM hmn hR₀ hsmP hsmP' hsmw hsmw' (hΦY.mono_set (by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L; rwa [henl] at h1)) (admissible_mono hadmQY hcells)
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
      (σ := Y₀.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)).trans Finset.sdiff_subset
    have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
        ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
        (Y₀.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC'
          ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
      rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
      exact fun c hc => finT_sub _ hc
    have hadm' := admissible_mono hadm2Y (ySigma_sub_cells (T := G.T') G.S'.mM G.n
      (Finset.image_subset_image (f := G.cellMap) hCY₀) hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR₀.good
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g UY vY _ AT _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hvY hsY hadm ht (h𝔟 Y₀ hY₀ k hk) (hH1 _ _ hσP UY _ vY hvY hsY hadm ht)
      (hH2 _ _ hσP' UY' _ vY' hvY' hsY' hadm' ht')
  · -- the first two kinds: admissible on the cells of `Y`
    have hCY := (Finset.mem_filter.1 hk).2
    have hσY := (finT_liftF_sub (T := G.T)
      (σ₀ := centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
      (σ := Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
      rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
      exact fun c hc => finT_sub _ hc
    have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
      (σ := Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)).trans Finset.sdiff_subset
    have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
        ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
        (Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC'
          ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
      rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
      exact fun c hc => finT_sub _ hc
    have hadm' := admissible_mono hadm2 (ySigma_sub_cells (T := G.T') G.S'.mM G.n
      (Finset.image_subset_image (f := G.cellMap) hCY) hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g U v _ A _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hv hs hadm ht (h𝔟K k hk) (hH1 _ _ hσP U _ v hv hs hadm ht)
      (hH2 _ _ hσP' U' _ v' hv' hs' hadm' ht')
  · -- the cubes of the step: admissible on the cells of `Y`
    have hσY := (finT_liftF_sub (T := G.T) (σ₀ := stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
      (σ := Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) :
        Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
      intro c hc
      have := finT_sub _ hc
      simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using this
    have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hk hσY)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    have hCY' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ Y.image G.cellMap := by
      show stepCells (oldSeq G.S' G.n) G.n (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ _
      rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk]
      exact Finset.image_subset_image hk
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
      (σ := Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))).trans
      Finset.sdiff_subset
    have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) :
        Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n
          (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) := by
      intro c hc
      have := finT_sub _ hc
      simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using this
    have hadm' := admissible_mono hadm2 (ySigma_sub_cells (T := G.T') G.S'.mM G.n hCY' hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k
      (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN'
        (natLt_of_eleven (by norm_num) (hsm11_of G hTM)) (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y
        hR.good k hk)).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g U v _ B _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hv hs hadm ht (h𝔟S k hk B hB) (hH1 _ _ hσP U _ v hv hs hadm ht)
      (hH2 _ _ hσP' U' _ v' hv' hs' hadm' ht')

/-- **`hin_grid` with the quadruples of the pair corresponding on a region `R`** containing the fine sites of the
cells of `Y` (`hYR`). -/
theorem hin_gridR (hG : GG.LieInput)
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
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ}
    {κp βp Bp δ θ ccube cE γ : ℝ}
    {RX : ℕ}
    {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (rM g : ℝ)
    (hc₁₂ : 0 < c₁₂)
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
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hYR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R)
    (hR : YRegion G Y)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (OD : OldTermData G.S G.n)
    (T : Finset (OldTerm G.S))
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))}
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (UY : Config N (SequenceAverages.N0 G.T))
    (vY : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hvY : LieCQuad GG vY)
    (hsY : ∀ μ ν x, vY.2.1 μ ν x = -vY.2.1 ν μ x)
    (UY' : Config N (SequenceAverages.N0 G.T'))
    (vY' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hvY' : LieCQuad GG vY')
    (hsY' : ∀ μ ν x, vY'.2.1 μ ν x = -vY'.2.1 ν μ x)
    (hΦY : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY) (Quad.move UY' vY'))
    (hadmQY : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY vY))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (h𝔟 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    {β₂ θ₂ γ₂ C₇ : ℝ}
    -- the fixed points and the summability in the first setting (`pf_lift_half` at `S`)
    (hH1 : ∀ (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))),
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ paramCubes (S := G.T) G.S.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T)) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T) G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      (∃ D, RetainedTripleSetFixedPointsAtD (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
          ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωH ι) •
        KH ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ω0 ι) •
        K0 ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))),
        Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωT ι) • KT ι (Quad.move U₁ v₁) (0, 0, g.val)))
    -- the fixed points in the second setting (`pf_lift_half` at `S'`)
    (hH2 : ∀ (Yc : Set (Tor (ellT G.T'.L G.T'.mT))) (σ : Finset (Tor (ellT G.T'.L G.T'.mT))),
      (σ : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆ paramCubes (S := G.T') G.S'.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T')) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
        Form1 N (SequenceAverages.N0 G.T'))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T') G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      ∃ D', RetainedTripleSetFixedPointsAtD (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
          Yc ωH' KH' ω0' K0' ωT' KT' (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D') :
    (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move UY vY) (Quad.move UY' vY') AT (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' (YRegion.mono hR (enl_sub hmn hY₀)).good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) ∧
    (∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) ∧
    (∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) := by
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hadm2 := admissible_cells_pushR hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hYR hadmQ
  refine ⟨fun Y₀ hY₀ k hk w hw => ?_, fun k hk w hw => ?_, fun k hk B hB w hw => ?_⟩
  · -- the third kind: the critical quadruple, admissible on the cells of `Y₀ ⊂ Y^{∼−2}`
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY₀ := (Finset.mem_filter.1 hk).2
    have hcells : G.T.ef ⁻¹' (⋃ c ∈ Y₀, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆
        G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := fun x hx => by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L hx
      rw [henl] at h1
      exact h1
    have hσY := (finT_liftF_sub (T := G.T)
      (σ₀ := centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
      (σ := Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
      rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
      exact fun c hc => finT_sub _ hc
    have hadm := admissible_mono hadmQY ((ySigma_sub_cells (T := G.T) G.S.mM G.n hCY₀ hσY).trans hcells)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    -- the second setting
    have hR₀ := YRegion.mono hR (enl_sub hmn hY₀)
    have hadm2Y := admissible_cells_push hmM hmn hR₀ hsmP hsmP' hsmw hsmw' (hΦY.mono_set (by
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L; rwa [henl] at h1)) (admissible_mono hadmQY hcells)
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
      (σ := Y₀.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)).trans Finset.sdiff_subset
    have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
        ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
        (Y₀.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC'
          ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
      rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
      exact fun c hc => finT_sub _ hc
    have hadm' := admissible_mono hadm2Y (ySigma_sub_cells (T := G.T') G.S'.mM G.n
      (Finset.image_subset_image (f := G.cellMap) hCY₀) hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR₀.good
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g UY vY _ AT _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hvY hsY hadm ht (h𝔟 Y₀ hY₀ k hk) (hH1 _ _ hσP UY _ vY hvY hsY hadm ht)
      (hH2 _ _ hσP' UY' _ vY' hvY' hsY' hadm' ht')
  · -- the first two kinds: admissible on the cells of `Y`
    have hCY := (Finset.mem_filter.1 hk).2
    have hσY := (finT_liftF_sub (T := G.T)
      (σ₀ := centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
      (σ := Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
      rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
      exact fun c hc => finT_sub _ hc
    have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
      (σ := Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)).trans Finset.sdiff_subset
    have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
        ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
        (Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC'
          ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
      rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
      exact fun c hc => finT_sub _ hc
    have hadm' := admissible_mono hadm2 (ySigma_sub_cells (T := G.T') G.S'.mM G.n
      (Finset.image_subset_image (f := G.cellMap) hCY) hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g U v _ A _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hv hs hadm ht (h𝔟K k hk) (hH1 _ _ hσP U _ v hv hs hadm ht)
      (hH2 _ _ hσP' U' _ v' hv' hs' hadm' ht')
  · -- the cubes of the step: admissible on the cells of `Y`
    have hσY := (finT_liftF_sub (T := G.T) (σ₀ := stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
      (σ := Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)).trans Finset.sdiff_subset
    have hσP : ((finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) :
        Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) := by
      intro c hc
      have := finT_sub _ hc
      simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using this
    have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hk hσY)
    have ht := norm_restrLift_extendSig_lt _ hR0 hw
    have hCY' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ Y.image G.cellMap := by
      show stepCells (oldSeq G.S' G.n) G.n (stepFwd hmM hvd hdN hdN' Y hR.good k hk) ⊆ _
      rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk]
      exact Finset.image_subset_image hk
    have hσY' := (finT_liftF_sub (T := G.T')
      (σ₀ := stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
      (σ := Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))).trans
      Finset.sdiff_subset
    have hσP' : ((finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) :
        Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n
          (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) := by
      intro c hc
      have := finT_sub _ hc
      simpa only [stepSigma0, Finset.mem_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using this
    have hadm' := admissible_mono hadm2 (ySigma_sub_cells (T := G.T') G.S'.mM G.n hCY' hσY')
    have ht' := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k
      (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN'
        (natLt_of_eleven (by norm_num) (hsm11_of G hTM)) (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y
        hR.good k hk)).symm) (fun i => hw _)
    exact liftInputs_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g U v _ B _ _ _ _ _ _
      (hPF _) hc₁₂.le hσP hv hs hadm ht (h𝔟S k hk B hB) (hH1 _ _ hσP U _ v hv hs hadm ht)
      (hH2 _ _ hσP' U' _ v' hv' hs' hadm' ht')

end WGrid
end GridMaps
end CoreLean
