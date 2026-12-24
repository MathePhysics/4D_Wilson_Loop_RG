module

public import CoreLean.LAIIF15

@[expose] public section

/-! # `eq:potentials-transported` at the critical pairs, with the identity of the functions of the cubes in the
small-field regime

`VpairQ_grid3` with the functions of the constituents of the third kind those of `eq:potential-pair` (`critKf`). The
functions `𝖪_□` of corresponding cubes are formed with box charts which are choices of the two settings; they agree only
in the small-field regime. So the identity is asked for the forms `H` with a predicate `PK □ H` (`hKC`, in the form in
which `KCube_transport` concludes it, at forms `H'` carried from `H` on the region of the lift), and the fields of the
lifts, at which the functions are read (`LAIIF13`), are asked to satisfy it (`hPK`: in the core, the bounds
`eq:cube-field` on `□^{∼4}` at a small `η`, `crit_fieldBounds`). Neither the evaluation nor the analyticity needs the
identity on an open set of forms: `consTerm_transport` compares the two functions of the parameters on the open polydisc,
and both are holomorphic there by the holomorphy of each `𝖪_□` at the fields (`hKan`, `hKan'`).
`VpairQ_grid_crit3R` asks the quadruples of the pair to correspond on a region `R` about the cells of `Y` only.
* `VpairQ_grid_crit3`, `VpairQ_grid_crit3R`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`eq:potentials-transported` at the critical pairs, small-field form** (see the module documentation). -/
theorem VpairQ_grid_crit3 (hG : GG.LieInput)
    (hGc : IsClosed GG.mats)
    (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1)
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
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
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
    (rM g : ℝ)
    (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l)
    (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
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
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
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
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ)
    (hβ : ∀ j, β' j = β j)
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
    {Zq : Set (Tor (ellT G.T.L G.T.mT))}
    {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq')
    (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))}
    (hO : O ∈ 𝓝 0)
    (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U O)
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
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm)))))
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
    (hadmQY' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (Quad.move UY' vY'))
    (hadm𝔔Y : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (Quad.move UY vY))
    {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
    (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
    (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S'))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (PK : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k} → Form1 N (SequenceAverages.N0 G.S) → Prop)
    (hPK : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      ∀ w ∈ openPoly (Real.exp κp), PK c (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))) cset bset rM g (Quad.move UY vY) AT (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))) w)))
    (hKC : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
      ∀ H H', PK c H → G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))))) H H' →
      KCube Q' OD' E' β' (Fin.last G.n) c' cZ'
          ((gg' (Fin.last G.n) c').h (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (cubeTheta (gg' (Fin.last G.n) c') (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (formProj hG H') =
        KCube Q OD E β (Fin.last G.n) c cZ
          ((gg (Fin.last G.n) c).h (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (cubeTheta (gg (Fin.last G.n) c) (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (formProj hG H))
    (h𝔟 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂)
    (h𝔟' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂)
    (hKan : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn Q OD E β cZ gg Uc U₀ Fc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move UY vY) AT p))
    (hKan' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') (consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT) p))
    (hin : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move UY vY) (Quad.move UY' vY') AT (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' (YRegion.mono hR (enl_sub hmn hY₀)).good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :

    VpairQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g
        (Quad.move U' v') (Quad.move UY' vY') (consK12 OD' T') (consK3top G.S' G.n) (consCc G.S' G.n G.mw G.hmw' G.hC' hmn')
        (consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') (Y.image G.cellMap) (G.transportNL A) (G.transportNL AT) =
      VpairQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g
        (Quad.move U v) (Quad.move UY vY) (consK12 OD T) (consK3top G.S G.n) (consCc G.S G.n G.mw G.hmw G.hC hmn)
        (consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) (critKf G.hn Q OD E β cZ gg Uc U₀ Fc) Y A AT := by
  refine VpairQ_grid3
    hG hGc hN h28 ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsz hTM hsz'
      hTM' ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset rM g hrM hc₁₂ hlev' hR8' h𝔔' hloc' hcO' hRn hRn' U v
      hv hs U' v' hv' hs' hΦ hR hadmQ hadm𝔔 hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' hE β β' hβ cZ cZ' hc Θc hc'
      Θc' hZq hZq' q A hO2 hDP hO hA hgO h𝔟K h𝔟K' hKan₁ hKan₁' hinK h𝔟S h𝔟S' hinS UY vY hvY hsY UY' vY' hvY' hsY' hΦY
      hadmQY hadmQY' hadm𝔔Y (critKf G.hn Q OD E β cZ gg Uc U₀ Fc) (critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') AT
      ?_ h𝔟 h𝔟' hKan hKan' hin
  intro Y₀ hY₀ k hk w hw H' hC
  obtain ⟨c, rfl⟩ := mem_consK3top (Finset.mem_filter.1 hk).1
  obtain ⟨hk', -⟩ := consMap3_fwd hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') hmn'
    (YRegion.mono hR (enl_sub hmn hY₀)) hk
  obtain ⟨c', e⟩ := mem_consK3top (Finset.mem_filter.1 hk').1
  show critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc' _ H' = critKf G.hn Q OD E β cZ gg Uc U₀ Fc _ _
  rw [e]
  exact hKC Y₀ hY₀ c c' hk e _ H' (hPK Y₀ hY₀ c hk w hw) hC

/-- **`VpairQ_grid_crit3` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about the fine
sites of the cells of `Y` (`hRY`). -/
theorem VpairQ_grid_crit3R (hG : GG.LieInput)
    (hGc : IsClosed GG.mats)
    (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1)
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
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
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
    (rM g : ℝ)
    (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l)
    (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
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
    (hR : YRegion G Y)
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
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
    (hβ : ∀ j, β' j = β j)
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
    {Zq : Set (Tor (ellT G.T.L G.T.mT))}
    {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq')
    (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))}
    (hO : O ∈ 𝓝 0)
    (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U O)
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
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    -- the functions of the constituents of the first two kinds agree at the fields of the lifts
    (hKK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ∀ H' : Form1 N (SequenceAverages.N0 G.T'), (∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) μ y) →
        consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
          (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k) H' =
        consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc k (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm)))))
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
    (hadmQY' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (Quad.move UY' vY'))
    (hadm𝔔Y : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (Quad.move UY vY))
    {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
    (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
    (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S'))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (PK : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k} → Form1 N (SequenceAverages.N0 G.S) → Prop)
    (hPK : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      ∀ w ∈ openPoly (Real.exp κp), PK c (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))) cset bset rM g (Quad.move UY vY) AT (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))) w)))
    (hKC : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
      ∀ H H', PK c H → G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))))) H H' →
      KCube Q' OD' E' β' (Fin.last G.n) c' cZ'
          ((gg' (Fin.last G.n) c').h (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (cubeTheta (gg' (Fin.last G.n) c') (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (formProj hG H') =
        KCube Q OD E β (Fin.last G.n) c cZ
          ((gg (Fin.last G.n) c).h (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (cubeTheta (gg (Fin.last G.n) c) (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (formProj hG H))
    (h𝔟 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂)
    (h𝔟' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂)
    (hKan : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn Q OD E β cZ gg Uc U₀ Fc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move UY vY) AT p))
    (hKan' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') (consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT) p))
    (hin : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move UY vY) (Quad.move UY' vY') AT (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' (YRegion.mono hR (enl_sub hmn hY₀)).good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :

    VpairQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g
        (Quad.move U' v') (Quad.move UY' vY') (consK12 OD' T') (consK3top G.S' G.n) (consCc G.S' G.n G.mw G.hmw' G.hC' hmn')
        (consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') (Y.image G.cellMap) (G.transportNL A) (G.transportNL AT) =
      VpairQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g
        (Quad.move U v) (Quad.move UY vY) (consK12 OD T) (consK3top G.S G.n) (consCc G.S G.n G.mw G.hmw G.hC hmn)
        (consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) (critKf G.hn Q OD E β cZ gg Uc U₀ Fc) Y A AT := by
  refine VpairQ_grid3R
    hG hGc hN h28 ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsz hTM hsz'
      hTM' ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset rM g hrM hc₁₂ hlev' hR8' h𝔔' hloc' hcO' hRn hRn' U v
      hv hs U' v' hv' hs' hΦ hR hRY hadmQ hadm𝔔 hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' β β' hβ cZ cZ' hc Θc hc'
      Θc' hZq hZq' q A hO2 hDP hO hA hgO h𝔟K h𝔟K' hKK hKan₁ hKan₁' hinK h𝔟S h𝔟S' hinS UY vY hvY hsY UY' vY' hvY' hsY' hΦY
      hadmQY hadmQY' hadm𝔔Y (critKf G.hn Q OD E β cZ gg Uc U₀ Fc) (critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') AT
      ?_ h𝔟 h𝔟' hKan hKan' hin
  intro Y₀ hY₀ k hk w hw H' hC
  obtain ⟨c, rfl⟩ := mem_consK3top (Finset.mem_filter.1 hk).1
  obtain ⟨hk', -⟩ := consMap3_fwd hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') hmn'
    (YRegion.mono hR (enl_sub hmn hY₀)) hk
  obtain ⟨c', e⟩ := mem_consK3top (Finset.mem_filter.1 hk').1
  show critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc' _ H' = critKf G.hn Q OD E β cZ gg Uc U₀ Fc _ _
  rw [e]
  exact hKC Y₀ hY₀ c c' hk e _ H' (hPK Y₀ hY₀ c hk w hw) hC

end WGrid
end GridMaps
end CoreLean
