module

public import CoreLean.LAIIFC10
public import CoreLean.LAIIFC11

@[expose] public section

/-! # The comparison of the three terms across the grid maps with the constituents of the first kind discharged

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii)" and the grid maps: `VpairQ_three_grid` with its hypotheses
`hKan₁`, `hKan₁'` (the holomorphy of the functions of the constituents of the first kind at the fields of the lifts,
in each setting) discharged (`VpairQ_three_grid_K`): `hKan₁_grid` reduces them to the holomorphy in each setting at the
row bounds `h𝔟K`, `h𝔟K'`, which is `consKfP_analyticAt_F12` at `S`, `Y` with a representative of the space of `Z ⊃ Y`,
and at `S'`, `τ(Y)` with a representative of the space of `Z' ⊃ τ(Y)` of the pushed pair, the quadruple of the second
setting admissible on the cells of `τ(Y)` by `admissible_cells_push`. The constants `a₆`, `c₁₅` are those of
`cor:direct-terms`; the inputs of `consKfP_analyticAt_F12` in the two settings are hypotheses (suffixes `_a`, `_b`).
* `VpairQ_three_grid_K`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace GridMaps

namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp
  RetainedGauge RetainedVariational MultiscaleAverages AxialReference BlockFormDirichlet PairConcrete BlockPaths AverageHolo

variable {N : ℕ} [NeZero N] {GG : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`VpairQ_three_grid` with the constituents of the first kind discharged** (see the module documentation). -/
theorem VpairQ_three_grid_K (hG : GG.LieInput) (hGc : IsClosed GG.mats)
    (hconn : IsConnected (GG.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (G : WGrid) (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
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
    (rM g : ℝ) (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    -- the inputs of `lem:remainder-local`(ii) in the second setting
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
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
    (hR : YRegion G Y)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (hXX : fineSet G.T X ⊆ G.X)
      (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X)) (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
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
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U O)
    -- the inputs at the constituents of the first two kinds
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
    -- the inputs of `consKfP_analyticAt_F12` in the first setting
    (hC₁₉_a : 0 ≤ C₁₉)
    (hL_a : 2 ≤ G.T.L)
    (h27_a : 27 ≤ G.T.R)
    (hθ_a : 0 < θ)
    (hr_a : G.T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ))
    (hc1_a : 0 ≤ G.T.toContSeq.c1 (1 / 2) (θ / 2))
    (hL9_a : 9 ≤ G.T.L)
    (hβ_a : 0 ≤ βp)
    (hβ1_a : βp ≤ 1)
    (hRM_a : 2 * G.S.L ≤ G.S.R * G.S.L ^ G.S.mM)
    (hRMT_a : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (hcO_a : ∀ c ∈ cset, c ∈ cO G.S G.n)
    (hbO_a : ∀ b ∈ bset, b ∈ bO G.S G.n)
    {η_a : ℝ}
    (hη_a : 20 * C₁₉ * G.T.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
      retainedLinearisingLayerNorm (S := oldSeq G.S G.n) Set.univ (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq G.S G.n) Set.univ) hG (constraintRowL G.S G.n (BprimeW cset bset rM
          (Vq (hS G.S) G.S.mT G.S.k (Quad.move U v).U G.n) ((g : ℂ) • A)))) ≤ η_a)
    (hN4n_a : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T)
    (hN2n_a : 2 * (G.S.L ^ G.n + 2) < SequenceAverages.N0 G.S)
    (hSL_a : G.S.L = R₀.L)
    (hSame_a : Q.P.SameNumbers P₀)
    (hϱ_a : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM'_a : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
    (hn_a : G.n + 1 ≤ G.S.k)
    (hR27_a : 27 ≤ G.S.R)
    (hΩ2_a : G.S.Ω (G.n + 2) = ∅)
    (hML_a : G.S.L ^ 2 ≤ G.S.L ^ G.S.mM)
    (hβd_a : 0 ≤ Q.βd)
    (hββ_a : βp = Q.βd)
    {α₀_a α₁_a E₀_a κ_a : ℝ}
    (hα₀_a : 0 < α₀_a)
    (hα₁_a : 0 < α₁_a)
    (hα₀a_a : α₀_a ≤ a₆)
    (hα₁a_a : α₁_a ≤ a₆)
    (hα₁88_a : α₁_a / 2 ≤ 1 / 88)
    (T'_a : ∀ j : ℕ, RetainedSmallField.OldFamily (S := G.S) Q j α₀_a α₁_a E₀_a κ_a)
    (hET_a : ∀ j, E j = (T'_a j).E)
    {h_a : ℝ}
    (hh_a : 0 < h_a)
    (hhα_a : h_a ≤ c₁₅ * min α₀_a α₁_a / 3)
    (hηh_a : 2 * η_a < h_a)
    (hZq_a : RetainedSmallField.IsCubeUnion G.S
      (RetainedSmallField.gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Zq)
    (hYZ_a : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Zq)
    (Ux_a : SupportedConfig G.S (RetainedSmallField.fineSet G.S Zq) N)
    (A'_a : RetainedSmallField.XBonds G.S Zq → Mat)
    {α₀'_a α₁'_a : ℝ}
    (hα₀'_a : 0 ≤ α₀'_a)
    (hα₁'_a : 0 ≤ α₁'_a)
    (h6_a : 6 * α₀'_a ≤ G.S.L * α₀_a)
    (h2_a : 2 * α₁'_a ≤ G.S.L * α₁_a)
    (hrep_a : RetainedSmallField.PairSpaceRep Q (G.n + 1) Zq α₀'_a α₁'_a α₀'_a q Ux_a A'_a)
    (harg_a : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
      (restrictPairTo G.S Zq X q, restrictRealTo G.S Zq X Ux_a) ∈ (T'_a j).dom.arg X)
    (hUG_a : ∀ μ x, U μ x ∈ GG.carrier)
    (hUZ_a : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet G.S Zq) μ →
      U μ x = supportedConfigValue G.S (RetainedSmallField.fineSet G.S Zq) Ux_a μ x)
    (hAZ_a : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet G.S Zq) μ →
      v.1 μ x = RetainedSmallField.formValue G.S Zq A'_a μ x)
    -- the inputs of `consKfP_analyticAt_F12` in the second setting
    (hC₁₉_b : 0 ≤ C₁₉)
    (hL_b : 2 ≤ G.T'.L)
    (h27_b : 27 ≤ G.T'.R)
    (hθ_b : 0 < θ)
    (hr_b : G.T'.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T'.R * G.T'.L ^ G.T'.mM : ℕ) : ℝ))
    (hc1_b : 0 ≤ G.T'.toContSeq.c1 (1 / 2) (θ / 2))
    (hL9_b : 9 ≤ G.T'.L)
    (hβ_b : 0 ≤ βp)
    (hβ1_b : βp ≤ 1)
    (hRM_b : 2 * G.S'.L ≤ G.S'.R * G.S'.L ^ G.S'.mM)
    (hRMT_b : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    (hbO_b : ∀ b ∈ bset', b ∈ bO G.S' G.n)
    {η_b : ℝ}
    (hη_b : 20 * C₁₉ * G.T'.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
      retainedLinearisingLayerNorm (S := oldSeq G.S' G.n) Set.univ (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq G.S' G.n) Set.univ) hG (constraintRowL G.S' G.n (BprimeW cset' bset' rM
          (Vq (hS G.S') G.S'.mT G.S'.k (Quad.move U' v').U G.n) ((g : ℂ) • (G.transportNL A))))) ≤ η_b)
    (hN4n_b : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
    (hN2n_b : 2 * (G.S'.L ^ G.n + 2) < SequenceAverages.N0 G.S')
    (hSL_b : G.S'.L = R₀.L)
    (hSame_b : Q'.P.SameNumbers P₀)
    (hϱ_b : Q'.P.ϱ ≤ Q'.layer.ϱb)
    (hM'_b : 2 * (27 + G.S'.L) * G.S'.L ^ Q'.mc ≤ G.S'.L ^ G.S'.mM)
    (hn_b : G.n + 1 ≤ G.S'.k)
    (hR27_b : 27 ≤ G.S'.R)
    (hΩ2_b : G.S'.Ω (G.n + 2) = ∅)
    (hML_b : G.S'.L ^ 2 ≤ G.S'.L ^ G.S'.mM)
    (hβd_b : 0 ≤ Q'.βd)
    (hββ_b : βp = Q'.βd)
    {α₀_b α₁_b E₀_b κ_b : ℝ}
    (hα₀_b : 0 < α₀_b)
    (hα₁_b : 0 < α₁_b)
    (hα₀a_b : α₀_b ≤ a₆)
    (hα₁a_b : α₁_b ≤ a₆)
    (hα₁88_b : α₁_b / 2 ≤ 1 / 88)
    (T'_b : ∀ j : ℕ, RetainedSmallField.OldFamily (S := G.S') Q' j α₀_b α₁_b E₀_b κ_b)
    (hET_b : ∀ j, E' j = (T'_b j).E)
    {h_b : ℝ}
    (hh_b : 0 < h_b)
    (hhα_b : h_b ≤ c₁₅ * min α₀_b α₁_b / 3)
    (hηh_b : 2 * η_b < h_b)
    (hZq_b : RetainedSmallField.IsCubeUnion G.S'
      (RetainedSmallField.gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Zq')
    (hYZ_b : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Zq')
    (Ux_b : SupportedConfig G.S' (RetainedSmallField.fineSet G.S' Zq') N)
    (A'_b : RetainedSmallField.XBonds G.S' Zq' → Mat)
    {α₀'_b α₁'_b : ℝ}
    (hα₀'_b : 0 ≤ α₀'_b)
    (hα₁'_b : 0 ≤ α₁'_b)
    (h6_b : 6 * α₀'_b ≤ G.S'.L * α₀_b)
    (h2_b : 2 * α₁'_b ≤ G.S'.L * α₁_b)
    (hrep_b : RetainedSmallField.PairSpaceRep Q' (G.n + 1) Zq' α₀'_b α₁'_b α₀'_b (pairPush hZq hZq' q) Ux_b A'_b)
    (harg_b : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X ⊆ Y.image G.cellMap →
      (restrictPairTo G.S' Zq' X (pairPush hZq hZq' q), restrictRealTo G.S' Zq' X Ux_b) ∈ (T'_b j).dom.arg X)
    (hUG_b : ∀ μ x, U' μ x ∈ GG.carrier)
    (hUZ_b : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet G.S' Zq') μ →
      U' μ x = supportedConfigValue G.S' (RetainedSmallField.fineSet G.S' Zq') Ux_b μ x)
    (hAZ_b : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet G.S' Zq') μ →
      v'.1 μ x = RetainedSmallField.formValue G.S' Zq' A'_b μ x)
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
    -- the inputs at the cubes of the step, at the functions `B ∈ O`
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
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))),
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n)
        (Quad.move U' v') (Y.image G.cellMap) (G.transportNL A) +
      VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) (Quad.move U' v') (Y.image G.cellMap)
        (G.transportNL A) +
      ∑ k' ∈ (consK12 OD' T').filter (fun k' => consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k' ⊆ Y.image G.cellMap),
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
          (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
          (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A) =
    VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g (yUnion G.S G.n)
        (Quad.move U v) Y A +
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) (Quad.move U v) Y A +
      ∑ k ∈ (consK12 OD T).filter (fun k => consCc G.S G.n G.mw G.hmw G.hC hmn k ⊆ Y),
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)
          cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, HF⟩ := RetainedUnit.consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro G hN h28 RW IH I0 IT IH' I0' IT' ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' 𝔔 hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsz hTM hsz' hTM' c₄ κ κ' Bc a₅ ha₅ h4 κp βp Bp δ θ ccube cE γ RX c₁₂ C₁₉ hκ hPF hPF' cset bset cset' bset' hbset hcset rM g hrM hc₁₂ hlev' hR8' h𝔔' hloc' hcO' hRn hRn' U v hv hs U' v' hv' hs' Y hΦ hR hadmQ hadm𝔔 hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' hE β β' hβ cZ cZ' hc Θc hc' Θc' Zq Zq' hZq hZq' q A hO2 hDP O hO hA hgO h𝔟K h𝔟K' hC₁₉_a hL_a h27_a hθ_a hr_a hc1_a hL9_a hβ_a hβ1_a hRM_a hRMT_a hcO_a hbO_a η_a hη_a hN4n_a hN2n_a hSL_a hSame_a hϱ_a hM'_a hn_a hR27_a hΩ2_a hML_a hβd_a hββ_a α₀_a α₁_a E₀_a κ_a hα₀_a hα₁_a hα₀a_a hα₁a_a hα₁88_a T'_a hET_a h_a hh_a hhα_a hηh_a hZq_a hYZ_a Ux_a A'_a α₀'_a α₁'_a hα₀'_a hα₁'_a h6_a h2_a hrep_a harg_a hUG_a hUZ_a hAZ_a hC₁₉_b hL_b h27_b hθ_b hr_b hc1_b hL9_b hβ_b hβ1_b hRM_b hRMT_b hbO_b η_b hη_b hN4n_b hN2n_b hSL_b hSame_b hϱ_b hM'_b hn_b hR27_b hΩ2_b hML_b hβd_b hββ_b α₀_b α₁_b E₀_b κ_b hα₀_b hα₁_b hα₀a_b hα₁a_b hα₁88_b T'_b hET_b h_b hh_b hhα_b hηh_b hZq_b hYZ_b Ux_b A'_b α₀'_b α₁'_b hα₀'_b hα₁'_b h6_b h2_b hrep_b harg_b hUG_b hUZ_b hAZ_b hinK h𝔟S h𝔟S' hinS
  have hsm := hsm11_of G hTM
  have hsm' := hsm11_of' G hmM hTM'
  have hsmw := G.hsm_of hsz hTM
  have hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [mul_assoc]; exact G.hsm_of' hsz' hTM'
  have hY := hR.good
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have h1 : 1 ≤ hS G.T := G.hS_pos
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  have hadmQ' := admissible_cells_push hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadmQ
  have hF1 := HF G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmn cset bset rM g U v A Y (fun _ => hPF _) hv hs hadmQ hC₁₉_a hL_a h27_a hθ_a hr_a hc1_a hL9_a hβ_a hβ1_a hRM_a hRMT_a hcO_a hbO_a (retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _) hη_a hN4n_a hN2n_a Q hSL_a hSame_a hϱ_a hM'_a hn_a hR27_a hΩ2_a hML_a hβd_a hββ_a OD T hT E β cZ (pairConfig G.T q) hc Θc hα₀_a hα₁_a hα₀a_a hα₁a_a hα₁88_a T'_a hET_a hh_a hhα_a hηh_a hZq_a hYZ_a q Ux_a A'_a hα₀'_a hα₁'_a h6_a h2_a hrep_a harg_a hUG_a hUZ_a hAZ_a
  replace hF1 := fun k hk hnp Cc hCc h𝔟 p hp => (hF1 k hk hnp Cc hCc h𝔟
    (fun c => (layerNorm_ge _ _ c).trans (tripleLayerNorm_rowsOf_le _ _)) p hp).1
  have hF2 := HF G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmn' cset' bset' rM g U' v' (G.transportNL A) (Y.image G.cellMap) (fun _ => hPF' _) hv' hs' hadmQ' hC₁₉_b hL_b h27_b hθ_b hr_b hc1_b hL9_b hβ_b hβ1_b hRM_b hRMT_b hcO' hbO_b (retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _) hη_b hN4n_b hN2n_b Q' hSL_b hSame_b hϱ_b hM'_b hn_b hR27_b hΩ2_b hML_b hβd_b hββ_b OD' T' hT' E' β' cZ' (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc' hα₀_b hα₁_b hα₀a_b hα₁a_b hα₁88_b T'_b hET_b hh_b hhα_b hηh_b hZq_b hYZ_b (pairPush hZq hZq' q) Ux_b A'_b hα₀'_b hα₁'_b h6_b h2_b hrep_b harg_b hUG_b hUZ_b hAZ_b
  replace hF2 := fun k hk hnp Cc hCc h𝔟 p hp => (hF2 k hk hnp Cc hCc h𝔟
    (fun c => (layerNorm_ge _ _ c).trans (tripleLayerNorm_rowsOf_le _ _)) p hp).1
  obtain ⟨H1, H2⟩ := hKan₁_grid hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hmM hvd hdN hdN' hmn hmn' hTM hTM' cset bset cset' bset' rM g U v U' v' hR hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' β β' cZ cZ' hc Θc hc' Θc' hZq hZq' q A hF1 hF2 h𝔟K h𝔟K'
  exact VpairQ_three_grid hG hGc hN h28 ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsz hTM hsz' hTM' ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset rM g hrM hc₁₂ hlev' hR8' h𝔔' hloc' hcO' hRn hRn' U v hv hs U' v' hv' hs' hΦ hR hadmQ hadm𝔔 hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' hE β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q A hO2 hDP hO hA hgO h𝔟K h𝔟K' H1 H2 hinK h𝔟S h𝔟S' hinS

end WGrid
end GridMaps
end CoreLean
