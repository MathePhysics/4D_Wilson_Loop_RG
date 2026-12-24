module

public import CoreLean.DomainPair8
public import CoreLean.LABoxPairMem
public import CoreLean.LAChartGaugeFacts
public import CoreLean.LAChartTransport
public import CoreLean.LADivRestrict
public import CoreLean.LAFieldQBounds
public import CoreLean.LAIIFC3
public import CoreLean.LAPairGeom
public import CoreLean.LASpaceLayer
public import CoreLean.LAVgCongr
public import CoreLean.PairTerms6
public import CoreLean.PairTerms5
public import CoreLean.LAA2Final
public import CoreLean.LAIIF6

@[expose] public section

/-! # The hypotheses `hKan`, `hKan'` of `VpairQ_grid_crit3`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy" and the grid maps: `hKan` and `hKan'` of
`VpairQ_grid_crit3` from the holomorphy of the functions `𝖪_□` of the constituents of `F₃` at the fields of the lifts in
each setting (`critKf_analyticAt_F3`, at `S`, `Y` and at `S'`, `τ(Y)`) and the bounds of the rows (`h𝔟`, `h𝔟'`,
`rowsBounds_grid`). In the second setting the constituent `consMap3 □` lies in `F₃'(τ(Y₀))` with the images of the centres
(`consMap3_fwd`), and `τ(Y₀)` has the enlargement `τ(Y)` (`enlEquiv`) (`hKan_grid`).
* `hKan_grid`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`hKan`, `hKan'` of `VpairQ_grid_crit3`** (see the module documentation). -/
theorem hKan_grid (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n)
    (Q : PairSetting hG G.S)
    (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S)
    (E' : ℕ → TermFamily (N := N) G.S')
    (β β' : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
    (Uc U₀ : Config N (SequenceAverages.N0 G.S))
    (Uc' U₀' : Config N (SequenceAverages.N0 G.S'))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (UY : Config N (SequenceAverages.N0 G.T))
    (vY : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (UY' : Config N (SequenceAverages.N0 G.T'))
    (vY' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    {c₄ κ κ' Bc a₅ κp c₁₂ : ℝ} (Fc : Form1 N (SequenceAverages.N0 G.S))
    (Fc' : Form1 N (SequenceAverages.N0 G.S'))
    -- the holomorphy at the fields of the lifts in the first setting (`critKf_analyticAt_F3` at `S`, `Y`)
    (hF1 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀)
      (Cc : Finset (Tor (ellT G.T.L G.T.mT))), consCc G.S G.n G.mw G.hmw G.hC hmn k = Cc →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC Cc)
          (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y₀ \ Cc)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC Cc)
          (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y₀ \ Cc))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move UY vY) AT)) ≤ c₁₂ →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn Q OD E β cZ gg Uc U₀ Fc) k)
        (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn Cc
          (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn Cc) (Y₀ \ Cc)) cset bset rM g (Quad.move UY vY) AT p))
    -- the holomorphy at the fields of the lifts in the second setting (`critKf_analyticAt_F3` at `S'`, `τ(Y)`)
    (hF2 : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T') hmn').toFinset.powerset.filter
        (fun Y₀ => enl2Cells G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀ = Y.image G.cellMap)) k
        (hk : k ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀)
      (Cc : Finset (Tor (ellT G.T'.L G.T'.mT))), consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k = Cc →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' Cc)
          (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y₀ \ Cc)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' Cc)
          (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y₀ \ Cc))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂ →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') k)
        (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG
          hmn' Cc (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' Cc) (Y₀ \ Cc)) cset' bset' rM g
          (Quad.move UY' vY') (G.transportNL AT) p))
    -- the bounds of the rows (`rowsBounds_grid`)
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
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT))) ≤ c₁₂) :
    (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn Q OD E β cZ gg Uc U₀ Fc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move UY vY) AT p)) ∧
    (∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) k (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((critKf G.hn' Q' OD' E' β' cZ' gg' Uc' U₀' Fc') (consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y₀.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move UY' vY') (G.transportNL AT) p)) := by
  refine ⟨fun Y₀ hY₀ k hk p hp => hF1 Y₀ hY₀ k hk _ rfl (h𝔟 Y₀ hY₀ k hk) p hp, fun Y₀ hY₀ k hk p hp => ?_⟩
  -- `consMap3 □ ∈ F₃'(τ(Y₀))` with the images of the centres, and `τ(Y₀)` has the enlargement `τ(Y)`
  have hR₀ : YRegion G Y₀ := YRegion.mono hR (enl_sub hmn hY₀)
  obtain ⟨hk', hcc⟩ := consMap3_fwd hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') hmn'
    hR₀ hk
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm11_of G hTM, hP0]
    exact_mod_cast h
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm11_of' G hmM hTM', hP0]
    exact_mod_cast h
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => (hw i).trans (by linarith only [hP0])
  have hm := (enlEquiv hmM hmn hmn' hvd hdN hdN' hsm3 hsm3' Y hR.lat hreg ⟨_, hY₀⟩).2
  rw [enlEquiv_val] at hm
  exact hF2 _ hm _ hk' _ hcc (h𝔟' Y₀ hY₀ k hk) p hp

end WGrid
end GridMaps
end CoreLean
