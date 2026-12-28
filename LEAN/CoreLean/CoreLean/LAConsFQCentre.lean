module

public import CoreLean.BGC1
public import CoreLean.HoloOsgood5
public import CoreLean.LACentres
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeSplit
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldConfig
public import CoreLean.LAIVReal
public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LAPairQY
public import CoreLean.LAScaleSmall
public import CoreLean.LASmallFamily
public import CoreLean.ParameterContinuity
public import CoreLean.SecondEntry1
public import CoreLean.LAParamFieldTransport
public import CoreLean.LAStepField
public import CoreLean.LACentreTerms

@[expose] public section

/-! # The constituent functions of a lift under a grid map, from the transport of the field

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "hence the field `𝓗°(q; s; a)` at the transported quadruple,
parameters, and function is the transport of the field … The expansions are formed from the values of the functions
`f_𝔠(s)`". The function `f_𝔠(s)` of a lift is `𝖪_𝔠` at the difference of the fields with parameters at the data
`𝔟(Φ; A)` and at `0` (`consFQ`). Its transport (`consFQ_transport`) asks the transports of the two fields, which
`paramField_transport` gives (`consFQ_centre`) from the fixed points of the two triples, the agreement of the quadruples
on the boxes about `Z(σ)`, the cubes at the rows, the transports of the operators (`paramOps_centre`), and the smallness of
the data and of the force; the data at the rows are carried (`rowsQ_rows_transport`, `rowsOf_zero_transport`).
The same holds for the functions of the lifts of the step cubes (`cubeFQ_centre`, `cubeFQ_transport`).
* `consFQ_centre`, `cubeFQ_centre`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The constituent function of a lift is carried** (see the module documentation). -/
theorem consFQ_centre (hG : GG.LieInput) {RW : ℕ}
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
    (c₄ κ κ' Bc a₅ : ℝ) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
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
    {β θ γ C₇ : ℝ}
    {D : ℂ × retainedTripleFineSpace (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) →
      (retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) →
        Matrix (Fin N) (Fin N) ℂ)}
    {D' : ℂ × retainedTripleFineSpace (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''')) →
      (retainedTripleSetRows (S := G.T') (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C')
        (finT σ''')) → Matrix (Fin N) (Fin N) ℂ)}
    (hFP : RetainedTripleSetFixedPointsAtD (S := G.T) hG
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) (0 : ℂ) (fun _ => Φ.U)
      (fun _ => (Φ.K, Φ.ψ, Φ.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) G.S.mM G.n
        (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ)
      β Bc θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD (S := G.T') hG
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''')) (0 : ℂ) (fun _ => Φ'.U)
      (fun _ => (Φ'.K, Φ'.ψ, Φ'.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') ωH' KH' ω0' K0' ωT' KT'
        (extendParam (finT σ''') (restrLift σ''' s')) Φ')
      β Bc θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    (hQ4 : G.QBox4 (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) Φ Φ')
    (hrow : ∀ c : retainedTripleSetRows (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')),
      ∃ q, G.CubeOK Φ.U Φ'.U q ∧ G.NearB q c.val)
    (hops : (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
          G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').H
          (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''')) ν) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).H ν)) ∧
      (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
          G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').H₀
          (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ''')) ν) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).H₀ ν)) ∧
      (∀ gg, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
          G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').green (spaceMap hG hZX hZZ gg) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).green gg)))
    (hB₁ : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) G.S.mM G.n
        (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).H₀
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))).val ≤ a₅)
    (hB₀ : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) G.S.mM G.n
        (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).H₀
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ))).val ≤ a₅)
    (hf : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) G.S.mM G.n
        (centreYc G.S G.n G.mw G.hmw G.hC C) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).green
        (retainedTripleCompress (S := G.T) hG (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤ a₅ / 4)
    (hrows : rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' C') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)))
    (hK : ∀ H H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ')) H H' →
      K' H' = K H) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' C' cset' bset' rM g Φ' K' σ''' (G.transportNL B) s' =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C
        cset bset rM g Φ K σ' B s := by
  have hr : retainedLinearisingRadius G.T'.L c₄ κ κ' Bc = retainedLinearisingRadius G.T.L c₄ κ κ' Bc := by
    rw [show G.T'.L = G.T.L from G.hL]
  obtain ⟨hH, hH₀, hGr⟩ := hops
  have hPF₁ := paramField_transport hG G.S.mM G.n G.S'.mM G.n _ _ (finT σ') (finT σ''') ωH KH ω0 K0 ωT KT ωH' KH' ω0'
    K0' ωT' KT' _ _ Φ Φ' hZX hZZ hFP hFP' ha₅ h4 hQ4 hrow hH hH₀ hGr _ hB₁ hf
  have hPF₀ := paramField_transport hG G.S.mM G.n G.S'.mM G.n _ _ (finT σ') (finT σ''') ωH KH ω0 K0 ωT KT ωH' KH' ω0'
    K0' ωT' KT' _ _ Φ Φ' hZX hZZ hFP hFP' ha₅ h4 hQ4 hrow hH hH₀ hGr _ hB₀ hf
  rw [hr] at hPF₁ hPF₀
  exact consFQ_transport hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' _ a₅ hmn hmn' C C' σ' σ''' cset bset cset' bset'
    rM g Φ Φ' K K' B s s' hZX hZZ hPF₁ hPF₀ hrows (rowsOf_zero_transport hZX hZZ) hK

/-- **The function of a lift of a step cube is carried** (as `consFQ_centre`, with `cubeFQ_transport`). -/
theorem cubeFQ_centre (hG : GG.LieInput) {RW : ℕ}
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
    (c₄ κ κ' Bc a₅ : ℝ) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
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
    {β θ γ C₇ : ℝ}
    {D : ℂ × retainedTripleFineSpace (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) →
      (retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) →
        Matrix (Fin N) (Fin N) ℂ)}
    {D' : ℂ × retainedTripleFineSpace (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''')) →
      (retainedTripleSetRows (S := G.T') (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k')
        (finT σ''')) → Matrix (Fin N) (Fin N) ℂ)}
    (hFP : RetainedTripleSetFixedPointsAtD (S := G.T) hG
      (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) (0 : ℂ) (fun _ => Φ.U)
      (fun _ => (Φ.K, Φ.ψ, Φ.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) G.S.mM G.n
        (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ)
      β Bc θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD (S := G.T') hG
      (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''')) (0 : ℂ) (fun _ => Φ'.U)
      (fun _ => (Φ'.K, Φ'.ψ, Φ'.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') ωH' KH' ω0' K0' ωT' KT'
        (extendParam (finT σ''') (restrLift σ''' s')) Φ')
      β Bc θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    (hQ4 : G.QBox4 (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) Φ Φ')
    (hrow : ∀ c : retainedTripleSetRows (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')),
      ∃ q, G.CubeOK Φ.U Φ'.U q ∧ G.NearB q c.val)
    (hops : (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
          G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').H
          (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''')) ν) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).H ν)) ∧
      (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
          G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').H₀
          (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ''')) ν) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).H₀ ν)) ∧
      (∀ gg, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
          G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') ωH' KH' ω0' K0' ωT' KT'
          (extendParam (finT σ''') (restrLift σ''' s')) Φ').green (spaceMap hG hZX hZZ gg) =
        spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT
          (extendParam (finT σ') (restrLift σ' s)) Φ).green gg)))
    (hB₁ : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) G.S.mM G.n
        (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).H₀
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))).val ≤ a₅)
    (hB₀ : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) G.S.mM G.n
        (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).H₀
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ))).val ≤ a₅)
    (hf : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) G.S.mM G.n
        (stepYc G.S G.n G.mw G.hmw G.hC k) ωH KH ω0 K0 ωT KT (extendParam (finT σ') (restrLift σ' s)) Φ).green
        (retainedTripleCompress (S := G.T) hG (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤ a₅ / 4)
    (hrows : rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) =
      zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' k') (finT σ'''))
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)))
    (hReg : ∀ x ∈ G.X, G.T'.ef (G.τ.map x) ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S' G.n) G.n k',
        cell (StepCubes.stepSide (oldSeq G.S' G.n) G.n) c) ↔
      G.T.ef x ∈ (⋃ c ∈ StepCubes.stepCells (oldSeq G.S G.n) G.n k, cell (StepCubes.stepSide (oldSeq G.S G.n) G.n) c))
    (hbox : BoxAgree4 G (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ')) Φ.U Φ'.U)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT σ'),
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) →
        StepCubes.stepZeta (oldSeq G.S' G.n) G.n k' (G.τ.map (ofs z v)) = StepCubes.stepZeta (oldSeq G.S G.n) G.n k (ofs z v))
    (ha0 : SequenceAverages.a0 (oldSeq G.S' G.n) = SequenceAverages.a0 (oldSeq G.S G.n)) :
    cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' k' σ''' cset' bset' rM g Φ' (G.transportNL B) s' =
      cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn k
        σ' cset bset rM g Φ B s := by
  have hr : retainedLinearisingRadius G.T'.L c₄ κ κ' Bc = retainedLinearisingRadius G.T.L c₄ κ κ' Bc := by
    rw [show G.T'.L = G.T.L from G.hL]
  obtain ⟨hH, hH₀, hGr⟩ := hops
  have hPF₁ := paramField_transport hG G.S.mM G.n G.S'.mM G.n _ _ (finT σ') (finT σ''') ωH KH ω0 K0 ωT KT ωH' KH' ω0'
    K0' ωT' KT' _ _ Φ Φ' hZX hZZ hFP hFP' ha₅ h4 hQ4 hrow hH hH₀ hGr _ hB₁ hf
  have hPF₀ := paramField_transport hG G.S.mM G.n G.S'.mM G.n _ _ (finT σ') (finT σ''') ωH KH ω0 K0 ωT KT ωH' KH' ω0'
    K0' ωT' KT' _ _ Φ Φ' hZX hZZ hFP hFP' ha₅ h4 hQ4 hrow hH hH₀ hGr _ hB₀ hf
  rw [hr] at hPF₁ hPF₀
  exact cubeFQ_transport hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' _ a₅ hmn hmn' k k' σ' σ''' cset bset cset' bset'
    rM g Φ Φ' B s s' hZX hZZ hPF₁ hPF₀ hrows (rowsOf_zero_transport hZX hZZ) hReg hbox hζ ha0


end WGrid
end GridMaps
end CoreLean
