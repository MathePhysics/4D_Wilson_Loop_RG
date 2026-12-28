module

public import CoreLean.LAConsMapK3
public import CoreLean.LAA2ConsTerm

@[expose] public section

/-! # The transport of the constituent functions at the fields of the lifts only

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "hence the field `𝓗°(q; s; a)` at the transported quadruple,
parameters, and function is the transport of the field … The expansions are formed from the values of the functions
`f_𝔠(s)`". The function `f_𝔠(s) = 𝖪_𝔠(𝓗(s))` of a lift (`consFQ`) reads `𝖪_𝔠` at one form only, the field of the lift at
the parameter `s` (`fieldQ`). So the identity of the functions of corresponding constituents is needed at that field and
at the forms carried from it, not at all carried pairs of forms: the versions `_at` of `consFQ_transport`,
`consFQ_centre`, `consFQ_lift`, and `consTerm_F3` ask `hK` (`hK3`) only at `H = 𝓗(s)`, for the parameters `s` of the
polydisc of the radius `e^{κ_p}` at which `consTerm_transport` evaluates them. The functions of the boxes of the cubes are
chart choices which correspond only in the small-field regime, where the fields of the lifts lie
(`crit_fieldBounds`); the identity of the functions there is the per-cube statement of `KCube_transport`.
The proofs are those of the originals.
* `consFQ_transport_at`, `consFQ_centre_at`, `consFQ_lift_at`, `consTerm_F3_at`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

section TransportAt

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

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


/-- **`consFQ_transport` with the identity of the functions at the field of the parameter only.** -/
theorem consFQ_transport_at (hG : GG.LieInput) {RW : ℕ}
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
    (hK : ∀ H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
      (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g Φ B s) H' → K' H' = K (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g Φ B s)) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' C' cset' bset' rM g Φ' K' σ'''
        (G.transportNL B) s' =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ' B s := by
  unfold consFQ fieldQ
  rw [hrows, hrows₀, hPF₁, hPF₀]
  exact hK _ ((carried_spaceMap hG hZX hZZ _).sub (carried_spaceMap hG hZX hZZ _))


end WGrid

end TransportAt

namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp


variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`consFQ_centre` with the identity of the functions at the field of the parameter only.** -/
theorem consFQ_centre_at (hG : GG.LieInput) {RW : ℕ}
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
    (hK : ∀ H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) (finT σ'))
      (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C σ' cset bset rM g Φ B s) H' → K' H' = K (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C σ' cset bset rM g Φ B s)) :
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
  exact consFQ_transport_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' _ a₅ hmn hmn' C C' σ' σ''' cset bset cset' bset'
    rM g Φ Φ' K K' B s s' hZX hZZ hPF₁ hPF₀ hrows (rowsOf_zero_transport hZX hZZ) hK

/-- **`consFQ_lift` with the identity of the functions at the field of the parameter only.** -/
theorem consFQ_lift_at (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (C : Finset (Tor (ellT G.T.L G.T.mT))) (hCY : C ⊆ Y)
    (K : Form1 N (SequenceAverages.N0 G.T) → ℂ) (K' : Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (w : liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C) → ℂ) (hw : w ∈ openPoly (Real.exp κp))
    (hin : G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v)
      (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))
        (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))
          (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap))
      (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
        (Y.image G.cellMap \ C.image G.cellMap)))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)))
        (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
              (Y.image G.cellMap \ C.image G.cellMap))
            (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm)))))
    (hK : ∀ H', G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)))) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w)) H' → K' H' = K (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w))) :
    consFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' (C.image G.cellMap) cset' bset' rM g (Quad.move U' v') K'
        (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
          (Y.image G.cellMap \ C.image G.cellMap)) (G.transportNL A)
        (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
            (Y.image G.cellMap \ C.image G.cellMap))
          (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm)) =
      consFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn C
        cset bset rM g (Quad.move U v) K (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) A
        (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) w) := by
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hgY : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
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
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL' : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) =
      (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C))).image G.cellMap := by
    rw [finT_liftF hσ', finT_liftF hσ, image_sdiff_good hgY hCY]
  have hYX := ySites_X hmarg
  have hZX := zSigma_X (G := G) hCY hLY hYX
  have hZZ := zSigma_image hmM hmn hCY hLY hY hdeep hsmP hsmP' hYX (C' := C.image G.cellMap) rfl hL'
  have hZY : ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C)
      ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
        ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c :=
    zSigma_sub_cells G.hD G.S.mM G.n hCY hLY
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hw' : ∀ i, ‖(w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hY C hCY).symm) i‖ < Real.exp κp :=
    fun i => hw _
  obtain ⟨⟨β, θ, γ', C₇, D₁, D₁', hFP, hFP'⟩, hsH, hs0, hsT, hB₁, hB₀, hf⟩ := hin
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
      paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC C) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn C]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap))
      (Y.image G.cellMap \ C.image G.cellMap)) : Finset _) : Set _) ⊆
        paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' (C.image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' (C.image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hops := paramOps_lift hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw hCY hLY hY hdeep hsmP hsmP' hYX
    (C' := C.image G.cellMap) rfl hL' hZX hZZ (hPF _) (hPF' _) hσP hσP' U v hv hs U' v' hv' hs' hadmQ hadmQ' hadm𝔔
    (hΦ.eqOn_sub hYX subset_rfl) _ _ (norm_restrLift_extendSig_lt _ hR0 hw) (norm_restrLift_extendSig_lt _ hR0 hw')
    (fun c hcL hcX => extendParam_lift_corr hmM hmn hmn' hvd hdN hdN' hY C hCY w hcL hcX) hsH hs0 hsT
  refine consFQ_centre_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' C (C.image G.cellMap) _ _
    cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') K K' A _ _ hZX hZZ hFP hFP' ha₅ h4
    (hΦ.qBox4 hmarg hZY) (rows_cubeOK (zSigma_cubes G.hD G.S.mM G.n hCY hLY) hmarg
      (fun z hz μ _ => (hΦ.1 z hz).1 μ) hΦ.2) hops hB₁ hB₀ hf ?_ hK
  exact rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g _ _ hRn hRn' D hD hsD hsD'
    (fun c hsc => hrowsY c.val (hZY c.prop) hsc) A

/-- **`consTerm_F3` with the identity of the functions at the fields of the lifts only.** -/
theorem consTerm_F3_at (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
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
    (hR : YRegion G Y)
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
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (Kf3 : ConsIdx G.S G.n → Form1 N (SequenceAverages.N0 G.T) → ℂ)
    (Kf3' : ConsIdx G.S' G.n → Form1 N (SequenceAverages.N0 G.T') → ℂ)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {k : ConsIdx G.S G.n} (hk : k ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y)
    (hK3 : ∀ w ∈ openPoly (Real.exp κp), ∀ H', G.Carried (ZSigma G.hD G.S.mM G.n
        (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k))
        (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k))
          (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) w)) H' →
      Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' = Kf3 k (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) cset bset rM g (Quad.move U v) A (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k)) w)))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ (Kf3 k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
        (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) cset' bset' rM g (Quad.move U' v') (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
        (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (G.transportNL A) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) (Kf3 k)
        (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)) A := by
  have hCY : (consCc G.S G.n G.mw G.hmw G.hC hmn k) ⊆ Y := (Finset.mem_filter.1 hk).2
  have hY := hR.good
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  rw [(consMap3_fwd hmM hvd hdN hdN' hmn hMs hMs' hsm hsm' hmn' hR hk).2]
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL'Y : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) : Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
    (Finset.image_subset_image (f := G.cellMap) hCY) hL'Y)
  refine consTerm_transport hmM hmn hmn' hvd hdN hdN' hY (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') (Kf3 k) (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) A hsmP hsmP'
    (Real.one_lt_exp_iff.2 hκ) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (consFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hσP cset bset rM g U v hv hs hadm A h𝔟
      (Kf3 k) _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw) (hKan _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)
  · exact (consFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL A) h𝔟' (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw)
      (hKan' _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) w)
  · exact consFQ_lift_at hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hadmQ hadmQ' hadm𝔔 A (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY (Kf3 k) (Kf3' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
      w hw (hin w hw) (hK3 w hw)


end WGrid
end GridMaps
end CoreLean
