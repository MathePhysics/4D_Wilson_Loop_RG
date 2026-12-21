import CoreLean.LAPFCentre
import CoreLean.LAOpsTransport

/-! # The operators with parameters at a centre under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "The operators with parameters whose parameters vanish outside
a union `Y₀ ⊂ Y` are the sums of the terms whose sets `X⁺(ω)` lie in `Y^∼ ⊂ Z`, and Lemma `lem:walk-locality` carries
these terms". At a centre `Y_c = ⋃_C □` of good cells with parameter cells `σ`, and at its image with the image cells
`σ'` and parameters taking the same values at corresponding cells, the three operators `H(s)`, `H₀(s)`, `G̃(s)` of the
triple on `Z` are carried to those on `Z'` (`paramOps_centre`): by `paramTripleOps_transport`, the operators of the
triple being those of the families (`hex`, `hex'`, `prop:parameter-field`(ii)), from the transports of the three
operators with parameters (`opParam_rows_transport`, `opParam_src_transport`) under the walk locality of the families
(`FamTransport`), the walks with a nonvanishing parameter lying in `Y(σ) ⊂ X̂` (`walk_sub_of_param`) and the parameters
of image walks being those of the walks (`walkParam_centre`).
* `paramOps_centre`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The operators of the triple at a centre are carried** (see the module documentation). -/
theorem paramOps_centre (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    {ωH : IH → RWalk G.hD RW}
    {KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ω0 : I0 → RWalk G.hD RW}
    {K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ωT : IT → RWalk G.hD RW}
    {KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ωH' : IH' → RWalk G.hD' RW}
    {KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {ω0' : I0' → RWalk G.hD' RW}
    {K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {ωT' : IT' → RWalk G.hD' RW}
    {KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {C : Finset (Tor (ellT G.T.L G.T.mT))}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    {σ : Finset (Tor (ellT G.T.L G.T.mT))} (t : σ → ℂ) {σ' : Finset (Tor (ellT G.T'.L G.T'.mT))} (t' : σ' → ℂ)
    (hs : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n), crd G.T 0 c ∈ G.X →
      extendParam σ' t' (G.cellMap c) = extendParam σ t c)
    (hYX : YSigma (S := G.T) G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) σ ⊆ G.X)
    (hYX' : YSigma (S := G.T') G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) σ' ⊆
      G.τ.map '' G.X)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hex : ∃ op : RetainedTripleSetOperators (S := G.T) hG Z,
      (∀ ν, (op.H ν).val = opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωH KH
        (extendParam σ t) Φ (extRows Z ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ω0 K0
        (extendParam σ t) Φ (extRows Z ν)) ∧
      (∀ g, (op.green g).val = opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωT KT
        (extendParam σ t) Φ (0, 0, g.val)))
    (hex' : ∃ op : RetainedTripleSetOperators (S := G.T') hG Z',
      (∀ ν, (op.H ν).val = opParam G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ωH' KH' (extendParam σ' t') Φ' (extRows Z' ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ω0' K0' (extendParam σ' t') Φ' (extRows Z' ν)) ∧
      (∀ g, (op.green g).val = opParam G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ωT' KT' (extendParam σ' t') Φ' (0, 0, g.val)))
    (hadmH : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωH ι) ≠ 0 →
      WalkFamilies.Admissible G.hD RW 𝔔 (ωH ι).X Φ)
    (hadm0 : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω0 ι) ≠ 0 →
      WalkFamilies.Admissible G.hD RW 𝔔 (ω0 ι).X Φ)
    (hadmT : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωT ι) ≠ 0 →
      WalkFamilies.Admissible G.hD RW 𝔔 (ωT ι).X Φ)
    (hEqH : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωH ι) ≠ 0 →
      Φ'.EqOn (G.τ.transportQuad (ωH ι).X Φ) (G.τ.map '' (ωH ι).X))
    (hEq0 : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω0 ι) ≠ 0 →
      Φ'.EqOn (G.τ.transportQuad (ω0 ι).X Φ) (G.τ.map '' (ω0 ι).X))
    (hEqT : ∀ ι, walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωT ι) ≠ 0 →
      Φ'.EqOn (G.τ.transportQuad (ωT ι).X Φ) (G.τ.map '' (ωT ι).X))
    (hsumH : ∀ ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ, Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωH ι) •
        KH ι Φ (extRows Z ν))
    (hsum0 : ∀ ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ, Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω0 ι) •
        K0 ι Φ (extRows Z ν))
    (hsumT : ∀ g : retainedTripleFineSpace (S := G.T) hG Z, Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωT ι) •
        KT ι Φ (0, 0, g.val))
    (hvalH : ∀ (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) μ x, x ∉ G.T.ef ⁻¹' Z →
      opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωH KH (extendParam σ t) Φ (extRows Z ν) μ x = 0)
    (hval0 : ∀ (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) μ x, x ∉ G.T.ef ⁻¹' Z →
      opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ω0 K0 (extendParam σ t) Φ (extRows Z ν) μ x = 0)
    (hvalT : ∀ (g : retainedTripleFineSpace (S := G.T) hG Z) μ x, x ∉ G.T.ef ⁻¹' Z →
      opParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωT KT (extendParam σ t) Φ (0, 0, g.val) μ x = 0) :
    (∀ ν, (paramTripleOps hG Z' G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') Φ').H (zRowMap (Z' := Z') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
        ωH KH ω0 K0 ωT KT (extendParam σ t) Φ).H ν)) ∧
    (∀ ν, (paramTripleOps hG Z' G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') Φ').H₀ (zRowMap (Z' := Z') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
        ωH KH ω0 K0 ωT KT (extendParam σ t) Φ).H₀ ν)) ∧
    (∀ g, (paramTripleOps hG Z' G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)
        ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') Φ').green (spaceMap hG hZX hZZ g) =
      spaceMap hG hZX hZZ ((paramTripleOps hG Z G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
        ωH KH ω0 K0 ωT KT (extendParam σ t) Φ).green g)) := by
  -- the supports and the parameters
  have hsupp : ∀ {I : Type} (ω : I → RWalk G.hD RW) (ι : I),
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω ι) ≠ 0 →
        (ω ι).X ⊆ G.X := fun ω ι h => walk_sub_of_param hmn hYX (ω ι) h
  have hsupp' : ∀ {I' : Type} (ω' : I' → RWalk G.hD' RW) (ι' : I'),
      walkParam G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) (extendParam σ' t')
        (ω' ι') ≠ 0 → (ω' ι').X ⊆ G.τ.map '' G.X := fun ω' ι' h =>
        walk_sub_of_param (by rw [hmM]; exact hmn') hYX' (ω' ι') h
  have hpar : ∀ (w : RWalk G.hD RW) (w' : RWalk G.hD' RW), w.X ⊆ G.X → WalkImage G.τ G.hk w w' →
      walkParam G.S'.mM G.n (⋃ c ∈ C.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c) (extendParam σ' t') w' =
        walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) w :=
    fun w w' hwX hw => by rw [hmM]; exact walkParam_centre hmM hvd hdN hdN' hmn hmn' hXcell hC _ _ hs hw hwX hsmw
  refine paramTripleOps_transport hG hZX hZZ _ _ _ _ _ _ _ _ Φ Φ' hex hex' (fun ν => ?_) (fun ν => ?_) (fun g => ?_)
  · exact opParam_rows_transport hZX hZZ hFH _ _ _ _ _ _ _ (hsupp ωH) (hsupp' ωH') hpar Φ Φ' hadmH hEqH ν (hsumH ν)
      (hvalH ν)
  · exact opParam_rows_transport hZX hZZ hF0 _ _ _ _ _ _ _ (hsupp ω0) (hsupp' ω0') hpar Φ Φ' hadm0 hEq0 ν (hsum0 ν)
      (hval0 ν)
  · exact opParam_src_transport hG hZX hZZ hFT _ _ _ _ _ _ _ (hsupp ωT) (hsupp' ωT') hpar Φ Φ' hadmT hEqT g (hsumT g)
      (hvalT g)

end WGrid
end GridMaps
end CoreLean
