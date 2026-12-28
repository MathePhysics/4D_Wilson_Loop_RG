module

public import CoreLean.ParamFieldF
public import CoreLean.LAFieldTransport

@[expose] public section

/-! # The field with parameters under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "so `𝓗°(q; s; a)` is carried". The field with
parameters (`paramField`) is the reconstructed solution of the triple of the operators with parameters on `Z(σ)` with
the force `G̃(s)` applied to the compression of the current `𝐉` of the quadruple. For quadruples agreeing on the boxes of
the radius `4` about the sites of `𝐞⁻¹Z(σ)` the currents agree there (`source_carried`), so the compressed currents are
carried (`compress_carried`) and, the Green operators being carried, so are the forces; then `tripleSol_transport`
carries the field (`paramField_transport`).
* `paramField_transport`. -/

open scoped Classical Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths ConcretePairing PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The field with parameters is carried** (see the module documentation). -/
theorem paramField_transport (hG : GG.LieInput) {RW : ℕ}
    {ΩD : Set (Tor (ellT G.T.L G.T.mT))} {ΩD' : Set (Tor (ellT G.T'.L G.T'.mT))}
    {hD : GridDirichlet G.T G.hM G.hR ΩD} {hD' : GridDirichlet G.T' G.hM' G.hR' ΩD'} (m n m' n' : ℕ) (Yc : Set (Tor (ellT G.T.L G.T.mT)))
    (Yc' : Set (Tor (ellT G.T'.L G.T'.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT)))
    (σ' : Finset (Tor (ellT G.T'.L G.T'.mT)))
    {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hZX : G.T.ef ⁻¹' ZSigma hD m n Yc σ ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' ZSigma hD m n Yc σ) = G.T'.ef ⁻¹' ZSigma hD' m' n' Yc' σ')
    {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
    {D : ℂ × retainedTripleFineSpace (S := G.T) hG (ZSigma hD m n Yc σ) →
      (retainedTripleSetRows (S := G.T) (ZSigma hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ)}
    {D' : ℂ × retainedTripleFineSpace (S := G.T') hG (ZSigma hD' m' n' Yc' σ') →
      (retainedTripleSetRows (S := G.T') (ZSigma hD' m' n' Yc' σ') → Matrix (Fin N) (Fin N) ℂ)}
    (hFP : RetainedTripleSetFixedPointsAtD (S := G.T) hG (ZSigma hD m n Yc σ) (0 : ℂ) (fun _ => Φ.U)
      (fun _ => (Φ.K, Φ.ψ, Φ.p))
      (fun _ => paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ) β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD (S := G.T') hG (ZSigma hD' m' n' Yc' σ') (0 : ℂ) (fun _ => Φ'.U)
      (fun _ => (Φ'.K, Φ'.ψ, Φ'.p))
      (fun _ => paramTripleOps hG (ZSigma hD' m' n' Yc' σ') m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ')
      β B θ γ c₄ κ κ' a₅ C₇ D')
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' B)
    (hQ4 : G.QBox4 (ZSigma hD m n Yc σ) Φ Φ')
    (hrow : ∀ c : retainedTripleSetRows (S := G.T) (ZSigma hD m n Yc σ),
      ∃ q, G.CubeOK Φ.U Φ'.U q ∧ G.NearB q c.val)
    (hH : ∀ ν, (paramTripleOps hG (ZSigma hD' m' n' Yc' σ') m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').H
        (zRowMap (Z' := ZSigma hD' m' n' Yc' σ') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).H ν))
    (hH₀ : ∀ ν, (paramTripleOps hG (ZSigma hD' m' n' Yc' σ') m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').H₀
        (zRowMap (Z' := ZSigma hD' m' n' Yc' σ') ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).H₀ ν))
    (hGr : ∀ g, (paramTripleOps hG (ZSigma hD' m' n' Yc' σ') m' n' Yc' ωH' KH' ω0' K0' ωT' KT' s' Φ').green
        (spaceMap hG hZX hZZ g) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).green g))
    (𝔟 : retainedTripleSetRows (S := G.T) (ZSigma hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ)
    (hB : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).H₀ 𝔟).val ≤ a₅)
    (hf : landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).green
        (retainedTripleCompress (S := G.T) hG (ZSigma hD m n Yc σ)
          (retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤ a₅ / 4) :
    paramField hG m' n' Yc' σ' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T'.L c₄ κ κ' B) a₅ s' Φ'
        (zRowMap (Z' := ZSigma hD' m' n' Yc' σ') 𝔟) =
      spaceMap hG hZX hZZ (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' B) a₅
        s Φ 𝔟) := by
  have hcs : retainedTripleCompress (S := G.T') hG (ZSigma hD' m' n' Yc' σ')
      (retainedTripleSource (S := G.T') Φ'.U (Φ'.K, Φ'.ψ, Φ'.p)) =
      spaceMap hG hZX hZZ (retainedTripleCompress (S := G.T) hG (ZSigma hD m n Yc σ)
        (retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p))) :=
    compress_carried hG hZX hZZ (source_carried hZX hQ4)
  unfold paramField
  rw [hcs, hGr]
  exact tripleSol_transport (q₀ := (0 : ℂ)) (q₀' := (0 : ℂ)) (V := fun _ => Φ.U) (V' := fun _ => Φ'.U)
    (s := fun _ => (Φ.K, Φ.ψ, Φ.p)) (s' := fun _ => (Φ'.K, Φ'.ψ, Φ'.p)) hG hZX hZZ hFP hFP' ha₅ h4 hQ4.box hrow
    (source_carried hZX hQ4) hH hH₀ hGr 𝔟 _ hB hf

end WGrid
end GridMaps
end CoreLean
