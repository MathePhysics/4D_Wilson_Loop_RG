module

public import CoreLean.BlockWalksFinal
public import CoreLean.WalkTrip3
public import CoreLean.GridGWDir2

@[expose] public section

/-! # Products of three families under grid maps

The family `Y = Q·G·Q^*h̄²` of `lem:block-walks`(i) lives on the linked triples of walks with the walks `tripleWalk`, and
the families of `lem:minimiser-walks` on the linked triples with the walks `trip3W`. Both walks are, by definition, the
products of the first walk with the product of the other two, so the transports of three families give that of their
product, reindexed by `tripleEquiv` (`famTransport_triple`, `famTransport_trip3`). With the families `Q h_□²` and
`Q^*h̄²` of `lem:local-units` and the family of `G`, this is the family `Y` of `lem:block-walks`(i) (`famTransport_bwY`).
* `WGrid.famTransport_triple`, `WGrid.famTransport_trip3`, `WGrid.famTransport_bwY`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SequenceIndex BlockFormDirichlet.LayerBump

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

section Triple

variable {E₁ E₂ E₃ E₄ E₁' E₂' E₃' E₄' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃']
  [NormedSpace ℂ E₃'] [NormedAddCommGroup E₄'] [NormedSpace ℂ E₄'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'}
  {T₄ : E₄ → E₄'} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)} {RW : ℕ}
  {I₁ I₂ I₃ I₁' I₂' I₃' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW} {ω₃ : I₃ → RWalk G.hD RW}
  {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} {ω₃' : I₃' → RWalk G.hD' RW}
  {K₁ : I₁ → Quad G.T N → E₂ →L[ℂ] E₁} {K₂ : I₂ → Quad G.T N → E₃ →L[ℂ] E₂} {K₃ : I₃ → Quad G.T N → E₄ →L[ℂ] E₃}
  {K₁' : I₁' → Quad G.T' N → E₂' →L[ℂ] E₁'} {K₂' : I₂' → Quad G.T' N → E₃' →L[ℂ] E₂'}
  {K₃' : I₃' → Quad G.T' N → E₄' →L[ℂ] E₃'}

/-- **`eq:walk-locality` for the products of three families** on the walks `tripleWalk`. -/
theorem famTransport_triple
    (h₁ : FamTransport G.τ G.hk T₂ T₁ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (h₂ : FamTransport G.τ G.hk T₃ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₂ K₂ ω₂' K₂')
    (h₃ : FamTransport G.τ G.hk T₄ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₃ K₃ ω₃' K₃') :
    FamTransport G.τ G.hk T₄ T₁ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (tripleWalk ω₁ ω₂ ω₃)
      (fun t Φ => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))) (tripleWalk ω₁' ω₂' ω₃')
      (fun t Φ => (K₁' t.1.1 Φ).comp ((K₂' t.1.2.1 Φ).comp (K₃' t.1.2.2 Φ))) := by
  have h := (G.famTransport_prodW h₁ (G.famTransport_prodW h₂ h₃)).equiv (tripleEquiv ω₁ ω₂ ω₃)
    (tripleEquiv ω₁' ω₂' ω₃')
  exact h

/-- **`eq:walk-locality` for the products of three families** on the walks `trip3W`. -/
theorem famTransport_trip3
    (h₁ : FamTransport G.τ G.hk T₂ T₁ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (h₂ : FamTransport G.τ G.hk T₃ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₂ K₂ ω₂' K₂')
    (h₃ : FamTransport G.τ G.hk T₄ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₃ K₃ ω₃' K₃') :
    FamTransport G.τ G.hk T₄ T₁ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (trip3W ω₁ ω₂ ω₃)
      (fun t Φ => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))) (trip3W ω₁' ω₂' ω₃')
      (fun t Φ => (K₁' t.1.1 Φ).comp ((K₂' t.1.2.1 Φ).comp (K₃' t.1.2.2 Φ))) := by
  have h := (G.famTransport_prodW h₁ (G.famTransport_prodW h₂ h₃)).equiv (tripleEquiv ω₁ ω₂ ω₃)
    (tripleEquiv ω₁' ω₂' ω₃')
  exact h

end Triple

/-- **`eq:walk-locality` for the family `Y = Q h_□²·G·Q^*h̄²`** of `lem:block-walks`(i), from the families of
`lem:local-units` and of `G`, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_bwY [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (tripleWalk (G.ω1 RW) (gwsW G.hD RW hRW) (G.ω1 RW))
      (fun t Φ => (LinearMap.toContinuousLinearMap
          (SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
            HL (fun x => hWDir _ G.hM G.hR G.hD t.1.1.1 x ^ 2))).comp
        ((gwsK G.hme G.heM G.hD GG hG RW hRW t.1.2.1 Φ).comp (LinearMap.toContinuousLinearMap
          (SequenceAverages.QseqStar G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
            ConcretePairing.mulW (fun c : LBond G.T =>
              (((hWDir _ G.hM G.hR G.hD t.1.2.2.1 (initialFine G.T c)) ^ 2 : ℝ) : ℂ))))))
      (tripleWalk (G.ω1' RW) (gwsW G.hD' RW hRW) (G.ω1' RW))
      (fun t Φ => (LinearMap.toContinuousLinearMap
          (SequenceAverages.Qseq G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
            HL (fun x => hWDir _ G.hM' G.hR' G.hD' t.1.1.1 x ^ 2))).comp
        ((gwsK G.hme G.heM' G.hD' GG hG RW hRW t.1.2.1 Φ).comp (LinearMap.toContinuousLinearMap
          (SequenceAverages.QseqStar G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U ∘ₗ
            ConcretePairing.mulW (fun c : LBond G.T' =>
              (((hWDir _ G.hM' G.hR' G.hD' t.1.2.2.1 (initialFine G.T' c)) ^ 2 : ℝ) : ℂ)))))) := by
  have h := G.famTransport_triple (G.famTransport_luQ 𝔔 RW) (G.famTransport_gws hG hρd 𝔔 hRW)
    (G.famTransport_luQs 𝔔 RW)
  exact h

end WGrid

end GridMaps
end CoreLean
