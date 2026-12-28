module

public import CoreLean.GridBIW1
public import CoreLean.GridLW

@[expose] public section

/-! # The families of `lem:perturbed-block-inverse` and `cor:landau-block-inverse` under grid maps

The family of the perturbed inverse is the union of `(Y⁻¹_κ)` and of the products `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}`,
`𝒲_ι = −𝒵_{ι₁}Y⁻¹_{ι₂}` (`pbK`). The index of a product is an index `κ` and a nonempty chain of `(𝒲_ι)` whose first term
is linked to `κ`; reindexed as a linked pair of `κ` and a chain of the walks `ω_𝒵ω_Y` (`pbEquiv`), the family is the
product of `(Y⁻¹_κ)` with the chains of `(𝒲_ι)` (`famTransport_pb`). The family of `cor:landau-block-inverse`(i) is a
product of three families (`famTransport_trip3`).
* `pb_chain_link`, `pbEquiv`, `WGrid.negD`, `WGrid.famTransport_pb`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

section Reindex

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- The link of `ω_Y(κ)` with a chain of `ω_𝒵ω_Y` is the link with the first walk `ω_𝒵`. -/
lemma pb_chain_link {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) (κ : IY)
    (j : gwChainIdx (prodW ωZ ωY)) :
    (ωY κ).Linked (gwChainW (prodW ωZ ωY) j) ↔ (ωY κ).Linked (ωZ (j.1.head j.2.1).1.1) :=
  RWalk.linked_congr rfl (pbChain_first ωZ ωY j.2.1 j.2.2)

/-- **The indices of the products `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}` as linked pairs** of an index of `Y⁻¹` and a chain of
`ω_𝒵ω_Y`. -/
def pbEquiv {IY IZ : Type} (ωY : IY → RWalk hD RW) (ωZ : IZ → RWalk hD RW) :
    pbJP ωY ωZ ≃ ProdIdx ωY (gwChainW (prodW ωZ ωY)) where
  toFun w := ⟨(w.1.1, ⟨w.1.2, w.2.1, lw_chain_linked ωZ ωY w.2.2.2⟩), pbChainW_linked ωY ωZ w⟩
  invFun x := ⟨(x.1.1, x.1.2.1), x.1.2.2.1, by
      have h := (pb_chain_link ωY ωZ x.1.1 x.1.2).1 x.2
      show (x.1.2.1.head?).elim True fun t => (ωY x.1.1).Linked (ωZ t.1.1)
      rw [List.head?_eq_some_head x.1.2.2.1]
      exact h,
    lw_chain_linked_rev ωZ ωY x.1.2.2.2⟩
  left_inv w := rfl
  right_inv x := rfl

end Reindex

namespace WGrid

variable (G : WGrid)

/-- `-1` commutes with the transport of the data. -/
lemma negD (g : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    (-ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)) (G.transportD g) =
      G.transportD ((-ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ)) g) := by
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, ← G.transportDl_apply, ← G.transportDl_apply, map_neg]

variable {RW : ℕ} {IY IZ IY' IZ' : Type} {ωY : IY → RWalk G.hD RW} {ωZ : IZ → RWalk G.hD RW}
  {ωY' : IY' → RWalk G.hD' RW} {ωZ' : IZ' → RWalk G.hD' RW}
  {KY : IY → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KZ : IZ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : IY' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {KZ' : IZ' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the family of the perturbed inverse** (`lem:perturbed-block-inverse`, `pbK`) from the
families of `Y⁻¹` and of `𝒵`. -/
theorem famTransport_pb
    (hY : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωY KY ωY' KY')
    (hZ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωZ KZ ωZ' KZ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ωY (pbJPW ωY ωZ)) (pbK (ωY := ωY) (ωZ := ωZ) KY KZ)
      (Sum.elim ωY' (pbJPW ωY' ωZ')) (pbK (ωY := ωY') (ωZ := ωZ') KY' KZ') := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  -- the family `𝒲_ι = −𝒵_{ι₁}Y⁻¹_{ι₂}`
  have hW := ((G.famTransport_prodW hZ hY).comp_left
    (-ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
    (-ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)) G.negD).congr
    (K₂ := fun t Φ => -((KZ t.1.1 Φ).comp (KY t.1.2 Φ)))
    (K₂' := fun t Φ => -((KZ' t.1.1 Φ).comp (KY' t.1.2 Φ)))
    (fun t Φ => ContinuousLinearMap.ext fun v => rfl) (fun t Φ => ContinuousLinearMap.ext fun v => rfl)
  -- its chains
  have hS := FamTransport.chains hW (gwChainW _) (fun _ => rfl) (gwChainW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  -- the products with `Y⁻¹`, reindexed
  have hP := (G.famTransport_prodW hY hS).equiv (pbEquiv ωY ωZ) (pbEquiv ωY' ωZ')
  exact hY.sumElim hP

end WGrid

end GridMaps
end CoreLean
