module

public import CoreLean.GridBig
public import CoreLean.GridLink
public import CoreLean.GridParam

@[expose] public section

/-! # Products and one-cube families with a parameter under grid maps

`famTransportP_prodW`: the product of two families with a parameter, on the regions `X(ω)`, as `famTransport_prodW`.
`famTransportP_onerBig`: a family of one cube with a parameter on the walks `(□, r)`, from the identity of its terms at
the good cubes with `CubeOK`, as `famTransport_onerBig`, with the bijection `eDrBig` of the cubes for all the values.
* `WGrid.famTransportP_prodW`, `WGrid.famTransportP_onerBig`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for a product of two families with a parameter**, on the regions `X(ω)`. -/
theorem famTransportP_prodW {E₁ E₂ E₃ E₁' E₂' E₃' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃'] [NormedSpace ℂ E₃']
    {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {RW : ℕ} {P : Type*} {I I' J J' : Type*} {ω : I → RWalk G.hD RW} {K : P → I → Quad G.T N → E₂ →L[ℂ] E₃}
    {ω₁ : I' → RWalk G.hD' RW} {K₁ : P → I' → Quad G.T' N → E₂' →L[ℂ] E₃'} {ν : J → RWalk G.hD RW}
    {L : P → J → Quad G.T N → E₁ →L[ℂ] E₂} {ν₁ : J' → RWalk G.hD' RW} {L₁ : P → J' → Quad G.T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP G.τ G.hk T₂ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω₁ K₁)
    (h' : FamTransportP G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν L ν₁ L₁) :
    FamTransportP G.τ G.hk T₁ T₃ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (prodW ω ν) (fun p => prodK (K p) (L p))
      (prodW ω₁ ν₁) (fun p => prodK (K₁ p) (L₁ p)) :=
  FamTransportP.product h h' _ (prodW_cubes ω ν) _ (prodW_cubes ω₁ ν₁) (prodW_X ω ν) (prodW_X ω₁ ν₁)
    (fun _ h => h) (fun _ h => h) fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂

/-- **`eq:walk-locality` for a family of one cube with a parameter** on the walks `(□, r)`, `2(r + 10)P` below the
sides of the tori. -/
theorem famTransportP_onerBig {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW r : ℕ) (hr : r ≤ RW) (hsm : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((r + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') {P : Type*}
    (K : P → {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N → E₁ →L[ℂ] E₂)
    (K' : P → {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      E₁' →L[ℂ] E₂')
    (hK : ∀ p q q', q'.1 = G.cm q.1 → ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      G.CubeOK Φ.U Φ'.U q.1 → G.Good q.1 → enl q.1 (r + 9) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q.1 (r + 9)) Φ →
      G.τ.QuadCorr (enl q.1 (r + 9)) Φ Φ' → ∀ f,
        K' p q' Φ' (T₁ f) = T₂ (K p q Φ f)) :
    FamTransportP G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW r hr) K (G.ω1r' RW r hr) K' := by
  refine ⟨G.eDrBig RW r hr hsm hsm', fun ι => ⟨rfl, fun p Φ Φ' hΦ hEq f => ?_⟩⟩
  have hX : enl ι.1.1 9 ⊆ G.X := (G.goodDr ι).2
  have hωX : enl ι.1.1 9 ⊆ (G.ω1r RW r hr ι.1).X := by
    rw [ω1r_X]
    exact enl_mono _ (by omega)
  have hok : G.CubeOK Φ.U Φ'.U ι.1.1 := by
    refine G.cubeOK_of_region Φ.U Φ'.U ι.1.1 ι.1.2 hX (fun z hz μ hzμ => ?_)
      (hEq.2.imp id fun hg z hz => hg z (hωX hz))
    have hz1 := hωX hz
    have hz2 := hωX hzμ
    have hzX := ι.2 hz1
    have hzX' := ι.2 hz2
    have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
      (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
    rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
  have e := G.ω1r_X RW r hr ι.1
  have hsub : enl ι.1.1 (r + 9) ⊆ G.X := by rw [← e]; exact ι.2
  rw [e] at hEq hΦ
  exact hK p ι.1 _ rfl Φ Φ' hok (G.goodDr ι) hsub hΦ hEq f

end WGrid

end GridMaps
end CoreLean
