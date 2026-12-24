module

public import CoreLean.GridLocalUnits
public import CoreLean.WilsonLoop.Core.SignedPermRelativeAverage
public import CoreLean.WilsonLoop.Proof.LatticeInvariance

@[expose] public section

/-! # One-cube families depending on the whole quadruple under grid maps

The one-cube terms of `lem:vertex-walks` are polynomials in the values of the quadruple `(𝐔, K, ψ, p)` and of `h_□`
in the cube, not only in the configuration. `famTransport_onerQ` is `famTransport_oner` with the identity of the terms
required at the quadruples which agree with the transported quadruple on the enlarged cube `□̃^{r+9}` of the walk (and
whose configurations then satisfy `CubeOK`).
* `WGrid.famTransport_onerQ`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for a family of one cube** on the walks `(□, r)`, `r ≤ 10`, from the identity of its terms at
the cubes with `CubeOK` and the quadruples which agree with the transported quadruple on `□̃^{r+9}`. -/
theorem famTransport_onerQ {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW r : ℕ) (hr : r ≤ RW) (hr10 : r ≤ 10)
    (K : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N → E₁ →L[ℂ] E₂)
    (K' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      E₁' →L[ℂ] E₂')
    (hK : ∀ q q', q'.1 = G.cm q.1 → ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N),
      G.CubeOK Φ.U Φ'.U q.1 → G.Good q.1 →
      G.τ.QuadCorr (enl q.1 (r + 9)) Φ Φ' → ∀ f,
        K' q' Φ' (T₁ f) = T₂ (K q Φ f)) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW r hr) K (G.ω1r' RW r hr) K' := by
  refine ⟨G.eDr RW r hr hr10, fun ι => ⟨rfl, fun Φ Φ' _ hEq f => ?_⟩⟩
  have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
    have := G.hsm40
    show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    omega
  have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
    have := G.hsm40'
    show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    omega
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
      (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
    rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
  have hE : G.τ.QuadCorr (enl ι.1.1 (r + 9)) Φ Φ' := by
    have e := G.ω1r_X RW r hr ι.1
    rw [e] at hEq
    exact hEq
  exact hK ι.1 _ rfl Φ Φ' hok (G.goodDr ι) hE f

end WGrid

end GridMaps
end CoreLean
