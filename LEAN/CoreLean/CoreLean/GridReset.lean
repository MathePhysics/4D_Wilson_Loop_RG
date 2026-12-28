module

public import CoreLean.GridSupT
public import CoreLean.GridHess

@[expose] public section

/-! # Families evaluated at the reset quadruple under grid maps

The vertex family (`lem:vertex-walks`(ii)) evaluates families of the earlier lemmata at the reset quadruple
`(𝐔, 0, 0, 0)` (`Quad.reset`). The transport of the zero forms is zero (`transport_zero`), so the reset of a quadruple
related to the transport of another is related to the transport of its reset (`eqOn_reset`); a family transported on
domains which contain the resets of the admissible quadruples is transported at the resets (`famTransport_reset`).
* `GridMap.transport_zero`, `WGrid.eqOn_reset`, `WGrid.famTransport_reset`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge

variable {N : ℕ}

/-- **The transport of the zero function is zero.** -/
lemma GridMap.transport_zero {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    (Y : Set (Site (SequenceAverages.N0 S))) {α : Type*} [Zero α] :
    τ.transport Y (0 : α) (0 : Site (SequenceAverages.N0 S) → α) = 0 := by
  classical
  funext y
  unfold GridMap.transport
  split_ifs <;> rfl

namespace WGrid

variable (G : WGrid)

/-- **The reset of a quadruple related to the transport of another is related to the transport of its reset.** -/
lemma eqOn_reset {Y : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    {Z : Set (Site (SequenceAverages.N0 G.T'))} (h : Φ'.EqOn (G.τ.transportQuad Y Φ) Z) :
    Φ'.reset.EqOn (G.τ.transportQuad Y Φ.reset) Z := by
  obtain ⟨-, h2, -⟩ := h
  refine ⟨fun x _ => ?_, fun μ x hx hx' => ⟨(h2 μ x hx hx').1, ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
  · show (0 : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) x = G.τ.transport Y 0 0 x
    rw [G.τ.transport_zero]
  · show (0 : Matrix (Fin N) (Fin N) ℂ) =
      G.τ.transport Y 0 (0 : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) x
    rw [G.τ.transport_zero]
    rfl
  · show (0 : Matrix (Fin N) (Fin N) ℂ) =
      G.τ.transport Y 0 (0 : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) x
    rw [G.τ.transport_zero]
    rfl

/-- **A family evaluated at the reset quadruple**, transported on domains which contain the resets of the admissible
quadruples. -/
theorem famTransport_reset {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
    {𝔔 𝔔₀ : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)} {RW : ℕ} {I I' : Type*}
    {ω : I → RWalk G.hD RW} {K : I → Quad G.T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk G.hD' RW}
    {K' : I' → Quad G.T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport G.τ G.hk T₁ T₂ 𝔔₀ (fun w => w.X) (fun w => w.X) ω K ω' K')
    (hadm : ∀ Y Φ, WalkFamilies.Admissible G.hD RW 𝔔 Y Φ → WalkFamilies.Admissible G.hD RW 𝔔₀ Y Φ.reset) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω (fun ι Φ => K ι Φ.reset) ω'
      (fun ι Φ => K' ι Φ.reset) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f =>
    (he ι).2 Φ.reset Φ'.reset (hadm _ _ hΦ) ⟨G.eqOn_reset hE.1, hE.2⟩ f⟩⟩

end WGrid

end GridMaps
end CoreLean
