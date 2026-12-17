import CoreLean.GridMaps

/-! # `def:grid-maps`(ii): transports along a grid map

For a grid map `τ` of `X` and `Y ⊆ X`, the transport of a function on the fine sites (with a value `d` off the image)
takes at `τ(x)`, `x ∈ Y`, the value at `x` (`transport_map`). Componentwise it carries forms, configurations, and
quadruples (`transportQuad`), whose values at the image of a site, a bond, or a plaquette are the values there, a grid
map of `def:grid-maps`(i) keeping the directions.
* `GridMap.transport`, `GridMap.transport_map`, `GridMap.transportQuad`, `GridMap.transportQuad_map`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}

open Classical in
/-- **The transport of a function on the sites of `Y`**: the value at `x` at `τ(x)`, `d` off `τ(Y)`. -/
def GridMap.transport (τ : GridMap S S' n X) (Y : Set (Site (SequenceAverages.N0 S))) {α : Type*} (d : α)
    (f : Site (SequenceAverages.N0 S) → α) : Site (SequenceAverages.N0 S') → α := fun y =>
  if h : ∃ x, x ∈ Y ∩ X ∧ τ.map x = y then f h.choose else d

/-- The transport takes the value at `x` at `τ(x)`. -/
theorem GridMap.transport_map (τ : GridMap S S' n X) {Y : Set (Site (SequenceAverages.N0 S))} {α : Type*} (d : α)
    (f : Site (SequenceAverages.N0 S) → α) {x : Site (SequenceAverages.N0 S)} (hY : x ∈ Y) (hX : x ∈ X) :
    τ.transport Y d f (τ.map x) = f x := by
  classical
  have h : ∃ x', x' ∈ Y ∩ X ∧ τ.map x' = τ.map x := ⟨x, ⟨hY, hX⟩, rfl⟩
  unfold GridMap.transport
  simp only [h, dite_true]
  congr 1
  exact τ.injOn h.choose_spec.1.2 hX h.choose_spec.2

/-- **The transport of a quadruple** on the sites of `Y` (componentwise, the configuration `1` off the image). -/
def GridMap.transportQuad {N : ℕ} (τ : GridMap S S' n X) (Y : Set (Site (SequenceAverages.N0 S)))
    (Φ : Quad S N) : Quad S' N where
  U μ := τ.transport Y 1 (Φ.U μ)
  K μ ν := τ.transport Y 0 (Φ.K μ ν)
  ψ := τ.transport Y 0 Φ.ψ
  p μ := τ.transport Y 0 (Φ.p μ)

/-- The transported quadruple takes the values of the quadruple at the images. -/
theorem GridMap.transportQuad_map {N : ℕ} (τ : GridMap S S' n X) {Y : Set (Site (SequenceAverages.N0 S))}
    (Φ : Quad S N) {x : Site (SequenceAverages.N0 S)} (hY : x ∈ Y) (hX : x ∈ X) :
    (∀ μ, (τ.transportQuad Y Φ).U μ (τ.map x) = Φ.U μ x) ∧
    (∀ μ ν, (τ.transportQuad Y Φ).K μ ν (τ.map x) = Φ.K μ ν x) ∧
    (τ.transportQuad Y Φ).ψ (τ.map x) = Φ.ψ x ∧
    (∀ μ, (τ.transportQuad Y Φ).p μ (τ.map x) = Φ.p μ x) :=
  ⟨fun _ => τ.transport_map 1 _ hY hX, fun _ _ => τ.transport_map 0 _ hY hX, τ.transport_map 0 _ hY hX,
    fun _ => τ.transport_map 0 _ hY hX⟩

end GridMaps
end CoreLean
