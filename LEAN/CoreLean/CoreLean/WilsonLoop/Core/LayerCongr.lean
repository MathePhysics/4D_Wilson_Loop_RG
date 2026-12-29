module

public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The layers of two sequences of domains which agree on a set

The layers `Γ_j` of a sequence of domains (Core, `def:regular-fields`, `def:regular-data`) are read
at the ends of their bonds and at the corners of their plaquettes: two sequences whose domains
`Ω_j`, `Ω_{j+1}` agree at these points have the same bonds and the same plaquettes of the layer
there.  This is how the Core passes between the sequences of the chain (`lem:chain-sequences`,
`prop:chain-identities`) and between a sequence and its restriction to a support (`lem:support`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_congr`: two sequences have the same bond in their
  layer `j` if their domains of the indices `j` and `j + 1` agree at its two ends.
* `CoreLean.WilsonLoop.DomainSeq.mem_layerPlaquettes_of_iff`: the same for the plaquettes of the
  data of a layer.
* `CoreLean.WilsonLoop.DomainSeq.mem_layerPlaquettes_of_forall_mem_Ω_iff`: the plaquettes of the
  data of a layer whose corners lie in a set on which the domains agree.

## Implementation notes

The natural place of these lemmas is next to `DomainSeq.mem_layerBonds` in
`Core/MinimalSequence.lean`, which upstream's library imports; they are kept here so that an edit
does not rebuild it.

## References

* Core, `def:regular-fields`, `def:regular-data`, `lem:chain-sequences`, `lem:support`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- **Two sequences have the same bond in their layer `j`** if their domains of the indices `j`
and `j + 1` agree at the two ends of the bond. -/
theorem mem_layerBonds_congr {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    (h : ∀ i x, (i = j ∨ i = j + 1) →
      (x = (S.cells j hj).centre b.2 ∨ x = (S.cells j hj).centre (b.2 + unit _ b.1)) →
        (x ∈ D.Ω i ↔ x ∈ D'.Ω i)) :
    b ∈ D.layerBonds j hj ↔ b ∈ D'.layerBonds j hj := by
  simp only [mem_layerBonds]
  rw [h j _ (Or.inl rfl) (Or.inl rfl), h j _ (Or.inl rfl) (Or.inr rfl),
    h (j + 1) _ (Or.inr rfl) (Or.inl rfl), h (j + 1) _ (Or.inr rfl) (Or.inr rfl)]

/-- **A plaquette of the data of a layer of one sequence is one of another** (Core,
`def:regular-data`), if the domains `Ω_j` have the same corners of the plaquette and `Ω'_{j+1}` has
no more of them than `Ω_{j+1}`. -/
theorem mem_layerPlaquettes_of_iff {j : ℕ} {hj : j ≤ S.k} {p : Site (S.cellNum j) × Fin 4 × Fin 4}
    (hp : p ∈ D.layerPlaquettes j hj)
    (hΩ : ∀ x ∈ plaqCornerSites j hj p, x ∈ D.Ω j ↔ x ∈ D'.Ω j)
    (hΩ' : ∀ x ∈ plaqCornerSites j hj p, x ∈ D'.Ω (j + 1) → x ∈ D.Ω (j + 1)) :
    p ∈ D'.layerPlaquettes j hj :=
  let ⟨hlt, ⟨x, hx, hxΩ⟩, hnot⟩ := D.mem_layerPlaquettes.1 hp
  D'.mem_layerPlaquettes.2
    ⟨hlt, ⟨x, hx, (hΩ x hx).1 hxΩ⟩, fun y hy hyΩ ↦ hnot y hy (hΩ' y hy hyΩ)⟩

/-- **Sequences with the same domains on `Y` have the same plaquettes of the data in `Y`**: a
plaquette of the data of a layer of `D'` whose corners lie in `Y` is one of the same layer of `D`,
if the domains of the two sequences agree on `Y`. -/
theorem mem_layerPlaquettes_of_forall_mem_Ω_iff {Y : Finset (Site S.size)}
    (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j) {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D'.layerPlaquettes j hj)
    (hpY : plaqCornerSites j hj p ⊆ Y) : p ∈ D.layerPlaquettes j hj :=
  mem_layerPlaquettes_of_iff hp (fun x hx ↦ hΩ j x (hpY hx))
    fun x hx ↦ (hΩ (j + 1) x (hpY hx)).2

end CoreLean.WilsonLoop.DomainSeq
