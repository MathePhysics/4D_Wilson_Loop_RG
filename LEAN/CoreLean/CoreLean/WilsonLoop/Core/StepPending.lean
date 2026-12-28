module

public import CoreLean.WilsonLoop.Core.RelicAnchors
public import CoreLean.WilsonLoop.Core.Density

@[expose] public section

/-!
# The pending variables and the anchors of the old terms in a step

Core, `def:other-terms`(iii) and the proof of `thm:step-density`(iii): "a term at scale `n + 1` which reads a relic term, or an old term which depends on the pending variables of
a relic region, depends on these variables, and for it the rotation satisfies `eq:anchor-rotation` at the anchors of the region". The new label has the relic regions of the old
one, and the set of the new term contains the sets of the terms which it reads.

* `IsDensityTerm.pendingFree_of_nearRelics`: if no relic region is near the set of the new term, the old boundary terms in it do not depend on the pending variables.
* `CoreTerm.boundaryRotations_old`: the rotations for the new term are, at the anchors of an old one, within `4/7` of the bound for the old one; `CoreTerm.relicRotations_old`:
  the same for a relic term.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Blocks

/-- A relic region lies in `X^+`. -/
theorem CubeSystem.subset_relicPlus {C : CubeSystem} {r : ℕ × Finset (Site C.size)} (hr : C.IsRelicBox r.1 r.2) : r.2 ⊆ C.relicPlus r := fun x hx => by
  obtain ⟨hk, cb, l, -, hbox⟩ := hr
  rw [CubeSystem.relicPlus, dite_eq_left hk, CubeGrid.mem_unionSites]
  refine subset_enlargeIter 2 _ (CubeGrid.mem_inner.2 fun z hz => ?_)
  rw [hbox] at hx ⊢
  rw [CubeGrid.mem_unionSites, CubeGrid.mem_sites.1 hz]
  exact CubeGrid.mem_unionSites.1 hx

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C} {m' : ℕ} {ℓ' : Label C m'} {j' : ℕ} {S' : Finset (Site C.size)}

/-- **An old boundary term in a new term without near relic regions does not depend on the pending variables.** -/
theorem IsDensityTerm.pendingFree_of_nearRelics (h : t.IsDensityTerm c D S) (hℓ : t.label.relics ⊆ ℓ'.relics) (hr : ℓ'.nearRelics j' S' = ∅) (j : Fin n) (hj : (j : ℕ) + 1 ≤ j')
    {X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} (hX : X ∈ t.label.boundaryDomains j)
    (hS : (C.pi (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter (t.bFamily j).width X) ⊆ S') : (t.bFamily j).PendingFree X := by
  by_contra hp
  obtain ⟨r, hr'⟩ := h.boundary_pending j X hX hp
  exact notMem_empty r (hr ▸ t.label.nearRelics_subset hℓ hj hS hr')

/-- **The rotations for a new term at the anchors of an old boundary term.** -/
theorem CoreTerm.boundaryRotations_old (t : CoreTerm C G n) (c : DensityConstants C G) (hℓ : t.label.relics ⊆ ℓ'.relics) {ρ : BoundaryRadii} (hρ : ρ.IsValid j') (j : Fin n)
    {X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} (hS : (C.pi (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter (t.bFamily j).width X) ⊆ S') {lam : ℝ} (hlam : lam ≤ 1)
    {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hr : r ∈ ℓ'.anchorRotations N (n + 1) S' fun i => lam * (C.anchorConst * c.collection.ρ₂ i) * 2⁻¹ ^ (n + 1 - i)) :
    ∀ i ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter (t.bFamily j).width X)), ∀ y ∈ C.relicAnchors i,
      AnchorBound (r y) (4 / 7 * (ρ.margin * (C.anchorConst * c.collection.ρ₂ i.1) * 2⁻¹ ^ ((j : ℕ) + 1 - i.1))) :=
  t.label.anchorRotations_old hℓ (Nat.succ_le_of_lt j.2) hS (a := fun i => C.anchorConst * c.collection.ρ₂ i)
    (fun i => mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos i).le) (by rcases hρ.margin_eq with e | e <;> rw [e]; norm_num) hlam hr

/-- **The rotations for a new term at the anchors of a relic region** whose relic term it reads: its set contains the marked cube of the region. -/
theorem CoreTerm.relicRotations_old (t : CoreTerm C G n) (c : DensityConstants C G) (hℓ : t.label.relics ⊆ ℓ'.relics) {i : ℕ × Finset (Site C.size)} (hi : i ∈ t.label.relics)
    {q : (C.pi i.1 (t.label.relic_scale_le_k hi)).Idx} (hq : C.IsMarkedCube i.1 (t.label.relic_scale_le_k hi) i.2 q)
    (hS : (C.pi i.1 (t.label.relic_scale_le_k hi)).sites q ⊆ S') {lam : ℝ} (hlam : lam ≤ 1) {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hr : r ∈ ℓ'.anchorRotations N (n + 1) S' fun i => lam * (C.anchorConst * c.collection.ρ₂ i) * 2⁻¹ ^ (n + 1 - i)) {mrg : ℝ} (hm : mrg = 7 / 8) :
    ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (4 / 7 * (mrg * (C.anchorConst * c.collection.ρ₂ i.1))) := fun y hy => by
  have hx := (C.pi i.1 (t.label.relic_scale_le_k hi)).centre_mem_sites q
  have hn := t.label.mem_nearRelics_of_mem hi le_rfl hx (CubeSystem.subset_relicPlus (t.label.relic_box i hi) (CubeGrid.mem_inner.1 hq.1 hx))
  have k := t.label.anchorRotations_old hℓ (t.label.relic_scale i hi).2 hS (a := fun i => C.anchorConst * c.collection.ρ₂ i)
    (fun i => mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos i).le) hm.ge hlam hr i hn y hy
  rwa [Nat.sub_self, pow_zero, mul_one] at k

end CoreLean.WilsonLoop

end
