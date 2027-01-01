module

public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The least support of a sequence of domains

Core, `def:support`: a support is a union of cubes of `π^{M₁}_0` which contains the sites within `R₂M₁a₁` of `Ω₁`.  The union of the cubes which meet this neighbourhood is the least one.  A pair is given on the support of its label only, and its base is compared with a minimiser on the least support of a link, whose cubes lie inside
the domain of the pair.

## Main statements

* `DomainSeq.exists_leastSupport`: **the least support**, and its distance from `Ω₁`.
* `DomainSeq.Support.sc_eq_zero_of_notMem_bondsIn`: the ends of a bond which is not in a support are sites of the layer zero.

## References

* Core `def:support`, `def:chain-pair`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Blocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The least support of a sequence of domains** (Core, `def:support`): the union of the cubes of `π^{M₁}_0` with a site within `R₂M₁a₁` of `Ω₁`. It lies in every support, and its sites are within `R₂M₁a₁ + M₁a₀` of `Ω₁`. -/
theorem exists_leastSupport (D : DomainSeq S e he R) {eM₁ : ℕ} (heM₁ : eM₁ ≤ S.mT + S.k) (R₂ : ℕ) :
    ∃ T : D.Support eM₁ heM₁ R₂, (∀ T₁ : D.Support eM₁ heM₁ R₂, T.sites ⊆ T₁.sites) ∧ ∀ x ∈ T.sites, ∃ y ∈ D.Ω 1, dinf x y ≤ R₂ * S.L ^ eM₁ * S.L + S.L ^ eM₁ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : CubeGrid S.size, g = S.grid eM₁ heM₁ := ⟨_, rfl⟩
  have hside : g.side = S.L ^ eM₁ := by rw [hg]; exact Scales.grid_side eM₁ heM₁
  obtain ⟨F, hF⟩ : ∃ F : Finset g.Idx, ∀ c, c ∈ F ↔ ∃ x, g.cubeOf x = c ∧ ∃ y ∈ D.Ω 1, dinf x y ≤ R₂ * S.L ^ eM₁ * S.L := ⟨univ.filter fun c ↦ ∃ x, g.cubeOf x = c ∧ ∃ y ∈ D.Ω 1, dinf x y ≤ R₂ * S.L ^ eM₁ * S.L, fun c ↦ by simp⟩
  refine ⟨⟨g.unionSites F, hg ▸ CubeGrid.isUnion_unionSites F, fun x y hy hxy ↦ CubeGrid.mem_unionSites.2 ((hF _).2 ⟨x, rfl, y, hy, hxy⟩)⟩, fun T₁ x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, hz, y, hy, hzy⟩ := (hF _).1 (CubeGrid.mem_unionSites.1 hx)
    have hT₁ : g.IsUnion T₁.sites := hg ▸ T₁.isUnion
    exact (hT₁.mem_iff_centre x).2 (hz ▸ (hT₁.mem_iff_centre z).1 (T₁.mem_of_dinf_le z y hy hzy))
  · obtain ⟨z, hz, y, hy, hzy⟩ := (hF _).1 (CubeGrid.mem_unionSites.1 hx)
    refine ⟨y, hy, ?_⟩
    have h₁ : dinf x z ≤ g.side - 1 := CubeGrid.dinf_le_side_sub_one hz.symm
    have h₂ := dinf_triangle x z y
    omega

/-- **The bonds outside of a support are bonds of the layer zero** (Core, `def:support`): one end of such a bond is not in the support, so neither end lies in `Ω₁`. -/
theorem Support.sc_eq_zero_of_notMem_bondsIn {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ} (T : D.Support eM₁ heM₁ R₂) (hR₂ : 1 ≤ R₂) {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn T.sites) : D.toDomSeq.sc b.2 = 0 ∧ D.toDomSeq.sc (b.2 + unit _ b.1) = 0 := by
  have hL := S.three_le_L
  have h₁ : 1 ≤ R₂ * S.L ^ eM₁ * S.L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (pow_pos S.L_pos _).ne') S.L_pos.ne')
  have hΩ {x : Site S.size} (hx : D.toDomSeq.sc x ≠ 0) : x ∈ D.Ω 1 := D.Ω_anti (Nat.one_le_iff_ne_zero.2 hx) (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x))
  have hself (x : Site S.size) : dinf x x ≤ R₂ * S.L ^ eM₁ * S.L := (dinf_self x).trans_le (Nat.zero_le _)
  have hd : dinf (b.2 + unit _ b.1) b.2 ≤ R₂ * S.L ^ eM₁ * S.L := (dinf_add_unit b.2 b.1).trans h₁
  refine ⟨by_contra fun h ↦ hb (mem_bondsIn.2 ⟨?_, ?_⟩), by_contra fun h ↦ hb (mem_bondsIn.2 ⟨?_, ?_⟩)⟩
  · exact T.mem_of_dinf_le _ _ (hΩ h) (hself _)
  · exact T.mem_of_dinf_le _ _ (hΩ h) hd
  · exact T.mem_of_dinf_le _ _ (hΩ h) ((dinf_comm _ _).trans_le hd)
  · exact T.mem_of_dinf_le _ _ (hΩ h) (hself _)

end CoreLean.WilsonLoop.DomainSeq

end
