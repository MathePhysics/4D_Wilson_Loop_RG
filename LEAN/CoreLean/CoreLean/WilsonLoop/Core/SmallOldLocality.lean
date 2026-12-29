module

public import CoreLean.WilsonLoop.Core.Collar
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.SmallOldAgreement
public import CoreLean.WilsonLoop.Core.StepLocality
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# Whether a component is small and old is decided near it

Whether a component `X` of the region `Z_n` of large fields is small and old (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:treated-components`) "is decided by the sets of the
label in it, … and, for its freeness, by the components of the region within `3c + 2` layers of it"
(the proof of `lem:operation-gluing`).  So two labels whose sets agree in `3c + 2` layers of cubes
of `𝗋_n` about `X` have, there, the same small and old components.  All but the freeness is
`Label.IsSmallOld.of_agreeIn`.

## Main statements

* `Label.AgreeIn.isSmallOld_iff`: two labels which agree in `3c + 2` layers of cubes of `𝗋_n` about
  `X` agree on whether `X` is small and old.
* `Label.AgreeIn.isSmallOld_iff_of_freeCollar`: two labels which agree in `K` and have no large
  fields in the collar of `3c + 3` layers about the boundary of `K` (`Label.FreeCollar`) have the
  same small and old components in `K`.
* `Label.AgreeIn.rLabel`: the labels which an operation forms agree where the old ones and the
  treated regions do.

## Implementation notes

* The condition (iv) of `def:treated-components`, on the marks of the earlier operations, is not
  part of `Label.IsSmallOld` (`Core/SmallOldComponents.lean`), so only the sets of the label enter.

## References

* Core, `def:treated-components`, `lem:operation-gluing` and `prop:operation-locality` with their
  proofs.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n}

namespace AgreeIn

variable {X : Finset (C.pi n ℓ.ord_le).Idx}

private theorem isSmallOld {P : OperationParams} (h : ℓ.AgreeIn ℓ' ((C.r n ℓ.ord_le).unionSites
      (enlargeIter (3 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))))
    (hX : ℓ.IsSmallOld P X) : ℓ'.IsSmallOld P X := by
  have h₁ := h.mono (unionSites_mono (enlargeIter_mono_left (show 1 ≤ 3 * P.width + 2 by omega) _))
  refine hX.of_agreeIn h₁ fun X' hX' hne ↦ disjoint_left.2 fun Q hQ hQ' ↦ ?_
  -- a component of `ℓ'` near `X` contains a cube of another component of `ℓ` near `X`
  obtain ⟨q', hq', hQq'⟩ := mem_enlargeIter.1 hQ'
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hq'
  obtain ⟨q, hq, hqQ⟩ := mem_enlargeIter.1 hQ
  have hcZ : c ∈ ℓ.largeCubes n ℓ.ord_le := (h.mem_largeCubes_iff
    ((sites_subset_unionSites_iff (C.pi_side_dvd_r ℓ.ord_le)).2
      (mem_enlargeIter.2 ⟨q, hq, (hqQ.trans hQq'.symm).mono (by omega)⟩))).2
      (subset_of_mem_touchComponents hX' hc)
  rw [← biUnion_touchComponents (ℓ.largeCubes n ℓ.ord_le), mem_biUnion] at hcZ
  obtain ⟨X'', hX'', hcX''⟩ := hcZ
  refine disjoint_left.1 (hX.free X'' hX'' ?_) hQ
    (mem_enlargeIter.2 ⟨_, mem_cover.2 ⟨c, hcX'', rfl⟩, hQq'⟩)
  rintro rfl
  exact disjoint_left.1 (disjoint_of_mem_touchComponents hX'
    (h₁.mem_largeComponents hX.mem_largeComponents) hne) hc hcX''

/-- **Whether a component is small and old is decided near it** (Core, `def:treated-components` and
the proof of `lem:operation-gluing`): two labels whose sets agree in `3c + 2` layers of cubes of
`𝗋_n` about `X`, for the width `c` of `def:treated-components`(v), agree on whether `X` is small and
old. -/
theorem isSmallOld_iff {P : OperationParams} (h : ℓ.AgreeIn ℓ' ((C.r n ℓ.ord_le).unionSites
      (enlargeIter (3 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)))) :
    ℓ.IsSmallOld P X ↔ ℓ'.IsSmallOld P X :=
  ⟨h.isSmallOld, h.symm.isSmallOld⟩

end AgreeIn

/-! ### The components on the two sides of a free collar -/

variable {P : OperationParams} {X X' : Finset (C.pi n ℓ.ord_le).Idx}

/-- Two small and old components which contain a common site are equal
(`eq_of_mem_unionSites_of_mem_largeComponents`). -/
theorem IsSmallOld.eq_of_mem (hX : ℓ.IsSmallOld P X) (hX' : ℓ.IsSmallOld P X') {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hx' : x ∈ (C.pi n ℓ.ord_le).unionSites X') :
    X = X' :=
  eq_of_mem_unionSites_of_mem_largeComponents hX.mem_largeComponents hX'.mem_largeComponents hx hx'

variable {K : Finset (C.r n ℓ.ord_le).Idx} {w : ℕ}

variable (ℓ) in
/-- **The region `Z_n` has no cube in the collar of `w` layers of cubes of `𝗋_n` about the boundary
of `K`** (Core, the proof of `lem:operation-gluing`). -/
def FreeCollar (K : Finset (C.r n ℓ.ord_le).Idx) (w : ℕ) : Prop :=
  ∀ c ∈ ℓ.largeCubes n ℓ.ord_le,
    parent (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) c ∉ enlargeIter w K \ shrink w K

theorem FreeCollar.compl (h : ℓ.FreeCollar K w) : ℓ.FreeCollar Kᶜ w := fun c hc ↦ by
  rw [collar_compl]
  exact h c hc

/-- **A component which meets `K` lies `w` layers inside `K`**, if the collar about the boundary of
`K` is free (Core, the proof of `lem:operation-gluing`: "a connected union of cubes which also had a
cube outside it would have one in `C`"). -/
theorem FreeCollar.cover_subset_shrink (h : ℓ.FreeCollar K w) (hw : 1 ≤ w)
    (hX : X ∈ ℓ.largeComponents) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxK : x ∈ (C.r n ℓ.ord_le).unionSites K) :
    cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X ⊆ shrink w K := by
  have hdvd := C.pi_side_dvd_r ℓ.ord_le
  have hXZ := subset_of_mem_touchComponents hX
  have key : ∀ c ∈ ℓ.largeCubes n ℓ.ord_le, parent (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) c ∈ K →
      parent (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) c ∈ shrink w K := fun c hc hcK ↦
    by_contra fun hc' ↦ h c hc (mem_sdiff.2 ⟨subset_enlargeIter w K hcK, hc'⟩)
  intro Q hQ
  obtain ⟨d, hd, rfl⟩ := mem_cover.1 hQ
  clear hQ
  have hlink := (mem_touchComponent.1 ((touchComponent_eq_of_mem_touchComponents hX
    (mem_unionSites.1 hx)).symm ▸ hd)).2
  clear hd
  induction hlink with
  | refl =>
    refine key _ (hXZ (mem_unionSites.1 hx)) ?_
    rw [parent_cubeOf hdvd]
    exact mem_unionSites.1 hxK
  | @tail a b _ hab ih =>
    exact key b hab.2.2 (mem_shrink.1 (shrink_anti_left hw K ih) _
      (Touch.parent hdvd hab.1))

/-- **Two labels which agree in `K` have the same small and old components in `K`**, if their
regions of large fields have no cube in a collar of `3c + 3` layers (Core, the proof of
`lem:operation-gluing`). -/
theorem AgreeIn.isSmallOld_iff_of_freeCollar
    (h : ℓ.AgreeIn ℓ' ((C.r n ℓ.ord_le).unionSites K)) (hℓ : ℓ.FreeCollar K w)
    (hℓ' : ℓ'.FreeCollar K w) (hw : 3 * P.width + 3 ≤ w) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxK : x ∈ (C.r n ℓ.ord_le).unionSites K) :
    ℓ.IsSmallOld P X ↔ ℓ'.IsSmallOld P X := by
  have key : cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X ⊆ shrink w K →
      (ℓ.IsSmallOld P X ↔ ℓ'.IsSmallOld P X) := fun hX ↦
    (h.mono (unionSites_mono (enlargeIter_subset_iff.2
      (hX.trans (shrink_anti_left (by omega) K))))).isSmallOld_iff
  exact ⟨fun hX ↦ (key (hℓ.cover_subset_shrink (by omega) hX.mem_largeComponents hx hxK)).1 hX,
    fun hX ↦ (key (hℓ'.cover_subset_shrink (by omega) hX.mem_largeComponents hx hxK)).2 hX⟩

/-! ### The sets of the new labels -/

/-- **The sets of the new labels agree where those of the old labels and the treated regions do**
(Core, the proof of `prop:operation-locality`: "the operation changes the sets of the label only by
adding the components of `𝒳`"). -/
theorem AgreeIn.rLabel {S : Finset (Site C.size)} (h : ℓ.AgreeIn ℓ' S) {ρ : ℓ.RChoice}
    {ρ' : ℓ'.RChoice} (hr : ∀ x ∈ S, x ∈ ρ.region ↔ x ∈ ρ'.region)
    (hf : ∀ x ∈ S, x ∈ ρ.firstRegion ↔ x ∈ ρ'.firstRegion) (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).AgreeIn (ℓ'.rLabel ρ' hLR) S := by
  intro j
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [rLabel_Ω_of_le _ _ hj.le, rLabel_Ω_of_le _ _ hj.le, rLabel_Λ_of_lt _ _ hj,
      rLabel_Λ_of_lt _ _ hj, rLabel_S_of_lt _ _ hj, rLabel_S_of_lt _ _ hj]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      refine and_congr_left fun hx ↦ ?_
    exacts [or_congr (h.mem_Ω_iff hx j) (hr x hx), or_congr (h.mem_Λ_iff hx j) (hr x hx),
      and_congr (h.mem_S_iff hx j) (not_congr (hr x hx))]
  · rw [rLabel_Ω_of_le _ _ le_rfl, rLabel_Ω_of_le _ _ le_rfl, rLabel_Λ_self, rLabel_Λ_self,
      rLabel_S_self, rLabel_S_self]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      refine and_congr_left fun hx ↦ ?_
    exacts [or_congr (h.mem_Ω_iff hx _) (hr x hx), or_congr (h.mem_Λ_iff hx _) (hf x hx),
      and_congr (h.mem_S_iff hx _) (not_congr (hf x hx))]
  · simp only [Ω_of_lt _ j hj, Λ_of_lt _ j hj, S_of_lt _ j hj, true_and]

end Label

end WilsonLoop

end CoreLean
