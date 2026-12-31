module

public import CoreLean.WilsonLoop.Core.StepLocality
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The step which is trivial in a region — `lem:step-gluing`

Let a label `ℓ` of the order `n` be trivial in a union `K` of cubes of `𝗋_{n+1}`: its sets agree
there with those of the label without large fields (`Label.top`).  Then a step of `ℓ` can be made
trivial in `K` and left as it is outside, if no large field of its region `Λ_{n+1}` lies about the
boundary of `K` (`Label.StepTermIndex.exists_trivialOn`).  This is the gluing of the indices of a
step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-gluing`;
`Label.StepTermIndex.exists_glueOn`) with the trivial index `(𝕋, ∅, 𝕋)` of the label without large
fields (`Label.univStepTermIndex`).

A term can thus omit in `K` the large fields which another term creates there, and create them at a
later step (`Core/StepTransfer.lean`) in the label version of [WL] `lem:matched-decomposition`.
`Label.StepTermIndex.IsTrivializedOn K p p'` says that the sets of the index `p'` are those of `p`
made trivial in `K`, for indices of the steps of two labels.  The label and the marks of the two
steps then agree outside `K` and are trivial in `K` (`IsTrivializedOn.newS_choice`,
`IsTrivializedOn.answers_eq`, `IsTrivializedOn.answers_eq_trivial`).

## Implementation notes

The home of the lemmas on `Cubes.HasFreeCollar` is next to its definition (`Core/StepGluing.lean`),
that of `Label.StepTermIndex.answers_eq_trivial_of_mem_newΛ` is `Core/StepTermIndex.lean`; they are
here to spare the dependents of those files a rebuild.

## References

* Core `lem:step-gluing`, `def:step-regions`, `eq:step-term`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### Collars -/

namespace Cubes

variable {m : ℕ} [NeZero m] {K N Y : Finset (Fin 4 → ZMod m)}

/-- The boundary of the empty union of cubes has no collar. -/
@[simp]
theorem hasFreeCollar_empty : HasFreeCollar ∅ N := by simp [HasFreeCollar]

/-- The boundary of the union of all cubes has no collar. -/
@[simp]
theorem hasFreeCollar_univ : HasFreeCollar univ N := by
  simp [HasFreeCollar, sdiff_eq_empty_iff_subset.2 (subset_univ _)]

/-- **The boundary layer of `Y ∪ K` is that of `Y` outside `K`**, if `Y` contains the cubes about
the boundary of `K`: no cube of `K` touches a cube outside `Y ∪ K`, and a cube outside `K` touches
only cubes of `K` which lie in `Y`. -/
theorem HasFreeCollar.sdiff_shrink_union (hK : HasFreeCollar K Yᶜ) :
    (Y ∪ K) \ shrink 1 (Y ∪ K) = (Y \ shrink 1 Y) \ K := by
  have hcol : ∀ {Q}, Q ∈ enlarge K \ shrink 1 K → Q ∈ Y := fun hQ ↦ by
    simpa using disjoint_right.1 hK hQ
  ext Q
  by_cases hQ : Q ∈ K
  · have : Q ∈ shrink 1 (Y ∪ K) := mem_shrink.2 fun Q' hQQ' ↦
      mem_union.2 <| or_iff_not_imp_right.2 fun hQ' ↦ hcol <| mem_sdiff.2
        ⟨mem_enlarge.2 ⟨Q, hQ, hQQ'⟩, fun hs ↦ hQ' (shrink_subset 1 _ hs)⟩
    simp [this, hQ]
  · have : Q ∈ shrink 1 (Y ∪ K) ↔ Q ∈ shrink 1 Y :=
      ⟨fun hs ↦ mem_shrink.2 fun Q' hQQ' ↦ (mem_union.1 (mem_shrink.1 hs Q' hQQ')).elim id
        fun hQ' ↦ hcol <| mem_sdiff.2 ⟨subset_enlarge _ hQ',
          fun hs' ↦ hQ (mem_shrink.1 hs' Q hQQ'.symm)⟩,
        fun hs ↦ shrink_mono subset_union_left 1 hs⟩
    simp [this, hQ]

end Cubes

/-! ### The step which is trivial in `K` -/

namespace Label.StepTermIndex

open Cubes CubeGrid

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {ℓ : Label C ord}
  {K : Finset (C.r (ord + 1) hk).Idx}

/-- **The step which is trivial in `K`** (Core, `lem:step-gluing`): if the label is trivial in the
union `K` of cubes of `𝗋_{n+1}`, and the complement of the region `Λ_{n+1}` of the index `q` has no
cube about the boundary of `K`, some index of the step has the sets of `q` outside `K` and is
trivial in `K`, where `Ω_{n+1}` and `Λ_{n+1}` contain every cube and `𝖱` none. -/
theorem exists_trivialOn (hℓ : ℓ.AgreeIn (top C ord hk.le) ((C.r (ord + 1) hk).unionSites K))
    (q : ℓ.StepTermIndex hk) (hK : HasFreeCollar K q.newΛᶜ) :
    ∃ q' : ℓ.StepTermIndex hk,
      (q'.region : Finset (C.r (ord + 1) hk).Idx) = (q.region : Finset _) ∪ K ∧
      q'.R = q.R \ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K ∧
      q'.newΛ = q.newΛ ∪ K := by
  have htop : (top C ord hk.le).NoLargeFields := noLargeFields_iff_eq_top.2 rfl
  obtain ⟨q', hΩ, hR, hΛ⟩ := exists_glueOn hℓ (.refl ℓ _) (univStepTermIndex htop) q
    (by simp [HasFreeCollar]) hK
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [hΩ, univStepTermIndex_region, coe_univRegion, glueOn, univ_inter, union_sdiff_self_eq_union,
      union_comm]
  · rw [hR, univStepTermIndex_R, glueOn, empty_inter, empty_union]
  · rw [hΛ, univStepTermIndex_newΛ, glueOn, univ_inter, union_sdiff_self_eq_union, union_comm]

/-! ### Indices with the same sets outside `K` -/

/-- **A cube of `𝗌_{n+1}` in `Λ_{n+1}` has the trivial answers** (Core, `def:local-density`): it
lies in `Ω_{n+1}` and not in `𝖱`. -/
theorem answers_eq_trivial_of_mem_newΛ (p : ℓ.StepTermIndex hk) {c : (C.s (ord + 1) hk).Idx}
    (hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ p.newΛ) :
    p.answers c = (true, false, true) := by
  have hΩ := CubeSystem.subset_of_mem_cascadeRegions p.newΛ_mem_cascadeRegions hc
  have hR : c ∉ p.R := fun h ↦
    CubeSystem.parent_notMem_of_mem_cascadeRegions p.newΛ_mem_cascadeRegions h hc
  simp only [answers, hΩ, hR, hc, decide_true, decide_false]

variable {ℓ' : Label C ord}

/-- **The index `p'` has the sets of the index `p` outside the union `K` of cubes of `𝗋_{n+1}`, and
is trivial in `K`** (Core, `lem:step-gluing`, for the trivial index in `K`), where `Ω_{n+1}` and
`Λ_{n+1}` contain every cube and `𝖱` none.  The indices belong to the steps of two labels. -/
structure IsTrivializedOn (K : Finset (C.r (ord + 1) hk).Idx) (p : ℓ.StepTermIndex hk)
    (p' : ℓ'.StepTermIndex hk) : Prop where
  region_eq : (p'.region : Finset (C.r (ord + 1) hk).Idx) = (p.region : Finset _) ∪ K
  R_eq : p'.R = p.R \ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K
  newΛ_eq : p'.newΛ = p.newΛ ∪ K

namespace IsTrivializedOn

variable {p : ℓ.StepTermIndex hk} {p' : ℓ'.StepTermIndex hk} (h : p.IsTrivializedOn K p')
include h

/-- Outside `K` the two indices have the same answers. -/
theorem answers_eq {c : (C.s (ord + 1) hk).Idx}
    (hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∉ K) : p'.answers c = p.answers c := by
  simp only [answers, h.region_eq, h.R_eq, h.newΛ_eq, mem_union, mem_sdiff, mem_refine, hc,
    or_false, not_false_eq_true, and_true]

/-- In `K` the second index has the trivial answers. -/
theorem answers_eq_trivial {c : (C.s (ord + 1) hk).Idx}
    (hc : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ K) :
    p'.answers c = (true, false, true) :=
  p'.answers_eq_trivial_of_mem_newΛ (h.newΛ_eq ▸ mem_union_right _ hc)

/-- **The set `S_{n+1}` of the second index is that of the first without `K`** (Core, `eq:new-s`),
if `Λ_{n+1}` contains the cubes about the boundary of `K`: then so does `Ω_{n+1}`
(`Cubes.HasFreeCollar.sdiff_shrink_union`). -/
theorem newS_choice (hK : HasFreeCollar K p.newΛᶜ) :
    p'.choice.newS = p.choice.newS \ (C.r (ord + 1) hk).unionSites K := by
  have hΩ : HasFreeCollar K (p.region : Finset (C.r (ord + 1) hk).Idx)ᶜ := hK.mono <|
    compl_subset_compl.2 (CubeSystem.subset_of_mem_cascadeRegions p.newΛ_mem_cascadeRegions)
  rw [StepChoice.newS, StepChoice.newS, R_choice, R_choice, StepChoice.ofCascade_region,
    StepChoice.ofCascade_region, h.region_eq, h.R_eq, hΩ.sdiff_shrink_union, unionSites_sdiff _ K,
    unionSites_sdiff _ (refine _ _ K), unionSites_refine (C.s_side_dvd_r hk), union_sdiff_distrib]

end IsTrivializedOn

end Label.StepTermIndex

end CoreLean.WilsonLoop
