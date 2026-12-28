module

public import CoreLean.WilsonLoop.Core.CascadeComponents
public import CoreLean.WilsonLoop.Core.SmallFieldRegionComponents
public import CoreLean.WilsonLoop.Core.StepTermIndex
public import CoreLean.WilsonLoop.Core.StepZetaComponents
public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.GlueOn

/-!
# The regions of two steps glued along a collar — the geometry of `lem:step-gluing`

Two terms of a step have the regions `Ω¹`, `Ω²`, the sets `𝖱₁`, `𝖱₂` and the regions `Λ¹`, `Λ²`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`), and `K` is a union of cubes
of `𝗋_{n+1}` such that the cubes about its boundary lie in `Λ¹` and in `Λ²`.  Then the sets which
equal the first in `K` and the second outside (`Finset.glueOn`) are the sets of a term of the step,
for every label of the order `n` whose region of large fields equals that of the first label in `K`
and that of the second outside.

The reason is that the complement `N_i` of `Λ^i` has no cube in the collar, so that `N₁ ∩ K` and
`N₂ \ K` are touch-closed parts of `N₁`, of `N₂` and of their union (`Cubes.IsTouchClosed`), and
all the sets of a step are formed by enlargements which stay in `N_i`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.HasFreeCollar K N`: no cube of `N` lies in the first layer on either
  side of the boundary of `K`.

## Main statements

* `Cubes.HasFreeCollar.enlargeIter_glue`, `Cubes.HasFreeCollar.meet_glue`: the enlargements and the
  contraction to a coarser grid commute with the gluing.
* `CubeSystem.glue_mem_cascadeRegions`: the glued region `Λ` is a region of the cascade of the glued
  `Ω` and `𝖱`.
* `Label.glue_mem_newRegions`: the glued region `Ω` is a region of the step.

## References

* Core, `lem:step-gluing` and its proof, `lem:region-components`, `def:step-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Cubes

/-! ### Sets without cubes about the boundary of `K` -/

variable {m : ℕ} [NeZero m] {K N N₁ N₂ Y Y₁ Y₂ : Finset (Fin 4 → ZMod m)}

/-- **A union `N` of cubes has no cube in the first layer on either side of the boundary of `K`**
(Core, the proof of `lem:step-gluing`). -/
def HasFreeCollar (K N : Finset (Fin 4 → ZMod m)) : Prop :=
  Disjoint N (enlarge K \ shrink 1 K)

namespace HasFreeCollar

theorem mono (h : HasFreeCollar K N) (hY : Y ⊆ N) : HasFreeCollar K Y :=
  h.mono_left hY

/-- A cube of `K` which touches a cube outside lies in the collar, and so does the second cube. -/
private theorem mem_collar {c d : Fin 4 → ZMod m} (hc : c ∈ K) (hd : d ∉ K) (hcd : Touch c d) :
    c ∈ enlarge K \ shrink 1 K ∧ d ∈ enlarge K \ shrink 1 K := by
  refine ⟨mem_sdiff.2 ⟨subset_enlarge _ hc, fun h ↦ hd (mem_shrink.1 h d hcd)⟩,
    mem_sdiff.2 ⟨mem_enlarge.2 ⟨c, hc, hcd⟩, fun h ↦ hd (shrink_subset 1 _ h)⟩⟩

protected theorem compl (h : HasFreeCollar K N) : HasFreeCollar Kᶜ N := by
  refine disjoint_left.2 fun c hcN hc ↦ ?_
  obtain ⟨hc, hc'⟩ := mem_sdiff.1 hc
  obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 hc
  by_cases hcK : c ∈ K
  · exact disjoint_left.1 h hcN (mem_collar hcK (mem_compl.1 hd) hdc.symm).1
  · obtain ⟨e, hce, he⟩ : ∃ e, Near 1 c e ∧ e ∉ Kᶜ := by
      by_contra hne
      push Not at hne
      exact hc' (mem_shrink.2 hne)
    exact disjoint_left.1 h hcN (mem_collar (by simpa using he) hcK hce.symm).2

/-- The part of `N` in `K` is touch-closed in `N`. -/
theorem isTouchClosed_inter (h : HasFreeCollar K N) : IsTouchClosed (N ∩ K) N where
  subset := inter_subset_left
  mem_of_touch c hc d hd hcd := by
    refine mem_inter.2 ⟨hd, by_contra fun hdK ↦ ?_⟩
    exact disjoint_left.1 h hd (mem_collar (mem_inter.1 hc).2 hdK hcd).2

/-- The parts `N₁ ∩ K` and `N₂ \ K` are touch-closed in the glued set. -/
theorem isTouchClosed_glue (h₁ : HasFreeCollar K N₁) :
    IsTouchClosed (N₁ ∩ K) (glueOn K N₁ N₂) where
  subset := subset_union_left
  mem_of_touch c hc d hd hcd := by
    by_cases hdK : d ∈ K
    · exact mem_inter.2 ⟨(mem_glueOn_of_mem hdK).1 hd, hdK⟩
    · exact absurd (mem_collar (mem_inter.1 hc).2 hdK hcd).1 (disjoint_left.1 h₁ (mem_inter.1 hc).1)

/-- **The enlargements commute with the gluing**, for sets whose enlargements have no cube about the
boundary of `K`. -/
theorem enlargeIter_glue {k : ℕ} (h₁ : HasFreeCollar K (enlargeIter k Y₁))
    (h₂ : HasFreeCollar K (enlargeIter k Y₂)) :
    enlargeIter k (glueOn K Y₁ Y₂) = glueOn K (enlargeIter k Y₁) (enlargeIter k Y₂) := by
  have key : ∀ {K Y : Finset (Fin 4 → ZMod m)}, HasFreeCollar K (enlargeIter k Y) →
      enlargeIter k (Y ∩ K) = enlargeIter k Y ∩ K := fun {K Y} h ↦ by
    have := h.isTouchClosed_inter.enlargeIter_inter Subset.rfl
    rw [← inter_assoc, ← inter_assoc, inter_self, inter_eq_left.2 (subset_enlargeIter k Y)] at this
    exact this
  rw [glueOn, enlargeIter_union, key h₁, sdiff_eq_inter_compl, key h₂.compl, glueOn,
    sdiff_eq_inter_compl]

end HasFreeCollar

end Cubes

/-- The refinement to a finer grid commutes with the gluing. -/
theorem CubeGrid.refine_glueOn {n : ℕ} [NeZero n] {g G : CubeGrid n} (K A B : Finset G.Idx) :
    refine g G (glueOn K A B) = glueOn (refine g G K) (refine g G A) (refine g G B) := by
  ext c
  simp only [mem_refine, mem_glueOn]

/-- The contraction of a union is the union of the contractions. -/
theorem CubeGrid.meet_union {n : ℕ} [NeZero n] {g G : CubeGrid n} (Y Y' : Finset g.Idx) :
    meet g G (Y ∪ Y') = meet g G Y ∪ meet g G Y' := by
  rw [meet, ← enlargeIter_one, enlargeIter_union, cover_union]
  rfl

/-- **The contraction to a coarser grid commutes with the gluing**, for sets whose contractions have
no cube about the boundary of `K`. -/
theorem Cubes.HasFreeCollar.meet_glue {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (hgG : g.side ∣ G.side) {K : Finset G.Idx} {Y₁ Y₂ : Finset g.Idx}
    (h₁ : HasFreeCollar K (meet g G Y₁)) (h₂ : HasFreeCollar K (meet g G Y₂)) :
    meet g G (glueOn (refine g G K) Y₁ Y₂) = glueOn K (meet g G Y₁) (meet g G Y₂) := by
  have key : ∀ {K : Finset G.Idx} {Y : Finset g.Idx}, HasFreeCollar K (meet g G Y) →
      meet g G (Y ∩ refine g G K) = meet g G Y ∩ K := fun {K Y} h ↦ by
    have := h.isTouchClosed_inter.meet_inter hgG Subset.rfl
    rw [refine_inter, ← inter_assoc, ← inter_assoc, inter_self,
      inter_eq_left.2 (subset_refine_meet Y)] at this
    exact this
  have hc : Y₂ \ refine g G K = Y₂ ∩ refine g G Kᶜ := by
    ext c
    simp
  rw [glueOn, CubeGrid.meet_union, key h₁, hc, key h₂.compl, glueOn, sdiff_eq_inter_compl]

/-! ### The region of the cascade -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k}
  {K Ω Ω₁ Ω₂ Λ Λ₁ Λ₂ : Finset (C.r (ord + 1) hk).Idx}
  {R R₁ R₂ : Finset (C.s (ord + 1) hk).Idx}

/-- The complement `Z^{(0)}` of the start of the cascade lies in the complement of its regions. -/
theorem compl_cascadeStart_subset_of_mem_cascadeRegions (h : Λ ∈ C.cascadeRegions hk Ω R) :
    (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ :=
  compl_subset_compl.2 (mem_powerset.1 (cascadeRegions_subset_powerset h))

/-- The sets which enter the start of the cascade lie in the complement of its regions. -/
theorem subset_compl_of_mem_cascadeRegions (h : Λ ∈ C.cascadeRegions hk Ω R) :
    enlargeIter 2 Ωᶜ ⊆ Λᶜ ∧ enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R) ⊆ Λᶜ := by
  have h' := compl_cascadeStart_subset_of_mem_cascadeRegions h
  rw [compl_cascadeStart] at h'
  exact ⟨subset_union_left.trans h', subset_union_right.trans h'⟩

/-- The regions of the cascade lie in `Ω`. -/
theorem subset_of_mem_cascadeRegions (h : Λ ∈ C.cascadeRegions hk Ω R) : Λ ⊆ Ω :=
  (mem_powerset.1 (cascadeRegions_subset_powerset h)).trans
    (cascadeStart_subset_shrink_two.trans (shrink_subset 2 Ω))

/-- No cube of `𝖱` lies in a region of the cascade. -/
theorem parent_notMem_of_mem_cascadeRegions (h : Λ ∈ C.cascadeRegions hk Ω R)
    {c : (C.s (ord + 1) hk).Idx} (hc : c ∈ R) :
    parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∉ Λ :=
  mem_compl.1 ((subset_compl_of_mem_cascadeRegions h).2 (subset_enlarge _
    (cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩))))

/-- The start of the cascade commutes with the gluing. -/
theorem compl_cascadeStart_glue (h₁ : Λ₁ ∈ C.cascadeRegions hk Ω₁ R₁)
    (h₂ : Λ₂ ∈ C.cascadeRegions hk Ω₂ R₂) (hK₁ : HasFreeCollar K Λ₁ᶜ) (hK₂ : HasFreeCollar K Λ₂ᶜ) :
    (C.cascadeStart hk (glueOn K Ω₁ Ω₂)
      (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) R₁ R₂))ᶜ =
        glueOn K (C.cascadeStart hk Ω₁ R₁)ᶜ (C.cascadeStart hk Ω₂ R₂)ᶜ := by
  obtain ⟨hΩ₁, hR₁⟩ := subset_compl_of_mem_cascadeRegions h₁
  obtain ⟨hΩ₂, hR₂⟩ := subset_compl_of_mem_cascadeRegions h₂
  have hR₁' := hK₁.mono hR₁
  have hR₂' := hK₂.mono hR₂
  rw [compl_cascadeStart, compl_cascadeStart, compl_cascadeStart, compl_glueOn,
    HasFreeCollar.enlargeIter_glue (hK₁.mono hΩ₁) (hK₂.mono hΩ₂),
    HasFreeCollar.meet_glue (C.s_side_dvd_r hk) (hR₁'.mono (subset_enlarge _))
      (hR₂'.mono (subset_enlarge _)), glueOn_union]
  exact congrArg _ (HasFreeCollar.enlargeIter_glue (k := 1) hR₁' hR₂')

/-- One of the two parts of the glued region: the iteration in `N₁ ∩ K` for the glued data is that
of the first data. -/
private theorem pieceRegion_glue {F₁ F : Finset (Fin 4 × Site (C.cellNum ord))}
    (h₁ : C.cascadeRegion hk Ω₁ R₁ F₁ = Λ₁)
    (h₂ : Λ₂ ∈ C.cascadeRegions hk Ω₂ R₂) (hK₁ : HasFreeCollar K Λ₁ᶜ) (hK₂ : HasFreeCollar K Λ₂ᶜ)
    (hF : ∀ b ∈ C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites (Λ₁ᶜ ∩ K)),
      b ∈ F ↔ b ∈ F₁) :
    C.pieceRegion hk (glueOn K Ω₁ Ω₂)
      (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) R₁ R₂) F (Λ₁ᶜ ∩ K) = Λ₁ᶜ ∩ K := by
  have h₁' := mem_cascadeRegions.2 ⟨F₁, h₁⟩
  -- the cubes of the first layer outside `K` are cubes of `Λ₁` and of `Λ₂`
  have hout : ∀ c ∈ enlarge (Λ₁ᶜ ∩ K), c ∉ K → c ∈ Λ₁ ∧ c ∈ Λ₂ := fun c hc hcK ↦ by
    have hmem : c ∈ enlarge K \ shrink 1 K := mem_sdiff.2
      ⟨enlarge_mono inter_subset_right hc, fun h ↦ hcK (shrink_subset 1 _ h)⟩
    exact ⟨by_contra fun h ↦ disjoint_left.1 hK₁ (mem_compl.2 h) hmem,
      by_contra fun h ↦ disjoint_left.1 hK₂ (mem_compl.2 h) hmem⟩
  have hsub₁ := compl_cascadeStart_subset_of_mem_cascadeRegions h₁'
  refine (pieceRegion_eq_iff_of_agree (Ω' := Ω₁) (R' := R₁) (F' := F₁) ?_ ?_ (fun b _ ↦ hF b)
    ?_ ?_).2 ?_
  · intro c hc
    by_cases hcK : c ∈ K
    · exact mem_glueOn_of_mem hcK
    · rw [mem_glueOn_of_notMem hcK]
      exact iff_of_true (subset_of_mem_cascadeRegions h₂ (hout c hc hcK).2)
        (subset_of_mem_cascadeRegions h₁' (hout c hc hcK).1)
  · intro c hc
    by_cases hcK : parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ K
    · exact mem_glueOn_of_mem (mem_refine.2 hcK)
    · rw [mem_glueOn_of_notMem (by simpa using hcK)]
      exact iff_of_false (fun h ↦ parent_notMem_of_mem_cascadeRegions h₂ h (hout _ hc hcK).2)
        fun h ↦ parent_notMem_of_mem_cascadeRegions h₁' h (hout _ hc hcK).1
  · rw [compl_cascadeStart_glue h₁' h₂ hK₁ hK₂]
    intro c hc
    obtain ⟨hc, hcX⟩ := mem_inter.1 hc
    by_cases hcK : c ∈ K
    · exact mem_inter.2 ⟨hsub₁ ((mem_glueOn_of_mem hcK).1 hc), hcK⟩
    · exact absurd (hout c hcX hcK).2 (mem_compl.1
        (compl_cascadeStart_subset_of_mem_cascadeRegions h₂ ((mem_glueOn_of_notMem hcK).1 hc)))
  · intro c hc
    obtain ⟨hc, hcX⟩ := mem_inter.1 hc
    refine mem_inter.2 ⟨hsub₁ hc, by_contra fun hcK ↦ ?_⟩
    exact mem_compl.1 (hsub₁ hc) (hout c hcX hcK).1
  · refine ((cascadeRegion_eq_iff_of_parts (𝒳 := {Λ₁ᶜ ∩ K, Λ₁ᶜ ∩ Kᶜ}) ?_ ?_).1 h₁).2 _
      (mem_insert_self _ _)
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hK₁.isTouchClosed_inter, hK₁.compl.isTouchClosed_inter⟩
    · intro c hc
      by_cases hcK : c ∈ K
      · exact ⟨_, mem_insert_self _ _, mem_inter.2 ⟨hc, hcK⟩⟩
      · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), mem_inter.2 ⟨hc, mem_compl.2 hcK⟩⟩

/-- **The glued region `Λ` is a region of the cascade of the glued `Ω` and `𝖱`** (Core,
`lem:step-gluing`), for two regions which contain the cubes about the boundary of `K`: the failing
bonds are those of the first with an end in the part of its complement in `K`, and those of the
second with an end in the part of its complement outside. -/
theorem glue_mem_cascadeRegions (h₁ : Λ₁ ∈ C.cascadeRegions hk Ω₁ R₁)
    (h₂ : Λ₂ ∈ C.cascadeRegions hk Ω₂ R₂) (hK₁ : HasFreeCollar K Λ₁ᶜ) (hK₂ : HasFreeCollar K Λ₂ᶜ) :
    glueOn K Λ₁ Λ₂ ∈ C.cascadeRegions hk (glueOn K Ω₁ Ω₂)
      (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) R₁ R₂) := by
  classical
  obtain ⟨F₁, hF₁⟩ := mem_cascadeRegions.1 h₁
  obtain ⟨F₂, hF₂⟩ := mem_cascadeRegions.1 h₂
  set B₁ := C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites (Λ₁ᶜ ∩ K)) with hB₁
  set B₂ := C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites (Λ₂ᶜ ∩ Kᶜ)) with hB₂
  -- no bond has an end in both parts
  have hB : Disjoint B₁ B₂ := disjoint_left.2 fun b hb hb' ↦ by
    obtain ⟨c, hc, hcX⟩ := mem_bondsMeeting_unionSites_iff.1 hb
    obtain ⟨d, hd, hdX⟩ := mem_bondsMeeting_unionSites_iff.1 hb'
    have hd' := (hK₁.isTouchClosed_glue (N₂ := Λ₂ᶜ)).mem_of_touch hcX
      (mem_union_right _ (by rwa [sdiff_eq_inter_compl]))
      (Scales.touch_of_mem_endCubes_singleton (C.cells_side_dvd_r_succ hk) hc hd)
    exact mem_compl.1 (mem_inter.1 hdX).2 (mem_inter.1 hd').2
  refine mem_cascadeRegions.2 ⟨F₁ ∩ B₁ ∪ F₂ ∩ B₂, ?_⟩
  have hglue : (glueOn K Λ₁ Λ₂)ᶜ = glueOn K Λ₁ᶜ Λ₂ᶜ := compl_glueOn
  have hglue' : (glueOn K Λ₁ Λ₂)ᶜ = glueOn Kᶜ Λ₂ᶜ Λ₁ᶜ := by rw [compl_glueOn, glueOn_compl]
  refine (cascadeRegion_eq_iff_of_parts (𝒳 := {Λ₁ᶜ ∩ K, Λ₂ᶜ ∩ Kᶜ}) ?_ ?_).2 ⟨?_, ?_⟩
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨hglue ▸ hK₁.isTouchClosed_glue, hglue' ▸ hK₂.compl.isTouchClosed_glue⟩
  · intro c hc
    rw [hglue] at hc
    by_cases hcK : c ∈ K
    · exact ⟨_, mem_insert_self _ _, mem_inter.2 ⟨(mem_glueOn_of_mem hcK).1 hc, hcK⟩⟩
    · exact ⟨_, mem_insert_of_mem (mem_singleton_self _),
        mem_inter.2 ⟨(mem_glueOn_of_notMem hcK).1 hc, mem_compl.2 hcK⟩⟩
  · rw [compl_cascadeStart_glue h₁ h₂ hK₁ hK₂, hglue]
    exact glueOn_mono (compl_cascadeStart_subset_of_mem_cascadeRegions h₁)
      (compl_cascadeStart_subset_of_mem_cascadeRegions h₂)
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · refine pieceRegion_glue hF₁ h₂ hK₁ hK₂ fun b hb ↦ ?_
      simp [mem_union, mem_inter, disjoint_left.1 hB hb, show b ∈ B₁ from hb]
    · have hr : refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) Kᶜ =
          (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K)ᶜ := by
        ext c
        simp
      rw [← glueOn_compl, ← glueOn_compl (K := refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K),
        ← hr]
      refine pieceRegion_glue hF₂ h₁ hK₂.compl hK₁.compl fun b hb ↦ ?_
      simp [mem_union, mem_inter, disjoint_right.1 hB hb, show b ∈ B₂ from hb]

/-- The cubes of the tests of the fluctuation of the glued region are the glued ones. -/
theorem glue_subset_innerCubes (hR₁ : R₁ ⊆ C.innerCubes hk Ω₁) (hR₂ : R₂ ⊆ C.innerCubes hk Ω₂)
    (hK₁ : HasFreeCollar K (enlarge Ω₁ᶜ)) (hK₂ : HasFreeCollar K (enlarge Ω₂ᶜ)) :
    glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) R₁ R₂ ⊆
      C.innerCubes hk (glueOn K Ω₁ Ω₂) := by
  have h : shrink 1 (glueOn K Ω₁ Ω₂) = glueOn K (shrink 1 Ω₁) (shrink 1 Ω₂) := by
    refine compl_injective ?_
    rw [compl_shrink, compl_glueOn, compl_glueOn, compl_shrink, compl_shrink]
    exact HasFreeCollar.enlargeIter_glue (k := 1) hK₁ hK₂
  intro c hc
  rw [mem_innerCubes, h]
  by_cases hcK : c ∈ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K
  · rw [mem_glueOn_of_mem (mem_refine.1 hcK)]
    exact mem_innerCubes.1 (hR₁ ((mem_glueOn_of_mem hcK).1 hc))
  · rw [mem_glueOn_of_notMem fun h ↦ hcK (mem_refine.2 h)]
    exact mem_innerCubes.1 (hR₂ ((mem_glueOn_of_notMem hcK).1 hc))

end CubeSystem

/-! ### The region of the step -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {ℓ ℓ₁ ℓ₂ : Label C ord}
  {K Ω₁ Ω₂ : Finset (C.r (ord + 1) hk).Idx}

/-- **The glued region `Ω` is a region of the step** (Core, `lem:step-gluing`), for a label whose
region of large fields `Z'_n` equals that of the first in `K` and that of the second outside, and
two regions which contain the cubes about the boundary of `K`: the pair is the one which equals
`(𝖯₁, 𝖰₁)` in `K` and `(𝖯₂, 𝖰₂)` outside. -/
theorem glue_mem_newRegions (hZ : ℓ.Zp hk = glueOn K (ℓ₁.Zp hk) (ℓ₂.Zp hk))
    (h₁ : Ω₁ ∈ ℓ₁.newRegions hk) (h₂ : Ω₂ ∈ ℓ₂.newRegions hk)
    (hK₁ : HasFreeCollar K Ω₁ᶜ) (hK₂ : HasFreeCollar K Ω₂ᶜ) :
    glueOn K Ω₁ Ω₂ ∈ ℓ.newRegions hk := by
  obtain ⟨P₁, hP₁, Q₁, hQ₁, rfl⟩ := mem_newRegions.1 h₁
  obtain ⟨P₂, hP₂, Q₂, hQ₂, rfl⟩ := mem_newRegions.1 h₂
  rw [compl_newΩ] at hK₁ hK₂
  have hdvd := C.s_side_dvd_r hk
  -- all the enlargements of the sets up to those of `eq:new-omega` commute with the gluing
  have hle : ∀ {k l : ℕ} (Y : Finset (C.r (ord + 1) hk).Idx), k ≤ l →
      enlargeIter k Y ⊆ enlargeIter l Y := fun Y h ↦ enlargeIter_mono_left h Y
  have hP : ∀ k ≤ 4, enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk)
      (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) P₁ P₂)) =
      glueOn K (enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) P₁))
        (enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) P₂)) := fun k hk4 ↦ by
    have a₁ := hK₁.mono ((hle _ hk4).trans (subset_union_left.trans subset_union_right))
    have a₂ := hK₂.mono ((hle _ hk4).trans (subset_union_left.trans subset_union_right))
    rw [HasFreeCollar.meet_glue hdvd (a₁.mono (subset_enlargeIter k _))
      (a₂.mono (subset_enlargeIter k _)), HasFreeCollar.enlargeIter_glue a₁ a₂]
  have hQ : ∀ k ≤ 2, enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk)
      (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) Q₁ Q₂)) =
      glueOn K (enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q₁))
        (enlargeIter k (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q₂)) := fun k hk2 ↦ by
    have a₁ := hK₁.mono ((hle _ hk2).trans subset_union_left)
    have a₂ := hK₂.mono ((hle _ hk2).trans subset_union_left)
    rw [HasFreeCollar.meet_glue hdvd (a₁.mono (subset_enlargeIter k _))
      (a₂.mono (subset_enlargeIter k _)), HasFreeCollar.enlargeIter_glue a₁ a₂]
  have hZ' : ∀ k ≤ 8, enlargeIter k (ℓ.Zp hk) =
      glueOn K (enlargeIter k (ℓ₁.Zp hk)) (enlargeIter k (ℓ₂.Zp hk)) := fun k hk8 ↦ by
    rw [hZ, HasFreeCollar.enlargeIter_glue
      (hK₁.mono ((hle _ hk8).trans (subset_union_right.trans subset_union_right)))
      (hK₂.mono ((hle _ hk8).trans (subset_union_right.trans subset_union_right)))]
  have hD₁ : ℓ.D₁ hk = glueOn K (ℓ₁.D₁ hk) (ℓ₂.D₁ hk) := by
    refine compl_injective ?_
    rw [compl_glueOn, D₁, D₁, D₁, compl_compl, compl_compl, compl_compl, hZ' 4 (by omega)]
  have hD₃ : ℓ.D₃ hk (glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) P₁ P₂) =
      glueOn K (ℓ₁.D₃ hk P₁) (ℓ₂.D₃ hk P₂) := by
    refine compl_injective ?_
    rw [compl_glueOn, compl_D₃, compl_D₃, compl_D₃, hP 2 (by omega), hZ' 6 (by omega), glueOn_union]
  refine mem_newRegions.2 ⟨glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) P₁ P₂, ?_,
    glueOn (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) K) Q₁ Q₂, ?_, compl_injective ?_⟩
  · rw [hD₁, refine_glueOn]
    exact glueOn_mono hP₁ hP₂
  · rw [hD₃, refine_glueOn]
    exact glueOn_mono hQ₁ hQ₂
  rw [compl_newΩ, hP 4 le_rfl, hQ 2 le_rfl, hZ' 8 le_rfl, compl_glueOn, compl_newΩ, compl_newΩ,
    glueOn_union, glueOn_union]

end Label

end WilsonLoop

end CoreLean
