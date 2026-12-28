module

public import CoreLean.WilsonLoop.Core.BoundaryChangeRegion
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.StepTests
public import CoreLean.WilsonLoop.Core.TouchComponents

@[expose] public section

/-!
# The region of small fields of a step component by component

The region `Λ_{n+1}` of a step is the final value of a cascade on the whole torus (`CubeSystem.cascadeRegion`).  For a union `Λ` of cubes with the
components `𝒳` of its complement, the region is `Λ` if and only if `Λ` lies in the start of the cascade and, for every `𝒳`, the cascade started from the
union of the start and of the complement of `𝒳` ends at the complement of `𝒳` (Core, `lem:region-components`; the iteration in `𝒳` of the Core is this
cascade, read on the complements).  The condition on `𝒳` reads the failing bonds with an end in `𝒳` only.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {w : ℕ} {D : Finset ((Fin 4 → ZMod m) × (Fin 4 → ZMod m))} {Λ S X : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}

/-- **The cubes at the ends of the failing bonds at the boundary of `S`**, for a set `D` of pairs of cubes (the cubes of the two ends of the failing
bonds): one of the cubes lies in `S^∼`, and not both lie in `S`. -/
def badPairs (D : Finset ((Fin 4 → ZMod m) × (Fin 4 → ZMod m))) (S : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  (D.filter fun p => (p.1 ∈ enlarge S ∨ p.2 ∈ enlarge S) ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S)).biUnion fun p => {p.1, p.2}

theorem mem_badPairs : c ∈ badPairs D S ↔ ∃ p ∈ D, ((p.1 ∈ enlarge S ∨ p.2 ∈ enlarge S) ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S)) ∧ (c = p.1 ∨ c = p.2) := by
  simp only [badPairs, mem_biUnion, mem_filter, mem_insert, mem_singleton, and_assoc]

/-- The set of a stage of the cascade before the filling. -/
abbrev keep (D : Finset ((Fin 4 → ZMod m) × (Fin 4 → ZMod m))) (S : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) := S \ enlarge (badPairs D S)

/-- Two cubes of a union which touch lie in the same component. -/
theorem mem_of_touch (hX : X ∈ touchComponents Λᶜ) {c c' : Fin 4 → ZMod m} (hc : c ∈ X) (hc' : c' ∉ Λ) (h : Touch c c') : c' ∈ X := by
  rw [← touchComponent_eq_of_mem_touchComponents hX hc, ← touchComponent_eq (subset_of_mem_touchComponents hX hc) (mem_compl.2 hc') h]
  exact self_mem_touchComponent (mem_compl.2 hc')

theorem exists_mem_touchComponents (hc : c ∉ Λ) : ∃ X ∈ touchComponents Λᶜ, c ∈ X :=
  ⟨_, mem_touchComponents.2 ⟨c, mem_compl.2 hc, rfl⟩, self_mem_touchComponent (mem_compl.2 hc)⟩

/-- For a set `S` which contains `Λ` and a cube `c` of a component `𝒳` of the complement of `Λ`, `c` lies in `(S ∪ 𝒳^c)^∼` iff it lies in `S^∼`. -/
theorem mem_enlarge_union_compl (hΛ : Λ ⊆ S) (hX : X ∈ touchComponents Λᶜ) (hc : c ∈ X) : c ∈ enlarge (S ∪ Xᶜ) ↔ c ∈ enlarge S := by
  refine ⟨fun h => ?_, fun h => enlarge_mono subset_union_left h⟩
  obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 h
  refine mem_enlarge.2 ⟨d, ?_, hdc⟩
  rcases mem_union.1 hd with h1 | h1
  · exact h1
  · exact hΛ (by_contra fun h2 => mem_compl.1 h1 (mem_of_touch hX hc h2 hdc.symm))

/-- The failing bonds of the cascade in a component are the failing bonds at the boundary of `S` with an end in the component and outside `S`. -/
theorem badPairs_cond_iff (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) (hX : X ∈ touchComponents Λᶜ) {p : (Fin 4 → ZMod m) × (Fin 4 → ZMod m)}
    (hp : p ∈ D) : ((p.1 ∈ enlarge (S ∪ Xᶜ) ∨ p.2 ∈ enlarge (S ∪ Xᶜ)) ∧ ¬(p.1 ∈ S ∪ Xᶜ ∧ p.2 ∈ S ∪ Xᶜ)) ↔
      (p.1 ∈ enlarge S ∨ p.2 ∈ enlarge S) ∧ (p.1 ∈ X ∧ p.1 ∉ S ∨ p.2 ∈ X ∧ p.2 ∉ S) := by
  have key : ∀ q q' : Fin 4 → ZMod m, Touch q q' → q ∈ X → q' ∈ enlarge (S ∪ Xᶜ) → q' ∈ enlarge S := fun q q' hqq hq h => by
    by_cases h1 : q' ∈ Λ
    · exact subset_enlarge _ (hΛ h1)
    · exact (mem_enlarge_union_compl hΛ hX (mem_of_touch hX hq h1 hqq)).1 h
  have hends : ¬(p.1 ∈ S ∪ Xᶜ ∧ p.2 ∈ S ∪ Xᶜ) ↔ (p.1 ∈ X ∧ p.1 ∉ S ∨ p.2 ∈ X ∧ p.2 ∉ S) := by
    simp only [mem_union, mem_compl]
    tauto
  rw [hends]
  refine and_congr_left fun h => ⟨fun h1 => ?_, fun h1 => h1.imp (fun h2 => enlarge_mono subset_union_left h2) fun h2 => enlarge_mono subset_union_left h2⟩
  rcases h with ⟨h2, -⟩ | ⟨h2, -⟩
  · exact h1.imp (mem_enlarge_union_compl hΛ hX h2).1 (key _ _ (hD p hp) h2)
  · exact h1.imp (key _ _ (hD p hp).symm h2) (mem_enlarge_union_compl hΛ hX h2).1

theorem badPairs_union_compl_subset (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) (hX : X ∈ touchComponents Λᶜ) :
    badPairs D (S ∪ Xᶜ) ⊆ badPairs D S := fun c hc => by
  obtain ⟨p, hp, h1, h2⟩ := mem_badPairs.1 hc
  obtain ⟨h3, h4⟩ := (badPairs_cond_iff hD hΛ hX hp).1 h1
  exact mem_badPairs.2 ⟨p, hp, ⟨h3, fun h5 => h4.elim (fun h => h.2 h5.1) fun h => h.2 h5.2⟩, h2⟩

/-- **The complement of the set of a stage before the filling is the union of the complements of the cascades in the components.** -/
theorem mem_compl_keep_iff (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) : c ∉ keep D S ↔ ∃ X ∈ touchComponents Λᶜ, c ∉ keep D (S ∪ Xᶜ) := by
  constructor
  · intro h
    by_cases hc : c ∈ S
    · obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 (not_not.1 fun h1 => h (mem_sdiff.2 ⟨hc, h1⟩))
      obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := mem_badPairs.1 hd
      obtain ⟨X, hX, hpX⟩ : ∃ X ∈ touchComponents Λᶜ, p.1 ∈ X ∧ p.1 ∉ S ∨ p.2 ∈ X ∧ p.2 ∉ S := by
        by_cases h4 : p.1 ∈ S
        · have h5 : p.2 ∉ S := fun h5 => h2 ⟨h4, h5⟩
          obtain ⟨X, hX, hpX⟩ := exists_mem_touchComponents fun h => h5 (hΛ h)
          exact ⟨X, hX, Or.inr ⟨hpX, h5⟩⟩
        · obtain ⟨X, hX, hpX⟩ := exists_mem_touchComponents fun h => h4 (hΛ h)
          exact ⟨X, hX, Or.inl ⟨hpX, h4⟩⟩
      exact ⟨X, hX, fun h4 => (mem_sdiff.1 h4).2 (mem_enlarge.2 ⟨d, mem_badPairs.2 ⟨p, hp, (badPairs_cond_iff hD hΛ hX hp).2 ⟨h1, hpX⟩, h3⟩, hdc⟩)⟩
    · obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents fun h => hc (hΛ h)
      exact ⟨X, hX, fun h1 => (mem_union.1 (mem_sdiff.1 h1).1).elim hc fun h2 => mem_compl.1 h2 hcX⟩
  · rintro ⟨X, hX, h⟩ h1
    exact h (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 h1).1, fun h2 =>
      (mem_sdiff.1 h1).2 (enlarge_mono (badPairs_union_compl_subset hD hΛ hX) h2)⟩)

/-- If the set of the stage before the filling contains `Λ`, the cascade in a component removes cubes of the component only. -/
theorem compl_keep_union_subset (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) (h : Λ ⊆ keep D S) (hX : X ∈ touchComponents Λᶜ) :
    (keep D (S ∪ Xᶜ))ᶜ ⊆ X := by
  intro c hc
  have hcΛ : c ∉ Λ := fun h1 => (mem_compl_keep_iff hD hΛ).2 ⟨X, hX, mem_compl.1 hc⟩ (h h1)
  by_cases h1 : c ∈ S ∪ Xᶜ
  · obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 (not_not.1 fun h2 => mem_compl.1 hc (mem_sdiff.2 ⟨h1, h2⟩))
    obtain ⟨p, hp, h2, h3⟩ := mem_badPairs.1 hd
    -- the cube `d` is not in `Λ`, and it lies in the component
    have hdΛ : d ∉ Λ := fun h4 => (mem_sdiff.1 (h h4)).2 (subset_enlarge _ (badPairs_union_compl_subset hD hΛ hX hd))
    refine mem_of_touch hX ?_ hcΛ hdc
    rcases ((badPairs_cond_iff hD hΛ hX hp).1 h2).2 with ⟨h4, -⟩ | ⟨h4, -⟩
    · rcases h3 with rfl | rfl
      exacts [h4, mem_of_touch hX h4 hdΛ (hD p hp)]
    · rcases h3 with rfl | rfl
      exacts [mem_of_touch hX h4 hdΛ (hD p hp).symm, h4]
  · exact not_not.1 fun h2 => h1 (mem_union_right _ (mem_compl.2 h2))

theorem notMem_fill {T : Finset (Fin 4 → ZMod m)} :
    c ∉ fill w T ↔ c ∉ T ∨ ∃ q ∉ T, IsSmall w (component Tᶜ q) ∧ c ∈ hull (component Tᶜ q) := by
  simp only [fill, mem_sdiff, mem_biUnion, mem_filter, mem_components, mem_compl, not_and_or, not_not]
  constructor
  · rintro (h | ⟨_, ⟨⟨q, hq, rfl⟩, h1⟩, h2⟩)
    exacts [Or.inl h, Or.inr ⟨q, hq, h1, h2⟩]
  · rintro (h | ⟨q, hq, h1, h2⟩)
    exacts [Or.inl h, Or.inr ⟨_, ⟨⟨q, hq, rfl⟩, h1⟩, h2⟩]

/-- The connected components of the complement are those of the cascades in the components. -/
theorem component_compl_keep (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) (H : ∀ X ∈ touchComponents Λᶜ, (keep D (S ∪ Xᶜ))ᶜ ⊆ X)
    (hX : X ∈ touchComponents Λᶜ) (hc : c ∉ keep D (S ∪ Xᶜ)) : component (keep D S)ᶜ c = component (keep D (S ∪ Xᶜ))ᶜ c := by
  have hsub : (keep D (S ∪ Xᶜ))ᶜ ⊆ (keep D S)ᶜ := fun d hd => mem_compl.2 ((mem_compl_keep_iff hD hΛ).2 ⟨X, hX, mem_compl.1 hd⟩)
  have key : ∀ d, Linked (keep D S)ᶜ c d → d ∉ keep D (S ∪ Xᶜ) ∧ Linked (keep D (S ∪ Xᶜ))ᶜ c d := fun d h => by
    induction h with
    | refl => exact ⟨hc, Relation.ReflTransGen.refl⟩
    | @tail u v _ huv ih =>
      obtain ⟨Y, hY, hv⟩ := (mem_compl_keep_iff hD hΛ).1 (mem_compl.1 huv.2.2)
      have hvY := H Y hY (mem_compl.2 hv)
      have huX := H X hX (mem_compl.2 ih.1)
      have hXY : X = Y := by_contra fun hne => not_touch_of_mem_touchComponents hX hY hne huX hvY (touch_of_adj huv.1)
      subst hXY
      exact ⟨hv, ih.2.tail ⟨huv.1, mem_compl.2 ih.1, mem_compl.2 hv⟩⟩
  ext d
  rw [mem_component, mem_component]
  exact ⟨fun h => ⟨mem_compl.2 (key d h.2).1, (key d h.2).2⟩, fun h => ⟨hsub h.1, h.2.mono hsub⟩⟩

/-- **The complement after a stage is the union of the complements after the stage in the components.** -/
theorem notMem_cascadeStep_iff (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S) (H : ∀ X ∈ touchComponents Λᶜ, (keep D (S ∪ Xᶜ))ᶜ ⊆ X) :
    c ∉ cascadeStep w (badPairs D) S ↔ ∃ X ∈ touchComponents Λᶜ, c ∉ cascadeStep w (badPairs D) (S ∪ Xᶜ) := by
  simp only [cascadeStep, notMem_fill]
  constructor
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · obtain ⟨X, hX, h1⟩ := (mem_compl_keep_iff hD hΛ).1 h
      exact ⟨X, hX, Or.inl h1⟩
    · obtain ⟨X, hX, h3⟩ := (mem_compl_keep_iff hD hΛ).1 hq
      have e := component_compl_keep hD hΛ H hX h3
      exact ⟨X, hX, Or.inr ⟨q, h3, e ▸ h1, e ▸ h2⟩⟩
  · rintro ⟨X, hX, h | ⟨q, hq, h1, h2⟩⟩
    · exact Or.inl ((mem_compl_keep_iff hD hΛ).2 ⟨X, hX, h⟩)
    · have e := component_compl_keep hD hΛ H hX hq
      exact Or.inr ⟨q, (mem_compl_keep_iff hD hΛ).2 ⟨X, hX, hq⟩, e.symm ▸ h1, e.symm ▸ h2⟩

/-- **A stage of the cascade component by component** (Core, the proof of `lem:region-components`): if the stage keeps `Λ`, or if each stage in a component
removes cubes of the component only, both hold, and the stage in a component is the stage, with the complement of the component. -/
theorem cascadeStep_union_compl (hD : ∀ p ∈ D, Touch p.1 p.2) (hΛ : Λ ⊆ S)
    (h : Λ ⊆ cascadeStep w (badPairs D) S ∨ ∀ X ∈ touchComponents Λᶜ, Xᶜ ⊆ cascadeStep w (badPairs D) (S ∪ Xᶜ)) :
    Λ ⊆ cascadeStep w (badPairs D) S ∧
      ∀ X ∈ touchComponents Λᶜ, cascadeStep w (badPairs D) (S ∪ Xᶜ) = cascadeStep w (badPairs D) S ∪ Xᶜ := by
  have H : ∀ X ∈ touchComponents Λᶜ, (keep D (S ∪ Xᶜ))ᶜ ⊆ X := fun X hX => by
    rcases h with h | h
    · exact compl_keep_union_subset hD hΛ (h.trans (fill_subset _ _)) hX
    · exact fun c hc => not_not.1 fun h1 => mem_compl.1 hc (fill_subset _ _ (h X hX (mem_compl.2 h1)))
  have HX : ∀ X ∈ touchComponents Λᶜ, ∀ c, c ∉ cascadeStep w (badPairs D) (S ∪ Xᶜ) → c ∈ X := fun X hX c hc => by
    rcases h with h | h
    · have hcΛ : c ∉ Λ := fun h1 => (notMem_cascadeStep_iff hD hΛ H).2 ⟨X, hX, hc⟩ (h h1)
      rw [cascadeStep, notMem_fill] at hc
      rcases hc with hc | ⟨q, hq, h1, h2⟩
      · exact H X hX (mem_compl.2 hc)
      · -- the hull of a component of the complement is connected and lies in the complement of `Λ`
        have hqX := H X hX (mem_compl.2 hq)
        have hhull : ∀ d ∈ hull (component (keep D (S ∪ Xᶜ))ᶜ q), d ∉ Λ := fun d hd hdΛ =>
          (notMem_cascadeStep_iff hD hΛ H).2 ⟨X, hX, by rw [cascadeStep, notMem_fill]; exact Or.inr ⟨q, hq, h1, hd⟩⟩ (h hdΛ)
        have hl : Linked (hull (component (keep D (S ∪ Xᶜ))ᶜ q)) q c := CubeSystem.linked_box (subset_hull _ (self_mem_component (mem_compl.2 hq))) h2
        have key : ∀ d, Linked (hull (component (keep D (S ∪ Xᶜ))ᶜ q)) q d → d ∈ X := fun d hd => by
          induction hd with
          | refl => exact hqX
          | tail _ huv ih => exact mem_of_touch hX ih (hhull _ huv.2.2) (touch_of_adj huv.1)
        exact key c hl
    · exact not_not.1 fun h1 => hc (h X hX (mem_compl.2 h1))
  refine ⟨fun c hc => not_not.1 fun h1 => ?_, fun X hX => ?_⟩
  · obtain ⟨X, hX, h2⟩ := (notMem_cascadeStep_iff hD hΛ H).1 h1
    exact mem_compl.1 (subset_of_mem_touchComponents hX (HX X hX c h2)) hc
  · ext c
    rw [mem_union, mem_compl]
    constructor
    · refine fun h1 => or_iff_not_imp_right.2 fun hcX => not_not.1 fun h2 => ?_
      obtain ⟨Y, hY, h3⟩ := (notMem_cascadeStep_iff hD hΛ H).1 h2
      have hXY : X = Y := by_contra fun hne => disjoint_left.1 (disjoint_of_mem_touchComponents hX hY hne) (not_not.1 hcX) (HX Y hY c h3)
      subst hXY
      exact h3 h1
    · rintro (h1 | h1)
      · exact not_not.1 fun h2 => (notMem_cascadeStep_iff hD hΛ H).2 ⟨X, hX, h2⟩ h1
      · exact not_not.1 fun h2 => h1 (HX X hX c h2)

/-- **The final value of the cascade component by component** (Core, `lem:region-components`): it is `Λ` if and only if `Λ` lies in the start and, for every
component `𝒳` of the complement of `Λ`, the cascade started from the start and the complement of `𝒳` ends at the complement of `𝒳`. -/
theorem cascadeLimit_eq_iff (hD : ∀ p ∈ D, Touch p.1 p.2) : cascadeLimit w (badPairs D) S = Λ ↔
    Λ ⊆ S ∧ ∀ X ∈ touchComponents Λᶜ, cascadeLimit w (badPairs D) (S ∪ Xᶜ) = Xᶜ := by
  have key : Λ ⊆ S → ((∀ i, Λ ⊆ cascade w (badPairs D) S i) ∨ ∀ i, ∀ X ∈ touchComponents Λᶜ, Xᶜ ⊆ cascade w (badPairs D) (S ∪ Xᶜ) i) →
      ∀ i, Λ ⊆ cascade w (badPairs D) S i ∧ ∀ X ∈ touchComponents Λᶜ, cascade w (badPairs D) (S ∪ Xᶜ) i = cascade w (badPairs D) S i ∪ Xᶜ := by
    intro hΛ h i
    induction i with
    | zero => exact ⟨hΛ, fun X _ => rfl⟩
    | succ i ih =>
      have h1 := cascadeStep_union_compl (w := w) hD ih.1 (h.imp (fun h2 => cascade_succ (w := w) (bad := badPairs D) (Λ0 := S) i ▸ h2 (i + 1))
        fun h2 X hX => by
          have h3 := h2 (i + 1) X hX
          rwa [cascade_succ, ih.2 X hX] at h3)
      rw [cascade_succ]
      refine ⟨h1.1, fun X hX => ?_⟩
      rw [cascade_succ, ih.2 X hX, h1.2 X hX]
  constructor
  · intro h
    have hi : ∀ i, Λ ⊆ cascade w (badPairs D) S i := fun i => h ▸ cascadeLimit_subset_cascade i
    refine ⟨hi 0, fun X hX => ?_⟩
    have h1 := (key (hi 0) (Or.inl hi) (Fintype.card (Fin 4 → ZMod m))).2 X hX
    rw [cascadeLimit, h1, ← cascadeLimit, h, union_eq_right]
    exact fun c hc => mem_compl.2 fun h2 => mem_compl.1 (subset_of_mem_touchComponents hX h2) hc
  · rintro ⟨hΛ, h⟩
    have h1 := key hΛ (Or.inr fun i X hX => (h X hX).symm.subset.trans (cascadeLimit_subset_cascade i)) (Fintype.card (Fin 4 → ZMod m))
    refine subset_antisymm (fun c hc => not_not.1 fun h2 => ?_) h1.1
    obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents h2
    have h3 := h1.2 X hX
    rw [← cascadeLimit, ← cascadeLimit, h X hX] at h3
    exact mem_compl.1 (h3.symm ▸ mem_union_left _ hc : c ∈ Xᶜ) hcX

end Cubes

namespace CubeSystem

open Cubes CubeGrid

open scoped ENNReal

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω : Finset (C.r (n + 1) hk).Idx} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {F F' : Finset (Fin 4 × Site (C.cellNum n))} {X : Finset (C.r (n + 1) hk).Idx} {t : ℝ≥0∞} {a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}

/-- The cubes of `𝗋_{n+1}` of the two ends of a bond of `T^{(n)}`. -/
def bondCubes (hk : n < C.k) (b : Fin 4 × Site (C.cellNum n)) : (C.r (n + 1) hk).Idx × (C.r (n + 1) hk).Idx :=
  ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2), (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)))

theorem touch_bondCubes (b : Fin 4 × Site (C.cellNum n)) : Touch (bondCubes hk b).1 (bondCubes hk b).2 := by
  refine near_of_dinf_le_mul_side ?_
  rw [one_mul]
  exact ((C.cells n hk.le).dinf_centre_add_unit_le b.2 b.1).trans (Nat.le_of_dvd (C.r (n + 1) hk).side_pos
    ((C.cells_side_dvd_pi_succ hk).trans (C.pi_side_dvd_r hk)))

/-- The cubes which a stage of the cascade removes, by the cubes of the ends of the failing bonds. -/
theorem badOf_eq_badPairs (S : Finset (C.r (n + 1) hk).Idx) :
    C.badOf hk Ω F S = badPairs ((C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω) ∩ F).image (bondCubes hk)) S := by
  ext c
  rw [badOf, Scales.mem_endCubes, mem_badPairs]
  simp only [mem_inter, mem_bondsAtBoundary, Scales.mem_bondsMeeting, Scales.mem_bondsWithin, mem_unionSites, mem_image, bondCubes]
  constructor
  · rintro ⟨b, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨_, ⟨b, ⟨h1, h4⟩, rfl⟩, ⟨h2, h3⟩, h5.imp Eq.symm Eq.symm⟩
  · rintro ⟨_, ⟨b, ⟨h1, h4⟩, rfl⟩, ⟨h2, h3⟩, h5⟩
    exact ⟨b, ⟨⟨h1, h2, h3⟩, h4⟩, h5.imp Eq.symm Eq.symm⟩

/-- **`lem:region-components`**: the region of a step is `Λ` if and only if `Λ` lies in `Λ^{(0)}` and, for every component `𝒳` of its complement, the
cascade started from `Λ^{(0)}` and the complement of `𝒳` ends at the complement of `𝒳`. -/
theorem cascadeRegion_eq_iff_components : C.cascadeRegion hk Ω R F = Λ ↔ Λ ⊆ C.cascadeStart hk Ω R ∧
    ∀ X ∈ touchComponents Λᶜ, cascadeLimit 100 (C.badOf hk Ω F) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ := by
  rw [cascadeRegion, show C.badOf hk Ω F = _ from funext badOf_eq_badPairs]
  refine cascadeLimit_eq_iff fun p hp => ?_
  obtain ⟨b, -, rfl⟩ := mem_image.1 hp
  exact touch_bondCubes b

open Classical in
/-- **The factor of a component `𝒳` in the indicator of the region**: one if the cascade started from `Λ^{(0)}` and the complement of `𝒳` ends at the
complement of `𝒳`. -/
def componentIndicator (hk : n < C.k) (Ω : Finset (C.r (n + 1) hk).Idx) (R : Finset (C.s (n + 1) hk).Idx) (t : ℝ≥0∞) (X : Finset (C.r (n + 1) hk).Idx)
    (a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞) : ℝ :=
  if cascadeLimit 100 (C.badOf hk Ω (failingBonds a t)) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ then 1 else 0

/-- **The indicator of the region is a product over the components** (Core, after `lem:region-components`), where `Λ` lies in the start of the cascade. -/
theorem regionIndicator_eq_prod (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    C.regionIndicator hk Ω R t Λ a = ∏ X ∈ touchComponents Λᶜ, componentIndicator hk Ω R t X a := by
  classical
  simp only [regionIndicator, componentIndicator]
  by_cases h : C.cascadeRegion hk Ω R (failingBonds a t) = Λ
  · rw [ite_eq_left h]
    exact (prod_eq_one fun X hX => ite_eq_left ((cascadeRegion_eq_iff_components.1 h).2 X hX)).symm
  · rw [ite_eq_right h]
    obtain ⟨X, hX, h2⟩ : ∃ X ∈ touchComponents Λᶜ, ¬cascadeLimit 100 (C.badOf hk Ω (failingBonds a t)) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ :=
      by_contra fun h1 => h (cascadeRegion_eq_iff_components.2 ⟨hΛ, fun X hX => not_not.1 fun h2 => h1 ⟨X, hX, h2⟩⟩)
    exact (prod_eq_zero hX (ite_eq_right h2)).symm

theorem componentIndicator_nonneg : 0 ≤ componentIndicator hk Ω R t X a := by
  unfold componentIndicator
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem componentIndicator_le_one : componentIndicator hk Ω R t X a ≤ 1 := by
  unfold componentIndicator
  split_ifs
  exacts [le_rfl, zero_le_one]

/-- **The factor of a component reads the field at the bonds of `𝖻^*(Ω_{n+1})` with an end in the component only** (Core, `lem:region-components`, the
last statement). -/
theorem componentIndicator_congr (h : ∀ b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω),
    b ∈ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites X) → a b = a' b) : componentIndicator hk Ω R t X a = componentIndicator hk Ω R t X a' := by
  have key : ∀ a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞, (∀ b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω),
      b ∈ C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites X) → a b = a' b) →
      cascadeLimit 100 (C.badOf hk Ω (failingBonds a t)) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ →
        cascadeLimit 100 (C.badOf hk Ω (failingBonds a' t)) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ := fun a a' h h1 => by
    refine Eq.trans (cascadeLimit_congr fun i => badOf_congr fun b hb => ?_).symm h1
    obtain ⟨hb1, -, hb3⟩ := mem_bondsAtBoundary.1 hb
    rw [mem_failingBonds, mem_failingBonds, h b hb1 ?_]
    -- a bond without an end in the component has both ends in the set of the stage
    by_contra h2
    have h3 : Xᶜ ⊆ _ := h1.symm.subset.trans (cascadeLimit_subset_cascade i)
    refine hb3 (Scales.mem_bondsWithin.2 ⟨unionSites_mono h3 (mem_unionSites.2 (mem_compl.2 fun h4 => h2 (Scales.mem_bondsMeeting.2 (Or.inl
      (mem_unionSites.2 h4))))), unionSites_mono h3 (mem_unionSites.2 (mem_compl.2 fun h4 => h2 (Scales.mem_bondsMeeting.2 (Or.inr
      (mem_unionSites.2 h4)))))⟩)
  exact ite_congr (propext ⟨key a a' h, key a' a fun b h1 h2 => (h b h1 h2).symm⟩) (fun _ => rfl) fun _ => rfl

/-- The factor of a component is a Borel function, for magnitudes which are. -/
theorem measurable_componentIndicator {α : Type*} [MeasurableSpace α] {a : α → Fin 4 × Site (C.cellNum n) → ℝ≥0∞} (ha : ∀ b, Measurable fun x => a x b) :
    Measurable fun x => componentIndicator hk Ω R t X (a x) :=
  Measurable.ite (measurable_failingBonds ha t (Set.toFinite {F | cascadeLimit 100 (C.badOf hk Ω F) (C.cascadeStart hk Ω R ∪ Xᶜ) = Xᶜ}).measurableSet)
    measurable_const measurable_const

end CubeSystem

end WilsonLoop

end CoreLean

end
