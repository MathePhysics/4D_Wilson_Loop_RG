module

public import CoreLean.WilsonLoop.Core.BoundaryChangeRegion
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.TouchComponents

/-!
# The region of small fields of a step, component by component

The region `Λ_{n+1}` of a step is formed by a cascade on the whole torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`(vi)).  `lem:region-components` says
that the condition `Λ_{n+1} = Λ`, for a union `Λ` of cubes of `𝗋_{n+1}`, is a condition on each
component `𝒳` of the complement of `Λ`: the cascade read on the complements,
`Z^{(i)} = 𝕋 \ Λ^{(i)}`, and started from `Z^{(0)} ∩ 𝒳`, ends at `𝒳`.  So the indicator of
`Λ_{n+1} = Λ` is a product of a condition on the label and of one function of the outer field for
each component.

The proof is about the cubes of one grid: a stage of the cascade adds to `Z` the cubes which touch
an end of a failing pair of touching cubes with one end in `Z` (`Cubes.boundaryCubes`), then the
hulls of the small connected components, and both respect the parts of a union which are closed
under touching (`Cubes.IsTouchClosed`).

## Main definitions

* `CoreLean.WilsonLoop.Cubes.boundaryCubes E Λ'`: the cubes which the cascade removes at the region
  `Λ'`, for the sets `E` of the cubes which contain the ends of a failing bond.
* `CoreLean.WilsonLoop.CubeSystem.pieceRegion`: the final value of the iteration in a union `𝒳`,
  read on the complements.

## Main statements

* `Cubes.cascadeLimit_eq_compl_iff`: for a family of touch-closed parts which cover `U`, the cascade
  ends at the complement of `U` iff its start contains it and the iteration in each part ends at the
  part.
* `CubeSystem.cascadeRegion_eq_iff_touchComponents`, `CubeSystem.cascadeRegion_eq_iff_of_parts`:
  `lem:region-components`, for the components and for any division into touch-closed parts.
* `CubeSystem.pieceRegion_eq_iff_of_agree`: the last clause of `lem:region-components`, the
  dependence on `Ω_{n+1}`, `𝖱` and the field near `𝒳`.

## Implementation notes

* **The dependence.**  The Core says that whether the iteration in `𝒳` ends at `𝒳` depends on
  `Ω_{n+1}` and `𝖱` in `𝒳^∼`.  The set `Z^{(0)} ∩ 𝒳` contains the cubes of `𝒳` in the two layers
  about the complement of `Ω_{n+1}`, which may come from cubes in the second layer about `𝒳`; these
  are excluded by the first condition of the lemma, `Z^{(0)} ⊆ ⋃ 𝒳_k`.  So the clause is stated
  under what this condition says near `𝒳`: `Z^{(0)} ∩ 𝒳^∼ ⊆ 𝒳`.
  Without it the clause is false; the source point is filed as
  `MathePhysics/4D_Wilson_Loop_RG#48`.

## References

* Core, `lem:region-components`, `lem:region-cascade`, `def:step-regions`(vi).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The cascade of a set of failing pairs of cubes -/

namespace Cubes

variable {m : ℕ} [NeZero m] {E : Finset (Finset (Fin 4 → ZMod m))}
  {X U A Z : Finset (Fin 4 → ZMod m)} {w : ℕ}

open Classical in
/-- **The cubes removed by a stage of the cascade** at the region `Λ'`, for a family `E` of sets of
cubes, the sets of the cubes which contain the ends of a failing bond: the cubes of the sets of `E`
which have a cube in `Λ'^∼` and a cube outside `Λ'`. -/
def boundaryCubes (E : Finset (Finset (Fin 4 → ZMod m))) (Λ' : Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  (E.filter fun s ↦ (∃ e ∈ s, e ∈ enlarge Λ') ∧ ∃ e ∈ s, e ∉ Λ').biUnion id

theorem mem_boundaryCubes {Λ' : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m} :
    c ∈ boundaryCubes E Λ' ↔ ∃ s ∈ E, c ∈ s ∧ (∃ e ∈ s, e ∈ enlarge Λ') ∧ ∃ e ∈ s, e ∉ Λ' := by
  simp only [boundaryCubes, mem_biUnion, mem_filter, id]
  tauto

/-- The complement of a region after a stage of the cascade, before the filling. -/
private def reached (E : Finset (Finset (Fin 4 → ZMod m))) (Z : Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  Z ∪ enlarge (boundaryCubes E Zᶜ)

/-- A union with the hulls of its small components. -/
private noncomputable def filled (w : ℕ) (A : Finset (Fin 4 → ZMod m)) :
    Finset (Fin 4 → ZMod m) :=
  open Classical in A ∪ ((components A).filter (IsSmall w)).biUnion hull

private theorem compl_cascadeStep (Λ' : Finset (Fin 4 → ZMod m)) :
    (cascadeStep w (boundaryCubes E) Λ')ᶜ = filled w (reached E Λ'ᶜ) := by
  have h : (Λ' \ enlarge (boundaryCubes E Λ'))ᶜ = reached E Λ'ᶜ := by
    rw [reached, compl_compl, compl_sdiff, himp_eq, sup_comm]
  rw [cascadeStep, fill, compl_sdiff, himp_eq, sup_comm, h, filled]

/-- The cubes of a failing pair with a cube outside `Λ'`, one of which touches a cube of `Λ'`. -/
private theorem mem_reached_of_mem {s : Finset (Fin 4 → ZMod m)} (hs : s ∈ E)
    {c e : Fin 4 → ZMod m} (hc : c ∈ s) (he : e ∈ s) (heZ : e ∈ Z) : c ∈ reached E Z := by
  by_cases hcZ : c ∈ Z
  · exact mem_union_left _ hcZ
  · exact mem_union_right _ (subset_enlarge _ (mem_boundaryCubes.2
      ⟨s, hs, hc, ⟨c, hc, subset_enlarge _ (mem_compl.2 hcZ)⟩, e, he, by simpa using heZ⟩))

variable (hE : ∀ s ∈ E, (touchGraph m).IsClique (s : Set (Fin 4 → ZMod m)))

include hE in
private theorem reached_inter (hX : IsTouchClosed X U) (hU : reached E Z ⊆ U) :
    reached E (Z ∩ X) = reached E Z ∩ X := by
  have hZ : Z ⊆ U := subset_union_left.trans hU
  ext P
  constructor
  · intro hP
    rcases mem_union.1 hP with hP | hP
    · exact mem_inter.2 ⟨mem_union_left _ (mem_inter.1 hP).1, (mem_inter.1 hP).2⟩
    obtain ⟨Q, hQ, hQP⟩ := mem_enlarge.1 hP
    obtain ⟨s, hs, hQs, -, e, hes, he⟩ := mem_boundaryCubes.1 hQ
    rw [mem_compl, not_not, mem_inter] at he
    have hQX : Q ∈ X := hX.mem_of_touch he.2 (hU (mem_reached_of_mem hs hQs hes he.1))
      (isClique_touchGraph_iff.1 (hE s hs) e hes Q hQs)
    have hPr : P ∈ reached E Z := by
      by_cases hPZ : P ∈ Z
      · exact mem_union_left _ hPZ
      · exact mem_union_right _ (mem_enlarge.2 ⟨Q, mem_boundaryCubes.2 ⟨s, hs, hQs,
          ⟨Q, hQs, mem_enlarge.2 ⟨P, mem_compl.2 hPZ, hQP.symm⟩⟩, e, hes, by simpa using he.1⟩,
          hQP⟩)
    exact mem_inter.2 ⟨hPr, hX.mem_of_touch hQX (hU hPr) hQP⟩
  · intro hP
    obtain ⟨hP, hPX⟩ := mem_inter.1 hP
    rcases mem_union.1 hP with hPZ | hPe
    · exact mem_union_left _ (mem_inter.2 ⟨hPZ, hPX⟩)
    obtain ⟨Q, hQ, hQP⟩ := mem_enlarge.1 hPe
    obtain ⟨s, hs, hQs, ⟨e', he's, he'⟩, e, hes, he⟩ := mem_boundaryCubes.1 hQ
    rw [mem_compl, not_not] at he
    have hQX : Q ∈ X :=
      hX.mem_of_touch hPX (hU (mem_reached_of_mem hs hQs hes he)) hQP.symm
    have heX : e ∈ X :=
      hX.mem_of_touch hQX (hZ he) (isClique_touchGraph_iff.1 (hE s hs) Q hQs e hes)
    refine mem_union_right _ (mem_enlarge.2 ⟨Q, mem_boundaryCubes.2 ⟨s, hs, hQs, ⟨e', he's, ?_⟩,
      e, hes, by simpa using ⟨he, heX⟩⟩, hQP⟩)
    exact enlarge_mono (compl_subset_compl.2 inter_subset_left) he'

private theorem mem_filled {c : Fin 4 → ZMod m} :
    c ∈ filled w A ↔ c ∈ A ∨ ∃ q ∈ A, IsSmall w (component A q) ∧ c ∈ hull (component A q) := by
  classical
  simp only [filled, mem_union, mem_biUnion, mem_filter, mem_components]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hs⟩, hc⟩
    exact ⟨q, hq, hs, hc⟩
  · rintro ⟨q, hq, hs, hc⟩
    exact ⟨_, ⟨⟨q, hq, rfl⟩, hs⟩, hc⟩

private theorem hull_subset_filled {q : Fin 4 → ZMod m} (hq : q ∈ A)
    (hs : IsSmall w (component A q)) : hull (component A q) ⊆ filled w A :=
  fun _ hc ↦ mem_filled.2 (Or.inr ⟨q, hq, hs, hc⟩)

private theorem filled_inter (hX : IsTouchClosed X U) (hU : filled w A ⊆ U) :
    filled w (A ∩ X) = filled w A ∩ X := by
  have hA : A ⊆ U := subset_union_left.trans hU
  have hh : ∀ q ∈ A, IsSmall w (component A q) → ∀ c ∈ hull (component A q), c ∈ X →
      q ∈ X := fun q hq hs c hc hcX ↦
    hX.box_subset ((hull_subset_filled hq hs).trans hU) hcX hc
      (subset_hull _ (self_mem_component hq))
  ext c
  rw [mem_inter, mem_filled, mem_filled]
  constructor
  · rintro (hc | ⟨q, hq, hs, hc⟩)
    · exact ⟨Or.inl (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩
    · rw [hX.component_inter hA hq] at hs hc
      obtain ⟨hqA, hqX⟩ := mem_inter.1 hq
      exact ⟨Or.inr ⟨q, hqA, hs, hc⟩, hX.box_subset ((hull_subset_filled hqA hs).trans hU) hqX
        (subset_hull _ (self_mem_component hqA)) hc⟩
  · rintro ⟨hc | ⟨q, hq, hs, hc⟩, hcX⟩
    · exact Or.inl (mem_inter.2 ⟨hc, hcX⟩)
    · have hq' : q ∈ A ∩ X := mem_inter.2 ⟨hq, hh q hq hs c hc hcX⟩
      exact Or.inr ⟨q, hq', by rwa [hX.component_inter hA hq'], by rwa [hX.component_inter hA hq']⟩

include hE in
/-- A stage of the cascade, read on the complements, respects the touch-closed parts of a union
which contains its result. -/
private theorem compl_cascadeStep_inter (hX : IsTouchClosed X U)
    (hU : (cascadeStep w (boundaryCubes E) Zᶜ)ᶜ ⊆ U) :
    (cascadeStep w (boundaryCubes E) (Z ∩ X)ᶜ)ᶜ = (cascadeStep w (boundaryCubes E) Zᶜ)ᶜ ∩ X := by
  rw [compl_cascadeStep, compl_compl] at hU ⊢
  rw [compl_cascadeStep, compl_compl, reached_inter hE hX (subset_union_left.trans hU),
    filled_inter hX hU]

include hE in
/-- If a stage of the cascade keeps its complement in each part, it does so for the whole. -/
private theorem compl_cascadeStep_subset (hZ : Z ⊆ U) {𝒳 : Finset (Finset (Fin 4 → ZMod m))}
    (h𝒳 : ∀ X ∈ 𝒳, IsTouchClosed X U) (hcov : ∀ c ∈ U, ∃ X ∈ 𝒳, c ∈ X)
    (h : ∀ X ∈ 𝒳, (cascadeStep w (boundaryCubes E) (Z ∩ X)ᶜ)ᶜ ⊆ X) :
    (cascadeStep w (boundaryCubes E) Zᶜ)ᶜ ⊆ U := by
  simp only [compl_cascadeStep, compl_compl] at h ⊢
  have hr : reached E Z ⊆ U := by
    refine union_subset hZ fun P hP ↦ ?_
    obtain ⟨Q, hQ, hQP⟩ := mem_enlarge.1 hP
    obtain ⟨s, hs, hQs, ⟨e', he's, he'⟩, e, hes, he⟩ := mem_boundaryCubes.1 hQ
    rw [mem_compl, not_not] at he
    obtain ⟨X, hX, heX⟩ := hcov e (hZ he)
    refine (h𝒳 X hX).subset (h X hX (subset_union_left (mem_union_right _
      (mem_enlarge.2 ⟨Q, mem_boundaryCubes.2 ⟨s, hs, hQs, ⟨e', he's, ?_⟩, e, hes, ?_⟩, hQP⟩))))
    · exact enlarge_mono (compl_subset_compl.2 inter_subset_left) he'
    · simpa using ⟨he, heX⟩
  intro c hc
  rcases mem_filled.1 hc with hc | ⟨q, hq, hs, hc⟩
  · exact hr hc
  obtain ⟨X, hX, hqX⟩ := hcov q (hr hq)
  have hq' : q ∈ reached E Z ∩ X := mem_inter.2 ⟨hq, hqX⟩
  refine (h𝒳 X hX).subset (h X hX ?_)
  rw [reached_inter hE (h𝒳 X hX) hr]
  refine hull_subset_filled hq' ?_ ?_ <;> rwa [(h𝒳 X hX).component_inter hr hq']

include hE in
/-- **The cascade in a touch-closed part**: if the complement of the final value of a cascade lies
in `U`, then the complements of the sets of the cascade started from `Z ∩ X` are the parts in `X` of
those of the cascade. -/
theorem compl_cascade_inter (hX : IsTouchClosed X U)
    (hU : (cascadeLimit w (boundaryCubes E) Zᶜ)ᶜ ⊆ U) (i : ℕ) :
    (cascade w (boundaryCubes E) (Z ∩ X)ᶜ i)ᶜ = (cascade w (boundaryCubes E) Zᶜ i)ᶜ ∩ X := by
  induction i with
  | zero => simp [cascade]
  | succ i ih =>
    have h := compl_cascadeStep_inter (w := w) hE (Z := (cascade w (boundaryCubes E) Zᶜ i)ᶜ) hX (by
      rw [compl_compl, ← cascade_succ]
      exact (compl_subset_compl.2 (cascadeLimit_subset_cascade _)).trans hU)
    rw [cascade_succ, cascade_succ, ← compl_compl (cascade w (boundaryCubes E) (Z ∩ X)ᶜ i), ih, h,
      compl_compl]

include hE in
/-- **The cascade part by part** (Core, `lem:region-components`): for a family of touch-closed parts
which cover `U`, the cascade started from `𝕋 \ Z` ends at `𝕋 \ U` if and only if `Z ⊆ U` and, for
every part `X`, the cascade started from `𝕋 \ (Z ∩ X)` ends at `𝕋 \ X`. -/
theorem cascadeLimit_eq_compl_iff {𝒳 : Finset (Finset (Fin 4 → ZMod m))}
    (h𝒳 : ∀ X ∈ 𝒳, IsTouchClosed X U) (hcov : ∀ c ∈ U, ∃ X ∈ 𝒳, c ∈ X) :
    cascadeLimit w (boundaryCubes E) Zᶜ = Uᶜ ↔
      Z ⊆ U ∧ ∀ X ∈ 𝒳, cascadeLimit w (boundaryCubes E) (Z ∩ X)ᶜ = Xᶜ := by
  constructor
  · intro h
    have hU : (cascadeLimit w (boundaryCubes E) Zᶜ)ᶜ = U := by rw [h, compl_compl]
    refine ⟨?_, fun X hX ↦ compl_injective ?_⟩
    · rw [← hU]
      exact compl_subset_compl.1 (by simpa using cascadeLimit_subset)
    · rw [compl_compl, cascadeLimit, compl_cascade_inter hE (h𝒳 X hX) hU.subset, ← cascadeLimit, hU]
      exact inter_eq_right.2 (h𝒳 X hX).subset
  · rintro ⟨hZ, h⟩
    have key : ∀ i, (cascade w (boundaryCubes E) Zᶜ i)ᶜ ⊆ U ∧ ∀ X ∈ 𝒳,
        (cascade w (boundaryCubes E) (Z ∩ X)ᶜ i)ᶜ = (cascade w (boundaryCubes E) Zᶜ i)ᶜ ∩ X := by
      intro i
      induction i with
      | zero => exact ⟨by simpa [cascade] using hZ, fun X _ ↦ by simp [cascade]⟩
      | succ i ih =>
        have hstep : ∀ X ∈ 𝒳, (cascade w (boundaryCubes E) (Z ∩ X)ᶜ (i + 1))ᶜ =
            (cascadeStep w (boundaryCubes E)
              ((cascade w (boundaryCubes E) Zᶜ i)ᶜ ∩ X)ᶜ)ᶜ := fun X hX ↦ by
          rw [cascade_succ, ← ih.2 X hX, compl_compl]
        have hsub : (cascadeStep w (boundaryCubes E) (cascade w (boundaryCubes E) Zᶜ i)ᶜᶜ)ᶜ ⊆ U :=
          compl_cascadeStep_subset hE ih.1 h𝒳 hcov fun X hX ↦ by
            have hi := compl_subset_compl.2 (cascadeLimit_subset_cascade (w := w)
              (bad := boundaryCubes E) (Λ0 := (Z ∩ X)ᶜ) (i + 1))
            rwa [h X hX, compl_compl, hstep X hX] at hi
        refine ⟨by simpa [cascade_succ] using hsub, fun X hX ↦ ?_⟩
        rw [hstep X hX, compl_cascadeStep_inter hE (h𝒳 X hX) hsub, compl_compl, cascade_succ]
    refine compl_injective ?_
    rw [compl_compl]
    refine Subset.antisymm (key _).1 fun c hc ↦ ?_
    obtain ⟨X, hX, hcX⟩ := hcov c hc
    have h' := (key (Fintype.card (Fin 4 → ZMod m))).2 X hX
    rw [← cascadeLimit, h X hX, compl_compl] at h'
    exact (mem_inter.1 (h'.subset hcX)).1

/-- **The iteration in `X` reads the failing pairs with a cube in `X` only**: if two families have
the same sets with a cube in `X`, one gives the final value `𝕋 \ X` iff the other does. -/
theorem cascadeLimit_boundaryCubes_eq_compl_iff_of_agree {E' : Finset (Finset (Fin 4 → ZMod m))}
    (h : ∀ s, (∃ e ∈ s, e ∈ X) → (s ∈ E ↔ s ∈ E')) {Λ0 : Finset (Fin 4 → ZMod m)} :
    cascadeLimit w (boundaryCubes E) Λ0 = Xᶜ ↔ cascadeLimit w (boundaryCubes E') Λ0 = Xᶜ := by
  have key : ∀ {E E' : Finset (Finset (Fin 4 → ZMod m))},
      (∀ s, (∃ e ∈ s, e ∈ X) → (s ∈ E ↔ s ∈ E')) → cascadeLimit w (boundaryCubes E) Λ0 = Xᶜ →
        cascadeLimit w (boundaryCubes E') Λ0 = Xᶜ := by
    intro E E' h hX
    rw [← hX]
    refine (cascadeLimit_congr fun i ↦ ?_).symm
    ext c
    have hi : ∀ e, e ∉ cascade w (boundaryCubes E) Λ0 i → e ∈ X := fun e he ↦ by
      by_contra heX
      exact he (cascadeLimit_subset_cascade i (hX ▸ mem_compl.2 heX))
    simp only [mem_boundaryCubes]
    exact exists_congr fun s ↦ ⟨fun ⟨hs, hc, h₁, e, he, he'⟩ ↦
        ⟨(h s ⟨e, he, hi e he'⟩).1 hs, hc, h₁, e, he, he'⟩,
      fun ⟨hs, hc, h₁, e, he, he'⟩ ↦ ⟨(h s ⟨e, he, hi e he'⟩).2 hs, hc, h₁, e, he, he'⟩⟩
  exact ⟨key h, key fun s hs ↦ (h s hs).symm⟩

end Cubes

/-! ### The region of a step -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω Ω' : Finset (C.r (ord + 1) hk).Idx}
  {R R' : Finset (C.s (ord + 1) hk).Idx} {F F' : Finset (Fin 4 × Site (C.cellNum ord))}
  {X Λ : Finset (C.r (ord + 1) hk).Idx}

variable (hk) in
/-- The side of the cells of `T^{(n)}` divides that of the cubes of `𝗋_{n+1}`. -/
theorem cells_side_dvd_r_succ :
    (C.cells ord hk.le).side ∣ (C.r (ord + 1) hk).side :=
  (C.cells_side_dvd_pi_succ hk).trans (C.pi_side_dvd_r hk)

/-- A bond of `T^{(n)}` has an end in a union of cubes of `𝗋_{n+1}` iff one of the cubes of its ends
belongs to the union. -/
theorem mem_bondsMeeting_unionSites_iff {b : Fin 4 × Site (C.cellNum ord)} :
    b ∈ C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites X) ↔
      ∃ c ∈ C.endCubes ord hk.le (C.r (ord + 1) hk) {b}, c ∈ X := by
  simp [Scales.mem_bondsMeeting, Scales.mem_endCubes]

/-- **The cubes removed by a stage of the cascade of a step** are those of the general cascade of
sets of cubes, for the cubes which contain the ends of the failing bonds of `𝖻^*(Ω)`. -/
theorem badOf_eq_boundaryCubes :
    C.badOf hk Ω F = boundaryCubes
      ((C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) ∩ F).image fun b ↦
        C.endCubes ord hk.le (C.r (ord + 1) hk) {b}) := by
  have hw : ∀ (b : Fin 4 × Site (C.cellNum ord)) (Λ' : Finset (C.r (ord + 1) hk).Idx),
      b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ') ↔
        ∃ c ∈ C.endCubes ord hk.le (C.r (ord + 1) hk) {b}, c ∉ Λ' := fun b Λ' ↦ by
    simp [Scales.mem_bondsWithin, Scales.mem_endCubes, imp_iff_not_or]
  funext Λ'
  ext c
  have hc : c ∈ C.badOf hk Ω F Λ' ↔ ∃ b ∈ C.bondsAtBoundary hk Ω Λ' ∩ F,
      c ∈ C.endCubes ord hk.le (C.r (ord + 1) hk) {b} := by
    simp only [badOf, Scales.mem_endCubes, mem_singleton, exists_eq_left]
  simp only [hc, mem_boundaryCubes, mem_image, mem_inter, mem_bondsAtBoundary,
    mem_bondsMeeting_unionSites_iff, hw]
  constructor
  · rintro ⟨b, ⟨⟨h₁, h₂, h₃⟩, h₄⟩, h₅⟩
    exact ⟨_, ⟨b, ⟨h₁, h₄⟩, rfl⟩, h₅, h₂, h₃⟩
  · rintro ⟨_, ⟨b, ⟨h₁, h₄⟩, rfl⟩, h₅, h₂, h₃⟩
    exact ⟨b, ⟨⟨h₁, h₂, h₃⟩, h₄⟩, h₅⟩

/-! ### `lem:region-components` -/

variable (C hk Ω R F X) in
/-- **The final value of the iteration in `𝒳`** (Core, `lem:region-components`): the cascade of
`def:step-regions`(vi) read on the complements and started from `Z^{(0)} ∩ 𝒳`, where `Z^{(0)}` is
the complement of the start `Λ^{(0)}` of the cascade. -/
noncomputable def pieceRegion : Finset (C.r (ord + 1) hk).Idx :=
  (cascadeLimit 100 (C.badOf hk Ω F) ((C.cascadeStart hk Ω R)ᶜ ∩ X)ᶜ)ᶜ

/-- The complement `Z^{(0)}` of the start of the cascade is `(𝕋 \ Ω)^{∼2} ∪ 𝖱'^∼`. -/
theorem compl_cascadeStart (Ω : Finset (C.r (ord + 1) hk).Idx) (R : Finset (C.s (ord + 1) hk).Idx) :
    (C.cascadeStart hk Ω R)ᶜ = enlargeIter 2 Ωᶜ ∪
      enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R) := by
  rw [cascadeStart, sdiff_eq_inter_compl, compl_inter, compl_compl, compl_shrink]

/-- **`lem:region-components`, for any division of the complement of `Λ`** into touch-closed parts:
the region of the step is `Λ` if and only if `Z^{(0)}` lies in the complement of `Λ` and the
iteration in each part ends at the part. -/
theorem cascadeRegion_eq_iff_of_parts {𝒳 : Finset (Finset (C.r (ord + 1) hk).Idx)}
    (h𝒳 : ∀ X ∈ 𝒳, IsTouchClosed X Λᶜ) (hcov : ∀ c ∈ Λᶜ, ∃ X ∈ 𝒳, c ∈ X) :
    C.cascadeRegion hk Ω R F = Λ ↔
      (C.cascadeStart hk Ω R)ᶜ ⊆ Λᶜ ∧ ∀ X ∈ 𝒳, C.pieceRegion hk Ω R F X = X := by
  have hE : ∀ s ∈ (C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) ∩ F).image
      fun b ↦ C.endCubes ord hk.le (C.r (ord + 1) hk) {b},
      (touchGraph (C.r (ord + 1) hk).num).IsClique (s : Set (C.r (ord + 1) hk).Idx) := fun s hs ↦ by
    obtain ⟨b, -, rfl⟩ := mem_image.1 hs
    exact isClique_touchGraph_iff.2 fun _ hc _ hc' ↦
      Scales.touch_of_mem_endCubes_singleton (C.cells_side_dvd_r_succ hk) hc hc'
  have h := cascadeLimit_eq_compl_iff (w := 100) (Z := (C.cascadeStart hk Ω R)ᶜ) hE h𝒳 hcov
  rw [compl_compl, compl_compl] at h
  rw [cascadeRegion, badOf_eq_boundaryCubes, h]
  refine and_congr_right fun _ ↦ forall₂_congr fun X _ ↦ ?_
  rw [pieceRegion, badOf_eq_boundaryCubes, compl_eq_comm, eq_comm]

/-- **`lem:region-components`** (Core): for a union `Λ` of cubes of `𝗋_{n+1}` and the components
`𝒳_1, …, 𝒳_m` of the closure of its complement, the maximal unions of its cubes joined by chains of
touching cubes, `Λ_{n+1} = Λ` if and only if `Z^{(0)} ⊆ ⋃_k 𝒳_k` and, for every `k`, the final value
of the iteration in `𝒳_k` is `𝒳_k`. -/
theorem cascadeRegion_eq_iff_touchComponents :
    C.cascadeRegion hk Ω R F = Λ ↔
      (C.cascadeStart hk Ω R)ᶜ ⊆ (touchComponents Λᶜ).biUnion id ∧
        ∀ X ∈ touchComponents Λᶜ, C.pieceRegion hk Ω R F X = X := by
  rw [biUnion_touchComponents]
  exact cascadeRegion_eq_iff_of_parts (fun _ ↦ isTouchClosed_of_mem_touchComponents)
    fun _ ↦ exists_mem_touchComponents

/-- The part of `Z^{(0)}` in `𝒳` is formed from the data in `𝒳^∼`, if `Z^{(0)}` has no cube next
to `𝒳`. -/
private theorem compl_cascadeStart_inter_subset
    (hΩ : ∀ c ∈ enlarge X, c ∈ Ω ↔ c ∈ Ω')
    (hR : ∀ c, parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ enlarge X → (c ∈ R ↔ c ∈ R'))
    (hZ : (C.cascadeStart hk Ω R)ᶜ ∩ enlarge X ⊆ X) :
    (C.cascadeStart hk Ω R)ᶜ ∩ X ⊆ (C.cascadeStart hk Ω' R')ᶜ ∩ X := by
  have hdvd := C.s_side_dvd_r hk
  intro P hP
  obtain ⟨hP, hPX⟩ := mem_inter.1 hP
  refine mem_inter.2 ⟨?_, hPX⟩
  -- a cube of `Z^{(0)}` next to a cube of `𝒳` lies in `𝒳`
  have hstep : ∀ Q ∈ (C.cascadeStart hk Ω R)ᶜ, ∀ Q' ∈ X, Touch Q Q' → Q ∈ X := fun Q hQ Q' hQ' h ↦
    hZ (mem_inter.2 ⟨hQ, mem_enlarge.2 ⟨Q', hQ', h.symm⟩⟩)
  rw [compl_cascadeStart] at hP hstep ⊢
  rcases mem_union.1 hP with hP | hP
  · obtain ⟨Q, hQ, hQP⟩ := mem_enlargeIter.1 hP
    obtain ⟨Q₁, hQQ₁, hQ₁P⟩ := Near.exists_mid (a := 1) (b := 1) hQP
    have hQ₁ : Q₁ ∈ X := hstep Q₁ (mem_union_left _
      (mem_enlargeIter.2 ⟨Q, hQ, hQQ₁.mono one_le_two⟩)) P hPX hQ₁P
    refine mem_union_left _ (mem_enlargeIter.2 ⟨Q, ?_, hQP⟩)
    rw [mem_compl] at hQ ⊢
    exact fun h ↦ hQ ((hΩ Q (mem_enlarge.2 ⟨Q₁, hQ₁, hQQ₁.symm⟩)).2 h)
  · obtain ⟨Q₁, hQ₁, hQ₁P⟩ := mem_enlarge.1 hP
    have hQ₁X : Q₁ ∈ X := hstep Q₁ (mem_union_right _ (subset_enlarge _ hQ₁)) P hPX hQ₁P
    obtain ⟨q, rfl, c, hc, hcq⟩ := mem_meet.1 hQ₁
    refine mem_union_right _ (mem_enlarge.2 ⟨_, mem_meet.2 ⟨q, rfl, c, (hR c ?_).1 hc, hcq⟩, hQ₁P⟩)
    exact mem_enlarge.2 ⟨_, hQ₁X, (Touch.parent hdvd hcq).symm⟩

/-- **The last clause of `lem:region-components`** (Core): whether the iteration in `𝒳` ends at `𝒳`
depends on `Ω_{n+1}` and `𝖱` in `𝒳^∼`, and on the failing bonds of `𝖻^*(Ω_{n+1})` with an end in `𝒳`
(which lies outside `Λ`).

**This departs from the source**, which states the clause without a condition on `Z^{(0)}`; as
stated there it is false (`MathePhysics/4D_Wilson_Loop_RG#48`, and the module docstring).  The
hypotheses `hZ`, `hZ'` say for the two sets of data that no cube of `𝒳^∼` outside `𝒳` lies in
`Z^{(0)}`; the first condition of the lemma, `Z^{(0)} ⊆ ⋃_k 𝒳_k`, implies this. -/
theorem pieceRegion_eq_iff_of_agree
    (hΩ : ∀ c ∈ enlarge X, c ∈ Ω ↔ c ∈ Ω')
    (hR : ∀ c, parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ enlarge X → (c ∈ R ↔ c ∈ R'))
    (hF : ∀ b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω),
      b ∈ C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites X) → (b ∈ F ↔ b ∈ F'))
    (hZ : (C.cascadeStart hk Ω R)ᶜ ∩ enlarge X ⊆ X)
    (hZ' : (C.cascadeStart hk Ω' R')ᶜ ∩ enlarge X ⊆ X) :
    C.pieceRegion hk Ω R F X = X ↔ C.pieceRegion hk Ω' R' F' X = X := by
  have hstart : (C.cascadeStart hk Ω R)ᶜ ∩ X = (C.cascadeStart hk Ω' R')ᶜ ∩ X :=
    Subset.antisymm (compl_cascadeStart_inter_subset hΩ hR hZ)
      (compl_cascadeStart_inter_subset (fun c hc ↦ (hΩ c hc).symm) (fun c hc ↦ (hR c hc).symm) hZ')
  -- the bonds of `𝖻^*` with an end in `𝒳` are the same for the two regions
  have hstar : ∀ {Ω Ω' : Finset (C.r (ord + 1) hk).Idx}, (∀ c ∈ enlarge X, c ∈ Ω ↔ c ∈ Ω') →
      ∀ b, (∃ e ∈ C.endCubes ord hk.le (C.r (ord + 1) hk) {b}, e ∈ X) →
        b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) →
          b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω') := by
    intro Ω Ω' hΩ b ⟨e, he, heX⟩ hb
    refine Scales.mem_stepStarBonds_of_mem_bondsMeeting
      ((isUnion_unionSites Ω).of_dvd (C.cells_side_dvd_r hk)) hb ?_
    obtain ⟨c, hc, hcΩ⟩ := mem_bondsMeeting_unionSites_iff.1 (C.stepStarBonds_subset _ _ _ hb)
    exact mem_bondsMeeting_unionSites_iff.2
      ⟨c, hc, (hΩ c (mem_enlarge.2 ⟨e, heX,
        Scales.touch_of_mem_endCubes_singleton (C.cells_side_dvd_r_succ hk) he hc⟩)).1 hcΩ⟩
  rw [pieceRegion, pieceRegion, hstart, compl_eq_comm, eq_comm, compl_eq_comm (y := X),
    eq_comm (a := Xᶜ) (b := cascadeLimit _ (C.badOf hk Ω' F') _), badOf_eq_boundaryCubes,
    badOf_eq_boundaryCubes]
  refine cascadeLimit_boundaryCubes_eq_compl_iff_of_agree fun s hs ↦ ?_
  simp only [mem_image, mem_inter]
  constructor <;> rintro ⟨b, ⟨hb, hbF⟩, rfl⟩
  · exact ⟨b, ⟨hstar hΩ b hs hb, (hF b hb (mem_bondsMeeting_unionSites_iff.2 hs)).1 hbF⟩, rfl⟩
  · have hb' := hstar (fun c hc ↦ (hΩ c hc).symm) b hs hb
    exact ⟨b, ⟨hb', (hF b hb' (mem_bondsMeeting_unionSites_iff.2 hs)).2 hbF⟩, rfl⟩

end CubeSystem

end WilsonLoop

end CoreLean
