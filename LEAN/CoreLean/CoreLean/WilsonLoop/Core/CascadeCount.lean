module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.RLabelComponents
public import CoreLean.WilsonLoop.Core.TouchConnectedParts
public import CoreLean.WilsonLoop.Core.TouchComponents
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The pieces of the complement of a cascade

The complement of the region `Λ_{n+1}` of a step is made of *pieces*, connected unions of cubes, and of the hulls which the fillings add (Core, the proof of `lem:step-components`).  We
prove for an arbitrary cascade that a component `X` of the complement of its final value is covered by the pieces in `X` and by at most as many sets, each in a cube of side `w`, as there are pieces in `X`; and that `X`
is a piece or the hull of a small piece if it contains only one.

## Main statements

* `Cubes.cascadeLimit_component_cover`: the cover, and the component with one piece.
* `Cubes.IsConn.hull_subset_box`: the hull of a connected set lies in every product of intervals which contains the set.

## Implementation notes

The Core counts the maximal hulls.  We follow the stages instead: a component of a stage is made of components of the stage before, which contain different pieces, and the hull of a component replaces all sets which have been used
for it before.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {w : ℕ} {X Y B C V : Finset (Fin 4 → ZMod m)} {𝒱 : Finset (Finset (Fin 4 → ZMod m))}

/-! ### Hulls -/

theorem IsSmall.hull (h : IsSmall w X) : IsSmall w (hull X) := fun μ ↦ (arcLen_proj_le (subset_refl (Cubes.hull X)) μ).trans (h μ)

/-- The hull of a hull is the hull. -/
theorem hull_hull (X : Finset (Fin 4 → ZMod m)) : hull (hull X) = hull X := by
  rcases (hull X).eq_empty_or_nonempty with h | h
  · have hX : X = ∅ := subset_empty.1 (h ▸ subset_hull X)
    rw [h, ← hX]
    exact hX ▸ h
  · refine (Subset.antisymm (subset_hull (hull X)) ?_).symm
    have hsub : ∀ μ, arc (arcStart (proj X μ)) (arcLen (proj X μ)) ⊆ arc (arcStart (proj (hull X) μ)) (arcLen (proj (hull X) μ)) :=
      arc_subset_of_box_subset h (subset_hull (hull X))
    intro c hc
    refine mem_box.2 fun μ ↦ ?_
    have he := eq_of_subset_of_card_le (hsub μ) (by
      rw [card_arc, card_arc]
      exact min_le_min_right _ (arcLen_proj_le (subset_refl (hull X)) μ))
    rw [he]
    exact mem_box.1 hc μ

/-- **The projections of a connected set of cubes are intervals.** -/
theorem IsConn.arc_subset_proj (hV : IsConn V) (μ : Fin 4) : arc (arcStart (proj V μ)) (arcLen (proj V μ)) ⊆ proj V μ := by
  intro v hv
  by_contra hvP
  set a := arcStart (proj V μ) with ha
  set k := (v - a).val with hk
  have hkl : k < arcLen (proj V μ) := mem_arc.1 hv
  have hva : v = a + (k : ZMod m) := by rw [hk, ZMod.natCast_zmod_val, add_sub_cancel]
  have hPa : ∀ u ∈ proj V μ, (u - a).val < arcLen (proj V μ) := fun u hu ↦ mem_arc.1 (subset_arc_arcStart _ hu)
  -- the set avoids `v`, so it does not go round the torus
  have hlm : arcLen (proj V μ) ≤ m - 1 := by
    refine arcLen_le (a := v + 1) fun u hu ↦ mem_arc.2 ?_
    have h1 : (u - (v + 1)).val < m := ZMod.val_lt _
    have h2 : (u - (v + 1)).val ≠ m - 1 := fun h ↦ by
      have h3 := ZMod.natCast_zmod_val (u - (v + 1))
      rw [h, Nat.cast_sub (NeZero.pos m), ZMod.natCast_self, Nat.cast_one, zero_sub] at h3
      exact hvP ((by linear_combination h3 : v = u) ▸ hu)
    omega
  have hne : ∀ u ∈ proj V μ, (u - a).val ≠ k := fun u hu h ↦ hvP ((by rw [hva, ← h, ZMod.natCast_zmod_val, add_sub_cancel] : v = u) ▸ hu)
  -- a cube before `v` and a cube after it
  obtain ⟨u₁, hu₁, h₁⟩ : ∃ u ∈ proj V μ, (u - a).val < k := by
    by_contra! h
    have := arcLen_le (P := proj V μ) (a := a + ((k + 1 : ℕ) : ZMod m)) (l := arcLen (proj V μ) - (k + 1)) fun u hu ↦ by
      have h1 := h u hu
      have h2 := hne u hu
      refine mem_arc.2 ?_
      rw [show u - (a + ((k + 1 : ℕ) : ZMod m)) = (((u - a).val - (k + 1) : ℕ) : ZMod m) by rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; ring,
        ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]
      have h3 := hPa u hu
      omega
    omega
  obtain ⟨u₂, hu₂, h₂⟩ : ∃ u ∈ proj V μ, k < (u - a).val := by
    by_contra! h
    have := arcLen_le (P := proj V μ) (a := a) (l := k) fun u hu ↦ mem_arc.2 (lt_of_le_of_ne (h u hu) (hne u hu))
    omega
  obtain ⟨c₁, hc₁, rfl⟩ := mem_image.1 hu₁
  obtain ⟨c₂, hc₂, rfl⟩ := mem_image.1 hu₂
  -- a chain between them passes `v`
  have h := hV.isTouchConn.preconnected ⟨c₁, mem_coe.2 hc₁⟩ ⟨c₂, mem_coe.2 hc₂⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ d : (V : Set (Fin 4 → ZMod m)), Relation.ReflTransGen ((touchGraph m).induce (V : Set (Fin 4 → ZMod m))).Adj ⟨c₁, mem_coe.2 hc₁⟩ d → ((d : Fin 4 → ZMod m) μ - a).val < k := by
    intro d hd
    induction hd with
    | refl => exact h₁
    | @tail b d _ hbd ih =>
      have hbP : b.1 μ ∈ proj V μ := mem_image_of_mem (· μ) (mem_coe.1 b.2)
      have hdP : d.1 μ ∈ proj V μ := mem_image_of_mem (· μ) (mem_coe.1 d.2)
      by_contra hd'
      have h1 := hne _ hdP
      have h2 := hPa _ hdP
      have h3 : (b.1 μ - d.1 μ).valMinAbs.natAbs ≤ 1 := near_iff.1 (touchGraph_adj.1 hbd).2 μ
      have h4 := ZMod.coe_valMinAbs (b.1 μ - d.1 μ)
      have hi := ZMod.natCast_zmod_val (b.1 μ - a)
      have hj := ZMod.natCast_zmod_val (d.1 μ - a)
      generalize (b.1 μ - a).val = i at *
      generalize (d.1 μ - a).val = j at *
      generalize (b.1 μ - d.1 μ).valMinAbs = z at *
      have hcast : ∀ p q : ℕ, p < m → q < m → (p : ZMod m) = q → p = q := fun p q hp hq h ↦ by
        rw [← ZMod.val_natCast_of_lt hp, ← ZMod.val_natCast_of_lt hq, h]
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = -1) with rfl | rfl | rfl
      · have := hcast j i (by omega) (by omega) (by rw [hi, hj]; push_cast at h4; linear_combination h4)
        omega
      · have := hcast (j + 1) i (by omega) (by omega) (by rw [Nat.cast_add, hi, hj]; push_cast at h4 ⊢; linear_combination h4)
        omega
      · have := hcast j (i + 1) (by omega) (by omega) (by rw [Nat.cast_add, hi, hj]; push_cast at h4 ⊢; linear_combination h4)
        omega
  exact absurd (key _ h) (by dsimp only; omega)

/-- **The hull of a connected set lies in every product of intervals which contains the set** (Core, `lem:step-components`(i), the last clause). -/
theorem IsConn.hull_subset_box (hV : IsConn V) {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ} (h : V ⊆ box c l) : hull V ⊆ box c l := fun d hd ↦ mem_box.2 fun μ ↦ by
  obtain ⟨c', hc', h1⟩ := mem_image.1 (hV.arc_subset_proj μ (mem_box.1 hd μ))
  exact h1 ▸ mem_box.1 (h hc') μ

/-! ### Covers by pieces -/

/-- The union `B` of cubes contains a piece, it is covered by the pieces in it and by at most as many small sets, and if it contains only one piece it is this piece, or the hull of this piece and the piece is small. -/
structure IsPieceCover (𝒱 : Finset (Finset (Fin 4 → ZMod m))) (w : ℕ) (B : Finset (Fin 4 → ZMod m)) : Prop where
  nonempty : (𝒱.filter (· ⊆ B)).Nonempty
  cover : ∃ 𝓗 : Finset (Finset (Fin 4 → ZMod m)), #𝓗 ≤ #(𝒱.filter (· ⊆ B)) ∧ (∀ H ∈ 𝓗, IsSmall w H) ∧ ∀ c ∈ B, (∃ V ∈ 𝒱, V ⊆ B ∧ c ∈ V) ∨ ∃ H ∈ 𝓗, c ∈ H
  single : ∀ V, 𝒱.filter (· ⊆ B) = {V} → B = V ∨ IsSmall w V ∧ B = hull V

/-- **A union of covered sets and of hulls of small ones is covered**, if the sets are disjoint; and if it contains only one piece, it is one of the sets or one of the hulls. -/
theorem isPieceCover_of_parts (h𝒱 : ∀ V ∈ 𝒱, V.Nonempty) {ℬ : Finset (Finset (Fin 4 → ZMod m))} (hdisj : ∀ B ∈ ℬ, ∀ B' ∈ ℬ, B ≠ B' → Disjoint B B') (hB : ∀ B ∈ ℬ, IsPieceCover 𝒱 w B)
    {e : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)} (he : ∀ B ∈ ℬ, e B = B ∨ IsSmall w B ∧ e B = hull B) (hC : C.Nonempty) (hcov : ∀ c ∈ C, ∃ B ∈ ℬ, c ∈ e B ∧ e B ⊆ C) :
    IsPieceCover 𝒱 w C ∧ ∀ V, 𝒱.filter (· ⊆ C) = {V} → ∃ B ∈ ℬ, 𝒱.filter (· ⊆ B) = {V} ∧ C = e B := by
  classical
  have heB : ∀ B ∈ ℬ, B ⊆ e B := fun B h ↦ (he B h).elim (fun h1 ↦ h1.symm.subset) fun h1 ↦ h1.2 ▸ subset_hull B
  have hpc : ∀ B ∈ ℬ, e B ⊆ C → 𝒱.filter (· ⊆ B) ⊆ 𝒱.filter (· ⊆ C) := fun B h h1 V hV ↦ mem_filter.2 ⟨(mem_filter.1 hV).1, (mem_filter.1 hV).2.trans ((heB B h).trans h1)⟩
  have hsingle : ∀ V, 𝒱.filter (· ⊆ C) = {V} → ∃ B ∈ ℬ, 𝒱.filter (· ⊆ B) = {V} ∧ C = e B := by
    intro V hV
    have h1 : ∀ B ∈ ℬ, e B ⊆ C → 𝒱.filter (· ⊆ B) = {V} := fun B h h1 ↦ (hB B h).nonempty.subset_singleton_iff.1 (hV ▸ hpc B h h1)
    obtain ⟨c, hc⟩ := hC
    obtain ⟨B, hBℬ, -, hBC⟩ := hcov c hc
    refine ⟨B, hBℬ, h1 B hBℬ hBC, Subset.antisymm (fun d hd ↦ ?_) hBC⟩
    obtain ⟨B', hB', hdB', hB'C⟩ := hcov d hd
    have h2 := mem_filter.1 ((h1 B hBℬ hBC).symm ▸ mem_singleton_self V)
    have h3 := mem_filter.1 ((h1 B' hB' hB'C).symm ▸ mem_singleton_self V)
    obtain ⟨v, hv⟩ := h𝒱 V h2.1
    by_cases h4 : B = B'
    · exact h4 ▸ hdB'
    · exact absurd (h3.2 hv) (disjoint_left.1 (hdisj B hBℬ B' hB' h4) (h2.2 hv))
  refine ⟨⟨?_, ?_, fun V hV ↦ ?_⟩, hsingle⟩
  · obtain ⟨c, hc⟩ := hC
    obtain ⟨B, hBℬ, -, hBC⟩ := hcov c hc
    exact (hB B hBℬ).nonempty.mono (hpc B hBℬ hBC)
  · have h1 : ∀ B, ∃ 𝓗 : Finset (Finset (Fin 4 → ZMod m)), B ∈ ℬ → #𝓗 ≤ #(𝒱.filter (· ⊆ B)) ∧ (∀ H ∈ 𝓗, IsSmall w H) ∧ ∀ c ∈ e B, (∃ V ∈ 𝒱, V ⊆ B ∧ c ∈ V) ∨ ∃ H ∈ 𝓗, c ∈ H := by
      intro B
      by_cases h : B ∈ ℬ
      · rcases he B h with h2 | h2
        · obtain ⟨𝓗, h3⟩ := (hB B h).cover
          exact ⟨𝓗, fun _ ↦ h2.symm ▸ h3⟩
        · refine ⟨{hull B}, fun _ ↦ ⟨?_, fun H hH ↦ mem_singleton.1 hH ▸ h2.1.hull, fun c hc ↦ Or.inr ⟨_, mem_singleton_self _, h2.2 ▸ hc⟩⟩⟩
          rw [card_singleton]
          exact card_pos.2 (hB B h).nonempty
      · exact ⟨∅, fun h' ↦ absurd h' h⟩
    choose 𝓗 h𝓗 using h1
    refine ⟨(ℬ.filter (e · ⊆ C)).biUnion 𝓗, ?_, fun H hH ↦ ?_, fun c hc ↦ ?_⟩
    · calc #((ℬ.filter (e · ⊆ C)).biUnion 𝓗) ≤ ∑ B ∈ ℬ.filter (e · ⊆ C), #(𝓗 B) := card_biUnion_le
        _ ≤ ∑ B ∈ ℬ.filter (e · ⊆ C), #(𝒱.filter (· ⊆ B)) := sum_le_sum fun B h ↦ (h𝓗 B (mem_filter.1 h).1).1
        _ = #((ℬ.filter (e · ⊆ C)).biUnion fun B ↦ 𝒱.filter (· ⊆ B)) := (card_biUnion fun B h B' h' hne ↦ disjoint_left.2 fun V hV hV' ↦ by
          obtain ⟨v, hv⟩ := h𝒱 V (mem_filter.1 hV).1
          exact disjoint_left.1 (hdisj B (mem_filter.1 h).1 B' (mem_filter.1 h').1 hne) ((mem_filter.1 hV).2 hv) ((mem_filter.1 hV').2 hv)).symm
        _ ≤ _ := card_le_card (biUnion_subset.2 fun B h ↦ hpc B (mem_filter.1 h).1 (mem_filter.1 h).2)
    · obtain ⟨B, h, hH⟩ := mem_biUnion.1 hH
      exact (h𝓗 B (mem_filter.1 h).1).2.1 H hH
    · obtain ⟨B, h, hcB, hBC⟩ := hcov c hc
      rcases (h𝓗 B h).2.2 c hcB with ⟨V, hV, hVB, hcV⟩ | ⟨H, hH, hcH⟩
      · exact Or.inl ⟨V, hV, hVB.trans ((heB B h).trans hBC), hcV⟩
      · exact Or.inr ⟨H, mem_biUnion.2 ⟨B, mem_filter.2 ⟨h, hBC⟩, hH⟩, hcH⟩
  · obtain ⟨B, h, h1, rfl⟩ := hsingle V hV
    rcases he B h with h2 | ⟨h2, h3⟩
    · rw [h2]
      exact (hB B h).single V h1
    · rw [h3]
      rcases (hB B h).single V h1 with rfl | ⟨h4, rfl⟩
      · exact Or.inr ⟨h2, rfl⟩
      · exact Or.inr ⟨h4, hull_hull V⟩

/-- A single cube which is a piece is covered. -/
theorem isPieceCover_singleton (h𝒱 : ∀ V ∈ 𝒱, V.Nonempty) {c : Fin 4 → ZMod m} (hc : {c} ∈ 𝒱) : IsPieceCover 𝒱 w {c} := by
  have h : 𝒱.filter (· ⊆ {c}) = {{c}} := by
    ext V
    rw [mem_filter, mem_singleton]
    refine ⟨fun hV ↦ (h𝒱 V hV.1).subset_singleton_iff.1 hV.2, ?_⟩
    rintro rfl
    exact ⟨hc, Subset.rfl⟩
  refine ⟨h ▸ singleton_nonempty _, ⟨∅, by simp, by simp, fun d hd ↦ Or.inl ⟨_, hc, Subset.rfl, hd⟩⟩, fun V hV ↦ Or.inl ?_⟩
  exact singleton_injective (h.symm.trans hV)

/-! ### The cascade -/

variable {bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)} {Λ0 : Finset (Fin 4 → ZMod m)}

/-- The complement of a stage: the complement before it, the removed cubes, and the hulls of the small components of the two. -/
theorem mem_compl_cascadeStep {Λ' : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m} :
    c ∈ (cascadeStep w bad Λ')ᶜ ↔ c ∈ (Λ' \ enlarge (bad Λ'))ᶜ ∨ ∃ B ∈ components (Λ' \ enlarge (bad Λ'))ᶜ, IsSmall w B ∧ c ∈ hull B := by
  classical
  rw [cascadeStep, fill, compl_sdiff, himp_eq, mem_union, mem_biUnion]
  simp only [mem_filter, and_assoc]
  exact or_comm

open Classical in
/-- **A stage of the cascade**: if the components of the complement of `Λ'` are covered and the removed cubes are pieces, then every set of the complement of the next region which is a union of its components is covered, and with
one piece it is this piece, or its hull if the piece is small. -/
theorem isPieceCover_cascadeStep (h𝒱 : ∀ V ∈ 𝒱, V.Nonempty) {Λ' : Finset (Fin 4 → ZMod m)} (hΛ : ∀ B ∈ components Λ'ᶜ, IsPieceCover 𝒱 w B) (hbad : ∀ c ∈ Λ', c ∈ enlarge (bad Λ') → {c} ∈ 𝒱)
    (hC : C.Nonempty) (hCsub : C ⊆ (cascadeStep w bad Λ')ᶜ) (hcl : ∀ Y ⊆ (cascadeStep w bad Λ')ᶜ, IsConn Y → (Y ∩ C).Nonempty → Y ⊆ C) :
    IsPieceCover 𝒱 w C ∧ ∀ V, 𝒱.filter (· ⊆ C) = {V} → C = if IsSmall w V then hull V else V := by
  set A := (Λ' \ enlarge (bad Λ'))ᶜ with hA
  -- the components before the filling
  have hAcov : ∀ B ∈ components A, IsPieceCover 𝒱 w B := by
    intro B hBA
    refine (isPieceCover_of_parts (ℬ := components Λ'ᶜ ∪ (Λ'.filter (· ∈ enlarge (bad Λ'))).image fun c ↦ {c}) (e := id) h𝒱 ?_ ?_ (fun _ _ ↦ Or.inl rfl) (nonempty_of_mem_components hBA) ?_).1
    · have h1 : ∀ B₁ ∈ components Λ'ᶜ, ∀ c ∈ Λ', Disjoint B₁ {c} := fun B₁ h c hc ↦ disjoint_singleton_right.2 fun h' ↦ mem_compl.1 (subset_of_mem_components h h') hc
      intro B₁ h B₂ h' hne
      rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
      · exact disjoint_of_mem_components h h' hne
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 h'
        exact h1 _ h c (mem_filter.1 hc).1
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        exact (h1 _ h' c (mem_filter.1 hc).1).symm
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        obtain ⟨c', hc', rfl⟩ := mem_image.1 h'
        exact disjoint_singleton.2 fun h2 ↦ hne (h2 ▸ rfl)
    · intro B₁ h
      rcases mem_union.1 h with h | h
      · exact hΛ B₁ h
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        exact isPieceCover_singleton h𝒱 (hbad c (mem_filter.1 hc).1 (mem_filter.1 hc).2)
    · intro c hc
      have hcA := subset_of_mem_components hBA hc
      by_cases h : c ∈ Λ'
      · have h2 : c ∈ enlarge (bad Λ') := by
          by_contra h3
          exact mem_compl.1 hcA (mem_sdiff.2 ⟨h, h3⟩)
        exact ⟨{c}, mem_union_right _ (mem_image.2 ⟨c, mem_filter.2 ⟨h, h2⟩, rfl⟩), mem_singleton_self c, singleton_subset_iff.2 hc⟩
      · have h2 : c ∈ Λ'ᶜ := mem_compl.2 h
        refine ⟨component Λ'ᶜ c, mem_union_left _ (mem_components.2 ⟨c, h2, rfl⟩), self_mem_component h2, ?_⟩
        refine (isConn_component h2).subset_of_mem_components ((component_subset _ _).trans fun d hd ↦ ?_) hBA ⟨c, mem_inter.2 ⟨self_mem_component h2, hc⟩⟩
        exact mem_compl.2 fun h3 ↦ mem_compl.1 hd (mem_sdiff.1 h3).1
  -- the filling
  have hsub : ∀ B ∈ components A, (if IsSmall w B then hull B else B) ⊆ (cascadeStep w bad Λ')ᶜ := by
    intro B h c hc
    split_ifs at hc with h1
    · exact mem_compl_cascadeStep.2 (Or.inr ⟨B, h, h1, hc⟩)
    · exact mem_compl_cascadeStep.2 (Or.inl (subset_of_mem_components h hc))
  have hconn : ∀ B ∈ components A, IsConn (if IsSmall w B then hull B else B) := by
    intro B h
    split_ifs with h1
    · exact isConn_box ((nonempty_of_mem_components h).mono (subset_hull B))
    · exact isConn_of_mem_components h
  obtain ⟨h1, h2⟩ := isPieceCover_of_parts (ℬ := components A) (e := fun B ↦ if IsSmall w B then hull B else B) (C := C) h𝒱 (fun B h B' h' ↦ disjoint_of_mem_components h h') hAcov
    (fun B _ ↦ by
      split_ifs with h
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl rfl) hC fun c hc ↦ by
    have h3 : ∃ B ∈ components A, c ∈ if IsSmall w B then hull B else B := by
      rcases mem_compl_cascadeStep.1 (hCsub hc) with h | ⟨B, h, h4, h5⟩
      · refine ⟨component A c, mem_components.2 ⟨c, h, rfl⟩, ?_⟩
        split_ifs
        · exact subset_hull _ (self_mem_component h)
        · exact self_mem_component h
      · exact ⟨B, h, by rwa [ite_eq_left h4]⟩
    obtain ⟨B, h, hcB⟩ := h3
    exact ⟨B, h, hcB, hcl _ (hsub B h) (hconn B h) ⟨c, mem_inter.2 ⟨hcB, hc⟩⟩⟩
  refine ⟨h1, fun V hV ↦ ?_⟩
  obtain ⟨B, h, h3, h4⟩ := h2 V hV
  rw [h4]
  rcases (hAcov B h).single V h3 with h5 | ⟨h5, h6⟩
  · rw [h5]
  · rw [h6]
    simp only [h5, h5.hull, ite_true, hull_hull]

open Classical in
/-- **The components of the complement of a cascade** (Core, the proof of `lem:step-components`), for a family of connected pieces which cover the complement of the start and which contains the removed cubes. -/
theorem cascadeLimit_component_cover (h𝒱 : ∀ V ∈ 𝒱, IsConn V) (h0 : ∀ c ∈ Λ0ᶜ, ∃ V ∈ 𝒱, c ∈ V ∧ V ⊆ Λ0ᶜ) (hbad : ∀ i, ∀ c ∈ cascade w bad Λ0 i, c ∈ enlarge (bad (cascade w bad Λ0 i)) → {c} ∈ 𝒱)
    (hX : X ∈ touchComponents (cascadeLimit w bad Λ0)ᶜ) : IsPieceCover 𝒱 w X ∧ ∀ V, 𝒱.filter (· ⊆ X) = {V} → X = if IsSmall w V then hull V else V := by
  have hne : ∀ V ∈ 𝒱, V.Nonempty := fun V h ↦ (h𝒱 V h).nonempty
  have hstage : ∀ i, ∀ B ∈ components (cascade w bad Λ0 i)ᶜ, IsPieceCover 𝒱 w B := by
    intro i
    induction i with
    | zero =>
      intro B hB
      have h1 : ∀ c ∈ B, ∃ V ∈ 𝒱, V ⊆ B ∧ c ∈ V := fun c hc ↦ by
        obtain ⟨V, hV, hcV, hVΛ⟩ := h0 c (subset_of_mem_components hB hc)
        exact ⟨V, hV, (h𝒱 V hV).subset_of_mem_components hVΛ hB ⟨c, mem_inter.2 ⟨hcV, hc⟩⟩, hcV⟩
      refine ⟨?_, ⟨∅, by simp, by simp, fun c hc ↦ Or.inl (h1 c hc)⟩, fun V hV ↦ Or.inl (Subset.antisymm (fun c hc ↦ ?_) ?_)⟩
      · obtain ⟨c, hc⟩ := nonempty_of_mem_components hB
        obtain ⟨V, hV, hVB, -⟩ := h1 c hc
        exact ⟨V, mem_filter.2 ⟨hV, hVB⟩⟩
      · obtain ⟨V', hV', hVB, hcV⟩ := h1 c hc
        exact mem_singleton.1 (hV ▸ mem_filter.2 ⟨hV', hVB⟩ : V' ∈ ({V} : Finset _)) ▸ hcV
      · exact (mem_filter.1 ((congrArg (V ∈ ·) hV).mpr (mem_singleton_self V))).2
    | succ i ih =>
      intro B hB
      rw [cascade_succ] at hB
      exact (isPieceCover_cascadeStep hne ih (hbad i) (nonempty_of_mem_components hB) (subset_of_mem_components hB) fun Y hY hYc h ↦ hYc.subset_of_mem_components hY hB h).1
  rw [← cascadeStep_cascadeLimit] at hX
  exact isPieceCover_cascadeStep hne (hstage _) (hbad _) (nonempty_of_mem_touchComponents hX) (subset_of_mem_touchComponents hX) fun Y hY hYc h ↦ hYc.isTouchConn.subset_of_mem_touchComponents hY hX h

end CoreLean.WilsonLoop.Cubes

end
