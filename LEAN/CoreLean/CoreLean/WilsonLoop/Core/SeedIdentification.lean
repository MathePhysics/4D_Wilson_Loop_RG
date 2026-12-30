module

public import CoreLean.WilsonLoop.Core.OperationSeedTerms

/-!
# Identifying the fields of a component

Core, `def:local-density`(L), `lem:local-density-seeds`(ii) and `lem:operation-seeds`(iv).
For a fixed component, group the terms by the marks on the enlargement of its
cover. Use one representative per class, and one map from each term to its
representative. The maps between terms then compose even for three unrelated
families. The representative has fields whenever any member of the class does.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn}
  {Φ : StepFrame C G} {w : ℕ}

namespace IndexedDensity

/-- The marks read at a component in (L), with the smallest possible cover. -/
def SeedNear (ϱ : IndexedDensity C G n hn) (w : ℕ) (X : Finset (C.pi n hn).Idx)
    (i j : ϱ.density.Index) : Prop :=
  C.AgreeOn ((C.r n hn).unionSites (enlargeIter w (cover (C.pi n hn) (C.r n hn) X)))
    (ϱ.index i) (ϱ.index j)

/-- A fixed identification of all occurrences of each component. The laws refer
to the maps of component fields, including at fields of zero density. -/
structure SeedIdentification (ϱ : IndexedDensity C G n hn) (w : ℕ) where
  change : ∀ {X : Finset (C.pi n hn).Idx} {i j : ϱ.density.Index},
    X ∈ (ϱ.density.term i).label.largeComponents → ϱ.SeedNear w X i j →
    (ϱ.form i).SameOn (ϱ.form j) X
  refl : ∀ {X : Finset (C.pi n hn).Idx} {i : ϱ.density.Index} (hi : X ∈ (ϱ.density.term i).label.largeComponents) (u : (ϱ.form i).Φ X),
    (change (j := i) hi (fun _ _ ↦ rfl)).equiv u = u
  trans : ∀ {X : Finset (C.pi n hn).Idx} {i j k : ϱ.density.Index} (hi : X ∈ (ϱ.density.term i).label.largeComponents)
    (h : ϱ.SeedNear w X i j) (h' : ϱ.SeedNear w X j k) (u : (ϱ.form i).Φ X),
    (change (change hi h).mem' h').equiv ((change hi h).equiv u) =
      (change (j := k) hi (fun _ hq ↦ (h hq).trans (h' hq))).equiv u

variable {X : Finset (C.pi n hn).Idx} {i j k : ϱ.density.Index}

omit [NeZero N] in
theorem SeedNear.symm (h : ϱ.SeedNear w X i j) : ϱ.SeedNear w X j i :=
  fun _ hq ↦ (h hq).symm

omit [NeZero N] in
theorem SeedNear.trans (h : ϱ.SeedNear w X i j) (h' : ϱ.SeedNear w X j k) :
    ϱ.SeedNear w X i k := fun _ hq ↦ (h hq).trans (h' hq)

omit [NeZero N] in
theorem SeedIdentification.symm (A : ϱ.SeedIdentification w)
    (hi : X ∈ (ϱ.density.term i).label.largeComponents) (h : ϱ.SeedNear w X i j)
    (u : (ϱ.form i).Φ X) :
    (A.change (A.change hi h).mem' h.symm).equiv ((A.change hi h).equiv u) = u :=
  (A.trans hi h h.symm u).trans (A.refl hi u)

omit [NeZero N] in
private theorem seedIndexRep (S : Set ϱ.density.Index) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, Nonempty (ϱ.form j).Fields → Nonempty (ϱ.form i).Fields := by
  by_cases h : ∃ j ∈ S, Nonempty (ϱ.form j).Fields
  · obtain ⟨j, hj, hu⟩ := h
    exact ⟨j, hj, fun _ _ _ ↦ hu⟩
  · obtain ⟨i, hi⟩ := hS
    exact ⟨i, hi, fun j hj hu ↦ (h ⟨j, hj, hu⟩).elim⟩

private def seedClass (ϱ : IndexedDensity C G n hn) (w : ℕ) (X : Finset (C.pi n hn).Idx)
    (i : ϱ.density.Index) : {S : Set ϱ.density.Index // S.Nonempty} :=
  ⟨{j | ϱ.SeedNear w X i j}, i, fun _ _ ↦ rfl⟩

omit [NeZero N] in
private theorem seedClass_eq (h : ϱ.SeedNear w X i j) :
    ϱ.seedClass w X i = ϱ.seedClass w X j := by
  apply Subtype.ext
  exact Set.ext fun _ ↦ ⟨h.symm.trans, h.trans⟩

private def seedCentre (ϱ : IndexedDensity C G n hn)
    (S : {S : Set ϱ.density.Index // S.Nonempty}) : ϱ.density.Index :=
  (seedIndexRep (ϱ := ϱ) S.1 S.2).choose

omit [NeZero N] in
private theorem seedBondsSubset {ℓ ℓ' : Label C n}
    (h : ℓ.AgreeIn ℓ' ((C.pi n hn).unionSites X))
    (hX : X ∈ ℓ.largeComponents) (hr : ℓ.relicsAt n = ∅) (hr' : ℓ'.relicsAt n = ∅) :
    ℓ.componentBonds X ⊆ ℓ'.componentBonds X := by
  rw [Label.componentBonds, Label.componentBonds, ℓ.haarBonds_eq_innerBonds hr,
    ℓ'.haarBonds_eq_innerBonds hr']
  intro b hb
  obtain ⟨hb, ho⟩ := mem_sdiff.1 hb
  have hs := mem_bondsWithin_unionSites_of_mem_largeComponents le_rfl hX
    (mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω n ho) hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hs
  exact mem_sdiff.2 ⟨hb, fun he ↦ ho (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 he).imp
    (h.mem_Ω_iff h₁ n).2 (h.mem_Ω_iff h₂ n).2))⟩

/-- Compare through a common representative. To check the block field, fill
the other components of the representative arbitrarily. -/
private def seedBridge (a : (ϱ.form i).SameOn (ϱ.form k) X)
    (b : (ϱ.form j).SameOn (ϱ.form k) X)
    (hnon : Nonempty (ϱ.form i).Fields → Nonempty (ϱ.form k).Fields)
    (hb : (ϱ.density.term i).componentBonds X ⊆ (ϱ.density.term k).componentBonds X) :
    (ϱ.form i).SameOn (ϱ.form j) X where
  mem := a.mem
  mem' := b.mem
  equiv := a.equiv.trans b.equiv.symm
  measurePreserving := (b.measurePreserving.symm b.equiv).comp a.measurePreserving
  weight_eq V u := by
    rw [← b.weight_eq, MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply, a.weight_eq]
  rest_eq φ ψ he l hl := by
    let θ := Function.update (Classical.choice (hnon ⟨φ⟩)) ⟨X, a.mem'⟩ (a.equiv (φ ⟨X, a.mem⟩))
    have ht : θ ⟨X, a.mem'⟩ = a.equiv (φ ⟨X, a.mem⟩) := Function.update_self ..
    have ht' : θ ⟨X, b.mem'⟩ = b.equiv (ψ ⟨X, b.mem⟩) := by
      rw [he, MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]
      exact ht
    obtain ⟨h₁, h₂⟩ := mem_inter.1 hl
    exact (a.rest_eq φ θ ht l (mem_inter.2 ⟨h₁, hb h₁⟩)).trans
      (b.rest_eq ψ θ ht' l (mem_inter.2 ⟨h₂, hb h₁⟩)).symm

end IndexedDensity

open IndexedDensity

/-- **Coherent identifications for a fresh density** (Core, `lem:local-density-seeds`(ii)).
The absence of relics of order `n` follows from `IsStepOf.relicsAt_eq_empty`. -/
theorem StepFrame.IsConstructed.exists_seedIdentification (hc : Φ.IsConstructed w ϱ)
    (hr : ∀ i, (ϱ.density.term i).label.relicsAt n = ∅) :
    Nonempty (ϱ.SeedIdentification w) := by
  let S := fun (X : Finset (C.pi n hn).Idx) i ↦ ϱ.seedClass w X i
  have chart : ∀ (X : Finset (C.pi n hn).Idx) (i : ϱ.density.Index),
      X ∈ (ϱ.density.term i).label.largeComponents →
      ∀ T, S X i = T → Nonempty ((ϱ.form i).SameOn (ϱ.form (ϱ.seedCentre T)) X) := by
    intro X i hi T he
    subst T
    exact hc.isLocal.2.1.nonempty_sameOn
      (seedIndexRep (ϱ := ϱ) (S X i).1 (S X i).2).choose_spec.1 hi
      (unionSites_subset_cover (C.pi_side_dvd_r hn) X)
  let a := fun X i hi T he ↦ Classical.choice (chart X i hi T he)
  have bridge : ∀ (X : Finset (C.pi n hn).Idx) (i j : ϱ.density.Index)
      (hi : X ∈ (ϱ.density.term i).label.largeComponents) (h : ϱ.SeedNear w X i j),
      ∃ s : (ϱ.form i).SameOn (ϱ.form j) X, ∀ T (ei : S X i = T) (ej : S X j = T) u,
        (a X j s.mem' T ej).equiv (s.equiv u) = (a X i hi T ei).equiv u := by
    intro X i j hi h
    have hj := (Classical.choice (hc.isLocal.2.1.nonempty_sameOn h hi
      (unionSites_subset_cover (C.pi_side_dvd_r hn) X))).mem'
    have e : S X j = S X i := seedClass_eq h.symm
    have hp := (seedIndexRep (ϱ := ϱ) (S X i).1 (S X i).2).choose_spec
    have ha := (hc.isLocal.2.1.labelsLocal _ i (ϱ.seedCentre (S X i)) hp.1).mono
      ((unionSites_subset_cover (C.pi_side_dvd_r hn) X).trans
        (unionSites_mono (subset_enlargeIter _ _)))
    refine ⟨seedBridge (a X i hi _ rfl) (a X j hj _ e)
      (hp.2 i (fun _ _ ↦ rfl)) (seedBondsSubset ha hi (hr i) (hr _)), ?_⟩
    intro T ei ej u
    subst T
    exact (a X j hj _ e).equiv.apply_symm_apply _
  choose s hs using bridge
  refine ⟨⟨fun {X i j} hi h ↦ s X i j hi h, ?_, ?_⟩⟩
  · intro X i hi u
    exact (a X i hi _ rfl).equiv.injective (hs X i i hi _ _ rfl rfl u)
  · intro X i j k hi h h' u
    have ej : S X j = S X i := seedClass_eq h.symm
    have ek : S X k = S X i := seedClass_eq (h.trans h').symm
    apply (a X k (s X i k hi (h.trans h')).mem' _ ek).equiv.injective
    exact (hs X j k _ h' _ ej ek _).trans
      ((hs X i j hi h _ rfl ej u).trans (hs X i k hi (h.trans h') _ rfl ek u).symm)

end CoreLean.WilsonLoop

end
