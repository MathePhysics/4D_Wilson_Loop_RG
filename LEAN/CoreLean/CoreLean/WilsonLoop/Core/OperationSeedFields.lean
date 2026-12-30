module

public import CoreLean.WilsonLoop.Core.OperationSeedTerms
public import CoreLean.WilsonLoop.Core.QuietComponents

/-!
# Common reference coordinates of a seed

Core (`BALABAN_CORE.tex`), `lem:local-density-seeds`(ii), `lem:operation-seeds`(iv).
All occurrences of a seed have the same new bonds and gauge trees. Choose
the old component fields once from a representative with the specified marks.
The resulting identifications of reference measures compose through this space.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {P : ROperationParams}

namespace Label

variable {ℓ ℓ' : Label C n} {X : Finset (C.pi n hn).Idx}

theorem AgreeIn.seedTreatedBox (h : ℓ.AgreeIn ℓ' ((C.pi n hn).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.treatedBox P.toOperationParams X = ℓ'.treatedBox P.toOperationParams X :=
  oldNbhd_congr (Nat.lt_of_succ_lt hX.isActive.baseOrder_add_one_lt)
    (Nat.lt_of_succ_lt hX.isActive.baseOrder_add_one_lt)
    (h.Z_inter_eq Subset.rfl _) 4

private theorem seedComponentBonds (h : ℓ.AgreeIn ℓ' ((C.pi n hn).unionSites X))
    (hX : X ∈ ℓ.largeComponents) (hr : ℓ.relicsAt n = ∅) (hr' : ℓ'.relicsAt n = ∅) :
    ℓ.componentBonds X ⊆ ℓ'.componentBonds X := by
  intro b hb
  rw [componentBonds, ℓ.haarBonds_eq_innerBonds hr] at hb
  rw [componentBonds, ℓ'.haarBonds_eq_innerBonds hr']
  obtain ⟨hb, ho⟩ := mem_sdiff.1 hb
  have hs := mem_bondsWithin_unionSites_of_mem_largeComponents le_rfl hX
    (mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω n ho) hb
  refine mem_sdiff.2 ⟨hb, fun he ↦ ho ?_⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hs
  exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 he).imp
    (h.mem_Ω_iff h₁ n).2 (h.mem_Ω_iff h₂ n).2)

/-- The new bonds are independent of the other components and of the rest of
the choice in the fresh term (`lem:operation-seeds`(iv)). -/
theorem AgreeIn.seedFieldBonds (h : ℓ.AgreeIn ℓ' ((C.pi n hn).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hX' : X ∈ ℓ'.largeComponents)
    (hr : ℓ.relicsAt n = ∅) (hr' : ℓ'.relicsAt n = ∅) :
    ℓ.regionBonds X \ ℓ.slabBonds P X = ℓ'.regionBonds X \ ℓ'.slabBonds P X := by
  have he := Subset.antisymm (seedComponentBonds h hX.mem_largeComponents hr hr')
    (seedComponentBonds h.symm hX' hr' hr)
  unfold slabBonds treatedBoxBonds
  rw [he, h.seedTreatedBox hX]

end Label

namespace StepFrame.IsConstructed

variable {ϱ : IndexedDensity C G n hn} {Φ : StepFrame C G}
  {σ : C.HistorySeed n hn Density.HistoryMark} {i i' : ϱ.density.Index}

private theorem seedMarked (hc : Φ.IsConstructed P.width ϱ)
    (h : σ.component ∈ ϱ.oldComponents P i) {q : C.HistorySlot n hn}
    (hq : q.sites ⊆ (C.r n hn).unionSites (enlargeIter P.width σ.cubes))
    (ho : ¬q.sites ⊆ (C.r n hn).unionSites σ.cubes) :
    ϱ.index i q = .trivial := by
  refine hc.index_eq i q fun hz ↦ ho ?_
  obtain ⟨x, hx⟩ := q.sites_nonempty
  obtain ⟨a, ha, hax⟩ := mem_enlargeIter.1 (mem_unionSites.1 (hq hx))
  obtain ⟨y, hy, hxy⟩ := (C.r n hn).exists_cubeOf_eq_dinf_le hax.symm
  have hX := mem_smallOldComponents.1 (mem_filter.1 h).1
  have he : (C.pi n hn).unionSites σ.component = (C.r n hn).unionSites σ.cubes :=
    unionSites_refine (C.pi_side_dvd_r hn) _
  have hy' : y ∈ (C.pi n hn).unionSites σ.component := he.symm ▸ mem_unionSites.2 (hy ▸ ha)
  rw [dinf_comm] at hxy
  exact (CubeSystem.HistorySlot.sites_subset_iff_of_mem hx (isUnion_unionSites _)).2
    (he.subset (hX.mem_of_dinf_le hy' (hz hx) (hxy.trans (Nat.mul_le_mul_right _ (by omega)))))

/-- **The indices agree throughout the width about a shared seed**, even if the
two families are unrelated (`lem:operation-seeds`(iv)). -/
theorem agreeOn_seedCubes (hc : Φ.IsConstructed P.width ϱ)
    (h : σ.component ∈ ϱ.oldComponents P i) (h' : σ.component ∈ ϱ.oldComponents P i')
    (hm : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), ϱ.index i q = σ.marks ⟨q, hq⟩)
    (hm' : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), ϱ.index i' q = σ.marks ⟨q, hq⟩) :
    C.AgreeOn ((C.r n hn).unionSites (enlargeIter P.width σ.cubes)) (ϱ.index i) (ϱ.index i') := by
  intro q hq
  by_cases ho : q.sites ⊆ (C.r n hn).unionSites σ.cubes
  · exact (hm q ho).trans (hm' q ho).symm
  · exact (hc.seedMarked h hq ho).trans (hc.seedMarked h' hq ho).symm

end StepFrame.IsConstructed

namespace StepFrame.IsConstructed

variable {ϱ : IndexedDensity C G n hn} {Φ : StepFrame C G}

/-- The new bonds in the representative of the seed, before specifying the other
treated components of a family. -/
abbrev seedReferenceBonds (P : ROperationParams) (t : CoreTerm C G n)
    (X : Finset (C.pi n t.label.ord_le).Idx) :=
  t.label.regionBonds X \ t.label.slabBonds P X

omit [NeZero N] in
private theorem seedBondChange {B B' : Finset (Fin 4 × Site (C.cellNum n))}
    (hb : B = B') (T T' : SignedPerm (Fin 4) → Finset (Fin 4 × Site (C.cellNum n)))
    (ht : ∀ R, T R = T' R) :
    ∃ e : (B → G.carrier) ≃ᵐ (B' → G.carrier),
      (∀ w b h h', e w ⟨b, h'⟩ = w ⟨b, h⟩) ∧
      ∀ R, MeasurePreserving e (Measure.piDiracOn {b | b.1 ∈ T R} 1 (haar G))
        (Measure.piDiracOn {b | b.1 ∈ T' R} 1 (haar G)) := by
  subst B'
  rw [funext ht]
  exact ⟨.refl _, fun _ _ _ _ ↦ rfl, fun _ ↦ MeasurePreserving.id _⟩

/-- **One system of reference coordinates for all occurrences of a seed**
(Core, `lem:operation-seeds`(iv)). The source is fixed by the seed. The new
coordinates are unchanged, the maps of the old coordinates preserve the
component densities, and the same equivalence works for every orientation. -/
theorem exists_seedRefEquiv (hc : Φ.IsConstructed P.width ϱ)
    (hr : ∀ i, (ϱ.density.term i).label.relicsAt n = ∅)
    (σ : ϱ.indexing.Seed Density.OperationMarks.historyMark P.toOperationParams) :
    let X := σ.1.component
    let i := σ.2.choose
    let B := seedReferenceBonds P (ϱ.density.term i) X
    ∀ j : ϱ.density.Index, X ∈ ϱ.oldComponents P j →
      (∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.1.cubes), ϱ.index j q = σ.1.marks ⟨q, hq⟩) →
      ∀ ρ : (ϱ.density.term j).label.RChoice, X ∈ ρ.treated →
      ∃ (s : (ϱ.form i).SameOn (ϱ.form j) X)
        (e : ((ϱ.form i).Φ X × (B → G.carrier)) ≃ᵐ (ϱ.form j).RField P ρ X),
        (∀ w, (e w).1 = s.equiv w.1) ∧
        (∀ w b h h', (e w).2 ⟨b, h'⟩ = w.2 ⟨b, h⟩) ∧
        ∀ R, MeasurePreserving e (((ϱ.form i).τ X).prod
          (Measure.piDiracOn {b | b.1 ∈ (ϱ.density.term i).label.boxGaugeTreeAt P X R} 1 (haar G)))
          ((ϱ.form j).refMeasure P ρ (fun _ ↦ R) X) := by
  intro X i B j hj hm ρ ht
  have hi : X ∈ ϱ.oldComponents P i := σ.2.choose_spec.1
  have ha := hc.agreeOn_seedCubes (σ := σ.1) hi hj σ.2.choose_spec.2 hm
  have hX := mem_smallOldComponents.1 (mem_filter.1 hi).1
  have hY := mem_smallOldComponents.1 (mem_filter.1 hj).1
  have hu : (C.pi n hn).unionSites X = (C.r n hn).unionSites σ.1.cubes :=
    unionSites_refine (C.pi_side_dvd_r hn) _
  obtain ⟨s⟩ := hc.isLocal.2.1.nonempty_sameOn (t := i) (t' := j) ha
    hX.mem_largeComponents hu.subset
  have hag := (hc.isLocal.2.1.labelsLocal σ.1.cubes i j ha).mono
    (hu.subset.trans (unionSites_mono (subset_enlargeIter _ _)))
  have hb : B = ρ.fieldBonds P X := by
    rw [RChoice.fieldBonds, ite_eq_left ht]
    exact hag.seedFieldBonds hX hY.mem_largeComponents (hr i) (hr j)
  have he : ∀ R, (ϱ.density.term i).label.boxGaugeTreeAt P X R =
      (ϱ.density.term j).label.boxGaugeTreeAt P X R := by
    intro R
    unfold boxGaugeTreeAt treatedBoxPoints
    rw [hag.seedTreatedBox hX]
  obtain ⟨e, hval, hmp⟩ := seedBondChange (G := G) hb _ _ he
  refine ⟨s, MeasurableEquiv.prodCongr s.equiv e, fun _ ↦ rfl, fun w ↦ hval w.2, fun R ↦ ?_⟩
  exact s.measurePreserving.prod (hmp R)

end StepFrame.IsConstructed

end CoreLean.WilsonLoop

end
