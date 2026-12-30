module

public import CoreLean.WilsonLoop.Core.OperationSeedFields
public import CoreLean.WilsonLoop.Core.SeedIdentification

/-!
# Coordinates of a seed in the fixed identifications

Core, `lem:local-density-seeds`(ii), `lem:operation-seeds`(iv).
The equivalence on the product is adjusted on the old fields only.
This leaves the new bonds and the trees for every orientation unchanged.
-/

@[expose] public section

open Finset MeasureTheory

namespace CoreLean.WilsonLoop.StepFrame.IsConstructed

open scoped Classical

open CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn}
  {P : ROperationParams} {Φ : StepFrame C G}

/-- **The same seed in any two terms** (Core, `lem:operation-seeds`(iv)).
The first projection uses the fixed identification of the old fields. -/
theorem exists_coherentSeedRefEquiv (hc : Φ.IsConstructed P.width ϱ)
    (hr : ∀ i, (ϱ.density.term i).label.relicsAt n = ∅)
    (A : ϱ.SeedIdentification P.width)
    (σ : ϱ.indexing.Seed Density.OperationMarks.historyMark P.toOperationParams)
    (i j : ϱ.density.Index)
    (hi : σ.1.component ∈ ϱ.oldComponents P i) (hj : σ.1.component ∈ ϱ.oldComponents P j)
    (mi : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.1.cubes), ϱ.index i q = σ.1.marks ⟨q, hq⟩)
    (mj : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.1.cubes), ϱ.index j q = σ.1.marks ⟨q, hq⟩)
    (ρ : (ϱ.density.term i).label.RChoice) (ρ' : (ϱ.density.term j).label.RChoice)
    (ht : σ.1.component ∈ ρ.treated) (ht' : σ.1.component ∈ ρ'.treated) :
    let X := σ.1.component
    ∃ (h : ϱ.SeedNear P.width X i j)
      (e : (ϱ.form i).RField P ρ X ≃ᵐ (ϱ.form j).RField P ρ' X),
      (∀ z, (e z).1 = (A.change (ρ.treated_subset ht) h).equiv z.1) ∧
      (∀ z l hl hl', (e z).2 ⟨l, hl'⟩ = z.2 ⟨l, hl⟩) ∧
      ∀ R, MeasurePreserving e ((ϱ.form i).refMeasure P ρ (fun _ ↦ R) X)
        ((ϱ.form j).refMeasure P ρ' (fun _ ↦ R) X) := by
  intro X
  have h : ϱ.SeedNear P.width X i j := by
    unfold IndexedDensity.SeedNear X
    rw [CubeSystem.HistorySeed.cover_component]
    exact hc.agreeOn_seedCubes (σ := σ.1) hi hj mi mj
  obtain ⟨si, ei, hoi, hni, hpi⟩ := hc.exists_seedRefEquiv hr σ i hi mi ρ ht
  obtain ⟨sj, ej, hoj, hnj, hpj⟩ := hc.exists_seedRefEquiv hr σ j hj mj ρ' ht'
  let s := A.change (ρ.treated_subset ht) h
  let a := sj.equiv.symm.trans (si.equiv.trans s.equiv)
  let e := (ei.symm.trans ej).trans
    (MeasurableEquiv.prodCongr a (MeasurableEquiv.refl (ρ'.fieldBonds P X → G.carrier)))
  refine ⟨h, e, ?_, ?_, ?_⟩
  · intro z
    have hi' := hoi (ei.symm z)
    rw [ei.apply_symm_apply] at hi'
    change a (ej (ei.symm z)).1 = s.equiv z.1
    rw [hoj, show a (sj.equiv (ei.symm z).1) = s.equiv (si.equiv (ei.symm z).1) by
      simp only [a, MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_apply], ← hi']
  · intro z l hl hl'
    have ha := hc.agreeOn_seedCubes (σ := σ.1) σ.2.choose_spec.1 hi σ.2.choose_spec.2 mi
    have hsub : (C.pi n hn).unionSites X ⊆
        (C.r n hn).unionSites (Cubes.enlargeIter (P.width - 1) σ.1.cubes) := by
      rw [show X = σ.1.component from rfl, CubeSystem.HistorySeed.component,
        unionSites_refine (C.pi_side_dvd_r hn)]
      exact unionSites_mono (Cubes.subset_enlargeIter _ _)
    have hag := (hc.isLocal.2.1.labelsLocal σ.1.cubes σ.2.choose i ha).mono hsub
    have hb : l ∈ seedReferenceBonds P (ϱ.density.term σ.2.choose) X := by
      have hX : X ∈ ϱ.oldComponents P σ.2.choose := σ.2.choose_spec.1
      have hs := mem_smallOldComponents.1 (mem_filter.1 hX).1
      unfold seedReferenceBonds
      rw [hag.seedFieldBonds hs (ρ.treated_subset ht) (hr _) (hr i)]
      rwa [RChoice.fieldBonds, ite_eq_left ht] at hl
    have he := hni (ei.symm z) l hb hl
    rw [ei.apply_symm_apply] at he
    exact (hnj (ei.symm z) l hb hl').trans he.symm
  · intro R
    have hm : MeasurePreserving a ((ϱ.form j).τ X) ((ϱ.form j).τ X) :=
      (s.measurePreserving.comp si.measurePreserving).comp (sj.measurePreserving.symm sj.equiv)
    exact (hm.prod (MeasurePreserving.id _)).comp ((hpj R).comp ((hpi R).symm ei))

end CoreLean.WilsonLoop.StepFrame.IsConstructed
