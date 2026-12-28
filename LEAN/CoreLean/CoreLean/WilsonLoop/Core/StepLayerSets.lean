module

public import CoreLean.WilsonLoop.Core.StepTermSets

@[expose] public section

/-!
# The sets of the potentials of a step

Core, the proof of `thm:step-density`. The potential of a domain `Y'` of `π_n` whose coarse set lies in `X` reads the pair at the sites of `Y'^∼` in the set `W` of the pairs of the
step, and the boundary field at the bonds which start in `Y'`. With the choice of the sets of `HistoryTests.BoundaryChangeStep.termSets` these sites are sites at which the new
boundary term with the domain `X` reads the pair, these bonds are bonds at which it reads the boundary field, and the bounds of the arguments hold there.

* `coarseSet_eq_activityCentre`: the coarse set of a domain is the set by which the activities are ordered.
* `HistoryTests.BoundaryChangeStep.LayerSets`, `HistoryTests.BoundaryChangeStep.layerSets`: the statements on the sets for the potential of one domain.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

/-- **The coarse set of a domain** `Y`, formed with the points of the grids, is the union of the cubes of `π_{n+1}` which contain a cube of `Y^{∼3}`. -/
theorem coarseSet_eq_activityCentre {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) (Y : Finset (scaleGrid S n).Idx) :
    coarseSet S hj Y = CubeGrid.activityCentre (stepGrid S (Nat.le_of_succ_le hj)) (stepGrid S hj) Y := by
  have h : (stepGrid S (Nat.le_of_succ_le hj)).side ∣ (stepGrid S hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
  have e3 : Cubes.enlargeIter 3 Y = Contracted.Grid.tilde (g := scaleGrid S n) (Contracted.Grid.tilde (Contracted.Grid.tilde Y)) := by
    rw [← enlarge_scaleGrid, ← enlarge_scaleGrid, ← enlarge_scaleGrid]
    rw [Cubes.enlargeIter_succ, Cubes.enlargeIter_succ, Cubes.enlargeIter_succ]
    rfl
  have e4 := fun c' => Finset.ext_iff.1 e3 c'
  ext c
  refine (Finset.mem_image.trans ?_).trans (CubeGrid.mem_activityCentre (g := stepGrid S (Nat.le_of_succ_le hj)) (G := stepGrid S hj) (Z₀ := Y) (c := c)).symm
  exact ⟨fun ⟨c', hc', e⟩ => ⟨c', (e4 c').2 hc', (parent_eq_K h (scaleCells_succ S hj) c').trans e⟩, fun ⟨c', hc', e⟩ =>
    ⟨c', (e4 c').1 hc', (parent_eq_K h (scaleCells_succ S hj) c').symm.trans e⟩⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

variable (S : H.BoundaryChangeStep eM₁ R₂ σ) {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} (hmw : mw ≤ (oldSeq S.seqDom n).mM) (hC : RetainedBaseCells (oldSeq S.seqDom n) mw)

/-- **The statements on the sets for the potential of a domain `Y'` of `π_n`**: the zones `Y_t`, `Y_s` of the bounds contain `Y'^∼` in the set `W_p` of the pairs of the
step; the sites of `Y'^∼` in `W_p` are sites of `D`; and the bonds which start in `Y'` are bonds at which the term reads the boundary field, if they carry one. -/
structure LayerSets (Y' : Finset (scaleGrid S.seqDom n).Idx) (Y D : Finset (Site (SequenceAverages.N0 S.seqDom))) (Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT)))
    (Rb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))) : Prop where
  zone_t : tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') ∩ latSupport S.seqDom S.seqDom.pairSupport ⊆ Yt
  zone_s : tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') ∩ latSupport S.seqDom S.seqDom.pairSupport ⊆ Ys
  sites : ∀ y, S.seqDom.ef y ∈ tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') → y ∈ S.seqDom.pairSupport → y ∈ D
  start : ∀ b : Bd S.seqDom n, levelPoint S.seqDom n b.2 ∈ gset S.seqDom n Y' → (fineRec hmw hC b).2 ∈ Y
  bonds : ∀ b : Bd S.seqDom n, levelPoint S.seqDom n b.2 ∈ gset S.seqDom n Y' → b ∈ S.castBonds S.boundaryBonds → fineRec hmw hC b ∈ Rb

variable {S hmw hC} {Λ : Finset (C.r (n + 1) hk).Idx}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The sites within `Ma₁` of `Ω₁` lie in the support of the label. -/
theorem pairSupport_subset_labelSites {y : Site (SequenceAverages.N0 S.seqDom)} (hy : y ∈ S.seqDom.pairSupport) : y ∈ S.labelSites := by
  obtain ⟨z, hz, h⟩ := DomainSeq.Support.pairSupport_subset (D := (ℓ.step σ S.hLR).toDomainSeq) (W := (ℓ.step σ S.hLR).support)
    (fun x v hv h => (ℓ.step σ S.hLR).mem_support_of_dinf_le (Nat.succ_pos n) hv h) hy
  exact Finset.mem_image.2 ⟨z, Finset.mem_coe.1 hz, h⟩

/-- **The choice of the sets has these properties for every domain whose coarse set lies in `X`.** -/
theorem layerSets (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hnew : σ.newΛ = Λ) {k : ℕ} (hk1 : 1 ≤ k) (h2 : 2 ≤ C.M * C.L)
    {Sb : ℕ → Set (Fin 4 × Site C.size)} (hSb : Sb (n + 1) = (ℓ.step σ S.hLR).boundaryBonds (n + 1)) {X : Finset (C.pi (n + 1) hk).Idx}
    {Y' : Finset (scaleGrid S.seqDom n).Idx} (hY' : coarseSet S.seqDom hj Y' ⊆ X) :
    S.LayerSets hmw hC Y' (S.termSites k X) (S.termSites k X ∩ S.labelSites)
      (tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (S.boundZone k X) ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)))
      (S.boundZone k X ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)))
      (S.readRecs Sb k X (Fin.last n)) := by
  have hX : ∀ {y : Site (SequenceAverages.N0 S.seqDom)}, S.seqDom.ef y ∈ tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') →
      y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.pi (n + 1) hk).unionSites X := fun h =>
    cast_mem_unionSites_of_mem_gset hj (gset_mono (X := coarseSet S.seqDom hj Y') hY' (tilde_gset_sub hj Y' h))
  have hT : ∀ {y : Site (SequenceAverages.N0 S.seqDom)}, S.seqDom.ef y ∈ tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') →
      y ∈ S.termSites k X := fun h => mem_termSites.2 ((ℓ.step σ S.hLR).mem_boundarySupport.2 (Or.inl (hX h)))
  have hsub : tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') ⊆ S.boundZone k X :=
    (tilde_gset_sub hj Y').trans ((gset_mono hY').trans ((gset_eq_toTorus (ℓ.step σ S.hLR).toDomainSeq hk X).le.trans
      (toTorus_subset_readZone (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le fun z hz =>
        Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((ℓ.step σ S.hLR).mem_boundarySupport.2 (Or.inl hz))))))
  have hW : latSupport S.seqDom S.seqDom.pairSupport ⊆ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)) :=
    fun z hz x hx => by
      obtain ⟨y, hy, h⟩ := Finset.mem_image.1 (pairSupport_subset_labelSites (hz x hx))
      exact ⟨y, Finset.mem_coe.2 hy, h⟩
  have hp : ∀ b : Bd S.seqDom n, levelPoint S.seqDom n b.2 ∈ gset S.seqDom n Y' →
      S.seqDom.ef (fineRec hmw hC b).2 ∈ tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (gset S.seqDom n Y') := fun b hb =>
    Or.inl (Set.mem_of_eq_of_mem (levelPoint_ups S.seqDom hk.le b.2) hb)
  exact ⟨Set.inter_subset_inter (hsub.trans Set.subset_union_left) hW, Set.inter_subset_inter hsub hW, fun y hy h => Finset.mem_inter.2 ⟨hT hy, pairSupport_subset_labelSites h⟩,
    fun b hb => hT (hp b hb), fun b hb h => fineRec_mem_reachBondsIn (hmw := hmw) (hC := hC) (t := 1) hΛ hnew (h2.trans (Nat.le_mul_of_pos_left _ hk1)) hSb h (hX (hp b hb))
      ((dinf_self _).trans_le (Nat.zero_le _))⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
