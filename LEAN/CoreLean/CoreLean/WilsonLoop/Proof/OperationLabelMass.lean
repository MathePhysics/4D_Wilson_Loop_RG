module

public import CoreLean.WilsonLoop.Core.LabelAgreeAbove
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.LabelMassFibres
public import CoreLean.WilsonLoop.Proof.OperationFibres
public import CoreLean.WilsonLoop.Proof.RetainedMarks

/-!
# One 𝐑-operation preserves the mass at every label

The parts of an 𝐑-operation with the same operation index are summed into one term of the new
density (Core `eq:r-exponentiation`, `Proof/OperationFibres.lean`). This file proves that they all
have the label of that term, so that the operation keeps the total mass of the terms with a given
label.

Two parts of one fibre may come from different terms of the old density: a component of the first
class leaves no mark, so the index of a part does not see what the old term was there. In such a
component the new label has no large fields. Elsewhere the two parts have the same marks, and the
label is a local function of the marks (the condition (L) of Core `def:local-density`). The freeness
of the treated components (Core `def:treated-components`(v)) leaves room for the width of (L).

## Main statements

* `Label.RChoice.TreatsSmallOld.not_near_of_mem_firstRegion`: `3c + 2` layers of cubes of `𝗋_n`
  separate the components of the first class from the other large fields.
* `Label.exists_near_of_mem_boundarySupport`: the support of a term on one cube stays within eight
  layers of cubes of `𝗋_n` of that cube or of a relic region near it.
* `StepFrame.IsStepOf.isFresh_indexing`: the density after a step is indexed as a fresh density.
* `StepFrame.mem_Λ_rLabel_iff`: the operation index gives the region `Λ_n` of the new label.
* `StepFrame.rLabel_eq_of_operationIndex_eq`: parts with the same operation index have the same new
  label.
* `StepFrame.IsOperationOf.label_termOfPart`: the term of a part has the label of the part.
* `StepFrame.IsOperationOf.sameLabelMasses`: the parts and the new density have the same mass at
  every label.

## References

Core `eq:r-exponentiation`, `thm:r-operation`(iii), (iv), `lem:operation-gluing`,
`lem:operation-seeds`, `def:label`, `def:local-density`, `def:treated-components`,
`def:other-terms`. [WL] `prop:large-field-weight`.
-/

@[expose] public noncomputable section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-! ### Distances in layers of cubes -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

/-- The large fields of the new label of an operation are those of the old one outside the
components of the first class (Core, `def:label`). -/
theorem notMem_rLabel_Λ_iff {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n} {x : Site C.size} :
    x ∉ (ℓ.rLabel ρ hLR).Λ n ↔ x ∈ ℓ.Z n ∧ x ∉ ρ.firstRegion := by
  rw [rLabel_Λ_self, mem_union, not_or, Z, mem_compl]

/-- The sites of a component of the second class are large fields of the new label. -/
theorem RChoice.notMem_rLabel_Λ_of_mem_sdiff {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated \ ρ.first) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∉ (ℓ.rLabel ρ hLR).Λ n :=
  notMem_rLabel_Λ_iff.2 ⟨ρ.unionSites_subset_Z (mem_sdiff.1 hX).1 hx,
    disjoint_left.1 (ρ.disjoint_firstRegion_of_mem_sdiff hX) hx⟩

/-- **The components of the first class are far from the other large fields** (Core,
`def:treated-components`(v)): `3c + 2` layers of cubes of `𝗋_n` separate them from the region `Z_n`
of the new label. -/
theorem RChoice.TreatsSmallOld.not_near_of_mem_firstRegion {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n) {x y : Site C.size}
    (hx : x ∉ (ℓ.rLabel ρ hLR).Λ n) (hy : y ∈ ρ.firstRegion) :
    ¬ Near (3 * P.width + 2) ((C.r n ℓ.ord_le).cubeOf x) ((C.r n ℓ.ord_le).cubeOf y) := by
  intro h
  obtain ⟨hxZ, hxf⟩ := notMem_rLabel_Λ_iff.1 hx
  obtain ⟨X, hX, hyX⟩ := ρ.mem_firstRegion.1 hy
  have hne : ℓ.compAt x ≠ X := fun he ↦
    hxf (ρ.mem_firstRegion.2 ⟨X, hX, he ▸ mem_unionSites_compAt hxZ⟩)
  have hcover {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Site C.size}
      (hz : z ∈ (C.pi n ℓ.ord_le).unionSites Y) :
      (C.r n ℓ.ord_le).cubeOf z ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) Y :=
    mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) Y hz)
  obtain ⟨c, hxc, hcy⟩ := Near.exists_mid (a := P.width) (b := 2 * P.width + 2)
    (h.mono (by omega))
  exact disjoint_left.1
    ((hρ X (ρ.first_subset hX)).free _ (compAt_mem_largeComponents hxZ) hne)
    (mem_enlargeIter.2 ⟨_, hcover hyX, hcy.symm⟩)
    (mem_enlargeIter.2 ⟨_, hcover (mem_unionSites_compAt hxZ), hxc⟩)

variable (ℓ) in
/-- A site of the set `X_q^+` of a relic region lies within two layers of cubes of `𝗋_n` of the
region (Core, `def:label`, the paragraph on the relic regions). -/
theorem exists_near_of_mem_relicPlus {q : ℕ × Finset (Site C.size)} (hq : q.1 ≤ n)
    {x : Site C.size} (hx : x ∈ C.relicPlus q) :
    ∃ z ∈ q.2, Near 2 ((C.r n ℓ.ord_le).cubeOf x) ((C.r n ℓ.ord_le).cubeOf z) := by
  have hqk : q.1 ≤ C.k := hq.trans ℓ.ord_le
  rw [CubeSystem.relicPlus, dite_eq_left hqk] at hx
  obtain ⟨d, hd, hdx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
  refine ⟨(C.r q.1 hqk).centre d, mem_inner.1 hd (centre_mem_sites d), ?_⟩
  have h := CubeGrid.Near.parent (C.r_side_dvd_r_of_le hq ℓ.ord_le) hdx.symm
  rwa [parent_cubeOf (C.r_side_dvd_r_of_le hq ℓ.ord_le), ← cubeOf_centre_eq_parent
    (C.r_side_dvd_r_of_le hq ℓ.ord_le)] at h

variable (ℓ) in
/-- **The reach of the support `□^♮` of a term on one cube** (Core, `def:other-terms`(ii), (iii)),
in layers of cubes of `𝗋_n`: a site of it lies within eight layers of the cube, or of a relic region
which has a site within six layers of the cube. -/
theorem exists_near_of_mem_boundarySupport {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} {w k : ℕ}
    (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {c : (C.pi j hj).Idx} {x : Site C.size}
    (hx : x ∈ ℓ.boundarySupport j hj w k {c}) :
    Near 8 ((C.r n ℓ.ord_le).cubeOf x) ((C.r n ℓ.ord_le).cubeOf ((C.pi j hj).centre c)) ∨
      ∃ q ∈ ℓ.relics, (∃ z ∈ q.2, Near 8 ((C.r n ℓ.ord_le).cubeOf x) ((C.r n ℓ.ord_le).cubeOf z)) ∧
        ∃ z ∈ q.2, Near 6 ((C.r n ℓ.ord_le).cubeOf ((C.pi j hj).centre c))
          ((C.r n ℓ.ord_le).cubeOf z) := by
  have hdvd : (C.pi j hj).side ∣ (C.r n ℓ.ord_le).side :=
    (C.pi_side_dvd_r hj).trans (C.r_side_dvd_r_of_le hjn ℓ.ord_le)
  have hpar {a : ℕ} {y z : Site C.size} (h : Near a ((C.pi j hj).cubeOf y) ((C.pi j hj).cubeOf z)) :
      Near a ((C.r n ℓ.ord_le).cubeOf y) ((C.r n ℓ.ord_le).cubeOf z) := by
    simpa only [parent_cubeOf hdvd] using CubeGrid.Near.parent hdvd h
  have hcube {y : Site C.size} (hy : y ∈ (C.pi j hj).unionSites (enlargeIter w {c})) :
      Near 3 ((C.r n ℓ.ord_le).cubeOf ((C.pi j hj).centre c)) ((C.r n ℓ.ord_le).cubeOf y) := by
    obtain ⟨c', hc', h⟩ := mem_enlargeIter.1 (mem_unionSites.1 hy)
    rw [mem_singleton.1 hc'] at h
    exact hpar (by rw [cubeOf_centre]; exact h.mono hw)
  rcases ℓ.mem_boundarySupport.1 hx with h | h | ⟨q, hq, h⟩
  · exact .inl ((hcube h).symm.mono (by omega))
  · obtain ⟨⟨y, hy, hxy⟩, -⟩ := ℓ.exists_dinf_le_of_mem_largeLayers h
    have h5 : k * (C.M * C.L ^ j) ≤ 5 * (C.r n ℓ.ord_le).side := by
      have h1 := ℓ.pi_side_le hjn
      have h2 := ℓ.r_side_le hjn
      calc k * (C.M * C.L ^ j) ≤ (C.R j + 4) * (C.M * C.L ^ j) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = C.M * C.R j * C.L ^ j + 4 * (C.M * C.L ^ j) := by ring
        _ ≤ _ := by omega
    exact .inl ((near_of_dinf_le (r := 5) (hxy.trans h5)).trans (hcube hy).symm)
  · obtain ⟨hq1, hq2, hq3⟩ := ℓ.mem_nearRelics.1 hq
    have hplus := fun y ↦ ℓ.exists_near_of_mem_relicPlus (x := y) (hq2.trans hjn)
    refine .inr ⟨q, hq1, ?_, ?_⟩
    · obtain ⟨d, hd, hdx⟩ := mem_enlargeIter.1 (mem_unionSites.1 h)
      obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hd
      obtain ⟨z, hz, hyz⟩ := hplus y hy
      exact ⟨z, hz, ((hpar hdx.symm).trans hyz).mono (by omega)⟩
    · unfold DistGE at hq3
      push Not at hq3
      obtain ⟨a, ha, b, hb, hab⟩ := hq3
      obtain ⟨z, hz, hbz⟩ := hplus b hb
      have h1 : dinf a b ≤ 1 * (C.r n ℓ.ord_le).side := by
        have := (C.r n ℓ.ord_le).side_pos
        omega
      exact ⟨z, hz, ((hcube ha).trans (near_of_dinf_le h1)).trans hbz⟩

end Label

namespace StepFrame

/-! ### The density after a step is fresh -/

/-- **A density formed by a step is indexed as a fresh density** (Core, `lem:step-gluing`,
`lem:operation-gluing`, `def:local-density`): its marks at the new order are without marks of an
operation, and a trivial one belongs to a cube of `Λ_{n+1}`. So every fresh density of a run has the
property which the operation on it needs. -/
theorem IsStepOf.isFresh_indexing {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {Φ : StepFrame C G} {hk : n < C.k} {K : StepConsts G} {a : ℝ}
    {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk}
    (h : Φ.IsStepOf hk K a ϱ ϱ') :
    ϱ'.indexing.IsFresh Density.OperationMarks.historyMark := by
  obtain ⟨π, hπ, hidx, -⟩ := h.exists_index
  have hlast (i') (b : (C.s (n + 1) hk).Idx) : ϱ'.index i' (.last hk b) =
      Density.StepMarks.historyMark.mark ((π i').2.answers b) :=
    (congrFun (hidx i') _).trans (Density.HistoryIndexing.stepIndex_last _ _ _ _ b)
  refine ⟨?_, ?_⟩
  · rintro i' ⟨j, b⟩ hq
    obtain rfl : j = Fin.last n := Fin.ext (Nat.succ_injective hq)
    exact Set.mem_of_eq_of_mem (hlast i' b) (Density.StepMarks.historyMark_mem_plain _)
  · rintro i' ⟨j, b⟩ hq ht
    obtain rfl : j = Fin.last n := Fin.ext (Nat.succ_injective hq)
    obtain ⟨hLR, hl⟩ := (hπ i').exists_label_eq
    have ha := Density.StepMarks.historyMark.mark.injective ((hlast i' b).symm.trans
      (ht.trans Density.StepMarks.historyMark.mark_trivial.symm))
    have hΛ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ (π i').2.newΛ := by
      simpa using (Prod.mk.inj (Prod.mk.inj ha).2).2
    have hsub : (C.s (n + 1) hk).sites b ⊆ (C.r (n + 1) hk).unionSites (π i').2.newΛ :=
      (sites_subset_unionSites_iff (C.s_side_dvd_r hk)).2 hΛ
    have hl' : (ϱ'.density.term i').label =
      (ϱ.density.term (π i').1).label.step (π i').2.choice hLR := hl
    rwa [hl', Label.step_Λ_succ, Label.StepTermIndex.newΛ_choice]

/-! ### The label of a part is read from its index -/

section Index

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} {P : ROperationParams}
  {p p' : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) ×
    (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)}

/-- The orientations which the index of a part records, those of the components of the second class
(Core, `lem:operation-gluing`), with the choice of the treated components. -/
def recordedChoice (p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) ×
    (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)) :
    (ϱ.density.term p.1).label.Orientations (ϱ.oldComponents P p.1) ×
      (ϱ.density.term p.1).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P p.1) :=
  open Classical in
  (fun X ↦ if X.1 ∈ p.2.2.choice.treated \ p.2.2.choice.first then p.2.1 X else 1, p.2.2)

variable [NeZero N]

/-- In a component of the first class the index of a part is trivial (Core,
`lem:operation-gluing`). -/
theorem operationIndex_of_mem_firstRegion {q : C.HistorySlot n hn} {x : Site C.size}
    (hxq : x ∈ q.sites) (hx : x ∈ p.2.2.choice.firstRegion) :
    operationIndex ϱ P p q = .trivial := by
  obtain ⟨X, hX, hxX⟩ := p.2.2.choice.mem_firstRegion.1 hx
  exact (congrFun (operationIndex_eq_retainedMark ϱ P p) q).trans <|
    Density.retainedMark_of_first ⟨X, hX, (q.sites_subset_iff_of_mem hxq
      (p.2.2.treatsSmallOld X (p.2.2.choice.first_subset hX)).isUnion_r).2 hxX⟩

/-- Outside the components of the first class the index of a part is that of the old term with the
marks of the operation (Core, `lem:operation-gluing`). -/
theorem operationIndex_of_notMem_firstRegion {q : C.HistorySlot n hn} {x : Site C.size}
    (hxq : x ∈ q.sites) (hx : x ∉ p.2.2.choice.firstRegion) :
    operationIndex ϱ P p q = (ϱ.density.term p.1).label.operationIndex
      Density.OperationMarks.historyMark (ϱ.index p.1) (recordedChoice p) q :=
  (congrFun (operationIndex_eq_retainedMark ϱ P p) q).trans <|
    Density.retainedMark_of_not_first fun ⟨X, hX, hqX⟩ ↦
      hx (p.2.2.choice.mem_firstRegion.2 ⟨X, hX, hqX hxq⟩)

variable (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark)
  (hZ : ∀ i (q : C.HistorySlot n hn), ¬ q.sites ⊆ (ϱ.density.term i).label.Z n →
    ϱ.index i q = .trivial)
  {hLR : 27 < C.L * C.R n}

include hF hZ in
/-- **The region `Λ_n` of the new label is read from the index of the part** (Core, `def:label`,
`lem:operation-gluing`): it consists of the cubes of `𝗌_n` with the trivial mark. -/
theorem mem_Λ_rLabel_iff {q : C.HistorySlot n hn} (hq : (q.1 : ℕ) + 1 = n) {x : Site C.size}
    (hxq : x ∈ q.sites) :
    x ∈ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n ↔
      operationIndex ϱ P p q = .trivial := by
  rw [Label.rLabel_Λ_self, mem_union]
  by_cases hx : x ∈ p.2.2.choice.firstRegion
  · exact iff_of_true (.inr hx) (operationIndex_of_mem_firstRegion hxq hx)
  rw [operationIndex_of_notMem_firstRegion hxq hx, or_iff_left hx]
  refine ⟨fun hΛ ↦ ?_, fun h ↦ hF.subset_Λ p.1 q hq
    (Label.index_eq_of_operationIndex_eq_trivial (ϱ.oldComponents_subset P p.1)
      (hF.plain p.1) h) hxq⟩
  have hqZ : ¬ q.sites ⊆ (ϱ.density.term p.1).label.Z n := fun h ↦ mem_compl.1 (h hxq) hΛ
  rw [Label.operationIndex_of_forall_not fun X hX _ hqX ↦ hqZ (hqX.trans
    (Label.mem_smallOldComponents.1 (ϱ.oldComponents_subset P p.1 hX)).unionSites_subset_Z)]
  exact hZ p.1 q hqZ

variable (h : operationIndex ϱ P p = operationIndex ϱ P p')

include hF hZ h

/-- Parts with the same index have the same region `Λ_n` in their new labels. -/
theorem mem_Λ_rLabel_iff_of_operationIndex_eq (x : Site C.size) :
    x ∈ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n ↔
      x ∈ ((ϱ.density.term p'.1).label.rLabel p'.2.2.choice hLR).Λ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp only [Label.Λ_zero]
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn h1 x
  rw [mem_Λ_rLabel_iff hF hZ hq hxq, mem_Λ_rLabel_iff hF hZ hq hxq, h]

omit hZ in
/-- **The old terms of two parts with the same index have the same marks** away from their
components of the first class (Core, `lem:operation-gluing`). -/
theorem agreeOn_index_of_operationIndex_eq {A : Finset (C.r n hn).Idx}
    (hA : ∀ y, (C.r n hn).cubeOf y ∈ A → y ∉ p.2.2.choice.firstRegion)
    (hA' : ∀ y, (C.r n hn).cubeOf y ∈ A → y ∉ p'.2.2.choice.firstRegion) :
    C.AgreeOn ((C.r n hn).unionSites A) (ϱ.index p.1) (ϱ.index p'.1) := by
  intro q hq
  obtain ⟨y, hy⟩ := q.sites_nonempty
  have hyA := mem_unionSites.1 (Set.mem_ofPred.1 hq hy)
  have hpq := congrFun h q
  rw [operationIndex_of_notMem_firstRegion hy (hA y hyA),
    operationIndex_of_notMem_firstRegion hy (hA' y hyA)] at hpq
  exact (Label.index_eq_of_operationIndex_eq (ϱ.oldComponents_subset P p.1)
    (ϱ.oldComponents_subset P p'.1)
    (hF.plain p.1) (hF.plain p'.1) hpq).1

/-- The treated components of two parts with the same index contain the same sites of the region
`Z_n` of their new labels (Core, `prop:operation-locality`). -/
theorem mem_region_iff_of_notMem_Λ {x : Site C.size}
    (hx : x ∉ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n) :
    (x ∈ p.2.2.choice.region ↔ x ∈ p'.2.2.choice.region) ∧
      x ∉ p.2.2.choice.firstRegion ∧ x ∉ p'.2.2.choice.firstRegion := by
  have hx' := mt (mem_Λ_rLabel_iff_of_operationIndex_eq hF hZ h x).2 hx
  rw [Label.notMem_rLabel_Λ_iff] at hx hx'
  refine ⟨(Label.mem_region_iff_of_operationIndex_eq (p := recordedChoice p)
    (p' := recordedChoice p') (ϱ.oldComponents_subset P p.1) (ϱ.oldComponents_subset P p'.1)
    (hF.plain p.1) (hF.plain p'.1) fun q hxq ↦ ?_).1, hx.2, hx'.2⟩
  exact (operationIndex_of_notMem_firstRegion hxq hx.2).symm.trans
    ((congrFun h q).trans (operationIndex_of_notMem_firstRegion hxq hx'.2))

/-- The old terms of two parts with the same index have the same marks within `w ≤ c` layers of a
set of cubes each of which is within eight layers of a large field of the new labels. -/
theorem agreeOn_index_enlargeIter {w : ℕ} (hw : w ≤ P.width) {K : Finset (C.r n hn).Idx}
    (hK : ∀ c ∈ K, ∃ z, z ∉ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n ∧
      Near 8 c ((C.r n hn).cubeOf z)) :
    C.AgreeOn ((C.r n hn).unionSites (enlargeIter w K)) (ϱ.index p.1) (ϱ.index p'.1) := by
  have h3 := P.three_le_width
  refine agreeOn_index_of_operationIndex_eq hF h (fun y hy hyf ↦ ?_) fun y hy hyf ↦ ?_ <;>
    obtain ⟨c, hc, hcy⟩ := mem_enlargeIter.1 hy <;> obtain ⟨z, hz, hcz⟩ := hK c hc
  · exact p.2.2.treatsSmallOld.not_near_of_mem_firstRegion hLR hz hyf
      ((hcz.symm.trans hcy).mono (by omega))
  · exact p'.2.2.treatsSmallOld.not_near_of_mem_firstRegion hLR
      (mt (mem_Λ_rLabel_iff_of_operationIndex_eq hF hZ h z).2 hz) hyf
      ((hcz.symm.trans hcy).mono (by omega))

/-- **The sets of the new labels of two parts with the same index agree** (Core,
`lem:operation-seeds`, `def:local-density`(L)): where the new labels have no large fields they are
trivial, and elsewhere the label is a local function of the marks. -/
theorem agreeIn_rLabel_of_operationIndex_eq {w : ℕ} (hw : w ≤ P.width)
    (hL : ϱ.indexing.LabelsLocal w) (x : Site C.size) :
    ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).AgreeIn
      ((ϱ.density.term p'.1).label.rLabel p'.2.2.choice hLR) {x} := by
  by_cases hx : x ∈ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n
  · have hx' := (mem_Λ_rLabel_iff_of_operationIndex_eq hF hZ h x).1 hx
    have ht := Label.agreeIn_top_of_subset_Λ (singleton_subset_iff.2 hx)
    have ht' := Label.agreeIn_top_of_subset_Λ (singleton_subset_iff.2 hx')
    exact fun j ↦ ⟨(ht j).1.trans (ht' j).1.symm, (ht j).2.1.trans (ht' j).2.1.symm,
      (ht j).2.2.trans (ht' j).2.2.symm⟩
  · obtain ⟨hr, hf, hf'⟩ := mem_region_iff_of_notMem_Λ hF hZ h hx
    have hag := hL {(C.r n hn).cubeOf x} p.1 p'.1 (agreeOn_index_enlargeIter hF hZ h hw
      fun c hc ↦ ⟨x, hx, by rw [mem_singleton.1 hc]; exact near_refl _ _⟩)
    refine (hag.mono (singleton_subset_iff.2 (mem_unionSites.2
      (subset_enlargeIter _ _ (mem_singleton_self _))))).rLabel (fun y hy ↦ ?_) (fun y hy ↦ ?_) hLR
    · rwa [mem_singleton.1 hy]
    · rw [mem_singleton.1 hy]
      exact iff_of_false hf hf'

/-- A component of the second class of a part lies in one of every part with the same index. -/
theorem exists_unionSites_subset_of_operationIndex_eq (hLR : 27 < C.L * C.R n)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ p.2.2.choice.treated \ p.2.2.choice.first) :
    ∃ X' ∈ p'.2.2.choice.treated \ p'.2.2.choice.first,
      (C.pi n hn).unionSites X ⊆ (C.pi n hn).unionSites X' := by
  have hXt := (mem_sdiff.1 hX).1
  have hreg := fun x (hx : x ∈ (C.pi n hn).unionSites X) ↦
    mem_region_iff_of_notMem_Λ hF hZ h
      (p.2.2.choice.notMem_rLabel_Λ_of_mem_sdiff (hLR := hLR) hX hx)
  have hsub : (C.pi n hn).unionSites X ⊆ p'.2.2.choice.region := fun x hx ↦
    (hreg x hx).1.1 (p.2.2.choice.unionSites_subset_region hXt hx)
  have hbox := p.2.2.choice.isRelicBox X hX
  obtain ⟨x, hx⟩ := hbox.nonempty
  obtain ⟨X', hX', hxX'⟩ := p'.2.2.choice.mem_region.1 (hsub hx)
  refine ⟨X', mem_sdiff.2 ⟨hX', fun hf ↦ (hreg x hx).2.2
    (p'.2.2.choice.mem_firstRegion.2 ⟨X', hf, hxX'⟩)⟩, ?_⟩
  exact (p'.2.2.choice.subset_or_disjoint_unionSites hbox.isDinfPreconnected
    (hsub.trans p'.2.2.choice.region_subset_Z) hX').resolve_right
      fun hd ↦ disjoint_left.1 hd hx hxX'

/-- **The components of the second class are the same** for two parts with the same index (Core,
`thm:r-operation`(iii)). -/
theorem exists_unionSites_eq_of_operationIndex_eq (hLR : 27 < C.L * C.R n)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ p.2.2.choice.treated \ p.2.2.choice.first) :
    ∃ X' ∈ p'.2.2.choice.treated \ p'.2.2.choice.first,
      (C.pi n hn).unionSites X' = (C.pi n hn).unionSites X := by
  obtain ⟨X', hX', h1⟩ := exists_unionSites_subset_of_operationIndex_eq hF hZ h hLR hX
  obtain ⟨Y, hY, h2⟩ := exists_unionSites_subset_of_operationIndex_eq hF hZ h.symm hLR hX'
  obtain ⟨x, hx⟩ := (p.2.2.choice.isRelicBox X hX).nonempty
  have hXY : X = Y := Label.eq_of_mem_unionSites_of_mem_largeComponents
    (p.2.2.choice.treated_subset (mem_sdiff.1 hX).1)
    (p.2.2.choice.treated_subset (mem_sdiff.1 hY).1) hx (h2 (h1 hx))
  exact ⟨X', hX', (hXY ▸ h2).antisymm h1⟩

/-- **A kept relic region of the old term of a part is one of the old term of every part with the
same index** (Core, `def:label`, `def:local-density`(L)): the support of its relic term stays far
from the components of the first class. -/
theorem mem_relics_of_operationIndex_eq {c : DensityConstants C G} {Sp : DensitySpaces N C}
    {w : ℕ} (hLR : 27 < C.L * C.R n) (hw : w ≤ P.width) (hL : ϱ.indexing.SatisfiesL c ϱ.form w)
    (hD : ∀ i, (ϱ.density.term i).IsDensityTerm c ϱ.density.couplings Sp)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ (ϱ.density.term p.1).label.relics)
    (hout : ∀ x ∈ r.2, x ∉ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n) :
    r ∈ (ϱ.density.term p'.1).label.relics := by
  classical
  obtain ⟨-, hrn⟩ := (ϱ.density.term p.1).label.relic_scale r hr
  obtain ⟨ρ, hρ, -⟩ := (hD p.1).relic r hr
  have hc := hout _ (mem_inner.1 ((hD p.1).relic_cube r hr).1 (centre_mem_sites _))
  refine hL.mem_relics (K := (((ϱ.density.term p.1).relicTerm r hr).term.support
    {((ϱ.density.term p.1).relicTerm r hr).cube}).image (C.r n hn).cubeOf)
    (agreeOn_index_enlargeIter hF hZ h (hLR := hLR) hw fun b hb ↦ ?_) hr
    fun x hx ↦ mem_unionSites.2 (mem_image_of_mem _ hx)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  rw [hρ.support_eq _ (Set.mem_singleton _)] at hx
  have hw3 : ((ϱ.density.term p.1).relicTerm r hr).term.width ≤ 3 := by
    rcases hρ.width_eq with h | h <;> omega
  rcases (ϱ.density.term p.1).label.exists_near_of_mem_boundarySupport hrn hw3 hρ.range_le hx with
    h8 | ⟨q, hq, ⟨z, hz, h8⟩, z', hz', h6⟩
  · exact ⟨_, hc, h8⟩
  -- a relic region near the marked cube does not lie in a component of the first class
  have hqZ := ((ϱ.density.term p.1).label.relic_subset_Z hq).trans
    ((ϱ.density.term p.1).label.Z_mono ((ϱ.density.term p.1).label.relic_scale q hq).2)
  refine ⟨z, Label.notMem_rLabel_Λ_iff.2 ⟨hqZ hz, fun hzf ↦ ?_⟩, h8⟩
  obtain ⟨X, hX, hzX⟩ := p.2.2.choice.mem_firstRegion.1 hzf
  have hqX := (p.2.2.choice.subset_or_disjoint_unionSites
    ((ϱ.density.term p.1).label.relic_box q hq).isDinfPreconnected hqZ
      (p.2.2.choice.first_subset hX)).resolve_right fun hd ↦ disjoint_left.1 hd hz hzX
  have h3 := P.three_le_width
  exact p.2.2.treatsSmallOld.not_near_of_mem_firstRegion hLR hc
    (p.2.2.choice.mem_firstRegion.2 ⟨X, hX, hqX hz'⟩) (h6.mono (by omega))

/-- The relic regions of the new label of a part are relic regions of the new label of every part
with the same index (Core, `def:label`, `thm:r-operation`(iii)). -/
theorem relics_rLabel_subset_of_operationIndex_eq {c : DensityConstants C G}
    {Sp : DensitySpaces N C} {w : ℕ} (hw : w ≤ P.width) (hL : ϱ.indexing.SatisfiesL c ϱ.form w)
    (hD : ∀ i, (ϱ.density.term i).IsDensityTerm c ϱ.density.couplings Sp) :
    ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).relics ⊆
      ((ϱ.density.term p'.1).label.rLabel p'.2.2.choice hLR).relics := by
  intro r hr
  rw [Label.mem_rLabel_relics] at hr ⊢
  rcases hr with ⟨X, hX, rfl⟩ | ⟨hr, hnot⟩
  · obtain ⟨X', hX', he⟩ := exists_unionSites_eq_of_operationIndex_eq hF hZ h hLR hX
    exact .inl ⟨X', hX', congrArg (Prod.mk n) he⟩
  have hd := p.2.2.choice.disjoint_region_of_relic hr hnot
  have hout : ∀ x ∈ r.2, x ∉ ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).Λ n := fun x hx ↦
    Label.notMem_rLabel_Λ_iff.2 ⟨(ϱ.density.term p.1).label.Z_mono
      ((ϱ.density.term p.1).label.relic_scale r hr).2
        ((ϱ.density.term p.1).label.relic_subset_Z hr hx),
      fun hf ↦ disjoint_left.1 hd hx (p.2.2.choice.firstRegion_subset_region hf)⟩
  refine .inr ⟨mem_relics_of_operationIndex_eq hF hZ h hLR hw hL hD hr hout, fun hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := ((ϱ.density.term p.1).label.relic_box r hr).nonempty
  exact disjoint_left.1 hd hx
    ((mem_region_iff_of_notMem_Λ hF hZ h (hout x hx)).1.2 (hsub hx))

/-- **Parts of an operation with the same index have the same new label** (Core,
`eq:r-exponentiation`, `thm:r-operation`(iii), (iv), `lem:operation-gluing`), for a fresh density
with the condition (L) of `def:local-density` at a width `w ≤ c`, whose marks are trivial at the
cubes which do not lie in `Z_n`. -/
theorem rLabel_eq_of_operationIndex_eq {c : DensityConstants C G} {Sp : DensitySpaces N C}
    {w : ℕ} (hw : w ≤ P.width) (hL : ϱ.indexing.SatisfiesL c ϱ.form w)
    (hD : ∀ i, (ϱ.density.term i).IsDensityTerm c ϱ.density.couplings Sp) :
    (ϱ.density.term p.1).label.rLabel p.2.2.choice hLR =
      (ϱ.density.term p'.1).label.rLabel p'.2.2.choice hLR := by
  have hag := agreeIn_rLabel_of_operationIndex_eq hF hZ h (hLR := hLR) hw hL.labelsLocal
  have hx := fun x : Site C.size ↦ mem_singleton_self x
  exact Label.ext (funext fun j ↦ Finset.ext fun x ↦ (hag x).mem_Ω_iff (hx x) j)
    (funext fun j ↦ Finset.ext fun x ↦ (hag x).mem_Λ_iff (hx x) j)
    (funext fun j ↦ Finset.ext fun x ↦ (hag x).mem_S_iff (hx x) j)
    ((relics_rLabel_subset_of_operationIndex_eq hF hZ h hw hL hD).antisymm
      (relics_rLabel_subset_of_operationIndex_eq hF hZ h.symm hw hL hD))

end Index

/-! ### The terms of the new density -/

namespace IsOperationOf

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {hn : n ≤ C.k} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
  {s₀ : LumpedNumbers} {K : StepConsts G} {ϱ ϱ' : IndexedDensity C G n hn}
  (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ')

/-- **The term of a part has the label of the part** (Core `eq:r-exponentiation`, `def:label`, and
the proof of `thm:r-operation`(iii), (iv), "Every measure … belongs to exactly one `𝔫`"; the index
is that of `lem:operation-gluing`): the parts which are summed into one term of the new density have
one label, with or without components of the first class. The density operated on is fresh, as
every density formed by a step is (`StepFrame.IsStepOf.isFresh_indexing`), and local with a width of
at most that of the operation. -/
theorem label_termOfPart {w : ℕ} (hd : Φ.IsConstructed w ϱ) (hw : w ≤ (op n).width)
    (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark)
    (p : (Φ.operationParts op hL s₀ ϱ).Index) :
    (ϱ'.density.term (H.termOfPart p)).label = ((Φ.operationParts op hL s₀ ϱ).term p).label := by
  obtain ⟨p', -, hp', hterm⟩ := H.exists_part (H.termOfPart p)
  obtain ⟨hLR, hlabel⟩ := hterm.exists_label_eq
  exact hlabel.trans <| rLabel_eq_of_operationIndex_eq hF hd.index_eq
    (hp'.symm.trans (H.index_termOfPart p)) hw hd.isLocal.2.1 hd.isStepDensity.isDensity.term

include H in
/-- **One operation preserves the mass at every label** (Core `eq:r-exponentiation`, the proof of
`thm:r-operation`(iii), (iv), with the index of `lem:operation-gluing`; used for [WL]
`prop:large-field-weight`): the terms with a given label have the same total mass among the parts of
the operation and in the new density. That the parts have finite total mass is assumed here; it is
`StepFrame.totalMass_operationParts_ne_top` under the hypotheses of Core `lem:r-integrals`. -/
theorem sameLabelMasses {w v : ℕ} (hd : Φ.IsConstructed w ϱ) (hd' : Φ.IsConstructed v ϱ')
    (hw : w ≤ (op n).width) (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark)
    (hf : (Φ.operationParts op hL s₀ ϱ).totalMass ≠ ∞) :
    (Φ.operationParts op hL s₀ ϱ).toDensityExpansion.SameLabelMasses
      ϱ'.density.toDensityExpansion :=
  DensityExpansion.sameLabelMasses_of_fibres H.termOfPart (H.label_termOfPart hd hw hF)
    (H.mass_eq_tsum hd hd' hf)

end IsOperationOf

end StepFrame

end CoreLean.WilsonLoop

end
