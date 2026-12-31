module

public import CoreLean.WilsonLoop.Proof.TwinBirthMap

/-!
# Reading treatments from the final history

For the twin in [WL] `lem:matched-decomposition`, `birthExceptions` records exactly the
second-class answers at birth among the operations omitted by the twin. The answers of
one operation give the bounds needed to skip it, even when the final history has further
actions at the same site (Core `lem:operation-gluing`, Supplement `S-def:matched-terms`(iii)).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.CubeSystem

open Cubes CubeGrid Density

variable {C : CubeSystem} {n i : ℕ} {hn : n ≤ C.k} {hi : i ≤ C.k}
  {𝔥 : C.HistorySlot n hn → HistoryMark} {O : Set ℕ}

/-- The sites where a skipped treatment adds to `Ω_j` at birth (Core, after
`lem:r-integrals`). A left component makes no change and the first class is born later. -/
def birthExceptions (𝔥 : C.HistorySlot n hn → HistoryMark) (O : Set ℕ) (j : ℕ) :
    Set (Site C.size) :=
  {x | j ∈ O ∧ birthMap 𝔥 O x = j ∧
    (markAt 𝔥 j x).2.map (fun o ↦ (o.1, o.2.1)) = some (true, false)}

@[simp]
theorem mem_birthExceptions {x : Site C.size} :
    x ∈ birthExceptions 𝔥 O i ↔ i ∈ O ∧ birthMap 𝔥 O x = i ∧
      (markAt 𝔥 i x).2.map (fun o ↦ (o.1, o.2.1)) = some (true, false) := Iff.rfl

/-- A site with a remaining mark belongs to a recorded birth region
(Core `def:treated-components`(iv)). -/
theorem exists_birthRegion_of_isRemaining (hin : i ≤ n) {x : Site C.size}
    (h : OperationMarks.historyMark.IsRemaining (markAt 𝔥 i x)) :
    ∃ Y, BirthRegion 𝔥 i Y ∧ x ∈ Y := by
  cases i with
  | zero =>
    rw [markAt_zero] at h
    exact absurd h (OperationMarks.not_isRemaining_of_mem_plain
      OperationMarks.historyMark.trivial_mem)
  | succ j =>
    let q : C.HistorySlot n hn := ⟨⟨j, hin⟩, (C.s (j + 1) (hin.trans hn)).cubeOf x⟩
    have hxq : x ∈ q.sites := mem_sites_cubeOf x
    have hq : (q.1 : ℕ) + 1 = j + 1 := rfl
    rw [markAt_of_mem hq hxq] at h
    obtain ⟨c, hc⟩ := q.exists_sites_subset (hj := hin.trans hn) hq
    have hc' : c ∈ C.remainingCubes .historyMark 𝔥 (j + 1) (hin.trans hn) :=
      mem_remainingCubes.2 ⟨q, hq, hc, h⟩
    obtain ⟨Y, hY, hcY⟩ := exists_mem_touchComponents hc'
    refine ⟨_, .inr ⟨_, Y, hY, rfl⟩, mem_unionSites.2 ?_⟩
    rwa [mem_sites.1 (hc hxq)]

/-- Read a skipped operation from the final marks. Every marked component is born at
or after this order, strictly after for the first class ([WL] `lem:matched-decomposition`). -/
theorem birthMap_of_operationIndex {ℓ : Label C i} {P : OperationParams}
    {S : Finset (Finset (C.pi i hi).Idx)} (hS : S ⊆ ℓ.smallOldComponents P)
    {𝔤 : C.HistorySlot i hi → HistoryMark} (hp : OperationMarks.historyMark.PlainAt 𝔤)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) (hin : i ≤ n) (ho : i ∈ O)
    (he : markAt (ℓ.operationIndex .historyMark 𝔤 p) i = markAt 𝔥 i)
    (X : Finset (C.pi i hi).Idx) (hX : X ∈ S) (x : Site C.size)
    (hx : x ∈ (C.pi i hi).unionSites X) :
    i < birthMap 𝔥 O x ∨ birthMap 𝔥 O x = i ∧ X ∉ p.2.choice.first ∧
      (X ∈ p.2.choice.treated → x ∈ birthExceptions 𝔥 O i) := by
  have hu := Label.mem_smallOldComponents.1 (hS hX)
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hi hu.one_le x
  have hm : markAt 𝔥 i x = OperationMarks.historyMark.mark (𝔤 q)
      (Label.operationAnswers p X) := by
    rw [← he, markAt_of_mem hq hxq, Label.operationIndex_of_mem hS hq hX
      ((q.sites_subset_iff_of_mem hxq hu.isUnion_r).2 hx)]
  by_cases hf : X ∈ p.2.choice.first
  · have hx' : x ∈ firstSites 𝔥 i := by
      rwa [mem_firstSites, hm, Label.isFirstClass_operationAnswers_iff (hp q hq)]
    have hE : BirthRegion 𝔥 i (firstSites 𝔥 i) := .inl rfl
    have := hE.birthOrder_le_birthMap hin ho hx'
    rw [birthOrder_firstSites] at this
    exact .inl this
  have hrem : OperationMarks.historyMark.IsRemaining (markAt 𝔥 i x) := by
    rw [hm, OperationMarks.isRemaining_mark_iff (hp q hq)]
    exact decide_eq_false hf
  obtain ⟨Y, hY, hxY⟩ := exists_birthRegion_of_isRemaining hin hrem
  rcases (le_birthOrder.trans (hY.birthOrder_le_birthMap hin ho hxY)).eq_or_lt with heq | hlt
  · refine .inr ⟨heq.symm, hf, fun ht ↦ mem_birthExceptions.2 ⟨ho, heq.symm, ?_⟩⟩
    rw [hm]
    change some (decide (X ∈ p.2.choice.treated), decide (X ∈ p.2.choice.first)) = _
    simp [ht, hf]
  exact .inl hlt

/-- The last step answers of a fresh term recover its region of large fields
(Core `lem:step-gluing`). -/
theorem stepSites_stepOptIndex {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {ϱ : Density C G i} {hk : i < C.k} {𝔤 : ϱ.TermMarks hk.le} {c : DensityConstants C G}
    (σ : Option (ϱ.StepData c hk)) (a : ℝ) (t : ((ϱ.stepOpt σ).mulFactor a).Index) :
    stepSites (stepOptIndex .historyMark 𝔤 a σ t) (i + 1) =
      (((ϱ.stepOpt σ).mulFactor a).term t).label.Z (i + 1) := by
  cases σ with
  | none => exact t.elim
  | some σ =>
    obtain ⟨j, p⟩ := t
    rw [label_term_mulFactor_stepOpt_some, Label.Z, Label.step_Λ_succ,
      Label.StepTermIndex.newΛ_choice, ← unionSites_compl]
    exact stepSites_index p (𝔤 j)

end CoreLean.WilsonLoop.CubeSystem
