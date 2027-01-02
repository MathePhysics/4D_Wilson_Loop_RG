module

public import CoreLean.WilsonLoop.Proof.RunDescent
public import CoreLean.WilsonLoop.Proof.TwinBirthLabels

/-!
# Twins with the same surviving regions

## Main statements

For [WL] `lem:matched-decomposition`, `exists_isTrivialAtFirstStep_descentSites_eq` gives
a representative with trivial extra step, the same label and the same descent at every
order when the first descent region is empty. This also applies when every component
has birth at least two in the numbering of run B.

## Implementation notes

The replay omits operations of old order below two. A component marked at such an
operation and meeting descent at that order carries a site of the first step to the
end. The induction keeps the whole box, since later first-class treatments cannot
split it. With empty first descent, no surviving site lies below its replay birth
and no relic of an omitted operation remains.

The label and descent comparison only needs a replay. Its existence uses
`hasROperationData_historyDensity`, hence the stage room result
`exists_isStageChainRoom_historyDensity`.

## References

[WL] `lem:matched-decomposition`, `eq:young-old`, `cor:unmatched-old`, Supplement
`def:matched-terms`(iii), `lem:matched-terms`, Core `def:treated-components`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeSystem Density

variable {C : CubeSystem} {n j : ℕ} {hn : n ≤ C.k}
  {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- Missing the first region is the birth threshold two in the numbering of run B
(Supplement `def:matched-terms`(iii), [WL] `eq:young-old`). -/
theorem RegionHistory.two_le_birthScale_iff_Z_one (R : RegionHistory C n)
    {X : Finset (Site C.size)} (hX : X.Nonempty) :
    2 ≤ R.birthScale X ↔ Disjoint (R.Z 1) X := by
  rw [Nat.succ_le_iff, ← not_le, ← RegionHistory.nonempty_inter_Z_iff hX,
    ← not_disjoint_iff_nonempty_inter, not_not]

/-- Every first-step site lies in a final component, so youth at any threshold
at least two excludes such sites ([WL] `cor:unmatched-old`). -/
theorem RegionHistory.IsYoung.Z_one_eq_empty {R : RegionHistory C n} (h : R.IsYoung j)
    (hj : 2 ≤ j) (hn : 1 ≤ n) : R.Z 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨X, hX, hyX⟩ := Cubes.exists_mem_touchComponents
    (CubeGrid.mem_inner.2 (R.isUnion_Z n le_rfl y (R.Z_mono hn hy)))
  have hmem := CubeGrid.mem_unionSites.2 hyX
  exact disjoint_left.1 ((R.two_le_birthScale_iff_Z_one ⟨y, hmem⟩).1
    (hj.trans (h X hX))) hy hmem

namespace RunData

variable {E : Finset (Site C.size)} {y : Site C.size}

/-- A first-class treatment cannot split a surviving box (Core `def:treated-components`). -/
private theorem disjoint_firstRegion_of_survives {ℓ : Label C n} (ρ : ℓ.RChoice)
    (hb : C.IsRelicBox j E) (hs : E ⊆ ℓ.Z n) (hy : y ∈ E) (hf : y ∉ ρ.firstRegion) :
    Disjoint E ρ.firstRegion := by
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  obtain ⟨X, hX, hzX⟩ := ρ.mem_firstRegion.1 hz'
  have hsX := (ρ.subset_or_disjoint_unionSites hb.isDinfPreconnected hs
    (ρ.first_subset hX)).resolve_right fun hd ↦ disjoint_left.1 hd hz hzX
  exact hf (ρ.mem_firstRegion.2 ⟨X, hX, hsX hy⟩)

/-- At an operation of old order below two, a remaining component or a new relic
meets the first region of the fresh label (Core `def:treated-components`,
Supplement `def:matched-terms`(iii)). -/
private theorem young_region_last {ℓ : Label C (n + 1)} {P : OperationParams}
    {S : Finset (Finset (C.pi (n + 1) ℓ.ord_le).Idx)} (hS : S ⊆ ℓ.smallOldComponents P)
    {M : C.HistorySlot (n + 1) ℓ.ord_le → HistoryMark} (hp : OperationMarks.historyMark.PlainAt M)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) (hLR : 27 < C.L * C.R (n + 1))
    (ho : P.oldOrder (n + 1) < 2)
    (hE : BirthRegion (ℓ.operationIndex .historyMark M p) (n + 1) E ∨
      (n + 1, E) ∈ (ℓ.rLabel p.2.choice hLR).relics)
    (hrel : ∀ r ∈ ℓ.relics, r.1 ≤ n) (hy : y ∈ E) (hf : y ∉ p.2.choice.firstRegion) :
    1 ≤ n ∧ C.IsRelicBox (n + 1) E ∧ E ⊆ ℓ.Z (n + 1) ∧ (ℓ.Z 1 ∩ E).Nonempty := by
  have hex : ∃ X, ℓ.IsSmallOld P X ∧ E = (C.pi (n + 1) ℓ.ord_le).unionSites X := by
    rcases hE with (rfl | ⟨_, Y, hY, rfl⟩) | hr
    · rw [firstSites_operationIndex hS hp] at hy
      exact (hf hy).elim
    · obtain ⟨X, hX, -, rfl⟩ :=
        (Label.mem_touchComponents_remainingCubes_operationIndex hS hp).1 hY
      have hu := Label.mem_smallOldComponents.1 (hS hX)
      exact ⟨X, hu, hu.unionSites_cover⟩
    rcases (Label.mem_rLabel_relics _ _).1 hr with ⟨X, hX, he⟩ | ⟨hr, -⟩
    · exact ⟨X, p.2.treatsSmallOld X (mem_sdiff.1 hX).1, (Prod.mk.inj he).2.symm⟩
    exact (Nat.not_succ_le_self n (hrel _ hr)).elim
  obtain ⟨X, hX, rfl⟩ := hex
  exact ⟨Nat.le_of_lt_succ (hX.isActive.one_le_oldOrder.trans_lt hX.oldOrder_lt),
    hX.isRelicBox, hX.unionSites_subset_Z, hX.inter_Z_nonempty (Nat.le_of_lt_succ ho) hX.one_le⟩

variable (𝔇 : RunData C G) {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- A marked region of old order below two meeting descent, including a surviving
second-class relic, carries a site of the first step to the final order
([WL] `lem:matched-decomposition`, Supplement `def:matched-terms`(iii)). -/
theorem young_region_descent (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index)
    (hj : j ≤ n) (ho : j ∈ 𝔇.youngOrders)
    (hE : BirthRegion (𝔇.runMarks f₀ a n hn t) j E ∨
      (j, E) ∈ ((𝔇.run f₀ a n hn).term t).label.relics)
    (hy : y ∈ E) (hd : y ∈ descentSites (𝔇.runMarks f₀ a n hn t) j) :
    C.IsRelicBox j E ∧ E ⊆ ((𝔇.run f₀ a n hn).term t).label.Z n ∧
      (descentSites (𝔇.runMarks f₀ a n hn t) 1 ∩ E).Nonempty := by
  induction n with
  | zero =>
    rw [Nat.le_zero.1 hj, descentSites_zero] at hd
    exact (notMem_empty _ hd).elim
  | succ n ih =>
    let hk := Nat.le_of_succ_le hn
    let f := 𝔇.runForm f₀ a n hk
    let M := 𝔇.runMarks f₀ a n hk
    let σ := 𝔇.stepData f hn
    let i := t.1.1
    let u := stepOptParent (σ := σ) i
    let ℓ := ((𝔇.fresh f hn (a n)).term i).label
    let H := 𝔇.runMarks f₀ a (n + 1) hn t
    let hLR := C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1)
    have hr := relics_term_stepOpt (σ := σ) i
    have hcast (q) : H (HistorySlot.castSucc q) = M u q :=
      (𝔇.nextMarks_castSucc f M (a n) t q).trans (stepOptIndex_castSucc (σ := σ) i q)
    have hp := plainAt_stepOptIndex (𝔥 := M) (a := a n) StepMarks.historyMark_mem_plain σ i
    have hfirst : firstSites H (n + 1) = t.2.2.choice.firstRegion :=
      firstSites_operationIndex (Density.markedOldComponents_subset i) hp t.2
    have hf : y ∉ t.2.2.choice.firstRegion := by
      rw [← hfirst]
      exact (mem_descentSites.1 hd).2 _ hj le_rfl
    -- Read the box and its witness just before the final treatment.
    have key : 1 ≤ n ∧ C.IsRelicBox j E ∧ E ⊆ ℓ.Z (n + 1) ∧
        (descentSites (M u) 1 ∩ E).Nonempty := by
      rcases hj.eq_or_lt with rfl | hj
      · have hrel : ∀ r ∈ ℓ.relics, r.1 ≤ n := by
          intro r h
          exact (Label.relic_scale _ r (hr.subset h)).2
        obtain ⟨hn', hb, hs, hne⟩ := young_region_last
          (Density.markedOldComponents_subset i) hp t.2 hLR ho hE hrel hy hf
        have hs₁ : ℓ.Z 1 ⊆ descentSites (M u) 1 :=
          (Z_term_stepOpt_of_le (σ := σ) i hn').subset.trans
            (𝔇.label_Z_subset_descentSites_run f₀ a hk u hn')
        exact ⟨hn', hb, hs, hne.mono (inter_subset_inter_right hs₁)⟩
      have hj' := Nat.le_of_lt_succ hj
      have he : BirthRegion (M u) j E ∨ (j, E) ∈ ((𝔇.run f₀ a n hk).term u).label.relics := by
        rcases hE with hE | hr'
        · left
          change BirthRegion H j E at hE
          simpa only [BirthRegion, firstSites_castSucc hcast hj',
            remainingCubes_congr (markAt_castSucc hcast hj')] using hE
        rcases (Label.mem_rLabel_relics t.2.2.choice hLR).1 hr' with ⟨X, -, he⟩ | ⟨hr', -⟩
        · exact (hj.ne (Prod.mk.inj he).1.symm).elim
        exact .inr (hr.subset hr')
      change y ∈ descentSites H j at hd
      rw [descentSites_castSucc hcast hj'] at hd
      obtain ⟨hb, hs, hne⟩ := ih hk u hj' he (mem_sdiff.1 hd).1
      have hjpos : 1 ≤ j := by
        by_contra! hj0
        simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj0)] at hd
      exact ⟨hjpos.trans hj', hb, hs.trans (Z_subset_Z_term_stepOpt (σ := σ) i), hne⟩
    obtain ⟨hpos, hb, hs, z, hz⟩ := key
    have hdis := disjoint_firstRegion_of_survives t.2.2.choice hb hs hy hf
    have hlast := Label.rLabel_Z_self t.2.2.choice hLR
    refine ⟨hb, fun _ hx ↦ hlast.symm.subset (mem_sdiff.2 ⟨hs hx, disjoint_left.1 hdis hx⟩),
      z, ?_⟩
    obtain ⟨hdz, hzE⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨(descentSites_castSucc hcast hpos).symm.subset
      (mem_sdiff.2 ⟨hdz, fun h ↦ disjoint_left.1 hdis hzE (hfirst.subset h)⟩), hzE⟩

/-- With empty first descent, a region marked by a skipped operation has no
survivors from its own order ([WL] `lem:matched-decomposition`). -/
theorem disjoint_descentSites_of_mem_youngOrders (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index)
    (hD : descentSites (𝔇.runMarks f₀ a n hn t) 1 = ∅)
    (hj : j ≤ n) (ho : j ∈ 𝔇.youngOrders)
    (hE : BirthRegion (𝔇.runMarks f₀ a n hn t) j E ∨
      (j, E) ∈ ((𝔇.run f₀ a n hn).term t).label.relics) :
    Disjoint (descentSites (𝔇.runMarks f₀ a n hn t) j) E := by
  refine disjoint_left.2 fun y hd hy ↦ ?_
  obtain ⟨z, hz⟩ := (𝔇.young_region_descent f₀ a hn t hj ho hE hy hd).2.2
  exact notMem_empty z (hD.subset (mem_inter.1 hz).1)

/-- No relic of a skipped operation survives if the first descent region is empty
([WL] `lem:matched-decomposition`). -/
theorem notMem_youngOrders_of_mem_relics (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index)
    (hD : descentSites (𝔇.runMarks f₀ a n hn t) 1 = ∅)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ((𝔇.run f₀ a n hn).term t).label.relics) :
    r.1 ∉ 𝔇.youngOrders := by
  intro ho
  let ℓ := ((𝔇.run f₀ a n hn).term t).label
  have hj := (ℓ.relic_scale r hr).2
  obtain ⟨y, hy⟩ := (ℓ.relic_box r hr).nonempty
  have hd := 𝔇.label_Z_subset_descentSites_run f₀ a hn t hj (ℓ.relic_subset_Z hr hy)
  exact disjoint_left.1
    (𝔇.disjoint_descentSites_of_mem_youngOrders f₀ a hn t hD hj ho (.inr hr)) hd hy

/-- With empty first descent, a site surviving from order `j` is born by `j` in the twin
([WL] `lem:matched-decomposition`). -/
theorem birthMap_le_of_mem_descentSites (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index)
    (hD : descentSites (𝔇.runMarks f₀ a n hn t) 1 = ∅)
    (hj : j ≤ n) (hy : y ∈ descentSites (𝔇.runMarks f₀ a n hn t) j) :
    birthMap (𝔇.runMarks f₀ a n hn t) 𝔇.youngOrders y ≤ j := by
  refine le_of_not_gt fun hlt ↦ ?_
  rcases lt_birthMap_iff.1 hlt with h2 | ⟨i, hi, ho, E, hE, hyE, hbi⟩
  · rcases (Nat.le_of_lt_succ h2).eq_or_lt with rfl | hj
    · exact notMem_empty _ (hD.subset hy)
    simp [Nat.lt_one_iff.1 hj] at hy
  have hji := Nat.le_of_lt_succ (hbi.trans_le birthOrder_le_succ)
  have hdi := (𝔇.recordsBirths_run f₀ a n hn t).descentSites_mono hji hi hy
  exact disjoint_left.1
    (𝔇.disjoint_descentSites_of_mem_youngOrders f₀ a hn t hD hi ho (.inl hE)) hdi hyE

end RunData

namespace CubeSystem

variable {M M' : C.HistorySlot n hn → HistoryMark} {O : Set ℕ} {y : Site C.size}

/-- Above birth, replay preserves the step answer and the first-class test, even
at an omitted operation ([WL] `lem:matched-decomposition`). -/
private theorem MarksAgreeAbove.mem_stepSites_and_firstSites_iff
    (h : MarksAgreeAbove (birthMap M O) O .historyMark M M')
    (hj : j ≤ n) (hb : birthMap M O y ≤ j) :
    (y ∈ stepSites M' j ↔ y ∈ stepSites M j) ∧
      (y ∈ firstSites M' j ↔ y ∈ firstSites M j) := by
  have hpos : 1 ≤ j := one_le_two.trans (two_le_birthMap.trans hb)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  let q : C.HistorySlot n hn := ⟨⟨k, hj⟩, (C.s (k + 1) (hj.trans hn)).cubeOf y⟩
  have hy : y ∈ q.sites := CubeGrid.mem_sites_cubeOf y
  by_cases ho : k + 1 ∈ O
  · have hplain := h.isPlainPart q ho y hy hb
    constructor
    · rw [mem_stepSites, mem_stepSites, markAt_of_mem (q := q) rfl hy,
        markAt_of_mem (𝔥 := M) (q := q) rfl hy]
      rcases hplain.2 with he | ⟨o, he⟩ <;> rw [he]
      rfl
    · refine iff_of_false ?_ fun hf ↦ ?_
      · rw [mem_firstSites, markAt_of_mem (q := q) rfl hy]
        exact OperationMarks.not_isFirstClass_of_mem_plain hplain.1
      have hF : BirthRegion M (k + 1) (firstSites M (k + 1)) := .inl rfl
      have hlt := hF.birthOrder_le_birthMap hj ho hf
      rw [birthOrder_firstSites] at hlt
      exact Nat.not_succ_le_self _ (hlt.trans hb)
  have he : markAt M' (k + 1) y = markAt M (k + 1) y := by
    rw [markAt_of_mem (q := q) rfl hy, markAt_of_mem (q := q) rfl hy]
    exact h.eq q ho y hy hb
  simp only [mem_stepSites, mem_firstSites, he, iff_self, and_self]

/-- Replay preserves descent when each surviving site has already been born
([WL] `lem:matched-decomposition`, Supplement `def:matched-terms`(iii)). -/
theorem MarksAgreeAbove.descentSites_eq
    (h : MarksAgreeAbove (birthMap M O) O .historyMark M M')
    (ht : IsTrivialBelowAt (birthMap M O) .trivial M') (hj : j ≤ n)
    (hb : ∀ y ∈ descentSites M j, birthMap M O y ≤ j) :
    descentSites M' j = descentSites M j := by
  ext y
  rcases le_or_gt (birthMap M O y) j with hle | hlt
  · rw [mem_descentSites, mem_descentSites,
      (h.mem_stepSites_and_firstSites_iff hj hle).1]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun hji ↦
      imp_congr_right fun hi ↦ not_congr (h.mem_stepSites_and_firstSites_iff hi
        (hle.trans hji)).2
  refine iff_of_false (fun hy ↦ ?_) (fun hy ↦ hlt.not_ge (hb y hy))
  have hs := (mem_descentSites.1 hy).1
  cases j with
  | zero => simp at hs
  | succ k =>
    let q : C.HistorySlot n hn := ⟨⟨k, hj⟩, (C.s (k + 1) (hj.trans hn)).cubeOf y⟩
    have hyq : y ∈ q.sites := CubeGrid.mem_sites_cubeOf y
    rw [mem_stepSites, markAt_of_mem (q := q) rfl hyq, ht q y hyq hlt] at hs
    contradiction

end CubeSystem

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {hn : n ≤ S.k}

/-- A replay of a term with empty first descent preserves the label and every
surviving region ([WL] `lem:matched-decomposition`). -/
theorem label_and_descentSites_eq_of_replaysWith_birthMap
    {t t' : (S.historyDensity 𝔇 β x n hn).Index}
    (h : Density.ReplaysWith (birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      𝔇.youngOrders (birthExceptions (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      (S.historyMarks 𝔇 β x n hn) t' t)
    (hD : descentSites (S.historyMarks 𝔇 β x n hn t) 1 = ∅) :
    ((S.historyDensity 𝔇 β x n hn).term t').label = ((S.historyDensity 𝔇 β x n hn).term t).label ∧
      ∀ j ≤ n, descentSites (S.historyMarks 𝔇 β x n hn t') j =
        descentSites (S.historyMarks 𝔇 β x n hn t) j := by
  let f₀ := Density.initialForm (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling
  let a := historyCoeff β x
  let M := S.historyMarks 𝔇 β x n hn t
  let ℓ := ((S.historyDensity 𝔇 β x n hn).term t).label
  let ℓ' := ((S.historyDensity 𝔇 β x n hn).term t').label
  have born : ∀ j ≤ n, ∀ y ∈ descentSites M j, birthMap M 𝔇.youngOrders y ≤ j :=
    fun _ hj _ hy ↦ 𝔇.birthMap_le_of_mem_descentSites f₀ a hn t hD hj hy
  refine ⟨?_, fun j hj ↦ h.marks.descentSites_eq h.marks_isTrivialBelowAt hj (born j hj)⟩
  have ht : ℓ.IsTrivialBelowAt (birthMap M 𝔇.youngOrders) := by
    intro j hj y hb
    by_contra hΛ
    exact hb.not_ge (born j hj y
      (𝔇.label_Z_subset_descentSites_run f₀ a hn t hj (mem_compl.2 hΛ)))
  refine h.agreeAbove.eq_of_isTrivialBelowAt ht h.label_isTrivialBelowAt ?_
    (fun _ hr ↦ 𝔇.notMem_youngOrders_of_mem_relics f₀ a hn t hD hr)
  intro j y hy
  obtain ⟨hj, hr⟩ := remaining_of_mem_birthExceptions hy
  obtain ⟨E, hE, hyE⟩ := exists_birthRegion_of_isRemaining hj hr
  obtain ⟨ho, hb, -⟩ := mem_birthExceptions.1 hy
  have hΛ : y ∈ ℓ.Λ j := by
    by_contra hnot
    have hd := 𝔇.label_Z_subset_descentSites_run f₀ a hn t hj (mem_compl.2 hnot)
    exact disjoint_left.1
      (𝔇.disjoint_descentSites_of_mem_youngOrders f₀ a hn t hD hj ho (.inl hE)) hd hyE
  have hΛ' := (h.agreeAbove.mem_Λ_iff j y hb.le).2 hΛ
  exact iff_of_true (ℓ'.Λ_subset_Ω j hΛ') (ℓ.Λ_subset_Ω j hΛ)

/-- **The twin for descent** ([WL] `lem:matched-decomposition`). A term whose first
region has no survivors has a representative with trivial extra step, the same
label and the same surviving regions through the last order. -/
theorem exists_isTrivialAtFirstStep_descentSites_eq [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (t : (S.historyDensity 𝔇 β x n hn).Index)
    (hD : descentSites (S.historyMarks 𝔇 β x n hn t) 1 = ∅) :
    ∃ t' : (S.historyDensity 𝔇 β x n hn).Index,
      IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x n hn t') ∧
      ((S.historyDensity 𝔇 β x n hn).term t').label = ((S.historyDensity 𝔇 β x n hn).term t).label ∧
      ∀ j ≤ n, descentSites (S.historyMarks 𝔇 β x n hn t') j =
        descentSites (S.historyMarks 𝔇 β x n hn t) j := by
  obtain ⟨t', hr⟩ := exists_replaysWith_historyDensity (β := β) (hn := hn) hR
    (fun j hj ↦ S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg (hj.trans hn))
    t (birthMap_compatible hR hop hreg hx hnum t) le_rfl t (fun _ _ ↦ rfl)
  refine ⟨t', isTrivialBelow_two_iff.1 ?_, label_and_descentSites_eq_of_replaysWith_birthMap hr hD⟩
  intro q hq
  obtain ⟨y, hy⟩ := q.sites_nonempty
  exact hr.marks_isTrivialBelowAt q y hy (hq.trans_le two_le_birthMap)

/-- For a young term of run B at a threshold at least two, the twin has the same
region history, including the extension past the last order ([WL] `eq:young-old`,
`lem:matched-decomposition`). -/
theorem exists_isTrivialAtFirstStep_descentRegions_eq_of_isYoung [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (t : (S.historyDensity 𝔇 β x n hn).Index)
    (hpos : 1 ≤ n) (hj : 2 ≤ j) (hy : (S.descentRegions 𝔇 β x n hn t).IsYoung j) :
    ∃ t' : (S.historyDensity 𝔇 β x n hn).Index,
      IsTrivialAtFirstStep .trivial (S.historyMarks 𝔇 β x n hn t') ∧
      ((S.historyDensity 𝔇 β x n hn).term t').label = ((S.historyDensity 𝔇 β x n hn).term t).label ∧
      S.descentRegions 𝔇 β x n hn t' = S.descentRegions 𝔇 β x n hn t := by
  have hD := hy.Z_one_eq_empty hj hpos
  rw [S.descentRegions_Z 𝔇 β x n hn t hpos] at hD
  obtain ⟨t', ht', he, hd⟩ :=
    exists_isTrivialAtFirstStep_descentSites_eq hR hop hroom hreg hx hnum t hD
  refine ⟨t', ht', he, RegionHistory.ext ?_⟩
  funext i
  rcases le_or_gt i n with hi | hi
  · rw [S.descentRegions_Z _ _ _ _ _ _ hi, S.descentRegions_Z _ _ _ _ _ _ hi, hd i hi]
  rw [RegionHistory.Z_of_lt _ i hi, RegionHistory.Z_of_lt _ i hi]

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
