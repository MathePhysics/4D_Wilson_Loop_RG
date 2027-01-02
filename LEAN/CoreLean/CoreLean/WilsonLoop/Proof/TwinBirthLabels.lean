module

public import CoreLean.WilsonLoop.Core.BoxUnion
public import CoreLean.WilsonLoop.Core.ReplayedTermsOperation
public import CoreLean.WilsonLoop.Core.TwinTerms
public import CoreLean.WilsonLoop.Proof.HistoryMarkReading
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.TwinBirthCompatible

/-!
# Replay along a history with births prescribed by the final term

For [WL] `lem:matched-decomposition`, the same birth map serves every ancestor. Agreement
of the recorded marks through the ancestor's order identifies its last step region. The
collar theorem then permits the trivial step on the unborn sites. At a young order the
twin skips the operation. At a later active order all sites have been born and it copies
the answers on the same marked components.

`exists_replaysWith_historyDensity` proves the induction. For descent in Supplement
`S-def:matched-terms`(iii), `birthMap_compatible` identifies the marked components and
`label_eq_of_replaysWith_birthMap` identifies the final labels.

## References

Core `def:treated-components`, the new label after `lem:r-integrals`, `lem:operation-gluing`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CubeSystem

variable {C : CubeSystem} {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {n i : ℕ}

/-- Orders at which the twin skips the operation ([WL] `lem:matched-decomposition`). -/
def RunData.youngOrders (𝔇 : RunData C G) : Set ℕ := {j | (𝔇.op j).oldOrder j < 2}

@[simp]
theorem RunData.mem_youngOrders {𝔇 : RunData C G} :
    i ∈ 𝔇.youngOrders ↔ (𝔇.op i).oldOrder i < 2 := Iff.rfl

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {hn : n ≤ S.k}
  {t : (S.historyDensity 𝔇 β x n hn).Index}

/-- At an active operation of old order at least two, every young action is strictly
earlier ([WL] `lem:depth`(i), `lem:matched-decomposition`). -/
theorem birthMap_le_of_oldOrder (hR : S.IsRunData 𝔇)
    (ho : i ∉ 𝔇.youngOrders) (ha : (𝔇.op i).IsActive S.cubeSystem i)
    (y : Site S.cubeSystem.size) :
    birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders y ≤ i := by
  have h2 := le_of_not_gt (mt RunData.mem_youngOrders.2 ho)
  refine le_of_not_gt fun hlt ↦ ?_
  obtain hlt | ⟨j, hj, hjO, Y, hY, hy, hlt⟩ := lt_birthMap_iff.1 hlt
  · exact hlt.not_ge (h2.trans ((𝔇.op i).oldOrder_le i))
  have h := 𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t
  have hjA := (h.free j hj Y hY y hy).1
  have hij := Nat.le_of_lt_succ (hlt.trans_le birthOrder_le_succ)
  exact (RunData.mem_youngOrders.1 hjO).not_ge
    (h2.trans (hR.oldOrder_mono hij (hj.trans hn) ha hjA))

/-- The enlarged set of cubes meeting the unborn sites satisfies all three requirements
for gluing the step of the twin ([WL] `lem:matched-decomposition`, Core `lem:step-gluing`). -/
theorem exists_isUnbornRegion_birthMap (hR : S.IsRunData 𝔇) (hi : i ≤ n)
    {ℓ : Label S.cubeSystem i} (hz : stepSites (S.historyMarks 𝔇 β x n hn t) i = ℓ.Z i) :
    ∃ K, ℓ.IsUnbornRegion (birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders) K := by
  let g := S.cubeSystem.r i (hi.trans hn)
  have hc := birthMap_collar hR β x hn t hi
  have hmeet : g.meeting (ℓ.Z i) = (g.inner (ℓ.Λ i))ᶜ := by
    ext c
    rw [Label.Z, mem_meeting, mem_compl, mem_inner, ← subset_compl_iff_disjoint_right,
      compl_compl]
  rw [hz, hmeet] at hc
  refine ⟨_, hc, fun y hy ↦ mem_unionSites.2 (subset_enlarge _
    (mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩)), ?_⟩
  intro y hy hb
  obtain ⟨c, hc, hcy⟩ := mem_enlarge.1 (mem_unionSites.1 hy)
  obtain ⟨z, hz', rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  have h := 𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t
  by_contra hnot
  have hy' : y ∈ stepSites (S.historyMarks 𝔇 β x n hn t) i := hz.symm ▸ mem_compl.2 hnot
  exact hb.not_gt (h.lt_birthMap_of_near (fun _ _ hjk hk ↦ hR.oldOrder_mono hjk (hk.trans hn))
    hi (mem_filter.1 hz').2 hy' (Cubes.Near.mono hcy one_le_two))

/-- Compatibility for [WL] `lem:matched-decomposition` along the prefixes of a final
history. Compare the marked components of the two fresh terms before each copied
operation, as finite sets of regions of sites. -/
def BirthMapCompatible (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {hn : n ≤ S.k}
    (𝔥 : S.cubeSystem.HistorySlot n hn → Density.HistoryMark) : Prop :=
  ∀ i (hi : i + 1 ≤ n), i + 1 ∉ 𝔇.youngOrders →
    ∀ p : (S.historyDensity 𝔇 β x (i + 1) (hi.trans hn)).Index,
      Set.EqOn (markAt (S.historyMarks 𝔇 β x (i + 1) (hi.trans hn) p)) (markAt 𝔥)
        (Set.Iic (i + 1)) →
      ∀ t', Density.ReplaysWith (birthMap 𝔥 𝔇.youngOrders) 𝔇.youngOrders
        (birthExceptions 𝔥 𝔇.youngOrders)
        (𝔇.freshMarks (S.historyForm 𝔇 β x i (Nat.le_of_succ_le (hi.trans hn)))
          (hi.trans hn) (S.historyMarks 𝔇 β x i (Nat.le_of_succ_le (hi.trans hn)))
          (historyCoeff β x i)) t' p.1.1 →
      (S.historyOldComponents 𝔇 β x i (hi.trans hn) t').image
        (S.cubeSystem.pi (i + 1) (hi.trans hn)).unionSites =
      (S.historyOldComponents 𝔇 β x i (hi.trans hn) p.1.1).image
        (S.cubeSystem.pi (i + 1) (hi.trans hn)).unionSites

/-- Replay every ancestor using the births and exceptions of the final term
([WL] `lem:matched-decomposition`). Restriction keeps all step and operation answers
up to the order of the ancestor, including actions subsequently erased. -/
theorem exists_replaysWith_historyDensity (hR : S.IsRunData 𝔇)
    (hdata : ∀ j (hj : j + 1 ≤ n),
      𝔇.HasROperationData (S.historyForm 𝔇 β x j (Nat.le_of_succ_le (hj.trans hn)))
        (hj.trans hn) (S.historyMarks 𝔇 β x j (Nat.le_of_succ_le (hj.trans hn)))
        (historyCoeff β x j))
    (t : (S.historyDensity 𝔇 β x n hn).Index)
    (hmarked : S.BirthMapCompatible 𝔇 β x (S.historyMarks 𝔇 β x n hn t))
    (hi : i ≤ n) (p : (S.historyDensity 𝔇 β x i (hi.trans hn)).Index)
    (hp : Set.EqOn (markAt (S.historyMarks 𝔇 β x i (hi.trans hn) p))
      (markAt (S.historyMarks 𝔇 β x n hn t)) (Set.Iic i)) :
    ∃ p', Density.ReplaysWith (birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      𝔇.youngOrders (birthExceptions (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      (S.historyMarks 𝔇 β x i (hi.trans hn)) p' p := by
  induction i with
  | zero => exact ⟨p, Density.replaysWith_self_of_ord_eq_zero _ p⟩
  | succ i ih =>
    have hk := hi.trans hn
    let f := S.historyForm 𝔇 β x i (Nat.le_of_succ_le hk)
    let 𝔤 := S.historyMarks 𝔇 β x i (Nat.le_of_succ_le hk)
    let a := historyCoeff β x i
    let u : (𝔇.fresh f hk a).Index := p.1.1
    let M := 𝔇.freshMarks f hk 𝔤 a
    let T := S.historyMarks 𝔇 β x n hn t
    let H := S.historyMarks 𝔇 β x (i + 1) hk p
    have he : markAt H (i + 1) = markAt T (i + 1) := hp (Set.mem_Iic.2 le_rfl)
    have hcast : ∀ q, H (HistorySlot.castSucc q) = M u q.castSucc :=
      Label.operationIndex_castSucc .historyMark (M u) p.2
    have hz : stepSites T (i + 1) = ((𝔇.fresh f hk a).term u).label.Z (i + 1) := by
      calc
        _ = stepSites H (i + 1) := Finset.ext fun y ↦
          mem_stepSites.trans (by rw [← he]; exact mem_stepSites.symm)
        _ = stepSites (M u) (i + 1) := stepSites_operationIndex p.2 _
        _ = _ := stepSites_stepOptIndex (𝔤 := 𝔤) (𝔇.stepData f hk) a u
    have hstep : ∃ u', Density.ReplaysWith (birthMap T 𝔇.youngOrders) 𝔇.youngOrders
        (birthExceptions T 𝔇.youngOrders) M u' u := by
      obtain ⟨u', hu⟩ := Density.exists_replaysWith_stepOpt
        (Q := fun m ↦ Set.EqOn (markAt m) (markAt T) (Set.Iic i))
        (ih (Nat.le_of_succ_le hi)) (𝔇.stepData f hk) a u
        (fun _ hj ↦ (markAt_castSucc hcast hj).symm.trans (hp ((Set.mem_Iic.1 hj).trans i.le_succ)))
        (exists_isUnbornRegion_birthMap hR hi hz)
      exact ⟨u', hu.agreeAbove, hu.label_isTrivialBelowAt, hu.marks, hu.marks_isTrivialBelowAt⟩
    let 𝔫 := 𝔇.c.stageNumbers
      (S.historyDensity 𝔇 β x i (Nat.le_of_succ_le hk)).couplings.coupling
    by_cases ho : i + 1 ∈ 𝔇.youngOrders
    · have hplain : Density.OperationMarks.historyMark.PlainAt (M u) :=
        Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _
      obtain ⟨p', hr⟩ := Density.exists_replaysWith_rCoreMeanOn_of_oldOrder_lt
        (𝔥 := M) (𝔇.nextData f hk 𝔤 a) 𝔇.hL 𝔫 𝔇.s 𝔇.c 𝔇.c.𝔱 p hstep hplain (hdata i hi) ho
        (fun _ ↦ (RunData.mem_youngOrders.1 ho).trans_le two_le_birthMap)
        (birthMap_of_operationIndex (Density.markedOldComponents_subset u) hplain p.2 hi ho he)
      exact ⟨p', hr.agreeAbove, hr.label_isTrivialBelowAt, hr.marks, hr.marks_isTrivialBelowAt⟩
    obtain ⟨p', hr⟩ := Density.exists_replaysWith_rCoreMeanOn (𝔥 := M) (𝔇.nextData f hk 𝔤 a)
      𝔇.hL 𝔫 𝔇.s 𝔇.c 𝔇.c.𝔱 p hstep (hdata i hi) ho (birthMap_le_of_oldOrder hR ho)
      (hmarked i hi ho p hp)
    exact ⟨p', hr.agreeAbove, hr.label_isTrivialBelowAt, hr.marks, hr.marks_isTrivialBelowAt⟩

/-- **Compatibility** for [WL] `lem:matched-decomposition`, last sentence.
A remaining young mark in the window blocks the term. For the twin, the chain
would start empty or violate the box condition. The old orders of all active
operations in the prefix are bounded by the one now being copied. -/
theorem birthMap_compatible [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (t : (S.historyDensity 𝔇 β x n hn).Index) :
    S.BirthMapCompatible 𝔇 β x (S.historyMarks 𝔇 β x n hn t) := by
  -- Preserve the history API. Only monotonicity of active old orders is needed here.
  have _ := hop
  have _ := hreg
  have _ := hx
  have _ := hnum
  intro i hi ho p hp u hu
  by_cases ha : (𝔇.op (i + 1)).IsActive S.cubeSystem (i + 1)
  · have hk := hi.trans hn
    let f := S.historyForm 𝔇 β x i (Nat.le_of_succ_le hk)
    let a := historyCoeff β x
    let 𝔤 := S.historyMarks 𝔇 β x i (Nat.le_of_succ_le hk)
    let M := 𝔇.freshMarks f hk 𝔤 (a i) p.1.1
    let H := S.historyMarks 𝔇 β x (i + 1) hk p
    let T := S.historyMarks 𝔇 β x n hn t
    have he : ∀ j < i + 1, markAt M j = markAt T j := by
      intro j hj
      refine Eq.trans (b := markAt H j) ?_ (hp (Set.mem_Iic.2 hj.le))
      funext y
      cases j with
      | zero => rfl
      | succ j =>
        have hji : j < i + 1 := Nat.lt_of_succ_lt hj
        rw [markAt_succ_of_lt (𝔥 := M) hji, markAt_succ_of_lt (𝔥 := H) hji]
        exact (Label.operationIndex_castSucc .historyMark M p.2
          ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, _⟩).symm
    have hs : stepSites M (i + 1) = stepSites T (i + 1) := by
      refine (stepSites_operationIndex p.2 _).symm.trans ?_
      change stepSites H (i + 1) = _
      have heq : markAt H (i + 1) = markAt T (i + 1) := hp (Set.mem_Iic.2 le_rfl)
      exact Finset.ext fun y ↦ mem_stepSites.trans (by rw [heq]; exact mem_stepSites.symm)
    have hw := retainsWindow_stepOpt (𝔇.retainsWindow_run
      (Density.initialForm (S.parameterSystem x).coupling) a i (Nat.le_of_succ_le hk)
      (fun j hj hjA ↦ hR.oldOrder_mono (hj.trans i.le_succ) hk hjA ha))
      (fun v ↦ (𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
        a i _ v).last) (𝔇.stepData f hk) (a i) p.1.1
    exact congrArg (image (S.cubeSystem.pi (i + 1) hk).unionSites)
      (markedOldComponents_eq_of_retainsWindow (Q := (𝔇.op (i + 1)).toOperationParams)
        hw he hs (𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
          a n hn t) (le_of_not_gt (mt RunData.mem_youngOrders.2 ho)) hi ho
        (birthMap_le_of_oldOrder hR ho ha) hu.agreeAbove hu.label_isTrivialBelowAt
        hu.marks hu.marks_isTrivialBelowAt)
  · have hem : ∀ v, S.historyOldComponents 𝔇 β x i (hi.trans hn) v = ∅ := fun v ↦
      subset_empty.1 ((Density.markedOldComponents_subset v).trans
        (Label.smallOldComponents_eq_empty_of_not_isActive ha).subset)
    exact congrArg (image (S.cubeSystem.pi (i + 1) (hi.trans hn)).unionSites)
      ((hem u).trans (hem p.1.1).symm)

/-- **The final label** for [WL] `lem:matched-decomposition`, last sentence.
A surviving young region would contain a large field at scale one or leave a
young relic. Erasure of these regions also covers every exception for `Ω`. -/
theorem label_eq_of_replaysWith_birthMap [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {t' : (S.historyDensity 𝔇 β x n hn).Index}
    (h : Density.ReplaysWith (birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      𝔇.youngOrders (birthExceptions (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      (S.historyMarks 𝔇 β x n hn) t' t)
    (hZ : ((S.historyDensity 𝔇 β x n hn).term t).label.Z 1 = ∅)
    (hrel : ∀ r ∈ ((S.historyDensity 𝔇 β x n hn).term t).label.relics,
      2 ≤ (𝔇.op r.1).oldOrder r.1) :
    ((S.historyDensity 𝔇 β x n hn).term t').label =
      ((S.historyDensity 𝔇 β x n hn).term t).label := by
  -- Erasure uses only the run marks and the two conditions on the final label.
  have _ := hR
  have _ := hop
  have _ := hreg
  have _ := hx
  have _ := hnum
  let ℓ := ((S.historyDensity 𝔇 β x n hn).term t).label
  let ℓ' := ((S.historyDensity 𝔇 β x n hn).term t').label
  let T := S.historyMarks 𝔇 β x n hn t
  suffices ℓ.IsTrivialBelowAt (birthMap T 𝔇.youngOrders) ∧
      ∀ j, ∀ y ∈ birthExceptions T 𝔇.youngOrders j, y ∈ ℓ.Λ j by
    refine h.agreeAbove.eq_of_isTrivialBelowAt this.1 h.label_isTrivialBelowAt ?_
      (fun r hr hy ↦ (hrel r hr).not_gt (RunData.mem_youngOrders.1 hy))
    intro j y hy
    have hΛ := this.2 j y hy
    have hΛ' := (h.agreeAbove.mem_Λ_iff j y (mem_birthExceptions.1 hy).2.1.le).2 hΛ
    exact iff_of_true (ℓ'.Λ_subset_Ω j hΛ') (ℓ.Λ_subset_Ω j hΛ)
  have hw := 𝔇.recordsYoungRegions_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t
  have erased : ∀ j ≤ n, j ∈ 𝔇.youngOrders → ∀ E, BirthRegion T j E → E ⊆ ℓ.Λ j := by
    intro j hj ho E hE y hy
    by_contra hnot
    rcases (hw j hj ho E hE y hy (mem_compl.2 hnot)).2.2 with ⟨z, hz⟩ | hr
    · exact notMem_empty z (hZ ▸ (mem_inter.1 hz).1)
    · exact (hrel _ hr).not_gt ho
  constructor
  · intro i hi y hb
    rcases lt_birthMap_iff.1 hb with h2 | ⟨j, hj, ho, E, hE, hy, hij⟩
    · exact ℓ.Λ_anti (Nat.le_of_lt_succ h2)
        (by
          by_contra h
          have hy : y ∈ ℓ.Z 1 := mem_compl.2 h
          exact notMem_empty y (hZ ▸ hy))
    exact ℓ.Λ_anti (Nat.le_of_lt_succ (hij.trans_le birthOrder_le_succ)) (erased j hj ho E hE hy)
  · intro j y hy
    obtain ⟨hj, hr⟩ := remaining_of_mem_birthExceptions hy
    obtain ⟨E, hE, hyE⟩ := exists_birthRegion_of_isRemaining hj hr
    exact erased j hj (mem_birthExceptions.1 hy).1 E hE hyE

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
