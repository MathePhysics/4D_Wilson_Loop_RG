module

public import CoreLean.WilsonLoop.Core.BoxUnion
public import CoreLean.WilsonLoop.Core.ReplayedTermsOperation
public import CoreLean.WilsonLoop.Core.TwinTerms
public import CoreLean.WilsonLoop.Proof.HistoryMarkReading
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels

/-!
# Replay along a history with births prescribed by the final term

For [WL] `lem:matched-decomposition`, the same birth map serves every ancestor. Agreement
of the recorded marks through the ancestor's order identifies its last step region. The
collar theorem then permits the trivial step on the unborn sites. At a young order the
twin skips the operation. At a later active order all sites have been born and it copies
the answers on the same marked components.

`exists_replaysWith_historyDensity` proves the induction. Two questions remain for the
interpretation of Supplement `S-def:matched-terms`(iii) by descent (#81). They are
`birthMap_compatible` (the marked components) and `label_eq_of_replaysWith_birthMap`
(the final label).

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
    have hcast : ∀ q, H (HistorySlot.castSucc q) = M u q.castSucc := by
      intro q
      exact Label.operationIndex_of_forall_not (p := p.2) (𝔥 := M u) (m := .historyMark)
        fun _ _ hq ↦ absurd hq (Nat.ne_of_lt (Nat.succ_lt_succ q.1.isLt))
    have hz : stepSites T (i + 1) = ((𝔇.fresh f hk a).term u).label.Z (i + 1) := by
      calc
        _ = stepSites H (i + 1) := Finset.ext fun y ↦
          mem_stepSites.trans (by rw [← he]; exact mem_stepSites.symm)
        _ = stepSites (M u) (i + 1) := stepSites_operationIndex p.2 _
        _ = _ := stepSites_stepOptIndex (𝔤 := 𝔤) (𝔇.stepData f hk) a u
    have hstep : ∃ u', Density.ReplaysWith (birthMap T 𝔇.youngOrders) 𝔇.youngOrders
        (birthExceptions T 𝔇.youngOrders) M u' u := by
      refine Density.exists_replaysWith_stepOpt
        (Q := fun m ↦ Set.EqOn (markAt m) (markAt T) (Set.Iic i))
        (ih (Nat.le_of_succ_le hi)) (𝔇.stepData f hk) a u ?_
        (exists_isUnbornRegion_birthMap hR hi hz)
      intro j hj
      exact (markAt_castSucc hcast hj).symm.trans (hp ((Set.mem_Iic.1 hj).trans i.le_succ))
    by_cases ho : i + 1 ∈ 𝔇.youngOrders
    · have hplain : Density.OperationMarks.historyMark.PlainAt (M u) :=
        Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _
      exact Density.exists_replaysWith_rCoreMeanOn_of_oldOrder_lt (𝔇.nextData f hk 𝔤 a)
        _ _ _ _ _ p hstep hplain (hdata i hi) ho
        (fun _ ↦ (RunData.mem_youngOrders.1 ho).trans_le two_le_birthMap)
        (birthMap_of_operationIndex (Density.markedOldComponents_subset u) hplain p.2 hi ho he)
    exact Density.exists_replaysWith_rCoreMeanOn (𝔇.nextData f hk 𝔤 a) _ _ _ _ _ p hstep
      (hdata i hi) ho (birthMap_le_of_oldOrder hR ho) (hmarked i hi ho p hp)

variable [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
  (hreg : S.HasRegularHistories 𝔇) (hx : S.tube.IsHistory S.K S.k x)
  (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)

include hR hop hreg hx hnum

/-- **Open compatibility step** for [WL] `lem:matched-decomposition`, last sentence
(#81, tentative). A remaining young mark in the window blocks the term. For the twin,
the chain must then start empty or violate the box condition. Fusion at the next step
determines which of the two birth orders is required. -/
theorem birthMap_compatible (t : (S.historyDensity 𝔇 β x n hn).Index) :
    S.BirthMapCompatible 𝔇 β x (S.historyMarks 𝔇 β x n hn t) := by
  intro i hi ho p hp u hu
  by_cases ha : (𝔇.op (i + 1)).IsActive S.cubeSystem (i + 1)
  · have hcomp := hu.agreeAbove.largeComponents_eq (birthMap_le_of_oldOrder hR ho ha)
    -- On these common components compare the two chains, using separation in the fusion case.
    have _ := @Cubes.not_isBox_union_of_distGE
    sorry
  · have hem : ∀ v, S.historyOldComponents 𝔇 β x i (hi.trans hn) v = ∅ := fun v ↦
      subset_empty.1 ((Density.markedOldComponents_subset v).trans
        (Label.smallOldComponents_eq_empty_of_not_isActive ha).subset)
    exact congrArg (image (S.cubeSystem.pi (i + 1) (hi.trans hn)).unionSites)
      ((hem u).trans (hem p.1.1).symm)

/-- **Open final label step** for [WL] `lem:matched-decomposition`, last sentence (#81,
tentative). The absence of large fields at scale one and of young relics must force
erasure of the remaining young regions, including the exceptions for `Ω`. -/
theorem label_eq_of_replaysWith_birthMap {t' : (S.historyDensity 𝔇 β x n hn).Index}
    (h : Density.ReplaysWith (birthMap (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      𝔇.youngOrders (birthExceptions (S.historyMarks 𝔇 β x n hn t) 𝔇.youngOrders)
      (S.historyMarks 𝔇 β x n hn) t' t)
    (hZ : ((S.historyDensity 𝔇 β x n hn).term t).label.Z 1 = ∅)
    (hrel : ∀ r ∈ ((S.historyDensity 𝔇 β x n hn).term t).label.relics,
      2 ≤ (𝔇.op r.1).oldOrder r.1) :
    ((S.historyDensity 𝔇 β x n hn).term t').label =
      ((S.historyDensity 𝔇 β x n hn).term t).label := by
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
  sorry

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
