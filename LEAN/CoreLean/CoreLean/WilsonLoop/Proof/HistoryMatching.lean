module

public import CoreLean.WilsonLoop.Proof.MatchedDescent
public import CoreLean.WilsonLoop.Proof.TwinDescent
public import CoreLean.WilsonLoop.Proof.TwinHistoryLabels
public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates

/-!
# Matching terms grouped by label and component histories

## Main definitions

`Density.HistoryKey.AgreeShifted` compares labels and the two counts of each component
under blocking. Birth orders differ by one and volumes agree.

## Main statements

* `ParameterConstants.TubeSetting.IsShift.exists_historyMatching` lifts a matching of
  labels to the history keys of two shifted runs and covers all young keys of run B.
* `ZeroCouplingSetting.WLConstruction.hasHistoryMatching` applies this at the stopping step.

## Implementation notes

Use a representative term only to show that a shifted key exists. The key is unique by
the correspondence of the final components. In the reverse direction a young term can
be replaced by a twin with a trivial first step without changing its key.

## References

[WL] `lem:matched-decomposition`, `eq:young-old`, `cor:unmatched-old`, `eq:history-quantities`.
Supplement `S-def:matched-terms`(i),(iii), `S-lem:matched-terms`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

namespace Density

variable {C C' : CubeSystem} {ρ : Density C G n} {ρ' : Density C' G (n + 1)}
  {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k}
  {R : ρ.Index → RegionHistory C n} {R' : ρ'.Index → RegionHistory C' (n + 1)}

/-- A term's key reads the counts of its history on the final components
([WL] `eq:history-quantities`). -/
@[simp]
theorem historyKeyOf_counts (t : ρ.Index) {X : Finset (C.pi n hn).Idx}
    (hX : X ∈ (ρ.term t).label.largeComponents) :
    (ρ.historyKeyOf hn R t).1.counts X = (R t).counts ((C.pi n hn).unionSites X) :=
  ρ.historyKey_counts hn (ρ.labelOf t) (R t) hX

/-- The label and the counts on its components determine a realised history key
([WL] `eq:history-quantities`). Off those components both counts are zero. -/
theorem historyKeys_ext {a b : ρ.historyKeys hn R} (hl : a.1.label.1 = b.1.label.1)
    (hc : ∀ X ∈ a.1.label.1.largeComponents, a.1.counts X = b.1.counts X) : a = b := by
  refine Subtype.ext (HistoryKey.ext (Subtype.ext hl) ?_)
  funext X
  by_cases hX : X ∈ a.1.label.1.largeComponents
  · exact hc X hX
  · exact (ρ.counts_eq_zero_of_notMem hn R a hX).trans
      (ρ.counts_eq_zero_of_notMem hn R b (hl ▸ hX)).symm

/-- Agreement of keys for [WL] `lem:matched-decomposition`. At a shared scale the
lift of each component has the same birth (one order higher) and the same volume
by descent through relics (Supplement `S-def:matched-terms`(iii)). -/
structure HistoryKey.AgreeShifted (a : ρ.HistoryKey hn) (b : ρ'.HistoryKey hn') : Prop where
  /-- The labels agree on shared scales. -/
  label : a.label.1.AgreeShifted b.label.1
  /-- The extra step has no large fields. -/
  Z_one : b.label.1.Z 1 = ∅
  /-- Component counts under blocking. -/
  counts : ∀ X ∈ a.label.1.largeComponents, ∀ Y ∈ b.label.1.largeComponents,
    (C'.pi (n + 1) hn').unionSites Y = blockPreimage C.L C'.size ((C.pi n hn).unionSites X) →
      b.counts Y = ⟨(a.counts X).birth + 1, (a.counts X).volume⟩

namespace HistoryKey.AgreeShifted

variable {a a' : ρ.historyKeys hn R} {b b' : ρ'.historyKeys hn' R'}

/-- The components lift under blocking, so a key has at most one image
([WL] `lem:matched-decomposition`). -/
theorem right_unique (hC : C.IsShift C') (h : a.1.AgreeShifted b.1)
    (h' : a.1.AgreeShifted b'.1) : b = b' := by
  have hl := h.label.right_unique h'.label h.Z_one h'.Z_one
  refine historyKeys_ext hl fun Y hY ↦ ?_
  have hY' : Y ∈ b'.1.label.1.largeComponents := hl ▸ hY
  have hm := hY
  rw [h.label.largeComponents_eq_map_of_Z_one hC h.Z_one] at hm
  obtain ⟨X, hX, rfl⟩ := Finset.mem_map.1 hm
  have he := (hC.isLift_pi hn hn').unionSites_map X
  exact (h.counts X hX _ hY he).trans (h'.counts X hX _ hY' he).symm

/-- Each lifted count determines the original one, giving injectivity on keys
([WL] `lem:matched-decomposition`). -/
theorem left_unique (hC : C.IsShift C') (h : a.1.AgreeShifted b.1)
    (h' : a'.1.AgreeShifted b.1) : a = a' := by
  have hl := h.label.left_unique hC h'.label
  refine historyKeys_ext hl fun X hX ↦ ?_
  have hX' : X ∈ a'.1.label.1.largeComponents := hl ▸ hX
  have hY : (hC.isLift_pi hn hn').cubeEquiv.finsetCongr X ∈ b.1.label.1.largeComponents := by
    rw [h.label.largeComponents_eq_map_of_Z_one hC h.Z_one]
    exact Finset.mem_map.2 ⟨X, hX, rfl⟩
  have he := (hC.isLift_pi hn hn').unionSites_map X
  have eq := (h.counts X hX _ hY he).symm.trans (h'.counts X hX' _ hY he)
  obtain ⟨hb, hv⟩ := HistoryCounts.mk.inj eq
  exact HistoryCounts.ext (Nat.succ.inj hb) hv

/-- The all-small-field keys correspond even when adjoined separately
([WL] `lem:matched-decomposition`). -/
theorem trivialHistoryKey :
    (ρ.trivialHistoryKey hn R).1.AgreeShifted (ρ'.trivialHistoryKey hn' R').1 := by
  refine ⟨Label.agreeShifted_top, Label.top_Z (Nat.succ_pos n), ?_⟩
  intro X hX
  rw [Density.trivialHistoryKey_label, Density.trivialTerm, DensityExpansion.coe_trivialTerm,
    Label.largeComponents_top] at hX
  exact absurd hX (Finset.notMem_empty _)

end HistoryKey.AgreeShifted

end Density

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} {S S' : PC.TubeSetting}
  {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
  {β β' : ℕ → (ℕ → ℝ) → ℝ} {x x' : ℕ → ℝ} {hn : n ≤ S.k} {hn' : n + 1 ≤ S'.k}

local notation "ρA" => historyDensity S 𝔇 β x n hn
local notation "ρB" => historyDensity S' 𝔇' β' x' (n + 1) hn'
local notation "RA" => descentRegions S 𝔇 β x n hn
local notation "RB" => descentRegions S' 𝔇' β' x' (n + 1) hn'
local notation "keyA" => Density.historyKeyOf ρA hn RA
local notation "keyB" => Density.historyKeyOf ρB hn' RB

/-- Matching with a trivial extra step transports the two counts by descent
(Supplement `S-lem:matched-terms`, [WL] `eq:history-quantities`). -/
theorem IsShift.agreeShifted_historyKeyOf (h : S.IsShift S')
    {t : (ρA).Index} {t' : (ρB).Index}
    (hm : Density.AreMatched (S.historyMarks 𝔇 β x n hn)
      (S'.historyMarks 𝔇' β' x' (n + 1) hn') t t')
    (ht : CubeSystem.IsTrivialAtFirstStep .trivial (S'.historyMarks 𝔇' β' x' (n + 1) hn' t')) :
    (keyA t).1.AgreeShifted (keyB t').1 := by
  have hd : (RA t).AgreeShifted (RB t') :=
    hm.marks.agreeShifted_descentRegions h.cubeSystem ht
  refine ⟨hm.agreeShifted, hm.Z_one, ?_⟩
  intro X hX Y hY he
  have hne := CubeGrid.unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents hX)
  rw [Density.historyKeyOf_counts (ρ := ρA) t hX,
    Density.historyKeyOf_counts (ρ := ρB) t' hY, he]
  exact HistoryCounts.ext (hd.birthScale_blockPreimage h.cubeSystem hne)
    (hd.historyVolume_blockPreimage h.cubeSystem _)

/-- Youth of the recorded counts is youth of the actual descent regions
([WL] `eq:young-old`). -/
theorem isYoung_descentRegions_of_historyKeyOf {j : ℕ} {t : (ρA).Index}
    (hy : ∀ X ∈ ((ρA).term t).label.largeComponents, j ≤ ((keyA t).1.counts X).birth) :
    (RA t).IsYoung j := by
  intro X hX
  rw [RegionHistory.largeComponents, descentRegions_Z_last] at hX
  have hb := hy X hX
  rw [Density.historyKeyOf_counts (ρ := ρA) t hX] at hb
  exact hb

variable [ConnectedSpace G.carrier]

/-- Each key has a shifted key, by choosing a term with trivial extra step
(Supplement `S-lem:matched-terms`). -/
theorem IsShift.exists_agreeShifted_historyKey (h : S.IsShift S')
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
    (hop' : S'.IsOperationNumbers 𝔇') (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (hx' : S'.tube.IsHistory S'.K S'.k x')
    (hnum' : ∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    (a : (ρA).historyKeys hn RA) :
    ∃ b : (ρB).historyKeys hn' RB, a.1.AgreeShifted b.1 := by
  rcases a with ⟨a, rfl | ⟨t, rfl⟩⟩
  · exact ⟨(ρB).trivialHistoryKey hn' RB, Density.HistoryKey.AgreeShifted.trivialHistoryKey⟩
  obtain ⟨t', hm, ht⟩ := h.exists_areMatched_isTrivialAtFirstStep hR hR' hop' hreg' hw
    β β' (x := x) hx' hn hnum' t
  exact ⟨keyB t', h.agreeShifted_historyKeyOf hm ht⟩

/-- A key with every birth at least two is shifted from run A. Replaying a representative
gives a trivial first step with the original key ([WL] `cor:unmatched-old`). -/
theorem IsShift.exists_agreeShifted_historyKey_of_isYoung (h : S.IsShift S')
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
    (hop : S.IsOperationNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (hop' : S'.IsOperationNumbers 𝔇') (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (hx : S.tube.IsHistory S.K S.k x)
    (hx' : S'.tube.IsHistory S'.K S'.k x')
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hnum' : ∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    (b : (ρB).historyKeys hn' RB)
    (hy : ∀ Y ∈ b.1.label.1.largeComponents, 2 ≤ (b.1.counts Y).birth) :
    ∃ a : (ρA).historyKeys hn RA, a.1.AgreeShifted b.1 := by
  rcases b with ⟨b, rfl | ⟨t', rfl⟩⟩
  · exact ⟨(ρA).trivialHistoryKey hn RA, Density.HistoryKey.AgreeShifted.trivialHistoryKey⟩
  have hy' : (RB t').IsYoung 2 := isYoung_descentRegions_of_historyKeyOf hy
  obtain ⟨u, hu, hl, hd⟩ := exists_isTrivialAtFirstStep_descentRegions_eq_of_isYoung
    hR' hop' hreg' hx' hnum' t' (Nat.succ_pos n) le_rfl hy'
  obtain ⟨t, hm⟩ := h.exists_areMatched_of_succ hR hR' hop hreg hw β β' hx hn hnum u hu
  have he : keyB u = keyB t' :=
    Subtype.ext (congrArg₂ (Density.historyKey _ hn') (Subtype.ext hl) hd)
  refine ⟨keyA t, ?_⟩
  change (keyA t).1.AgreeShifted (keyB t').1
  rw [← he]
  exact h.agreeShifted_historyKeyOf hm hu

variable {r : ℕ} {hr : r ≤ S'.k}
  {W : GField G (S.cubeSystem.cellNum 0) → ℂ} {hW : Measurable W}
  {W' : GField G (S'.cubeSystem.cellNum 0) → ℂ} {hW' : Measurable W'}
  {κ κ' : ℂ}
  {hf : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞}
  {hf' : (S'.historyDensity 𝔇' β' x' r hr).totalMass ≠ ∞}
  {hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B}
  {hb' : ∃ B, ∀ i y, ‖S'.carriedLoop 𝔇' β' x' W' hW' r hr i y‖ ≤ B}
  {D : S.StoppingTermsData 𝔇 β x W hW n hn κ}
  {D' : S'.StoppingTermsData 𝔇' β' x' W' hW' r hr κ'}

local notation "A" => stoppingTerms S 𝔇 β x W hW n hn κ hf hb D
local notation "B" => stoppingTerms S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'
local notation "AH" => historyStoppingTerms S 𝔇 β x W hW n hn κ hf hb D
local notation "BH" => historyStoppingTerms S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'
local notation "HA" => descentHistory S 𝔇 β x W hW n hn κ hf hb D
local notation "HB" => descentHistory S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'
local notation "πA" => historyCoarsening S 𝔇 β x W hW n hn κ hf hb D
local notation "πB" => historyCoarsening S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'

/-- At any shared order, the matching of [WL] `lem:matched-decomposition` on history keys
lies over the given label matching and covers every nontrivial young key of run B
at depth `m < n` ([WL] `eq:young-old`). The propositional equality `e : r = n + 1`
transports the stopping terms and histories of run B from order `r` to order `n + 1`. -/
theorem IsShift.exists_historyMatching (h : S.IsShift S') (e : r = n + 1)
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
    (hop : S.IsOperationNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (hop' : S'.IsOperationNumbers 𝔇') (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (hx : S.tube.IsHistory S.K S.k x)
    (hx' : S'.tube.IsHistory S'.K S'.k x')
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hnum' : ∀ j < r, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    (M : (A).Matching ((B).castStep e)) :
    ∃ M' : (AH).Matching ((BH).castStep e),
      M'.PreservesHistory HA ((HB).castStep e) ∧
      (∀ a, ((πB).castStep e).toFun (M' a) = M ((πA).toFun a)) ∧
      ∀ m : ℕ, m + 1 ≤ n → ∀ b ∈ ((HB).castStep e).youngSet m, b ∈ Set.range M' := by
  subst r
  choose f hmatch using h.exists_agreeShifted_historyKey (β := β) (β' := β')
    (x := x) (hn := hn) (hn' := hr) hR hR' hop' hreg' hw hx' hnum'
  refine ⟨{
    toFun := f
    injective' := fun a b e ↦ (hmatch a).left_unique h.cubeSystem (e.symm ▸ hmatch b)
    label_agree' := fun a ↦ (hmatch a).label
    map_trivialTerm' := (hmatch _).right_unique h.cubeSystem
      Density.HistoryKey.AgreeShifted.trivialHistoryKey
    Z_one_eq_empty' := fun a ↦ (hmatch a).Z_one
  }, ?_, ?_, ?_⟩
  · constructor
    · intro a X Y he
      have hc := (hmatch a).counts X.1 X.2 Y.1 Y.2 he
      exact congrArg HistoryCounts.birth hc
    · intro a X Y he
      have hc := (hmatch a).counts X.1 X.2 Y.1 Y.2 he
      exact (congrArg HistoryCounts.volume hc : _ = _)
  · intro a
    exact Subtype.ext ((hmatch a).label.right_unique (M.label_agree a.1.label)
      (hmatch a).Z_one (M.Z_one_eq_empty a.1.label))
  · intro m hm b hbYoung
    obtain ⟨a, ha⟩ := h.exists_agreeShifted_historyKey_of_isYoung (β := β) (β' := β')
      (hn := hn) (hn' := hr) hR hR' hop hreg hop' hreg' hw hx hx' hnum hnum' b
      (fun Y hY ↦ (show 2 ≤ n + 1 - m by omega).trans (hbYoung.1 ⟨Y, hY⟩))
    exact ⟨a, (hmatch a).right_unique h.cubeSystem ha⟩

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

open ConstructionConstants in
/-- The matching of [WL] `lem:matched-decomposition` for every construction, on terms
grouped by label, birth and volume. For large cutoffs the operation widths agree at
shared active scales, as in [WL] `lem:shared-parameters`. -/
theorem hasHistoryMatching [ConnectedSpace G.carrier] (w : P.WLConstruction T) (Λstar : ℝ) :
    w.HasHistoryMatching Λstar := by
  intro mT q hmq g hg hle E _ _
  have he := (w.PC.stoppingDataOf (tube hg (w.le_γ₀ hle))).eventually_cubeExp_add_two_le
    (tube hg (w.le_γ₀ hle)).gbar
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop 2).and ((tendsto_sub_atTop_nat 2).eventually he))
  refine ⟨k₀, fun K hK hK₀ DA DB M ↦ ?_⟩
  have hS := stoppingTubeSetting_isShift (w := w) (hg := hg) (hle := hle) (mT := mT) hK.le
  set SA := w.stoppingTubeSetting hg hle mT q K hK.le
  set SB := w.stoppingTubeSetting hg hle mT q (K + 1) (hK.le.trans K.le_succ)
  obtain ⟨h₂, hwidth⟩ := hk₀ K hK₀
  rw [Nat.sub_add_cancel h₂] at hwidth
  have hrare := CubeSystem.noConsecutiveRareFrom_zero_two SA.cubeSystem hwidth
  exact hS.exists_historyMatching (Nat.sub_add_comm (m := 1) hK.le)
    (w.runFamily.isRunData SA) (w.runFamily.isRunData SB)
    (isOperationNumbers_levelTubeSetting _ hmq) (w.isWLConstruction.isWLRun.hasRegularHistories SA)
    (isOperationNumbers_levelTubeSetting _ hmq) (w.isWLConstruction.isWLRun.hasRegularHistories SB)
    (w.isWLConstruction.isWLRun.isShiftWidths hS hrare)
    (isHistory_levelTubeSetting _) (isHistory_levelTubeSetting _)
    (isStepNumbers_levelTubeSetting _) (isStepNumbers_levelTubeSetting _) M

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
