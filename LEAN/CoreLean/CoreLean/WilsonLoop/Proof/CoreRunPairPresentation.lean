module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.OptionElim
public import CoreLean.WilsonLoop.Proof.CoreRunHistoryPresentation
public import CoreLean.WilsonLoop.Proof.HistoryMatching
public import CoreLean.WilsonLoop.Proof.PairAbsentTerm

/-!
# The pair of two history keys from the members of two Core runs

The mass and the numerator of a history key are sums over the members of the key in a Core run
(`CoreRunHistoryPresentation`). Here the sums of two keys, one of each run, are written over one
finite set of choices, and the two terms of a choice are presented on one measure space. The
disjoint union of these spaces presents the pair of keys in common variables.

## Main definitions and results

* `TubeSetting.historyPairPresentation` is the pair of two scaled keys, for any index type which
  meets each member of each key once.
* `TubeSetting.hasLocalBounds_historyPairPresentation_iff` and
  `TubeSetting.integral_excess_historyPairPresentation_le` read the local bounds and the excess of
  the pair off its members.
* `TubeSetting.IsShift.SharedChoice` is an index type for two shifted runs: the marks of the
  members of run B, and those of run A with trivial marks at the extra step.
  `TubeSetting.IsShift.exists_sharedChoice_iff` says that two members of matching keys have a
  choice in common exactly when they are matched and the extra step is trivial.

## Implementation notes

The index is a choice and not a pair of members, so nothing is assumed about which choices give a
term of a Core run. A choice with a term in one run only contributes the whole mass of this term to
the excess. On a young pair this must not occur: [WL] `lem:matched-decomposition` excludes a
nontrivial extra step, and the bijection of Supplement `lem:matched-terms` gives the partner. Neither
is proved here for the members of a Core run.

The exponent `w` of the word comparison is the same for all members, as `HasLocalBounds` asks.

The laws of the carried loops are hypotheses: `HasJointLaws` compares the loop `1` only.

## References

[WL] `eq:term-integral`, `eq:term-expectation`, `eq:young-old`, `eq:three-piece`,
`sec:cauchy-proof`; Supplement `def:matched-terms`, `lem:matched-terms`; Core `def:local-density`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

/-! ### Marks of run A with a trivial extra step -/

namespace CubeSystem.IsShift

variable {C C' : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {M : Type}

/-- The index of run B with the marks `𝔥` of run A at the shared scales and the mark `a₀` at the
slots of the extra step (Supplement `def:matched-terms`(i), Core `def:local-density`). -/
noncomputable def extendMarks (hC : C.IsShift C') (hn' : n + 1 ≤ C'.k) (a₀ : M)
    (𝔥 : C.HistorySlot n hn → M) : C'.HistorySlot (n + 1) hn' → M :=
  Function.extend (HistorySlot.shift hC hn') 𝔥 fun _ ↦ a₀

variable (hC : C.IsShift C') (hn' : n + 1 ≤ C'.k) (a₀ : M)

/-- The marks of run A are determined by their extension (Supplement `def:matched-terms`(i)). -/
theorem extendMarks_injective : Function.Injective (hC.extendMarks (hn := hn) hn' a₀) :=
  Function.extend_injective (HistorySlot.shift_injective hC hn') _

/-- The extended index is the one which agrees with that of run A at the shared scales and is
trivial at the extra step (Supplement `def:matched-terms`(i)). -/
theorem extendMarks_eq_iff {𝔥 : C.HistorySlot n hn → M} {𝔥' : C'.HistorySlot (n + 1) hn' → M} :
    hC.extendMarks hn' a₀ 𝔥 = 𝔥' ↔ MarksAgreeShifted 𝔥 𝔥' ∧ IsTrivialAtFirstStep a₀ 𝔥' := by
  have hinj := HistorySlot.shift_injective hC hn' (hn := hn)
  have hzero (q' : C'.HistorySlot (n + 1) hn') (hq' : (q'.1 : ℕ) = 0) :
      hC.extendMarks hn' a₀ 𝔥 q' = a₀ :=
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ by simp [← hq] at hq'
  rw [marksAgreeShifted_iff hC]
  constructor
  · rintro rfl
    exact ⟨hinj.extend_apply _ _, hzero⟩
  · rintro ⟨h, h₀⟩
    funext q'
    rcases Nat.eq_zero_or_pos (q'.1 : ℕ) with hq' | hq'
    · rw [hzero q' hq', h₀ q' hq']
    · obtain ⟨q, rfl⟩ := HistorySlot.exists_shift_eq hn hC q' hq'
      exact (hinj.extend_apply _ _ q).trans (h q).symm

end CubeSystem.IsShift

namespace ParameterConstants.TubeSetting

/-! ### The sums over the choices -/

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S S' : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (𝔇' : RunData S'.cubeSystem G)
  (β β' : ℕ → (ℕ → ℝ) → ℝ) (x x' : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (W' : GField G (S'.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (hW' : Measurable W')
  (n n' : ℕ) (hn : n ≤ S.k) (hn' : n' ≤ S'.k) (κ κ' : ℂ)
  (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hfin' : (S'.historyDensity 𝔇' β' x' n' hn').totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (hB' : ∃ B, ∀ i y, ‖S'.carriedLoop 𝔇' β' x' W' hW' n' hn' i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)
  (D' : S'.StoppingTermsData 𝔇' β' x' W' hW' n' hn' κ')
  {R : S.HistoryRun G} {R' : S'.HistoryRun G}

/-- A history key has finitely many members in a Core run ([WL] `eq:history-quantities`). -/
theorem finite_historyMembers
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :
    Finite (S.historyMembers 𝔇 β x n hn R k) :=
  have := IndexedDensity.finite_index (C := S.cubeSystem) (R.density n hn)
  Subtype.finite

/-- A member of a history key has the label of the key ([WL] `eq:history-quantities`). -/
theorem label_historyMembers
    {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
    (j : S.historyMembers 𝔇 β x n hn R k) :
    ((R.density n hn).density.term j.1).label = k.1.label.1 :=
  let ⟨_, he⟩ := j.2
  congrArg (fun a ↦ a.label.1) he

/-- The mass of a member of a history key in a Core run, scaled by `c`
([WL] `eq:term-integral`). -/
noncomputable abbrev memberMass (c : ℝ≥0)
    {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
    (j : S.historyMembers 𝔇 β x n hn R k) : ℝ :=
  c * ((R.density n hn).density.term j.1).mass.toReal

/-- The numerator of a member of a history key in a Core run with the loop `F` and the normalisation
`κ`, scaled by `c` ([WL] `eq:term-expectation`). -/
noncomputable abbrev memberNumerator
    (F : ∀ j, ((R.density n hn).density.term j).Field → ℂ) (c : ℝ≥0)
    {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
    (j : S.historyMembers 𝔇 β x n hn R k) : ℂ :=
  c * ∫ y, F j.1 y / κ ∂((R.density n hn).density.term j.1).weighted

variable {F : ∀ j, ((R.density n hn).density.term j).Field → ℂ}
  {F' : ∀ j, ((R'.density n' hn').density.term j).Field → ℂ}
  {ι : Type} [Fintype ι]

/-- The scaled mass of a history key as a sum over choices which meet each member once
([WL] `eq:term-integral`; Supplement `lem:matched-terms`). -/
theorem mass_smulMeasure_historyStoppingTerms_eq_sum_option (h : S.HasJointLaws 𝔇 β x R)
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    (l : ι → Option (S.historyMembers 𝔇 β x n hn R k)) (hl : ∀ j, ∃! i, l i = some j) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).mass k =
      ∑ i, (l i).elim 0 (S.memberMass 𝔇 β x n hn c) := by
  have := S.finite_historyMembers 𝔇 β x n hn (R := R) k
  let := Fintype.ofFinite (S.historyMembers 𝔇 β x n hn R k)
  rw [Fintype.sum_option_elim l hl]
  exact S.mass_smulMeasure_historyStoppingTerms_eq_sum 𝔇 β x W hW n hn κ hfin hB D h c hc k
    (Equiv.refl _)

/-- The scaled numerator of a history key as a sum over choices which meet each member once
([WL] `eq:term-expectation`; Supplement `lem:matched-terms`). The law of the carried loop is assumed
here (expected from Supplement `prop:ensemble-operation`(ii) along the Core run). -/
theorem termNumerator_smulMeasure_historyStoppingTerms_eq_sum_option
    (eF : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
      (R.density n hn).toMarkedDensity F)
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    (l : ι → Option (S.historyMembers 𝔇 β x n hn R k)) (hl : ∀ j, ∃! i, l i = some j) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).termNumerator k =
      ∑ i, (l i).elim 0 (S.memberNumerator 𝔇 β x n hn κ F c) := by
  have := S.finite_historyMembers 𝔇 β x n hn (R := R) k
  let := Fintype.ofFinite (S.historyMembers 𝔇 β x n hn R k)
  rw [Fintype.sum_option_elim l hl]
  exact S.termNumerator_smulMeasure_historyStoppingTerms_eq_sum 𝔇 β x W hW n hn κ hfin hB D
    (R := R) eF c hc k (Equiv.refl _)

/-! ### The pair of two keys -/

section pair

variable (h : S.HasJointLaws 𝔇 β x R) (h' : S'.HasJointLaws 𝔇' β' x' R')
  (eF : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
    (R.density n hn).toMarkedDensity F)
  (eF' : (S'.markedHistory 𝔇' β' x' n' hn').SameJointLaw (S'.carriedLoop 𝔇' β' x' W' hW' n' hn')
    (R'.density n' hn').toMarkedDensity F')
  {c c' : ℝ≥0} (hc : c ≠ 0) (hc' : c' ≠ 0)
  {k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)}
  {k' : (S'.historyDensity 𝔇' β' x' n' hn').historyKeys hn' (S'.descentRegions 𝔇' β' x' n' hn')}
  {l : ι → Option (S.historyMembers 𝔇 β x n hn R k)} (hl : ∀ j, ∃! i, l i = some j)
  {l' : ι → Option (S'.historyMembers 𝔇' β' x' n' hn' R' k')} (hl' : ∀ j, ∃! i, l' i = some j)
  {X : ι → Type} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  (p : ∀ i j, l i = some j → IntegralPresentation (μ i) (S.memberMass 𝔇 β x n hn c j)
    (S.memberNumerator 𝔇 β x n hn κ F c j))
  (p' : ∀ i j, l' i = some j → IntegralPresentation (μ i) (S'.memberMass 𝔇' β' x' n' hn' c' j)
    (S'.memberNumerator 𝔇' β' x' n' hn' κ' F' c' j))

/-- **The pair of two scaled history keys from the members of two Core runs** (Supplement
`lem:matched-terms`, [WL] `sec:cauchy-proof`). The choices `i : ι` meet each member of each key
once, and the members of a choice are presented on the common space `X i`. A choice without a
member in one run has the test `0` there. The laws of the loop `1` are assumed here (expected from
[WL] `thm:densities`), and so are those of the carried loops (expected from Supplement
`prop:ensemble-operation`(ii)) and the presentations of the members (expected from Supplement
`def:matched-terms`(ii)). -/
noncomputable def historyPairPresentation :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).PairPresentation
      ((S'.historyStoppingTerms 𝔇' β' x' W' hW' n' hn' κ' hfin' hB' D').smulMeasure c' hc') k k' :=
  .ofSigma (fun i ↦ .ofOption (l i) (p i)) (fun i ↦ .ofOption (l' i) (p' i))
    (S.mass_smulMeasure_historyStoppingTerms_eq_sum_option 𝔇 β x W hW n hn κ hfin hB D h c hc k
      l hl)
    (S.termNumerator_smulMeasure_historyStoppingTerms_eq_sum_option 𝔇 β x W hW n hn κ hfin hB D
      eF c hc k l hl)
    (S'.mass_smulMeasure_historyStoppingTerms_eq_sum_option 𝔇' β' x' W' hW' n' hn' κ' hfin' hB' D'
      h' c' hc' k' l' hl')
    (S'.termNumerator_smulMeasure_historyStoppingTerms_eq_sum_option 𝔇' β' x' W' hW' n' hn' κ'
      hfin' hB' D' eF' c' hc' k' l' hl')

local notation "pairP" => historyPairPresentation S S' 𝔇 𝔇' β β' x x' W W' hW hW' n n' hn hn' κ κ'
  hfin hfin' hB hB' D D' h h' eF eF' hc hc' hl hl' p p'

/-- The local bounds of [WL] `sec:cauchy-proof` on the pair of two keys, member by member: at a
choice with a term in both runs those of the two terms, and for a term without a partner the bound
of its word (`lem:term-bound`). The exponent `w` of the word comparison is the same for all
choices. -/
theorem hasLocalBounds_historyPairPresentation_iff (f g : ∀ i, X i → ℝ) {cost : ℝ → Prop} {w : ℂ}
    {b d : ℝ} :
    (pairP).HasLocalBounds (fun y : Σ i, X i ↦ f y.1 y.2) (fun y : Σ i, X i ↦ g y.1 y.2)
        cost w b d ↔
      ∀ i, (∀ j j' (hj : l i = some j) (hj' : l' i = some j'),
          (p i j hj).HasLocalBounds (p' i j' hj') (f i) (g i) cost w b d) ∧
        (∀ j (hj : l i = some j), l' i = none → ∀ᵐ y ∂μ i,
          (p i j hj).test y * (p i j hj).rest y ≠ 0 → ‖(p i j hj).word y‖ ≤ b) ∧
        ∀ j' (hj' : l' i = some j'), l i = none → ∀ᵐ y ∂μ i,
          (p' i j' hj').test y * (p' i j' hj').rest y ≠ 0 → ‖(p' i j' hj').word y‖ ≤ b :=
  (StoppingTerms.PairPresentation.hasLocalBounds_ofSigma_iff _ _ _ _ _ _ f g).trans
    (forall_congr' fun i ↦ IntegralPresentation.hasLocalBounds_ofOption_iff (p i) (p' i))

/-- The integral of the excess of [WL] `eq:three-piece` on the pair of two keys, from bounds `σ i`
at the choices. A choice with a term in one run only costs the whole mass of this term; on a young
pair the source excludes such a choice ([WL] `lem:matched-decomposition`, Supplement
`lem:matched-terms`). -/
theorem integral_excess_historyPairPresentation_le {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hm : ∀ i j j' (hj : l i = some j) (hj' : l' i = some j'),
      AEStronglyMeasurable ((p i j hj).excess (p' i j' hj')) (μ i))
    (hboth : ∀ i j j' (hj : l i = some j) (hj' : l' i = some j'),
      ∫ y, (p i j hj).excess (p' i j' hj') y ∂μ i ≤ σ i)
    (hleft : ∀ i j, l i = some j → l' i = none → S.memberMass 𝔇 β x n hn c j ≤ σ i)
    (hright : ∀ i j', l' i = some j' → l i = none → S'.memberMass 𝔇' β' x' n' hn' c' j' ≤ σ i) :
    ∫ y, (pairP).excess y ∂(pairP).μ ≤ ∑ i, σ i :=
  (StoppingTerms.PairPresentation.integral_excess_ofSigma _ _ _ _ _ _ fun i ↦
    IntegralPresentation.aestronglyMeasurable_excess_ofOption (p i) (p' i) (hm i)).trans_le
    (Finset.sum_le_sum fun i _ ↦ IntegralPresentation.integral_excess_ofOption_le (p i) (p' i)
      (hσ i) (hboth i) (hleft i) (hright i))

end pair

/-! ### The choices of two shifted runs -/

namespace IsShift

variable {S S' 𝔇 𝔇' β β' x x' n hn} {hn' : n + 1 ≤ S'.k} (hS : S.IsShift S')
  (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
  (k' : (S'.historyDensity 𝔇' β' x' (n + 1) hn').historyKeys hn'
    (S'.descentRegions 𝔇' β' x' (n + 1) hn'))

/-- The marks of a member of a key of run A, with trivial marks at the extra step of run B
(Supplement `def:matched-terms`(i)). -/
noncomputable def leftMarks (hn' : n + 1 ≤ S'.k) (j : S.historyMembers 𝔇 β x n hn R k) :
    S'.cubeSystem.HistorySlot (n + 1) hn' → Density.HistoryMark :=
  hS.cubeSystem.extendMarks (hn := hn) hn' .trivial ((R.density n hn).index j.1)

/-- The marks of a member of a key of run B (Core `def:local-density`). -/
def rightMarks (j : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k') :
    S'.cubeSystem.HistorySlot (n + 1) hn' → Density.HistoryMark :=
  (R'.density (n + 1) hn').index j.1

/-- Different members of a key of run A have different extended marks (Core `def:local-density`). -/
theorem leftMarks_injective : Function.Injective (hS.leftMarks (R := R) k hn') :=
  (hS.cubeSystem.extendMarks_injective (hn := hn) hn' _).comp
    ((R.density n hn).injective_index.comp Subtype.val_injective)

/-- Different members of a key of run B have different marks (Core `def:local-density`). -/
theorem rightMarks_injective : Function.Injective (rightMarks (R' := R') k') :=
  (R'.density (n + 1) hn').injective_index.comp Subtype.val_injective

variable (R R') in
/-- **The choices of two keys** (Supplement `def:matched-terms`(i)): the marks of the members of
run B, and those of the members of run A with trivial marks at the extra step. -/
abbrev SharedChoice : Type :=
  ↥(Set.range (hS.leftMarks (R := R) k hn') ∪ Set.range (rightMarks (R' := R') k'))

/-- There are finitely many choices, since each run has finitely many terms (Supplement
`lem:matched-terms`). -/
instance finite_sharedChoice : Finite (hS.SharedChoice R R' k k') :=
  have := S.finite_historyMembers 𝔇 β x n hn (R := R) k
  have := S'.finite_historyMembers 𝔇' β' x' (n + 1) hn' (R := R') k'
  ((Set.finite_range _).union (Set.finite_range _)).to_subtype

variable {k k'}

/-- The member of run A with a given choice, if there is one (Supplement `def:matched-terms`(i)). -/
noncomputable def SharedChoice.left (i : hS.SharedChoice R R' k k') :
    Option (S.historyMembers 𝔇 β x n hn R k) :=
  Function.partialInv (hS.leftMarks k hn') i.1

/-- The member of run B with a given choice, if there is one (Supplement `def:matched-terms`(i)). -/
noncomputable def SharedChoice.right (i : hS.SharedChoice R R' k k') :
    Option (S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k') :=
  Function.partialInv (rightMarks k') i.1

/-- The member of run A with a choice is the one with these extended marks (Supplement
`def:matched-terms`(i)). -/
theorem SharedChoice.left_eq_some_iff {i : hS.SharedChoice R R' k k'} {j} :
    SharedChoice.left hS i = some j ↔ hS.leftMarks k hn' j = i.1 :=
  (hS.leftMarks_injective k).isPartialInv _ _

/-- The member of run B with a choice is the one with these marks (Supplement
`def:matched-terms`(i)). -/
theorem SharedChoice.right_eq_some_iff {i : hS.SharedChoice R R' k k'} {j} :
    SharedChoice.right hS i = some j ↔ rightMarks k' j = i.1 :=
  (rightMarks_injective k').isPartialInv _ _

/-- The choices meet each member of run A once: different terms have different marks
(Core `def:local-density`). -/
theorem SharedChoice.existsUnique_left (j : S.historyMembers 𝔇 β x n hn R k) :
    ∃! i : hS.SharedChoice R R' k k', SharedChoice.left hS i = some j :=
  (hS.leftMarks_injective k).existsUnique_partialInv_eq_some Set.subset_union_left j

/-- The choices meet each member of run B once: different terms have different marks
(Core `def:local-density`). -/
theorem SharedChoice.existsUnique_right (j : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k') :
    ∃! i : hS.SharedChoice R R' k k', SharedChoice.right hS i = some j :=
  (rightMarks_injective k').existsUnique_partialInv_eq_some Set.subset_union_right j

/-- **Two members of matching keys have a choice in common exactly when they are matched and the
extra step is trivial** (Supplement `def:matched-terms`(i), `lem:matched-terms`). The matching of
the keys is that of [WL] `lem:matched-decomposition` (`IsShift.exists_historyMatching`). -/
theorem exists_sharedChoice_iff (hk : k.1.AgreeShifted k'.1)
    (j : S.historyMembers 𝔇 β x n hn R k)
    (j' : S'.historyMembers 𝔇' β' x' (n + 1) hn' R' k') :
    (∃ i : hS.SharedChoice R R' k k',
        SharedChoice.left hS i = some j ∧ SharedChoice.right hS i = some j') ↔
      Density.AreMatched (R.density n hn).index (R'.density (n + 1) hn').index j.1 j'.1 ∧
        CubeSystem.IsTrivialAtFirstStep .trivial ((R'.density (n + 1) hn').index j'.1) := by
  have hmarks : hS.leftMarks k hn' j = rightMarks k' j' ↔ _ :=
    hS.cubeSystem.extendMarks_eq_iff (hn := hn) hn' _
  simp only [SharedChoice.left_eq_some_iff, SharedChoice.right_eq_some_iff]
  constructor
  · rintro ⟨i, hi, hi'⟩
    obtain ⟨hm, ht⟩ := hmarks.1 (hi.trans hi'.symm)
    refine ⟨⟨?_, ?_, hm⟩, ht⟩
    · rw [S.label_historyMembers, S'.label_historyMembers]
      exact hk.label
    · rw [S'.label_historyMembers]
      exact hk.Z_one
  · rintro ⟨hm, ht⟩
    exact ⟨⟨rightMarks k' j', .inr ⟨j', rfl⟩⟩, hmarks.2 ⟨hm.marks, ht⟩, rfl⟩

end IsShift

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
