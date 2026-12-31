module

public import CoreLean.WilsonLoop.Core.ReplayedTermsBirth

/-!
# Operations on terms replayed with a birth map

In [WL] `lem:matched-decomposition` the replay skips the operations of orders in `O`.
At these orders the birth bounds on the marked components account for the changes to the
label. At other orders equality of the marked components suffices to copy each choice.
The two `Density.exists_replaysWith_rCoreMeanOn` lemmas take a replay of the particular
input term, so they also apply when replay is known only under a condition on its marks.

## References

Core `def:treated-components`, `def:r-operation`, the new label after `lem:r-integrals`,
`lem:operation-gluing`. Supplement `S-def:matched-terms`(iii), #81.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {b : Site C.size → ℕ} {O : Set ℕ}
  {E : ℕ → Set (Site C.size)} {ℓ ℓ' : Label C n}

namespace Label.AgreeAbove

/-- Skipping a treatment preserves agreement above birth (Core, after `lem:r-integrals`).
The first class must be born strictly later since the treatment also changes `Λ_n` and `S_n`.
A second-class treatment at birth only needs the exception for `Ω_n`. -/
theorem skip (h : ℓ.AgreeAbove b O E ℓ') (ht : ℓ'.IsTrivialBelowAt b) (ho : n ∈ O)
    (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hr : ∀ x ∈ ρ.region, n < b x ∨ b x = n ∧ x ∈ E n)
    (hf : ∀ x ∈ ρ.firstRegion, n < b x) :
    (ℓ.rLabel ρ hLR).AgreeAbove b O E ℓ' := by
  have hout (j x) (hj : j < n) (hb : b x ≤ j) : x ∈ ρ.regionᶜ := by
    refine mem_compl.2 fun hx ↦ ?_
    exact hj.not_ge (((hr x hx).elim le_of_lt fun h ↦ h.1.ge).trans hb)
  have hu := rLabel_agreeIn ρ hLR
  refine ⟨fun j x hb hx ↦ ?_, fun j x hb ↦ ?_, fun j x hb ↦ ?_, fun r ↦ ?_⟩
  · rcases lt_trichotomy j n with hj | rfl | hj
    · exact (h.mem_Ω_iff j x hb hx).trans (hu.mem_Ω_iff (hout j x hj hb) j).symm
    · rw [rLabel_Ω_of_le _ _ le_rfl, mem_union, or_iff_left, h.mem_Ω_iff _ x hb hx]
      exact fun hx' ↦ hx ((hr x hx').resolve_left hb.not_gt).2
    · rw [ℓ'.Ω_of_lt _ hj, Label.Ω_of_lt _ _ hj]
  · rcases lt_trichotomy j n with hj | rfl | hj
    · exact (h.mem_Λ_iff j x hb).trans (hu.mem_Λ_iff (hout j x hj hb) j).symm
    · rw [rLabel_Λ_self, mem_union, or_iff_left (fun hx ↦ hb.not_gt (hf x hx)), h.mem_Λ_iff _ _ hb]
    · rw [ℓ'.Λ_of_lt _ hj, Label.Λ_of_lt _ _ hj]
  · rcases lt_trichotomy j n with hj | rfl | hj
    · exact (h.mem_S_iff j x hb).trans (hu.mem_S_iff (hout j x hj hb) j).symm
    · rw [rLabel_S_self, mem_sdiff, and_iff_left (fun hx ↦ hb.not_gt (hf x hx)), h.mem_S_iff _ _ hb]
    · rw [ℓ'.S_of_lt _ hj, Label.S_of_lt _ _ hj]
  · rw [mem_rLabel_relics]
    constructor
    · intro hr'
      obtain ⟨hr₀, hO⟩ := (h.mem_relics_iff r).1 hr'
      refine ⟨.inr ⟨hr₀, fun hs ↦ ?_⟩, hO⟩
      obtain ⟨x, hx⟩ := (ℓ'.relic_box r hr').nonempty
      have hj := (ℓ'.relic_scale r hr').2
      have hlt := hj.lt_of_ne (fun he ↦ hO (he.symm ▸ ho))
      exact mem_compl.1 (hout _ _ hlt (le_of_not_gt fun hb ↦
        disjoint_left.1 (ℓ'.relic_disjoint_Λ r hr') hx (ht _ hj x hb))) (hs hx)
    · rintro ⟨(⟨X, _, rfl⟩ | ⟨hr₀, _⟩), hO⟩
      · exact absurd ho hO
      · exact (h.mem_relics_iff r).2 ⟨hr₀, hO⟩

variable {A : Type} {a₀ : A} {m : Density.OperationMarks A a₀} {P : OperationParams}
  {𝔥 𝔥' : C.HistorySlot n hn → A}
  (hm : ℓ'.markedOldComponents m P 𝔥' = ℓ.markedOldComponents m P 𝔥)

/-- Copy the answers on identical marked components (Core `lem:operation-gluing`).
Once these sets agree this bijection needs no condition on the old order. -/
noncomputable def operationChoiceEquiv :
    ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
        ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥) ≃
      ℓ'.Orientations (ℓ'.markedOldComponents m P 𝔥') ×
        ℓ'.SmallOldChoice P (ℓ'.markedOldComponents m P 𝔥') :=
  operationChoiceCongrOfEq markedOldComponents_subset markedOldComponents_subset hm

variable (p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
  ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥))

/-- The two treatments change the same sets and keep exactly the corresponding relics
(Core, the new label after `lem:r-integrals`). -/
theorem agreeAbove_rLabel_operationChoiceEquiv (h : ℓ.AgreeAbove b O E ℓ') (ho : n ∉ O)
    (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel p.2.choice hLR).AgreeAbove b O E
      (ℓ'.rLabel (operationChoiceEquiv hm p).2.choice hLR) := by
  let ρ := p.2.choice
  let ρ' := (operationChoiceEquiv hm p).2.choice
  have ht : ρ'.treated = ρ.treated := treated_operationChoiceCongrOfEq p
  have hf : ρ'.first = ρ.first := first_operationChoiceCongrOfEq p
  have hr : ρ'.region = ρ.region := congrArg (fun X ↦ ℓ.treatedRegion X) ht
  have hfr : ρ'.firstRegion = ρ.firstRegion := by
    rw [RChoice.firstRegion, RChoice.firstRegion, hf]
  change (ℓ.rLabel ρ hLR).AgreeAbove b O E (ℓ'.rLabel ρ' hLR)
  refine ⟨fun j x hb hx ↦ ?_, fun j x hb ↦ ?_, fun j x hb ↦ ?_, fun r ↦ ?_⟩
  · rcases le_or_gt j n with hj | hj
    · simp only [rLabel_Ω_of_le _ _ hj, mem_union, hr, h.mem_Ω_iff j x hb hx]
    · rw [Label.Ω_of_lt _ _ hj, Label.Ω_of_lt _ _ hj]
  · rcases lt_trichotomy j n with hj | rfl | hj
    · simp only [rLabel_Λ_of_lt _ _ hj, mem_union, hr, h.mem_Λ_iff j x hb]
    · simp only [rLabel_Λ_self, mem_union, hfr, h.mem_Λ_iff _ x hb]
    · rw [Label.Λ_of_lt _ _ hj, Label.Λ_of_lt _ _ hj]
  · rcases lt_trichotomy j n with hj | rfl | hj
    · simp only [rLabel_S_of_lt _ _ hj, mem_sdiff, hr, h.mem_S_iff j x hb]
    · simp only [rLabel_S_self, mem_sdiff, hfr, h.mem_S_iff _ x hb]
    · rw [Label.S_of_lt _ _ hj, Label.S_of_lt _ _ hj]
  · rw [mem_rLabel_relics, mem_rLabel_relics, h.mem_relics_iff, ht, hf, hr]
    by_cases hO : r.1 ∈ O
    · have hne : ∀ X, (n, (C.pi n hn).unionSites X) ≠ r := by
        rintro X rfl
        exact ho hO
      simp [hne, hO]
    · simp [hO]

/-- Copying the answers preserves agreement of the indices (Core `lem:operation-gluing`). -/
theorem marksAgreeAbove_operationIndex_operationChoiceEquiv
    (h : CubeSystem.MarksAgreeAbove b O m 𝔥 𝔥') (ho : n ∉ O) :
    CubeSystem.MarksAgreeAbove b O m (ℓ.operationIndex m 𝔥 p)
      (ℓ'.operationIndex m 𝔥' (operationChoiceEquiv hm p)) := by
  constructor
  · intro q hq x hx hb
    exact operationIndex_congr markedOldComponents_subset markedOldComponents_subset
      (h.eq q hq x hx hb) (fun X _ ↦ by rw [hm])
      fun X _ _ ↦ operationAnswers_operationChoiceCongrOfEq p X
  · intro q hq x hx hb
    have hne : (q.1 : ℕ) + 1 ≠ n := fun he ↦ ho (he ▸ hq)
    rw [operationIndex_of_forall_not fun _ _ he ↦ absurd he hne,
      operationIndex_of_forall_not fun _ _ he ↦ absurd he hne]
    exact h.isPlainPart q hq x hx hb

end Label.AgreeAbove

namespace Density

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {ϱ : Density C G n} {𝔥 : ϱ.TermMarks hn} {P : ROperationParams}
  {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
  (𝔱 : TransportRule G C.toScales)
  (p : (rCoreMeanOn D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥)
    hL 𝔫 s c 𝔱).Index)

/-- An operation with old order below every birth is skipped by the replay
([WL] `lem:matched-decomposition`). The orders and exceptions are fixed in advance.
At equality with birth, only a second-class treatment adds sites to the exception set. -/
theorem exists_replaysWith_rCoreMeanOn_of_oldOrder_lt
    (h : ∃ t', ReplaysWith b O E 𝔥 t' p.1.1)
    (h𝔥 : OperationMarks.historyMark.PlainAt (𝔥 p.1.1)) (hJ : ∀ i, i ∈ J)
    (ho : n ∈ O) (hb : ∀ x, P.oldOrder n < b x)
    (hact : ∀ X ∈ ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 p.1.1,
      ∀ x ∈ (C.pi n hn).unionSites X, n < b x ∨ b x = n ∧ X ∉ p.2.2.choice.first ∧
        (X ∈ p.2.2.choice.treated → x ∈ E n)) :
    ∃ p', ReplaysWith b O E
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥)
        hL 𝔫 s c 𝔱 .historyMark 𝔥) p' p := by
  obtain ⟨t', ht⟩ := h
  have hZ : (ϱ.term t').label.Z (P.oldOrder n) = ∅ := by
    exact eq_empty_of_forall_notMem fun x hx ↦ mem_compl.1 hx
      (ht.label_isTrivialBelowAt _ (P.oldOrder_le n) x (hb x))
  have hem : ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 t' = ∅ :=
    subset_empty.1 ((markedOldComponents_subset t').trans
      (Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty hZ).subset)
  refine ⟨⟨⟨t', hJ t'⟩, fun _ ↦ 1, default⟩, ?_, ?_, ?_, ?_⟩
  · rw [label_term_rCoreMeanOn_of_eq_empty hem]
    refine ht.agreeAbove.skip ht.label_isTrivialBelowAt ho p.2.2.choice
      (C.lt_L_mul_R_of_le_L hL n) ?_ ?_
    · intro x hx
      obtain ⟨X, hX, hxX⟩ := p.2.2.choice.mem_region.1 hx
      exact (hact X (p.2.2.treated_subset hX) x hxX).imp_right fun h ↦ ⟨h.1, h.2.2 hX⟩
    · intro x hx
      obtain ⟨X, hX, hxX⟩ := p.2.2.choice.mem_firstRegion.1 hx
      exact (hact X (p.2.2.treated_subset (p.2.2.choice.first_subset hX)) x hxX).resolve_right
        fun h ↦ h.2.1 hX
  · rw [label_term_rCoreMeanOn_of_eq_empty hem]
    exact ht.label_isTrivialBelowAt
  · rw [rCoreMeanOnIndex_of_eq_empty hem]
    change CubeSystem.MarksAgreeAbove b O .historyMark
      ((ϱ.term p.1.1).label.operationIndex .historyMark (𝔥 p.1.1) p.2) (𝔥 t')
    constructor
    · intro q hq x hx hbx
      rw [Label.operationIndex_of_forall_not fun _ _ he ↦ absurd (he.symm ▸ ho) hq]
      exact ht.marks.eq q hq x hx hbx
    · intro q hq x hx hbx
      have hu := ht.marks.isPlainPart q hq x hx hbx
      by_cases H : ∃ X ∈ ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 p.1.1,
          (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
      · obtain ⟨X, hX, he, hqX⟩ := H
        rw [Label.operationIndex_of_mem (markedOldComponents_subset _) he hX hqX]
        obtain ⟨hp, heq | ⟨o, heq⟩⟩ := hu
        · exact ⟨hp, .inr ⟨_, by rw [heq]⟩⟩
        · exact (OperationMarks.historyMark.mark_notMem _ hp o (heq ▸ h𝔥 q he)).elim
      · push Not at H
        rwa [Label.operationIndex_of_forall_not H]
  · rw [rCoreMeanOnIndex_of_eq_empty hem]
    exact ht.marks_isTrivialBelowAt

/-- At a copied operation it suffices that the marked components agree as sets of sites
and that all sites have been born if the operation is active (Core `def:treated-components`,
[WL] `lem:matched-decomposition`). -/
theorem exists_replaysWith_rCoreMeanOn (h : ∃ t', ReplaysWith b O E 𝔥 t' p.1.1)
    (hJ : ∀ i, i ∈ J) (ho : n ∉ O) (hb : P.IsActive C n → ∀ x, b x ≤ n)
    (hmarked : ∀ t', ReplaysWith b O E 𝔥 t' p.1.1 →
      (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 t').image (C.pi n hn).unionSites =
        (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 p.1.1).image
          (C.pi n hn).unionSites) :
    ∃ p', ReplaysWith b O E
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥)
        hL 𝔫 s c 𝔱 .historyMark 𝔥) p' p := by
  obtain ⟨t', ht⟩ := h
  have hm := image_injective CubeGrid.unionSites_injective (hmarked t' ht)
  have hLR := C.lt_L_mul_R_of_le_L hL n
  let p' := Label.AgreeAbove.operationChoiceEquiv hm p.2
  refine ⟨⟨⟨t', hJ t'⟩, p'⟩,
    ht.agreeAbove.agreeAbove_rLabel_operationChoiceEquiv hm p.2 ho hLR,
    fun j hj x hx ↦ Label.Λ_subset_rLabel_Λ p'.2.choice hLR j (ht.label_isTrivialBelowAt j hj x hx),
    Label.AgreeAbove.marksAgreeAbove_operationIndex_operationChoiceEquiv hm p.2 ht.marks ho, ?_⟩
  intro q x hx hq
  refine (Label.operationIndex_of_forall_not ?_).trans (ht.marks_isTrivialBelowAt q x hx hq)
  intro X hX he _
  exact hq.not_ge ((hb (Label.mem_markedOldComponents.1 hX).1.isActive x).trans_eq he.symm)

end Density

end CoreLean.WilsonLoop
