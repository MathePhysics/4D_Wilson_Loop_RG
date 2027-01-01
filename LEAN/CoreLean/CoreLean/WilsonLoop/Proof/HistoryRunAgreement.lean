module

public import CoreLean.WilsonLoop.Core.StepTori
public import CoreLean.WilsonLoop.Proof.CoreRun

/-!
# Agreement of history runs on covers of a tube setting — [WL] `lem:infinite-volume`(ii)

## Main definitions

* `HistoryRun.Agree` and `HistoryRun.FreshAgree` compare the first, collected and R families
  and both coefficients on two covers, in both directions.
* `HistoryRun.StepWitness` gives the change of sequence, world and step on the previous density.
  `HistoryRun.MatchingStep` identifies both fresh entries with the outputs at common coefficients.
* `HistoryRun.OperationAgrees` asks only for the comparison of the resulting top R families.

## Main statements

* `StepFrame.FamiliesAgreeBoth.step` applies to two preceding densities, even while the
  runs end at that order.
* `HistoryRun.outputsAgree` compares the outputs for arbitrary common scalars. The families
  can thus be compared before taking the limits that define the next coefficients.
* `HistoryRun.freshAgree` transfers this comparison to the fresh entries of the two runs.
  `HistoryRun.agree_succ` passes through the operations.
* `HistoryRun.agree_of_steps` gives the comparison at one order from the choices before it.
* `HistoryRun.agree_and_freshAgree` gives both comparisons at all orders under these conditions.

## Implementation notes

The covers need no ordering. `LocalShift` already requires the domain to fit on both tori.
The open classes for the collected terms at order `j + 1` read the R families only through
`j`. We use their congruence on the reference sequences of the steps, then change back.
The construction must choose compatible steps and operations. `HistoryRun.IsWL` alone does
not give these identifications. The comparison excludes the order-zero walk family `𝐄₀`
(Supplement `lem:zero-order-family`, Core `lem:pair-terms`(iii)).

The lemmas on `StepFrame.FamiliesAgree`, the definition and lemmas of
`StepFrame.FamiliesAgreeBoth`, and `StepFrame.IsStepDensity.isRFamily_atStep` are general
`StepFrame` API. They could move upstream alongside Core's comparison on two tori.

## References

[WL] `lem:infinite-volume`(ii), `eq:beta-definition`. Core `lem:polarisation-covering`,
`thm:step-density`(ii)–(iii), `thm:r-operation`(ii)–(iii), `thm:inductive`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

variable {C : CubeSystem} {m m' : ℕ} {h : C.mT ≤ m} {h' : C.mT ≤ m'}

/-- The two comparisons on small domains used together in Core `thm:step-density`(iii).
The R terms have domains of their own, so one uses shifts in both directions. -/
def FamiliesAgreeBoth (Φ : StepFrame (C.onTorus m h) G) (Φ' : StepFrame (C.onTorus m' h') G)
    (n : ℕ) (Rf : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m h).pi i hi))
    (Rf' : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m' h').pi i hi))
    (D : DensityCouplings N (C.onTorus m h)) (D' : DensityCouplings N (C.onTorus m' h')) :
    Prop :=
  Φ.FamiliesAgree Φ' n Rf Rf' D D' ∧ Φ'.FamiliesAgree Φ n Rf' Rf D' D

variable {Φ : StepFrame (C.onTorus m h) G} {Φ' : StepFrame (C.onTorus m' h') G}
  {Rf T : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m h).pi i hi)}
  {Rf' T' : ∀ i (hi : i ≤ C.k), RTermFamily N ((C.onTorus m' h').pi i hi)}
  {D F : DensityCouplings N (C.onTorus m h)} {D' F' : DensityCouplings N (C.onTorus m' h')}

/-- At order zero the five ranges of scales in Core `thm:inductive`(ii) are empty. -/
theorem FamiliesAgree.zero : Φ.FamiliesAgree Φ' 0 Rf Rf' D D' := by
  have empty : ∀ i : ℕ, 1 ≤ i → i ≤ 0 → False := by omega
  exact {
    β := fun i h₁ h₂ ↦ (empty i h₁ h₂).elim
    βc := fun i h₁ h₂ ↦ (empty i h₁ h₂).elim
    rTerm := fun i _ h₁ h₂ ↦ (empty i h₁ h₂).elim
    regular := fun i _ h₁ h₂ ↦ (empty i h₁ h₂).elim
    regularC := fun i _ h₁ h₂ ↦ (empty i h₁ h₂).elim
  }

variable {j : ℕ}

/-- Transfer Core `thm:inductive`(ii) through a change of the top R family. The lower
identities include scale zero for the open classes of the collected terms. Only the top
comparison remains to be supplied by Core `thm:r-operation`(iii). -/
theorem FamiliesAgree.congr_top (ha : Φ.FamiliesAgree Φ' (j + 1) Rf Rf' D D')
    (hj : j < C.k) (hc : Φ.HasClass) (hc' : Φ'.HasClass)
    (hD : F = D) (hD' : F' = D')
    (hr : ∀ i hi, i ≤ j → T i hi = Rf i hi)
    (hr' : ∀ i hi, i ≤ j → T' i hi = Rf' i hi)
    (htop : (T (j + 1) hj).Agrees (T' (j + 1) hj) (C.r (j + 1) hj).side) :
    Φ.FamiliesAgree Φ' (j + 1) T T' F F' := by
  rw [hD, hD']
  refine {
    β := ha.β
    βc := ha.βc
    regular := ha.regular
    rTerm := ?_
    regularC := ?_
  }
  · intro i hi h₁ h₂
    obtain hi' | rfl := h₂.lt_or_eq
    · rw [hr i hi (Nat.le_of_lt_succ hi'), hr' i hi (Nat.le_of_lt_succ hi')]
      exact ha.rTerm i hi h₁ h₂
    · exact htop
  · intro i hi h₁ h₂
    rw [hc.openOver_congr hj hr h₂, hc'.openOver_congr hj hr' h₂]
    exact ha.regularC i hi h₁ h₂

/-- Core `thm:step-density`(ii)–(iii) only needs the identities of the R families through
the fresh order. No condition on the higher entries of the two arrays is required. -/
theorem FamiliesAgree.congr (ha : Φ.FamiliesAgree Φ' (j + 1) Rf Rf' D D')
    (hj : j < C.k) (hc : Φ.HasClass) (hc' : Φ'.HasClass)
    (hD : F = D) (hD' : F' = D')
    (hr : ∀ i hi, i ≤ j + 1 → T i hi = Rf i hi)
    (hr' : ∀ i hi, i ≤ j + 1 → T' i hi = Rf' i hi) :
    Φ.FamiliesAgree Φ' (j + 1) T T' F F' := by
  refine ha.congr_top hj hc hc' hD hD'
    (fun i hi hle ↦ hr i hi (Nat.le_succ_of_le hle))
    (fun i hi hle ↦ hr' i hi (Nat.le_succ_of_le hle)) ?_
  rw [hr _ _ le_rfl, hr' _ _ le_rfl]
  exact ha.rTerm _ hj (Nat.succ_pos j) le_rfl

/-- Both comparisons at order zero are empty (Core `thm:inductive`(ii)). -/
theorem FamiliesAgreeBoth.zero : Φ.FamiliesAgreeBoth Φ' 0 Rf Rf' D D' :=
  ⟨FamiliesAgree.zero, FamiliesAgree.zero⟩

/-- Transfer both comparisons through Core `thm:r-operation`(ii)–(iii) using the
unchanged lower R families and the two comparisons of the new top families. -/
theorem FamiliesAgreeBoth.transfer (ha : Φ.FamiliesAgreeBoth Φ' (j + 1) Rf Rf' D D')
    (hj : j < C.k) (hc : Φ.HasClass) (hc' : Φ'.HasClass)
    (hD : F = D) (hD' : F' = D')
    (hr : ∀ i hi, i ≤ j → T i hi = Rf i hi)
    (hr' : ∀ i hi, i ≤ j → T' i hi = Rf' i hi)
    (htop : (T (j + 1) hj).Agrees (T' (j + 1) hj) (C.r (j + 1) hj).side ∧
      (T' (j + 1) hj).Agrees (T (j + 1) hj) (C.r (j + 1) hj).side) :
    Φ.FamiliesAgreeBoth Φ' (j + 1) T T' F F' :=
  ⟨ha.1.congr_top hj hc hc' hD hD' hr hr' htop.1,
    ha.2.congr_top hj hc' hc hD' hD hr' hr htop.2⟩

/-- Transfer both comparisons to the fresh entries using the identities through the
fresh order (Core `thm:step-density`(ii)–(iii)). -/
theorem FamiliesAgreeBoth.congr (ha : Φ.FamiliesAgreeBoth Φ' (j + 1) Rf Rf' D D')
    (hj : j < C.k) (hc : Φ.HasClass) (hc' : Φ'.HasClass)
    (hD : F = D) (hD' : F' = D')
    (hr : ∀ i hi, i ≤ j + 1 → T i hi = Rf i hi)
    (hr' : ∀ i hi, i ≤ j + 1 → T' i hi = Rf' i hi) :
    Φ.FamiliesAgreeBoth Φ' (j + 1) T T' F F' :=
  ⟨ha.1.congr hj hc hc' hD hD' hr hr', ha.2.congr hj hc' hc hD' hD hr' hr⟩

/-- The two directions of the comparison survive a change of the two reference sequences
(Core `thm:step-density`(iii)). The same statement with `SeqAgree.symm` returns to the
original frames. -/
theorem FamiliesAgreeBoth.withSeq (ha : Φ.FamiliesAgreeBoth Φ' j Rf Rf' D D')
    {E : DomainSeq (C.onTorus m h).toScales (C.onTorus m h).eM (C.onTorus m h).eM_le_mT Φ.R₁}
    {E' : DomainSeq (C.onTorus m' h').toScales (C.onTorus m' h').eM
      (C.onTorus m' h').eM_le_mT Φ'.R₁}
    (hs : Φ.SeqAgree E) (hs' : Φ'.SeqAgree E') :
    (Φ.withSeq E).FamiliesAgreeBoth (Φ'.withSeq E') j Rf Rf' D D' :=
  ⟨ha.1.withSeq hs hs', ha.2.withSeq hs' hs⟩

/-- The old R families are families of the construction on the step sequence
(Core `thm:inductive`(ii), `thm:step-density`(iii)). -/
theorem IsStepDensity.isRFamily_atStep {Ψ : StepFrame C G}
    {U : ∀ i (hi : i ≤ C.k), RTermFamily N (C.pi i hi)} {ϱ : Density C G j}
    (hϱ : Ψ.IsStepDensity U ϱ) (hj : j < C.k) (i : ℕ) (hi : i ≤ C.k)
    (h₁ : 1 ≤ i) (h₂ : i ≤ j) : (Ψ.atStep hj).IsRFamily hi (U i hi) :=
  (hϱ.rFamilies i hi h₁ h₂).withSeq (Ψ.atStep hj).D₀

/-- **Comparison on two tori from the preceding densities alone**
(Core `thm:step-density`(iii), [WL] `lem:infinite-volume`(ii)). This form also applies
while the runs stop at `j`. The new first, collected and R families are fixed before the
choice of the common coefficients. -/
theorem FamiliesAgreeBoth.step {hj : j < C.k}
    {ϱ : Density (C.onTorus m h) G j} {ϱ' : Density (C.onTorus m' h') G j}
    (ha : Φ.FamiliesAgreeBoth Φ' j Rf Rf' ϱ.couplings ϱ'.couplings)
    (hϱ : Φ.IsStepDensity Rf ϱ) (hϱ' : Φ'.IsStepDensity Rf' ϱ')
    (hs : Φ.SeqAgree (Φ.atStep hj).D₀) (hs' : Φ'.SeqAgree (Φ'.atStep hj).D₀)
    {𝒲 : StepWorld (Φ.atStep hj)} {𝒲' : StepWorld (Φ'.atStep hj)}
    (𝒯 : TorusStep 𝒲 hj Rf ϱ.couplings) (𝒯' : TorusStep 𝒲' hj Rf' ϱ'.couplings)
    (hc : 𝒲'.consts = 𝒲.consts) (β βc : ℝ) :
    (Φ.atStep hj).FamiliesAgreeBoth (Φ'.atStep hj) (j + 1)
      (newRf (C := C.onTorus m h) Rf (j + 1) hj 𝒯.Rn)
      (newRf (C := C.onTorus m' h') Rf' (j + 1) hj 𝒯'.Rn)
      (ϱ.couplings.extend j β βc (fun _ ↦ 𝒯.E) (fun _ ↦ 𝒯.Ec))
      (ϱ'.couplings.extend j β βc (fun _ ↦ 𝒯'.E) (fun _ ↦ 𝒯'.Ec)) := by
  have h := ha.withSeq hs hs'
  have hr := hϱ.isRFamily_atStep hj
  have hr' := hϱ'.isRFamily_atStep hj
  exact ⟨h.1.step h.2 𝒯 𝒯' hc hr hr' β βc, h.2.step h.1 𝒯' 𝒯 hc.symm hr' hr β βc⟩

end StepFrame

namespace ParameterConstants.TubeSetting.HistoryRun

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

section OneRun

variable (R : S.HistoryRun G) {j : ℕ}

/-- The choices at step `j + 1` of Core `thm:step-density` on the actual previous density.
The choice of coefficients and the identification with a fresh entry come later. -/
structure StepWitness (hj : j < S.k) where
  /-- The open classes agree on changing to the step sequence. -/
  seqAgree : R.Φ.SeqAgree (R.Φ.atStep hj).D₀
  /-- The world over that sequence. -/
  world : StepWorld (R.Φ.atStep hj)
  /-- The step on the resulting density of order `j`. -/
  step : TorusStep world hj (R.density j hj.le).rTerms (R.density j hj.le).density.couplings

namespace StepWitness

variable {R} {hj : j < S.k} (w : R.StepWitness hj)

/-- The R families returned by the torus step of Core `thm:step-density`(iii). -/
def rTerms (i : ℕ) (hi : i ≤ S.k) : RTermFamily N (S.cubeSystem.pi i hi) :=
  newRf (R.density j hj.le).rTerms (j + 1) hj w.step.Rn i hi

/-- At the new scale the step supplies its own R family (Core `thm:step-density`(iii)). -/
@[simp] theorem rTerms_self : w.rTerms (j + 1) hj = w.step.Rn :=
  newRf_self (R.density j hj.le).rTerms hj w.step.Rn

/-- At every other index the step retains the old entry (Core `thm:step-density`(ii)). -/
@[simp] theorem rTerms_of_ne {i : ℕ} (hi : i ≤ S.k) (hne : i ≠ j + 1) :
    w.rTerms i hi = (R.density j hj.le).rTerms i hi :=
  newRf_of_ne (R.density j hj.le).rTerms hj w.step.Rn hi hne

/-- The extension in Core `thm:step-density`(ii) for arbitrary scalars. Both new families
are fixed before the scalars are chosen. -/
def couplings (β βc : ℝ) : DensityCouplings N S.cubeSystem :=
  (R.density j hj.le).density.couplings.extend j β βc (fun _ ↦ w.step.E) (fun _ ↦ w.step.Ec)

/-- The identifications of the fresh entry needed from Core `thm:step-density`(ii)–(iii).
The lower R identities already belong to the run. -/
structure Matches (β βc : ℝ) : Prop where
  /-- The new R family is that of the given step. -/
  top : (R.run.fresh j hj).rTerms (j + 1) hj = w.step.Rn
  /-- The regular families and coefficients extend the previous ones. -/
  couplings_eq : (R.run.fresh j hj).density.couplings = w.couplings β βc

variable {w} {β βc : ℝ}

/-- The actual R entries through the fresh order are those of `newRf`, by the two parts
of Core `thm:step-density`(ii)–(iii). -/
theorem Matches.rTerms_eq (hm : w.Matches β βc) (i : ℕ) (hi : i ≤ S.k) (hle : i ≤ j + 1) :
    (R.run.fresh j hj).rTerms i hi = w.rTerms i hi := by
  obtain hlt | rfl := hle.lt_or_eq
  · exact ((R.run.isStepOf j hj).rTerms_eq i hi (Nat.le_of_lt_succ hlt)).trans
      (w.rTerms_of_ne hi hlt.ne).symm
  · exact hm.top.trans w.rTerms_self.symm

end StepWitness

end OneRun

section Covers

variable {a b : ℕ} (R : (S.cover a).HistoryRun G) (R' : (S.cover b).HistoryRun G)

/-- Agreement on two covers of the same setting ([WL] `lem:infinite-volume`(ii)).
By `cubeSystem_cover` this is Core's comparison at exponents `S.mT + a` and `S.mT + b`. -/
abbrev coverAgreeBoth (Φ : StepFrame (S.cover a).cubeSystem G)
    (Φ' : StepFrame (S.cover b).cubeSystem G) :=
  StepFrame.FamiliesAgreeBoth (C := S.cubeSystem) (m := S.mT + a) (m' := S.mT + b)
    (h := Nat.le_add_right _ _) (h' := Nat.le_add_right _ _) Φ Φ'

/-- Comparison of the resulting densities at order `n` ([WL] `lem:infinite-volume`(ii),
Core `thm:inductive`(ii)). The cover cube systems reduce to `onTorus` by `cubeSystem_cover`. -/
def Agree (n : ℕ) (hn : n ≤ S.k) : Prop :=
  coverAgreeBoth R.Φ R'.Φ n
    (R.density n hn).rTerms (R'.density n hn).rTerms
    (R.density n hn).density.couplings (R'.density n hn).density.couplings

/-- Comparison before the operation, at the fresh order `j + 1` ([WL] `lem:infinite-volume`(ii),
Core `thm:step-density`(iii)). -/
def FreshAgree {j : ℕ} (hj : j < S.k) : Prop :=
  coverAgreeBoth R.Φ R'.Φ (j + 1)
    (R.run.fresh j hj).rTerms (R'.run.fresh j hj).rTerms
    (R.run.fresh j hj).density.couplings (R'.run.fresh j hj).density.couplings

/-- The induction starts with no coefficients and no positive scales (Core `thm:inductive`). -/
theorem agree_zero : R.Agree R' 0 (Nat.zero_le _) :=
  StepFrame.FamiliesAgreeBoth.zero

variable {j : ℕ}

/-- Compatible choices at one order of [WL] `lem:infinite-volume`(ii). Both directions
of comparison use the same witnesses. -/
structure MatchingStep (hj : j < S.k) where
  /-- Step on the first cover. -/
  left : R.StepWitness hj
  /-- Step on the second cover. -/
  right : R'.StepWitness hj
  /-- Both worlds use the same construction constants (Core `sec:labels`). -/
  consts_eq : right.world.consts = left.world.consts
  /-- Common coefficient of the first family. -/
  β : ℝ
  /-- Common coefficient of the collected family. -/
  βc : ℝ
  /-- The step produces the fresh entry on the first cover. -/
  left_matches : left.Matches β βc
  /-- The step produces the fresh entry on the second cover. -/
  right_matches : right.Matches β βc

/-- The construction chooses steps giving the fresh entries (Core `thm:step-density`(ii)–(iii),
upstream #95 T1 and #96 X1–X2). Both tori use the same coefficients by [WL]
`eq:beta-definition` and `lem:infinite-volume`(i), and the same step constants by Core
`sec:labels` (upstream #95 point 2). -/
def HasMatchingStep (hj : j < S.k) : Prop :=
  Nonempty (R.MatchingStep R' hj)

/-- The remaining comparison from Core `thm:r-operation`(iii) on the chosen densities.
Part (ii) already holds on a run. Upstream #95 T2 must supply compatible operations. -/
def OperationAgrees (hj : j < S.k) : Prop :=
  R.FreshAgree R' hj →
    ((R.density (j + 1) hj).rTerms (j + 1) hj).Agrees
      ((R'.density (j + 1) hj).rTerms (j + 1) hj) (S.cubeSystem.r (j + 1) hj).side ∧
    ((R'.density (j + 1) hj).rTerms (j + 1) hj).Agrees
      ((R.density (j + 1) hj).rTerms (j + 1) hj) (S.cubeSystem.r (j + 1) hj).side

variable {R R'} {hj : j < S.k}

/-- Compare the outputs on the sequences of the steps (Core `thm:step-density`(iii)).
Neither step needs to have been identified with a fresh entry yet. -/
def OutputsAgree (w : R.StepWitness hj) (w' : R'.StepWitness hj) (β βc : ℝ) : Prop :=
  coverAgreeBoth (R.Φ.atStep hj) (R'.Φ.atStep hj) (j + 1) w.rTerms w'.rTerms
    (w.couplings β βc) (w'.couplings β βc)

/-- **Comparison before choosing the next coefficients** ([WL] `lem:infinite-volume`(ii),
`eq:beta-definition`). Apply Core `thm:step-density`(iii) on both tori for the same two
arbitrary scalars. Only the agreement of the preceding entries is needed. -/
theorem outputsAgree (ha : R.Agree R' j hj.le)
    (w : R.StepWitness hj) (w' : R'.StepWitness hj) (hc : w'.world.consts = w.world.consts)
    (β βc : ℝ) : OutputsAgree w w' β βc :=
  StepFrame.FamiliesAgreeBoth.step ha (R.isConstructed j hj.le).isStepDensity
    (R'.isConstructed j hj.le).isStepDensity w.seqAgree w'.seqAgree w.step w'.step hc β βc

/-- Transfer the step comparison to the fresh entries and return to the original sequences
([WL] `lem:infinite-volume`(ii), Core `thm:step-density`(ii)–(iii)). -/
theorem freshAgree_of_outputs {w : R.StepWitness hj} {w' : R'.StepWitness hj} {β βc : ℝ}
    (ha : OutputsAgree w w' β βc) (hm : w.Matches β βc) (hm' : w'.Matches β βc) :
    R.FreshAgree R' hj := by
  have h := ha.congr hj w.world.classes w'.world.classes
    hm.couplings_eq hm'.couplings_eq hm.rTerms_eq hm'.rTerms_eq
  exact h.withSeq w.seqAgree.symm w'.seqAgree.symm

/-- **The fresh comparison for given matching steps** ([WL] `lem:infinite-volume`(ii)).
This stage uses no operation comparison. -/
theorem freshAgree (ha : R.Agree R' j hj.le)
    {w : R.StepWitness hj} {w' : R'.StepWitness hj} (hc : w'.world.consts = w.world.consts)
    {β βc : ℝ} (hm : w.Matches β βc) (hm' : w'.Matches β βc) : R.FreshAgree R' hj :=
  freshAgree_of_outputs (outputsAgree ha w w' hc β βc) hm hm'

/-- **The operation preserves agreement** (Core `thm:r-operation`(ii)–(iii)). On the
sequences of the steps the classes see only the unchanged R families. This uses neither
the step outputs nor the equality of the worlds' constants. -/
theorem agree_succ (ha : R.FreshAgree R' hj)
    (hs : R.Φ.SeqAgree (R.Φ.atStep hj).D₀) (hs' : R'.Φ.SeqAgree (R'.Φ.atStep hj).D₀)
    (hc : (R.Φ.atStep hj).HasClass) (hc' : (R'.Φ.atStep hj).HasClass)
    (hop : R.OperationAgrees R' hj) : R.Agree R' (j + 1) hj := by
  have op := R.run.isOperationOf j hj
  have op' := R'.run.isOperationOf j hj
  have hf := ha.withSeq hs hs'
  have h := hf.transfer hj hc hc' op.couplings_eq op'.couplings_eq
    (fun i hi hle ↦ op.rTerms_eq i hi (Nat.lt_succ_of_le hle))
    (fun i hi hle ↦ op'.rTerms_eq i hi (Nat.lt_succ_of_le hle)) (hop ha)
  exact h.withSeq hs.symm hs'.symm

/-- One stage of the induction of [WL] `lem:infinite-volume`(ii) for compatible choices
at this step alone. -/
theorem HasMatchingStep.agree (hm : R.HasMatchingStep R' hj) (hop : R.OperationAgrees R' hj)
    (ha : R.Agree R' j hj.le) : R.FreshAgree R' hj ∧ R.Agree R' (j + 1) hj := by
  obtain ⟨s⟩ := hm
  have hf := freshAgree ha s.consts_eq s.left_matches s.right_matches
  exact ⟨hf, agree_succ hf s.left.seqAgree s.right.seqAgree
    s.left.world.classes s.right.world.classes hop⟩

variable (R R')

/-- Agreement of the densities at order `n`, conditional form of [WL] `lem:infinite-volume`(ii).
Matching steps and compatible operations are assumed here at the steps before `n` only
(expected from Core `thm:step-density` and `thm:r-operation`(iii)). -/
theorem agree_of_steps {n : ℕ} (hn : n ≤ S.k)
    (hm : ∀ i (hi : i < n), R.HasMatchingStep R' (hi.trans_le hn))
    (hop : ∀ i (hi : i < n), R.OperationAgrees R' (hi.trans_le hn)) : R.Agree R' n hn := by
  induction n with
  | zero => exact R.agree_zero R'
  | succ j ih =>
    exact ((hm j j.lt_succ_self).agree (hop j j.lt_succ_self)
      (ih (Nat.le_of_succ_le hn) (fun i hi ↦ hm i (hi.trans j.lt_succ_self))
        fun i hi ↦ hop i (hi.trans j.lt_succ_self))).2

/-- **Agreement on covers at all orders**, conditional form of [WL] `lem:infinite-volume`(ii)
for the first, collected and R families. Core `thm:inductive`(ii) alternates the step and
the operation. Each comparison is required only for the choices at that order. -/
theorem agree_and_freshAgree (hm : ∀ j (hj : j < S.k), R.HasMatchingStep R' hj)
    (hop : ∀ j (hj : j < S.k), R.OperationAgrees R' hj) :
    (∀ n (hn : n ≤ S.k), R.Agree R' n hn) ∧ ∀ j (hj : j < S.k), R.FreshAgree R' hj := by
  have after : ∀ n (hn : n ≤ S.k), R.Agree R' n hn := fun n hn ↦
    R.agree_of_steps R' hn (fun i hi ↦ hm i (hi.trans_le hn)) fun i hi ↦ hop i (hi.trans_le hn)
  exact ⟨after, fun j hj ↦ ((hm j hj).agree (hop j hj) (after j hj.le)).1⟩

end Covers

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop

end
