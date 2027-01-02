module

public import CoreLean.WilsonLoop.Proof.RetainedState
public import CoreLean.WilsonLoop.Proof.RunPendingReading

/-!
# The laws of the retained state and the pending family — Supplement `prop:ensemble-operation`

A dressed loop reads the block field, the live data, the outer variables and the pending variables
of the relic regions ([WL] `sec:old-regions`).  To move such a loop from the concrete history to a
run of Core `thm:inductive`, the two must have the same joint law of all of these, key by key.

## Main definitions

* `MarkedDensity.SamePendingLaw`: two densities have the same law of the retained state and of given
  readings of the pending family.
* `ParameterConstants.TubeSetting.HasRetainedLaws`: the history and a run of the Core have the same
  law of the retained states at every order.
* `ParameterConstants.TubeSetting.HasPendingLawsWith`: at every order this holds for given
  measurable readings of the run, against the pending family of the history.
* `ParameterConstants.TubeSetting.HasPendingLaws`: the run has such readings.

## Main statements

* `TermExpansion.SameKeyLaw.mul_isKeyTest`, `TermExpansion.SameKeyLaw.of_isKeyTest`: equality of
  laws is kept when the loops are multiplied by one test of the key and the observables.
* `MarkedDensity.SamePendingLaw.sameKeyLaw_of_isKeyTest`: one function of the key, the retained
  state and the pending family gives loops with the same law on the two densities.
* `HasPendingLaws.hasRetainedLaws`, `HasPendingLaws.hasJointLaws`: the weaker comparisons.
* `HistoryRun.IsWL.samePendingLaw_zero`: the laws agree at order zero.

## Implementation notes

The relation takes the readings as arguments.  A run of the Core records its pending variables in a
space which can vary with the term, so `HasPendingLaws` asks for some measurable readings with
values in the common space `PendingFamily`.  It is a hypothesis at positive orders, and a clause of
`IsHistoryCoreRun`, which is why this file is below that structure.

## References

* Supplement `prop:ensemble-operation`(ii).
* Core `thm:r-operation`(v), `eq:r-exponentiation`, `thm:inductive`.
* [WL] `sec:old-regions`, `thm:densities`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Loops which are functions of the key and the observables -/

namespace TermExpansion

variable {V V' κ Ω : Type*} [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace Ω]

/-- The product of two tests of the key and the observables is a test (Supplement
`prop:ensemble-operation`(ii)). -/
theorem IsKeyTest.mul {g h : κ → Ω → ℂ} (hg : IsKeyTest g) (hh : IsKeyTest h) :
    IsKeyTest fun j ω ↦ g j ω * h j ω := fun j ↦ by
  obtain ⟨hgm, B, hB⟩ := hg j
  obtain ⟨hhm, B', hB'⟩ := hh j
  exact ⟨hgm.mul hhm, B * B', fun ω ↦ norm_mul_le_of_le (hB ω) (hB' ω)⟩

variable {𝔈 : TermExpansion V} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
  {W : ∀ i, (𝔈.term i).Field → ℂ} {𝔈' : TermExpansion V'} {k' : 𝔈'.Index → κ}
  {obs' : ∀ i, (𝔈'.term i).Field → Ω} {W' : ∀ i, (𝔈'.term i).Field → ℂ} {g : κ → Ω → ℂ}

/-- Two loops with the same law still have the same law after multiplication by one test of the key
and the observables (Supplement `prop:ensemble-operation`(ii)). -/
theorem SameKeyLaw.mul_isKeyTest (e : 𝔈.SameKeyLaw k obs W 𝔈' k' obs' W') (hg : IsKeyTest g) :
    𝔈.SameKeyLaw k obs (fun i y ↦ g (k i) (obs i y) * W i y) 𝔈' k' obs'
      fun i y ↦ g (k' i) (obs' i y) * W' i y := fun p h hh ↦ by
  simpa only [keyIntegral, mul_assoc] using e p _ (hh.mul hg)

/-- **Transfer of a loop to another expansion** (Supplement `prop:ensemble-operation`(ii)): if the
loops `1` have the same law on two expansions, so have the loops `g (key, observables)`, for every
test `g`. -/
theorem SameKeyLaw.of_isKeyTest (e : 𝔈.SameKeyLaw k obs (fun _ _ ↦ 1) 𝔈' k' obs' fun _ _ ↦ 1)
    (hg : IsKeyTest g) :
    𝔈.SameKeyLaw k obs (fun i y ↦ g (k i) (obs i y)) 𝔈' k' obs'
      fun i y ↦ g (k' i) (obs' i y) := by
  simpa only [mul_one] using e.mul_isKeyTest hg

end TermExpansion

/-! ### The law of the retained state and the pending family -/

namespace MarkedDensity

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-- **Two densities have the same law of the retained state and of the readings `A`, `A'` of the
pending family**, key by key (Supplement `prop:ensemble-operation`(ii), Core `thm:r-operation`(v),
`eq:r-exponentiation`; the pending variables are those of [WL] `sec:old-regions`). -/
def SamePendingLaw (s s' : MarkedDensity C G n hn)
    (A : ∀ i, (s.density.term i).Field → PendingFamily G C)
    (A' : ∀ i, (s'.density.term i).Field → PendingFamily G C) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key
    (fun i y ↦ ((s.density.term i).retainedState y, A i y)) (fun _ _ ↦ 1)
    s'.density.toDensityExpansion.toTermExpansion s'.key
    (fun i y ↦ ((s'.density.term i).retainedState y, A' i y)) fun _ _ ↦ 1

/-- Equal retained laws give equal laws with the pending family if both readings are one constant
family, as at order zero, where there are no relic regions ([WL] `sec:old-regions`). -/
theorem SameRetainedLaw.samePendingLaw_const {s s' : MarkedDensity C G n hn}
    (h : s.SameRetainedLaw s') (a : PendingFamily G C) :
    s.SamePendingLaw s' (fun _ _ ↦ a) fun _ _ ↦ a :=
  TermExpansion.SameKeyLaw.comp_obs (fun ω ↦ (ω, a)) measurable_prodMk_right h

namespace SamePendingLaw

variable {s s' s'' : MarkedDensity C G n hn}
  {A : ∀ i, (s.density.term i).Field → PendingFamily G C}
  {A' : ∀ i, (s'.density.term i).Field → PendingFamily G C}
  {A'' : ∀ i, (s''.density.term i).Field → PendingFamily G C}

/-- A density has its own law, for every reading (Supplement `prop:ensemble-operation`(ii)). -/
@[refl]
theorem refl : s.SamePendingLaw s A A :=
  TermExpansion.SameKeyLaw.refl

/-- The comparison is symmetric, with the readings exchanged (Supplement
`prop:ensemble-operation`(ii)). -/
theorem symm (h : s.SamePendingLaw s' A A') : s'.SamePendingLaw s A' A :=
  TermExpansion.SameKeyLaw.symm h

/-- The comparison is transitive through one reading of the middle density (Supplement
`prop:ensemble-operation`(ii)). -/
theorem trans (h : s.SamePendingLaw s' A A') (h' : s'.SamePendingLaw s'' A' A'') :
    s.SamePendingLaw s'' A A'' :=
  TermExpansion.SameKeyLaw.trans h h'

/-- Forgetting the pending family gives the law of the retained state (Core `thm:step-density`,
`eq:r-exponentiation`). -/
theorem sameRetainedLaw (h : s.SamePendingLaw s' A A') : s.SameRetainedLaw s' :=
  TermExpansion.SameKeyLaw.comp_obs Prod.fst measurable_fst h

/-- **Transfer of a loop** (Supplement `prop:ensemble-operation`(ii)): one test `g` of the key, the
retained state and the pending family gives loops with the same law on the two densities. -/
theorem sameKeyLaw_of_isKeyTest (h : s.SamePendingLaw s' A A')
    {g : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      RetainedSpace N C G n × PendingFamily G C → ℂ} (hg : TermExpansion.IsKeyTest g) :
    s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key
      (fun i y ↦ ((s.density.term i).retainedState y, A i y))
      (fun i y ↦ g (s.key i) ((s.density.term i).retainedState y, A i y))
      s'.density.toDensityExpansion.toTermExpansion s'.key
      (fun i y ↦ ((s'.density.term i).retainedState y, A' i y))
      fun i y ↦ g (s'.key i) ((s'.density.term i).retainedState y, A' i y) :=
  TermExpansion.SameKeyLaw.of_isKeyTest h hg

end SamePendingLaw

end MarkedDensity

/-! ### The history and a run of the Core -/

namespace ParameterConstants.TubeSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} {S : PC.TubeSetting}

variable (S) in
/-- **The retained laws agree at every order**: at each order up to the last one the history and the
run have the same law of the retained states, summed by label and marks
(`MarkedDensity.SameRetainedLaw`).  This is what the induction in the proof of Core `thm:inductive`
carries when the two are compared.  It is not a statement of the Core, which has one sequence of
densities. -/
def HasRetainedLaws (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G) : Prop :=
  ∀ n (hn : n ≤ S.k),
    (S.markedHistory 𝔇 β x n hn).SameRetainedLaw (R.density n hn).toMarkedDensity

variable (S) in
/-- **The laws with the pending family agree at every order, for given readings `A` of the run**
(Core `thm:r-operation`(v), `eq:r-exponentiation`; Supplement `prop:ensemble-operation`(ii)): with
the readings `A` the retained states of the run have the law of those of the history with
`TubeSetting.pendingReading` ([WL] `sec:old-regions`).  The law does not determine `A`, so a
statement which uses more of the readings, such as the update by an operation, takes the same `A`
as an argument. -/
structure HasPendingLawsWith (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G)
    (A : ∀ n (hn : n ≤ S.k) (i : (R.density n hn).density.Index),
      ((R.density n hn).density.term i).Field → PendingFamily G S.cubeSystem) : Prop where
  /-- The readings are measurable. -/
  measurable : ∀ n hn i, Measurable (A n hn i)
  /-- The laws agree at each order. -/
  samePendingLaw : ∀ n hn, (S.markedHistory 𝔇 β x n hn).SamePendingLaw
    (R.density n hn).toMarkedDensity (S.pendingReading 𝔇 β x n hn) (A n hn)

variable (S) in
/-- **The laws with the pending family agree at every order** (Core `thm:r-operation`(v),
`eq:r-exponentiation`; Supplement `prop:ensemble-operation`(ii)): the run has measurable readings of
the pending family with which its retained states have the law of those of the history with
`TubeSetting.pendingReading` ([WL] `sec:old-regions`).  It is not a statement of the Core, which has
one sequence of densities.  The readings are not identified with the variables which the run records
as pending (`HasPendingLawsWith` is the form with given readings).  The family has the data and the
outer fields of the relic regions.  `B'` and the stage coordinates `B_j` of a region have no entry
of their own; they are functions of the record, formed with the label of the fresh term
(`RunData.boxCoordinate_nextPending`, `RunData.stageCoordinate_nextPending`). -/
def HasPendingLaws (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G) : Prop :=
  ∃ A, S.HasPendingLawsWith 𝔇 β x R A

variable {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}
  {K : DensityConstructionConstants} {O : ROperationConstants}

/-- Equal retained laws give equal joint laws of the block field and the background, which is a
function of the label and the live data (Core `def:density`(i); [WL] `thm:densities`). -/
theorem HasRetainedLaws.hasJointLaws (h : S.HasRetainedLaws 𝔇 β x R) (hN : R.HasNumbersOf 𝔇) :
    S.HasJointLaws 𝔇 β x R :=
  R.hasJointLaws_of_sameRetainedLaw hN.historyNumbers_eq h

/-- The readings of the run may be given for each order separately (Core `thm:r-operation`(v);
Supplement `prop:ensemble-operation`(ii)). -/
theorem hasPendingLaws_iff : S.HasPendingLaws 𝔇 β x R ↔ ∀ n (hn : n ≤ S.k),
    ∃ A, (∀ i, Measurable (A i)) ∧ (S.markedHistory 𝔇 β x n hn).SamePendingLaw
      (R.density n hn).toMarkedDensity (S.pendingReading 𝔇 β x n hn) A := by
  refine ⟨fun ⟨A, hA⟩ n hn ↦ ⟨A n hn, hA.measurable n hn, hA.samePendingLaw n hn⟩, fun h ↦ ?_⟩
  choose A hm hA using h
  exact ⟨A, hm, hA⟩

namespace HasPendingLaws

/-- The laws with the pending family give the retained laws at every order (Core `thm:inductive`,
`eq:r-exponentiation`). -/
theorem hasRetainedLaws (h : S.HasPendingLaws 𝔇 β x R) : S.HasRetainedLaws 𝔇 β x R :=
  let ⟨_, hA⟩ := h
  fun n hn ↦ (hA.samePendingLaw n hn).sameRetainedLaw

/-- The laws with the pending family give the joint laws of the block field and the background, if
the run has the numbers of the history ([WL] `thm:densities`). -/
theorem hasJointLaws (h : S.HasPendingLaws 𝔇 β x R) (hN : R.HasNumbersOf 𝔇) :
    S.HasJointLaws 𝔇 β x R :=
  h.hasRetainedLaws.hasJointLaws hN

/-- **Transfer of a loop from the history to the run** (Supplement `prop:ensemble-operation`(ii)):
at each order the run has measurable readings of the pending family, the same for all loops, such
that every test `g` of the key, the retained state and the pending family gives loops with the same
law on the history and on the run. -/
theorem exists_sameKeyLaw (h : S.HasPendingLaws 𝔇 β x R) (n : ℕ) (hn : n ≤ S.k) :
    ∃ A : ∀ i, ((R.density n hn).density.term i).Field → PendingFamily G S.cubeSystem,
      (∀ i, Measurable (A i)) ∧
      ∀ g : Label S.cubeSystem n × (S.cubeSystem.HistorySlot n hn → Density.HistoryMark) →
          RetainedSpace N S.cubeSystem G n × PendingFamily G S.cubeSystem → ℂ,
        TermExpansion.IsKeyTest g →
        (S.historyDensity 𝔇 β x n hn).toDensityExpansion.toTermExpansion.SameKeyLaw
          (S.markedHistory 𝔇 β x n hn).key
          (fun i y ↦ (((S.historyDensity 𝔇 β x n hn).term i).retainedState y,
            S.pendingReading 𝔇 β x n hn i y))
          (fun i y ↦ g ((S.markedHistory 𝔇 β x n hn).key i)
            (((S.historyDensity 𝔇 β x n hn).term i).retainedState y,
              S.pendingReading 𝔇 β x n hn i y))
          (R.density n hn).density.toDensityExpansion.toTermExpansion
          (R.density n hn).toMarkedDensity.key
          (fun i y ↦ (((R.density n hn).density.term i).retainedState y, A i y))
          fun i y ↦ g ((R.density n hn).toMarkedDensity.key i)
            (((R.density n hn).density.term i).retainedState y, A i y) :=
  let ⟨A, hm, hA⟩ := hasPendingLaws_iff.1 h n hn
  ⟨A, hm, fun _ hg ↦ hA.sameKeyLaw_of_isKeyTest hg⟩

end HasPendingLaws

/-- **The laws with the pending family agree at order zero**, where both runs are the bare density
and the pending family is trivial, since there are no relic regions yet ([WL] `thm:densities`,
`sec:old-regions`). -/
theorem HistoryRun.IsWL.samePendingLaw_zero (h : R.IsWL x K O) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) :
    (S.markedHistory 𝔇 β x 0 (Nat.zero_le _)).SamePendingLaw
      (R.density 0 (Nat.zero_le _)).toMarkedDensity
      (S.pendingReading 𝔇 β x 0 (Nat.zero_le _)) fun _ _ _ ↦ .trivial :=
  (h.sameRetainedLaw_zero 𝔇 β).samePendingLaw_const fun _ ↦ .trivial

/-- At horizon zero the initial law is the full comparison ([WL] `thm:densities`). -/
theorem HistoryRun.IsWL.hasPendingLaws_of_k_eq_zero (h : R.IsWL x K O) (hk : S.k = 0)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) : S.HasPendingLaws 𝔇 β x R := by
  refine hasPendingLaws_iff.2 fun n hn ↦ ?_
  obtain rfl := Nat.eq_zero_of_le_zero (hn.trans_eq hk)
  exact ⟨_, fun _ ↦ measurable_const, h.samePendingLaw_zero 𝔇 β⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
