module

public import CoreLean.WilsonLoop.Core.LabelNumbers
public import CoreLean.WilsonLoop.Core.MatchedTerms
public import CoreLean.WilsonLoop.Core.TrivialTermPositive
public import CoreLean.WilsonLoop.Proof.OperationData

/-!
# The term of small fields along the run — Core `lem:numbers-form`

Core `lem:numbers-form` ([WL], the proof of `prop:large-field-weight`: "`ℓ₀` is its term of small
fields, the term of the trivial index") says that the trivial index `𝔥_⋆` is the index of a term of
every density of the construction, a term without large fields.  The proof follows the term: `ϱ₀`
has it, a step forms from it the new term with `Ω_{n+1} = Λ_{n+1} = 𝕋` and `𝖱 = ∅`, and an
operation, which may treat no component of a term without large fields, keeps it.  This file proves
this for marks given as a bare function of the terms and for the densities of a run, and that every
term of a run has the weight one.

## Main definitions

* `Density.HasTrivialTopTerm`: a term with the trivial marks and the label `top`.

## Main statements

* `Density.HistoryIndexing.hasSmallFieldTerm_iff_hasTrivialTopTerm`: the term of small fields of
  an indexing (`HistoryIndexing.HasSmallFieldTerm`) is this property of its index function.
* `Label.eq_empty_of_subset_smallOldComponents_of_eq_top`: the label of `ℓ₀` has no small and old
  components.
* `Density.HasTrivialTopTerm.initial`, `.stepOptIndex`, `.rCoreMeanOnIndex`: `ϱ₀` has the term, a
  step with data and an operation keep it.
* `RunData.hasTrivialTopTerm_next`: the operation of a step of the run keeps it.
* `RunData.hasTrivialTopTerm_run`: the term persists along a run with step data and
  nonempty fields.
* `RunData.weight_term_run`: the terms of a run have the weight one, if those of `ϱ₀` have.
* `ParameterConstants.TubeSetting.hasTrivialTopTerm_historyDensity`: every density `ϱ^h_n` of a
  history has the term of small fields.
* `ParameterConstants.TubeSetting.weight_term_historyDensity`: the terms of `ϱ^h_n` have the
  weight one.

## Implementation notes

The statements on one step and one operation generalise those of the indexings
(`HistoryIndexing.HasSmallFieldTerm.step`, `.operation`, `Core/LabelNumbers.lean`) in two ways:
the marks are a function of the terms, not asked to be injective (the marks of the run,
`RunData.runMarks`, are such a function), and the operation is asked to keep the term of small
fields only, not every term (`J` contains the terms without large fields with the trivial marks).
Along the run the latter is free: a term without large fields has no small and old components, so
that it has the integrals of the construction (`HasROperationData.of_eq_empty`).

## References

* Core `lem:numbers-form`, `def:local-density`, `def:r-operation`; [WL] `prop:large-field-weight`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- **The label of `ℓ₀` has no small and old components**: it has no large fields
(`Label.smallOldComponents_eq_empty_of_Z_eq_empty`), so every set of its small and old components
is empty. -/
theorem Label.eq_empty_of_subset_smallOldComponents_of_eq_top {ℓ : Label C n} {hn : n ≤ C.k}
    {P : OperationParams} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hS : S ⊆ ℓ.smallOldComponents P) (h : ℓ = Label.top C n hn) : S = ∅ :=
  Finset.subset_empty.1 <|
    Label.smallOldComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top h) ▸ hS

namespace Density

/-- **The density has a term with the trivial marks and without large fields** (Core
`lem:numbers-form`: "`𝔥_⋆` is the index of a term, the term of small fields"): a term `t` whose
marks `𝔥 t` are the trivial mark `a₀` at every pair `(i, □)` and whose label is `top`
(`Ω_j = Λ_j = 𝕋`, no relics, `𝒵 = ∅`).

The marks are any function of the terms; for an indexing (`HistoryIndexing`, whose marks are
injective) this is `HistoryIndexing.HasSmallFieldTerm`
(`HistoryIndexing.hasSmallFieldTerm_iff_hasTrivialTopTerm`). -/
def HasTrivialTopTerm (ϱ : Density C G n) {hn : n ≤ C.k} {A : Type} (a₀ : A)
    (𝔥 : ϱ.Index → C.HistorySlot n hn → A) : Prop :=
  ∃ t, 𝔥 t = (fun _ ↦ a₀) ∧ (ϱ.term t).label = Label.top C n hn

/-- The term of small fields of an indexing is that of its index function. -/
theorem HistoryIndexing.hasSmallFieldTerm_iff_hasTrivialTopTerm {ϱ : Density C G n}
    {hn : n ≤ C.k} {A : Type} (I : ϱ.HistoryIndexing hn A) :
    I.HasSmallFieldTerm ↔ ϱ.HasTrivialTopTerm I.trivialMark I.index :=
  Iff.rfl

namespace HasTrivialTopTerm

variable {A : Type} {a₀ : A}

/-- **`ϱ₀` has the term of small fields** (Core, the proof of `lem:numbers-form`): its one term has
the label of the order `0`, which is `top` (`Label.zero_eq_top`), and there are no pairs `(i, □)`
with `1 ≤ i ≤ 0` to mark. -/
theorem initial [CompactSpace G.carrier] (g : ℕ → ℝ) {h0 : 0 ≤ C.k}
    (𝔥 : (initial (C := C) (G := G) g).Index → C.HistorySlot 0 h0 → A) :
    (initial g).HasTrivialTopTerm a₀ 𝔥 :=
  ⟨default, funext fun q ↦ q.1.elim0, Label.zero_eq_top _⟩

variable [CompactSpace G.carrier] [NeZero N] {ϱ : Density C G n}

/-- **A step with data keeps the term of small fields** (Core, the proof of `lem:numbers-form`):
the new term of the term of small fields with `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)`
(`Label.univStepTermIndex`) has the label `top` (`Density.label_term_mulFactor_step_univ`) and the
marks of the old term followed by the trivial marks of the step. -/
theorem stepOptIndex {c : DensityConstants C G} {hk : n < C.k}
    {𝔥 : ϱ.Index → C.HistorySlot n hk.le → A} (h : ϱ.HasTrivialTopTerm a₀ 𝔥)
    (s : StepMarks A a₀) {σ : Option (ϱ.StepData c hk)} (hσ : σ.isSome) (a : ℝ) :
    ((ϱ.stepOpt σ).mulFactor a).HasTrivialTopTerm a₀ (Density.stepOptIndex s 𝔥 a σ) := by
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hσ
  obtain ⟨t, ht, hℓ⟩ := h
  have hΛ := Label.noLargeFields_iff_eq_top.2 hℓ
  refine ⟨⟨t, Label.univStepTermIndex hΛ⟩,
    funext (CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q ↦ ?_, fun b ↦ ?_⟩),
    label_term_mulFactor_step_univ σ a hΛ⟩
  · exact (Label.StepTermIndex.index_castSucc _ s _ q).trans (congrFun ht q)
  · refine (Label.StepTermIndex.index_last _ s _ b).trans ?_
    rw [Label.StepTermIndex.answers]
    simpa using s.mark_trivial

/-- **An operation keeps the term of small fields** (Core, the proof of `lem:numbers-form`), if the
term of small fields of `ϱ` is among the terms `J` which it keeps: the operation may treat no
component of a term without large fields
(`Label.eq_empty_of_subset_smallOldComponents_of_eq_top`), so that its new term with the empty
choice keeps the label (`label_term_rCoreMeanOn_of_eq_empty`) and the marks
(`rCoreMeanOnIndex_of_eq_empty`).  `HistoryIndexing.HasSmallFieldTerm.operation` asks that `J`
contains every term. -/
theorem rCoreMeanOnIndex {hn : n ≤ C.k} {𝔥 : ϱ.Index → C.HistorySlot n hn → A}
    (h : ϱ.HasTrivialTopTerm a₀ 𝔥) {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) {S : ϱ.ComponentSets}
    (hS : ∀ t, S t ⊆ (ϱ.term t).label.smallOldComponents P.toOperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (m : OperationMarks A a₀)
    (hJ : ∀ t, 𝔥 t = (fun _ ↦ a₀) → (ϱ.term t).label = Label.top C n hn → t ∈ J) :
    (rCoreMeanOn D S hL 𝔫 s c 𝔱).HasTrivialTopTerm a₀
      (Density.rCoreMeanOnIndex D S hL 𝔫 s c 𝔱 m 𝔥) := by
  obtain ⟨t, ht, hℓ⟩ := h
  have hSt := Label.eq_empty_of_subset_smallOldComponents_of_eq_top (hS t) hℓ
  have hJt := hJ t ht hℓ
  exact ⟨⟨⟨t, hJt⟩, fun _ ↦ 1, default⟩, (rCoreMeanOnIndex_of_eq_empty hSt hJt _).trans ht,
    (label_term_rCoreMeanOn_of_eq_empty hSt hJt _).trans hℓ⟩

end HasTrivialTopTerm

/-! ### The weights of the terms -/

variable [CompactSpace G.carrier] [NeZero N]

omit [NeZero N] in
/-- The term of `ϱ₀` has the weight one. -/
@[simp]
theorem weight_term_initial (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    ((initial g).term i).weight = 1 :=
  rfl

/-- **The terms which the operation forms have the weight one** (`ROperationData.rCoreTerm` is built
with the weight `1`; the weight of the orientations is a factor of the integrand). -/
@[simp]
theorem weight_term_rCoreMeanOn {ϱ : Density C G n} {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).weight = 1 :=
  rfl

end Density

namespace RunData

variable [CompactSpace G.carrier] [NeZero N] (𝔇 : RunData C G)

/-- **The operation of a step of the run keeps the term of small fields** (Core, the proof of
`lem:numbers-form`): the term of small fields of the fresh density `F T ϱ` has no small and old
components (`Label.eq_empty_of_subset_smallOldComponents_of_eq_top`), hence the integrals of the
construction (`HasROperationData.of_eq_empty`, as its field is not empty), and the operation keeps
it (`Density.HasTrivialTopTerm.rCoreMeanOnIndex`). -/
theorem hasTrivialTopTerm_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}
    (hne : ∀ i, Nonempty ((𝔇.fresh f hk a).term i).Field)
    (h : (𝔇.fresh f hk a).HasTrivialTopTerm .trivial (𝔇.freshMarks f hk 𝔥 a)) :
    (𝔇.next f hk 𝔥 a).HasTrivialTopTerm .trivial (𝔇.nextMarks f hk 𝔥 a) := by
  have hS : ∀ i, 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset
  refine h.rCoreMeanOnIndex (𝔇.nextData f hk 𝔥 a) hS _ _ _ _ _ _ fun i _ hi ↦ ?_
  have := hne i
  exact DensityTerm.ComponentForm.HasROperationData.of_eq_empty _ <|
    Label.eq_empty_of_subset_smallOldComponents_of_eq_top (hS i) hi

/-- The terms of a step of the run have the weight one (`Density.weight_term_rCoreMeanOn`). -/
@[simp]
theorem weight_term_next {ϱ : Density C G n} (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).weight = 1 :=
  Density.weight_term_rCoreMeanOn ..

/-- **The terms of the run have the weight one** if those of `ϱ₀` have: every later term is formed
by an operation (`weight_term_next`).  The densities of the components are carried by the component
forms (`DensityTerm.ComponentForm.weight`). -/
theorem weight_term_run {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)
    (h₀ : ∀ i, (ϱ₀.term i).weight = 1) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index), ((𝔇.run f₀ a n h).term i).weight = 1
  | 0, _, i => h₀ i
  | _ + 1, _, _ => 𝔇.weight_term_next ..

/-- A run preserves the term of small fields (Core `lem:numbers-form`). At each order
below `n`, the step data give the term with the trivial new marks and the nonempty fields
allow the operation to keep it. -/
theorem hasTrivialTopTerm_run {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (a : ℕ → ℝ) (h₀ : ϱ₀.HasTrivialTopTerm .trivial (𝔇.runMarks f₀ a 0 (Nat.zero_le _)))
    (hn : n ≤ C.k)
    (hne : ∀ j (hj : j < n) i, Nonempty ((𝔇.run f₀ a j (hj.le.trans hn)).term i).Field)
    (hstep : ∀ j (hj : j < n),
      (𝔇.stepData (𝔇.runForm f₀ a j (hj.le.trans hn)) (hj.trans_le hn)).isSome) :
    (𝔇.run f₀ a n hn).HasTrivialTopTerm .trivial (𝔇.runMarks f₀ a n hn) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h := ih (Nat.le_of_succ_le hn) (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    dsimp only [run_succ, runMarks_succ]
    apply 𝔇.hasTrivialTopTerm_next
    · exact Density.nonempty_field_term_stepOpt (hne n n.lt_succ_self) _
    · exact h.stepOptIndex .historyMark (hstep n n.lt_succ_self) _

end RunData

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- The marks of a history after the step and the operation at order `n + 1`
(Core `def:local-density`, [WL] `def:construction`). -/
theorem historyMarks_succ (n : ℕ) (h : n + 1 ≤ S.k) :
    S.historyMarks 𝔇 β x (n + 1) h =
      𝔇.nextMarks (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) :=
  𝔇.runMarks_succ (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n h

/-- **The terms of the densities `ϱ^h_n` of a history have the weight one**: the term of `ϱ₀` has
(`Density.weight_term_initial`), and so have the terms of the run (`RunData.weight_term_run`).
In the Core the measure of a term is the product of the measures of its components, whose densities
the component forms carry; so the weight is the empty product. -/
@[simp]
theorem weight_term_historyDensity {n : ℕ} (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : ((S.historyDensity 𝔇 β x n hn).term i).weight = 1 :=
  𝔇.weight_term_run _ _ (Density.weight_term_initial _) n hn i

/-- **Every density `ϱ^h_n` of a history has the term of small fields** (Core `lem:numbers-form`;
[WL], the proof of `prop:large-field-weight`: "`ℓ₀` is its term of small fields, the term of the
trivial index"): a term with the trivial marks `HistoryMark.trivial` (`historyMarks`) and the label
`top`, for run data of the tube whose steps have the numbers of the Core at the orders below `n`.

Apply `RunData.hasTrivialTopTerm_run` to the initial term, using the step data of
`exists_isConstruction_historyDensity` and the fields of `nonempty_field_historyDensity`. -/
theorem hasTrivialTopTerm_historyDensity (hR : S.IsRunData 𝔇) :
    ∀ {n : ℕ} (hn : n ≤ S.k), (∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      (S.historyDensity 𝔇 β x n hn).HasTrivialTopTerm .trivial (S.historyMarks 𝔇 β x n hn) := by
  intro n hn hnum
  refine 𝔇.hasTrivialTopTerm_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) (Density.HasTrivialTopTerm.initial _ _) hn
    (fun _ _ ↦ S.nonempty_field_historyDensity 𝔇 β x _) ?_
  intro j hj
  obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
    (S.exists_isConstruction_historyDensity 𝔇 β x hR (hj.trans_le hn) (hnum j hj))
  exact Option.isSome_iff_exists.2 ⟨σ, hσ⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
