module

public import CoreLean.WilsonLoop.Proof.BoundLoopForm
public import CoreLean.WilsonLoop.Proof.EndpointInduction
public import CoreLean.WilsonLoop.Proof.FlatSum
public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RetainedMarks
public import CoreLean.WilsonLoop.Proof.RunPendingReading
public import CoreLean.WilsonLoop.Proof.SummedLoop

/-!
# The dressed form of the summed loop along a run — [WL] `thm:inductive-step`

After an operation the source writes the numerator of a term with a given label as the term of the
density times the quotient `Ξ^𝒞 / Ξ` (Supplement `S-prop:ensemble-operation`(ii)): both sums run
over the histories of the components which the operation has integrated out, and the quotient, not
the loop of a single history, is the dressed loop of the next step. The density `ϱ^h_n` of a run
keeps one term for every history (`ParameterConstants.ChainRunSetting.density`). This file states
the class of [WL] `def:dressed-loop` for such a family of terms. The terms, their measures and their
weights stay as they are; the carried loop `W` is replaced by a loop `W'` which has the sums of `W`
over the terms with the same label and the same retained marks (`TermExpansion.IsSummedLoop`), and
the dressed forms represent `W'`. The groups of a form may be bound to relic regions, and then
read the pending variables of the term ([WL] `sec:old-regions`).

## Main definitions

* `ChainRunSetting.retainedKey`: the label and the retained marks of a term of the run.
* `ChainRunSetting.blockBackground`: the block field and the background of a term, on which the
  sums are tested.
* `ChainRunSetting.ensembleLoop`: the loop of the ensemble carried to a term.
* `ChainRunSetting.IsSummedShape`: dressed forms of a loop, with one value on all flat terms.
* `ChainRunSetting.IsSummedEndpointFamily`: such forms of a loop with the sums of the carried loop.
* `TubeSetting.SummedLoopFor`: such families exist at every step of the runs at small coupling.

## Main statements

* `ChainRunSetting.IsSummedShape.of_isEndpointFormOf`: forms in the full class, with no bound
  group, have this shape.
* `ChainRunSetting.IsSummedShape.isEndpointFormOf_of_flat`: on a flat term no group is bound.
* `ChainRunSetting.IsSummedEndpointFamily.of_isEndpointForm`: endpoint forms of the carried loop
  itself are such a family if the loop has one value on the flat terms.
* `ChainRunSetting.isSummedEndpointFamily_zero`: the family at the step `0`.
* `ChainRunSetting.IsSummedEndpointFamily.sameKeyLaw`: the joint law of the loop of a family with
  the key, the block field and the background is that of the carried loop.
* `ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_label`: the sums over each label.

## Implementation notes

* No term is left out of the sums: they run over all fresh terms, all choices of components of the
  first class and all orientations which have one key, each with its own weight. The key keeps the
  orientations of the components of the second class.
* The common value on the flat terms (`IsSummedEndpointFamily.eq_on_flat`) is a clause of its own.
  The sums over a key determine only an average of the loops of the flat terms, and the value
  identity of a form holds only on the support of its term.
* On terms with a component of the second class the class of `def:dressed-loop` without pending
  variables is too strong: it asks for covariance under every gauge transformation, and a bound
  insertion has it only for those fixing the anchors (Supplement `prop:operation-groups`(v)).
* `SummedLoopFor` asks for families along the run. The reduction of
  `TubeSetting.exists_summedLoopFor` to one dressed loop at each order is in `CanonicalLoops`.

## References

* [WL] `def:dressed-loop`, `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`,
  `prop:old-regions`(ii), `eq:flat-value-ratio`.
* Supplement `S-prop:ensemble-operation`, `S-eq:ensemble-gas`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

section Family

variable (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-! ### The key, the observables and the loop of a term -/

/-- **The key of a term of `ϱ^h_n`**: its label and its retained marks (`RunData.retainedKey`). The
terms with one key are those which Supplement `S-prop:ensemble-operation`(ii) is expected to sum:
they may differ in the histories of the components of the first class. -/
def retainedKey (i : (Z.density n hn).Index) :
    Label Z.setting.cubeSystem n ×
      (Z.setting.cubeSystem.HistorySlot n hn → Density.HistoryMark) :=
  Z.runData.retainedKey (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i

/-- The first component of the key is the label. -/
@[simp]
theorem retainedKey_fst (i : (Z.density n hn).Index) :
    (Z.retainedKey n hn i).1 = ((Z.density n hn).term i).label :=
  rfl

/-- **The block field and the background of a term**, on which the sums over the terms with one key
are tested (Supplement `S-prop:ensemble-operation`(ii): `Ξ^𝒞` and `Ξ` are "read at the new
background and at the fields of the new term"). The pending variables are not among them: their type
depends on the term. -/
def blockBackground (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field) :
    GField G (Z.setting.cubeSystem.cellNum n) × GField G Z.setting.cubeSystem.size :=
  ((Z.density n hn).term i).blockBackground y

/-- The pair of a term of the run is that of the term itself (`CoreTerm.blockBackground`). -/
theorem blockBackground_eq (i : (Z.density n hn).Index) :
    Z.blockBackground n hn i = ((Z.density n hn).term i).blockBackground :=
  rfl

/-- **The loop of the ensemble carried to a term of `ϱ^h_n`** (`TubeSetting.carriedLoop` at the
observable of the ensemble; [WL] `sec:two-integrals`). -/
abbrev ensembleLoop (i : (Z.density n hn).Index) : ((Z.density n hn).term i).Field → ℂ :=
  Z.setting.carriedLoop Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn i

/-- The densities of the run have finitely many terms. -/
instance finite_index_density : Finite (Z.density n hn).Index :=
  Z.setting.instFiniteIndexHistoryDensity _ _ _ n hn

/-- The carried loop of the ensemble is bounded by one on every term of the run
(`TubeSetting.norm_carriedLoop_le`). -/
theorem norm_ensembleLoop_le_one (i : (Z.density n hn).Index)
    (y : ((Z.density n hn).term i).Field) : ‖Z.ensembleLoop hq E n hn i y‖ ≤ 1 :=
  Z.setting.norm_carriedLoop_le _ _ _ _ _ Z.isRunData Z.isOperationNumbers Z.isHistory hn
    (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)) (fun _ ↦ E.norm_observable_le_one _ _) i y

/-! ### The class -/

/-- **The shape of a summed loop** ([WL] `def:dressed-loop`, `sec:old-regions`, `sec:assembly`).
The forms are evaluated on the terms with the outer fields, at the pending values of the field.
Regular groups occur in a term without large fields, and the loop has one value on flat terms. -/
structure IsSummedShape
    (F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop where
  /-- The form, at the pending values of the field, represents the loop wherever the
  integrand is nonzero. -/
  isBoundFormOf : ∀ i, (F i).IsBoundFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
    (Z.pendingReading n hn i) (Z.measurable_pendingReading n hn i)
    c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i)
  /-- [WL] `prop:old-regions`(ii): the regular groups of each form are groups of the form of a term
  without large-field regions, with the same data. -/
  exists_regularPartIn : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧
    (F i).RegularPartIn (F p).toFullDressedLoopForm
  /-- On all flat terms `W'` is one function of the block field, even off the supports. It is
  intended as the quotient of [WL] `eq:flat-value-ratio` before the evaluation at `1`. -/
  eq_on_flat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
    W' i ((Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)
      = W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)

/-- **Dressed forms of the summed loop** ([WL] `def:dressed-loop` with the choice of `sec:assembly`,
for the dressed ensemble `Ξ^𝒞 / Ξ` of Supplement `S-prop:ensemble-operation`(ii)): the loop `W'` has
the sums of the carried loop over the terms with one key, and `F i` is a form of `W' i` with the
normalisation `κ₀`, whose groups may be bound to relic regions. Nothing is asked of the carried
loop of a single term. -/
structure IsSummedEndpointFamily
    (F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop
    extends Z.IsSummedShape c hq E hG κ₀ n hn F W' where
  /-- The loop `W'` has the sums of the carried loop over the terms with one key, tested on the
  block field and the background. -/
  isSummedLoop : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
    (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W'

end Family

variable {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
  {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {hG : G.LieInput}
  {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}
  {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- An endpoint form on a term, for [WL] `def:dressed-loop`, is one on the term with the outer
fields, which the run stores (`readingTerm_eq`). -/
theorem isEndpointFormOf_onTerm_readingTerm {i : (Z.density n hn).Index}
    {F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W : ((Z.density n hn).term i).Field → ℂ}
    (h : F.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W) :
    (F.onTerm (Z.readingTerm n hn i)).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W := by
  have key : ∀ (A : ((Z.density n hn).term i).Field → ScaleForms N Z.setting.cubeSystem.size)
      (hA : Measurable A), A = ((Z.density n hn).term i).fluct →
      (F.onTerm (((Z.density n hn).term i).withFluct A hA)).IsEndpointFormOf
        (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
        (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W := by
    rintro A hA rfl
    exact h
  exact key _ _ (Z.outerReading_eq_fluct n hn i)

/-- Forms in the full class of [WL] `def:dressed-loop` on the original terms have the shape of
a summed loop, with no group bound to a relic region. -/
theorem IsSummedShape.of_isEndpointFormOf
    {F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)}
    (hF : ∀ i, (F i).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i))
    (hr : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧ (F i).RegularPartIn (F p))
    (hflat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
      W' i ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
        W' j ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)) :
    Z.IsSummedShape c hq E hG κ₀ n hn
      (fun i ↦ ((F i).onTerm (Z.readingTerm n hn i)).toBound _) W' where
  isBoundFormOf i := (isEndpointFormOf_onTerm_readingTerm (hF i)).isBoundFormOf _ _
  exists_regularPartIn i := (hr i).imp fun _ ⟨hp, hR⟩ ↦
    ⟨hp, hR.regularGroups_subset, hR.insertion_eq, hR.subtracted_eq, hR.perInsertionCoeff_eq,
      hR.madeSize_eq⟩
  eq_on_flat := hflat

/-- On a term without large fields a form with bound groups of [WL] `sec:old-regions` has none, and
read on the original term it is an endpoint form of the same function. -/
theorem isEndpointFormOf_onTerm_of_isBoundFormOf {i : (Z.density n hn).Index}
    (hi : ((Z.density n hn).term i).label.NoLargeFields)
    {F : BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W : ((Z.density n hn).term i).Field → ℂ}
    (h : F.IsBoundFormOf (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.pendingReading n hn i)
      (Z.measurable_pendingReading n hn i) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W) :
    (F.toFullDressedLoopForm.onTerm ((Z.density n hn).term i)).IsEndpointFormOf
      (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ W :=
  haveI : Nonempty (Z.readingTerm n hn i).Field :=
    ⟨(Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
      ⟨i, Label.noLargeFields_iff_eq_top.1 hi⟩ 1⟩
  (h.isEndpointFormOf hi).onTerm_of_eq_fluct (Z.outerReading_eq_fluct n hn i)

/-- On a flat term no group is bound, and the underlying form is an endpoint form of the
loop on the term with the outer fields ([WL] `def:dressed-loop`, `sec:old-regions`). -/
theorem IsSummedShape.isEndpointFormOf_of_flat (h : Z.IsSummedShape c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    (F i).toFullDressedLoopForm.IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀
      (W' i) :=
  haveI : Nonempty (Z.readingTerm n hn i).Field :=
    ⟨(Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1⟩
  (h.isBoundFormOf i).isEndpointFormOf (Label.noLargeFields_iff_eq_top.2 i.2)

/-- On a flat term the underlying form of [WL] `def:dressed-loop` also represents the loop
on the original term. -/
theorem IsSummedShape.isEndpointFormOf_onTerm_of_flat (h : Z.IsSummedShape c hq E hG κ₀ n hn F W')
    (i : (Z.density n hn).FlatIndex hn) :
    ((F i).toFullDressedLoopForm.onTerm ((Z.density n hn).term i)).IsEndpointFormOf
      (fun j ↦ E.loops[j].2.toUnitaryRep) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i) :=
  isEndpointFormOf_onTerm_of_isBoundFormOf (Label.noLargeFields_iff_eq_top.2 i.2)
    (h.isBoundFormOf i)

/-- **The loop `W'` of a summed family has the law of the carried loop**, jointly with the key, the
block field and the background (Supplement `S-prop:ensemble-operation`(ii)): the integrals agree for
every predicate of the key and every test (`TermExpansion.isSummedLoop_iff_sameKeyLaw`). -/
theorem IsSummedEndpointFamily.sameKeyLaw
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.SameKeyLaw
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground) W'
      (Z.density n hn).toDensityExpansion.toTermExpansion
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground)
      (Z.ensembleLoop hq E n hn) :=
  (TermExpansion.isSummedLoop_iff_sameKeyLaw.1 h.isSummedLoop).2.2

/-- **Endpoint forms of the carried loop itself** are a summed family, if the carried loop has one
value on the flat terms and each form has its regular groups in the form of a term without
large-field regions: then no sum is needed. -/
theorem IsSummedEndpointFamily.of_isEndpointForm
    {F : ∀ i, FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)}
    (hF : ∀ i, Z.IsEndpointForm c hq E hG κ₀ n hn i (F i))
    (hr : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧ (F i).RegularPartIn (F p))
    (hflat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
      Z.ensembleLoop hq E n hn i ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
        Z.ensembleLoop hq E n hn j ((Z.density n hn).flatField hn
          (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)) :
    Z.IsSummedEndpointFamily c hq E hG κ₀ n hn
      (fun i ↦ ((F i).onTerm (Z.readingTerm n hn i)).toBound _) (Z.ensembleLoop hq E n hn) where
  toIsSummedShape := .of_isEndpointFormOf hF hr hflat
  isSummedLoop := .refl (Z.setting.measurable_carriedLoop _ _ _ _ _ n hn)
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩

/-- **The summed loop has the sums of the carried loop over each label** (the terms of [WL]
`eq:term-integral`). -/
theorem IsSummedEndpointFamily.isSummedLoop_label
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (DensityExpansion.labelOf _) (fun _ _ ↦ ()) (Z.ensembleLoop hq E n hn) W' :=
  h.isSummedLoop.coarsen (o := fun _ ↦ ()) (fun _ _ hk ↦ Subtype.ext (congrArg Prod.fst hk))
    measurable_const

variable (Z c hq E hG) in
/-- At the order `0` the form without groups is an endpoint form of the observable of the
ensemble ([WL], the remark after `def:dressed-loop`). -/
theorem isEndpointForm_leading_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k)
    (i : (Z.density 0 h).Index) :
    Z.IsEndpointForm c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h i
      (.leading _ _) :=
  ⟨Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq c q hq E hG h i,
    fun _ hW ↦ (Set.notMem_empty _ hW).elim⟩

variable (Z c hq E hG) in
/-- **The summed family at the step `0`** ([WL], the remark after `def:dressed-loop`): `ϱ₀` has one
term, so the summed loop is the observable of the ensemble, and its form is the form without
groups. -/
theorem isSummedEndpointFamily_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsSummedEndpointFamily c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ (FullDressedLoopForm.leading _ _).toBound _) (Z.ensembleLoop hq E 0 h) := by
  have : Subsingleton (Z.density 0 h).Index := inferInstanceAs (Subsingleton PUnit)
  refine .of_isEndpointForm (Z.isEndpointForm_leading_zero c hq E hG rg h)
    (fun i ↦ ⟨i, Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _), .refl _⟩) fun i j V ↦ ?_
  rw [Subsingleton.elim i j]

end ChainRunSetting

/-! ### The class at every step of the run -/

namespace TubeSetting

variable [NeZero L]

/-- **The summed loops are dressed at every step** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, for the summed loops): there are constants of the class, nondecreasing in
`c_𝒞`, and a bound on the coupling of the stopping scale, such that for all small `γ`, for every
chain run with the data of a construction at the constants in `J` and the fixed numbers in `I`, on
all the tori which the recovery of the step factors reads (`ChainRunSetting.HasDataOnTori`), every
level, every ensemble and every RG construction in the setting of the inductive step with the step
factors recovered from the run, there is at every step `n ≤ k` a summed family
(`ChainRunSetting.IsSummedEndpointFamily`) with the normalisation of the construction. The constants
and the bound are chosen before `γ`; the forms and the loop `W'` depend on the run, the ensemble and
the step. Compare `NewLoopFor`, which asks for a form of the carried loop of each single term. -/
def SummedLoopFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
      (∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) → ∀ (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
      (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F W', Z.IsSummedEndpointFamily (c E.repConst)
        hZ.isLevel.le E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F W'

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
