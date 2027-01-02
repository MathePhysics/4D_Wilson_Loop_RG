module

public import CoreLean.WilsonLoop.Proof.SummedBoundShape
import CoreLean.WilsonLoop.Core.MatchedTerms
import CoreLean.WilsonLoop.Proof.ChainFlatTerm

/-!
# The shapes of a summed loop hold for the leading words

## Main definitions

* `FullDressedLoopForm.leadingUniv` is the form without groups for which every pair is a real
  configuration. Its data do not depend on the term.

## Main statements

* `ChainRunSetting.isReadingShape_leading` and `ChainRunSetting.isBoundReadingShape_leading`
  show that at every order the leading words times `κ₀` have the shape of a summed loop.
* `ChainRunSetting.isBoundFreshShape_leading` shows the same on the fresh terms.

## Implementation notes

These instances show that the shapes can be met at every order. They also show that a shape
alone carries no information on the run, since the loops here have no relation to the carried
ensemble. No group is present, so they do not test the clauses on bound groups.

## References

[WL] `def:dressed-loop`, `eq:regrouped`, Supplement `prop:ensemble-operation`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

namespace FullDressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {κ : Type*} [DecidableEq κ]
  {d : κ → ℕ}

/-- The form without groups of [WL] `def:dressed-loop` for which every pair is a real
configuration. Unlike those of `leading`, its real configurations do not depend on the term. -/
def leadingUniv (t : CoreTerm C G k) (γ : κ → List (Bond C.size)) :
    FullDressedLoopForm t γ (d := d) where
  toDressedLoopForm := .leading t γ
  realConf _ := Set.univ
  madeSize _ := 0

variable {t : CoreTerm C G k} {γ : κ → List (Bond C.size)}

/-- Without groups the partition function of the reference gas of [WL] `sec:reference-gas` is
one. -/
theorem partitionFunction_referenceGas_leadingUniv :
    (leadingUniv t γ (d := d)).referenceGas.partitionFunction = 1 :=
  HardCoreGas.partitionFunction_withActivity_zero _

/-- The regular part of a form without groups is empty ([WL] `prop:old-regions`(ii)). -/
theorem regularPartIn_leadingUniv (t' : CoreTerm C G k) :
    (leadingUniv t γ (d := d)).RegularPartIn (leadingUniv t' γ) where
  regularGroups_subset := fun _ h ↦ (Set.notMem_empty _ h.1).elim
  insertion_eq _ _ := rfl
  subtracted_eq _ _ := rfl
  perInsertionCoeff_eq _ _ := rfl
  madeSize_eq _ _ := rfl

/-- The forms without groups have the same data on all terms (Supplement `lem:marked-seeds`). -/
theorem formsLocal_leadingUniv {hk : k ≤ C.k} {ι : Type*} (T : ι → CoreTerm C G k)
    (m : ι → C.HistorySlot k hk → Density.HistoryMark) (r : ℕ) :
    FormsLocal T m r fun i ↦ leadingUniv (T i) γ (d := d) where
  group_congr _ _ _ _ _ :=
    ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩
  localTerm_congr _ _ _ _ _ := rfl
  constant_eq _ _ := rfl

/-- The form without groups already has zero scalars ([WL] `def:dressed-loop`(e)). -/
theorem withScalars_toBound_leadingUniv {t : CoreTerm C G (k + 1)} (R : Type*) :
    ((leadingUniv t γ (d := d)).toBound R).withScalars 0 0 =
      (leadingUniv t γ (d := d)).toBound R := by
  have h : (leadingUniv t γ (d := d)).withScalars 0 0 = leadingUniv t γ := by
    unfold withScalars leadingUniv DressedLoopForm.leading
    congr 2
    exact Function.update_eq_self (Fin.last k) fun (_ : Fin (k + 1)) _ ↦ (0 : ℂ)
  exact congrArg (fun F ↦ F.toBound R) h

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput} (π : ∀ c, UnitaryRep G (d c))

/-- The form without groups is in the class of [WL] `def:dressed-loop`, as
`isFullyDressed_leading`. -/
theorem isFullyDressed_leadingUniv (hb : (bs k).Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c (bs k) t.label γ (t.backgroundField x) 𝔫) :
    (leadingUniv t γ (d := d)).IsFullyDressed π c bs a hG :=
  { isFullyDressed_leading (a := a) (hG := hG) π hb hins with
    realConf_anti := fun _ _ _ _ _ ↦ subset_rfl
    realPoints_subset := Set.subset_univ _
    smul_mem_realConf := fun _ _ _ _ _ ↦ Set.mem_univ _
    productionSpace_subset_domain := fun _ h ↦ (Set.notMem_empty _ h).elim
    holomorphicOn_insertion := fun _ h ↦ (Set.notMem_empty _ h).elim
    productionSup_add_le := fun _ h ↦ (Set.notMem_empty _ h).elim }

/-- On the support of its term the form without groups has the value `κ₀` times the leading word
([WL] `eq:dressed-loop`). -/
theorem isEndpointFormOf_leadingUniv (κ₀ : ℂ) (hb : (bs k).Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c (bs k) t.label γ (t.backgroundField x) 𝔫) :
    (leadingUniv t γ (d := d)).IsEndpointFormOf π c bs a hG κ₀
      fun y ↦ κ₀ * t.leadingWord π γ y where
  isFullyDressed := isFullyDressed_leadingUniv π hb hins
  value_eq y _ := (DressedLoopForm.value_leading π κ₀ y).symm
  hasProductionTheta _ h := (Set.notMem_empty _ h).elim

end FullDressedLoopForm

namespace ParameterConstants.ChainRunSetting

open FullDressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ)

/-- The coefficient `ρ_{t,n}` of the marks in [WL] `eq:insertion-bound` is nonnegative along the
history of the run. -/
theorem rhoT_coupling_nonneg {n : ℕ} (hn : n ≤ Z.k) :
    0 ≤ c.params.rhoT ((Z.setting.parameterSystem Z.run.x).coupling n) := by
  have hpos := Z.isHistory.coupling_pos hn
  have hcut := cutoffRadius_nonneg PC.p₀ PC.A₁_pos.le
    (show |(Z.setting.parameterSystem Z.run.x).coupling n| ≤ 1 by
      rw [TubeSetting.parameterSystem_coupling, abs_of_pos hpos]
      exact (Tube.coupling_le_gamma (Z.isHistory.lower_le n hn)).trans PC.γ_lt_one.le)
  rw [ClassParameterConstants.rhoT]
  exact mul_nonneg (mul_nonneg c.params.Ct_nonneg hpos.le) (by linarith)

/-- The right side of [WL] `eq:insertion-bound` with the bounds of the run is nonnegative. The
bounds before the operation have the same right side. -/
theorem insertionBound_runBounds_nonneg {n : ℕ} (hn : n ≤ Z.k)
    (ℓ : Label Z.setting.cubeSystem n) {κ : Type*}
    (γ : κ → List (Bond Z.setting.cubeSystem.size)) (U : GField G Z.setting.cubeSystem.size)
    (𝔫 : κ × ℕ) :
    0 ≤ insertionBound c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E n) ℓ γ U 𝔫 :=
  insertionBound_nonneg _ (Z.setting.runBounds_nonneg c Z.run.x E hn)
    (mul_nonneg c.Catt_nonneg (c.params.rhoHat_nonneg _))
    (mul_nonneg c.Cmark_nonneg (Z.rhoT_coupling_nonneg c hn)) ℓ γ U 𝔫

/-- At every order the leading words of the background times `κ₀` have the shape of a summed
loop ([WL] `def:dressed-loop`). The shape does not relate the loop to the run. -/
theorem isReadingShape_leading (n : ℕ) (hn : n ≤ Z.k) :
    Z.IsReadingShape c hq E hG κ₀ n hn (fun i ↦ leadingUniv (Z.readingTerm n hn i) _)
      fun i y ↦ κ₀ * ((Z.density n hn).term i).leadingWord (fun j ↦ E.loops[j].2.toUnitaryRep)
        (Z.setting.loopPath hq E) y where
  isEndpointFormOf _ :=
    isEndpointFormOf_leadingUniv _ κ₀ (Z.setting.runBounds_nonneg c Z.run.x E hn)
      fun _ _ 𝔫 ↦ Z.insertionBound_runBounds_nonneg c E hn _ _ _ 𝔫
  exists_regularPartIn _ :=
    (Z.exists_noLargeFields n hn).imp fun _ h ↦ ⟨h, regularPartIn_leadingUniv _⟩
  onTerm_eq _ _ _ := rfl
  formsLocal := formsLocal_leadingUniv _ _ _
  measurable_insertionAt _ _ h := (Set.notMem_empty _ h).elim
  eq_on_flat i j V := by
    simp only [CoreTerm.leadingWord, Z.backgroundField_flatField_eq_of_flatIndex n hn i j V]

/-- The leading words times `κ₀` also have the shape with bound groups, with no group bound
([WL] `sec:old-regions`). -/
theorem isBoundReadingShape_leading (n : ℕ) (hn : n ≤ Z.k) :
    Z.IsBoundReadingShape c hq E hG κ₀ n hn
      (fun i ↦ (leadingUniv (Z.readingTerm n hn i) _).toBound _)
      fun i y ↦ κ₀ * ((Z.density n hn).term i).leadingWord (fun j ↦ E.loops[j].2.toUnitaryRep)
        (Z.setting.loopPath hq E) y :=
  (Z.isReadingShape_leading c hq E hG κ₀ n hn).isBoundReadingShape

/-- If the step has a term, it has one without large fields (Core `def:step-operation`). -/
theorem exists_noLargeFields_freshReadingTerm (m : ℕ) (hm : m < Z.k)
    (p : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.Index) :
    ∃ p₀, (Z.freshReadingTerm m hm p₀).label.NoLargeFields := by
  obtain ⟨i, hi⟩ := Z.exists_noLargeFields m hm.le
  have key : ∀ o : Option ((Z.density m hm.le).StepData Z.runData.c hm),
      (Density.stepOpt (Z.density m hm.le) o).Index → o.isSome := by
    rintro (_ | _) p
    · exact p.elim
    · rfl
  obtain ⟨j, hj⟩ := Density.exists_label_term_stepOpt_eq_top (key _ p)
    (TubeSetting.historyCoeff Z.run.β Z.run.x m) (Label.noLargeFields_iff_eq_top.1 hi)
  exact ⟨j, Label.noLargeFields_iff_eq_top.2 hj⟩

/-- On the fresh terms the leading words times `κ₀` have the shape of the input of the
operation ([WL] `eq:regrouped`). The shape does not relate the loop to the run. -/
theorem isBoundFreshShape_leading (m : ℕ) (hm : m < Z.k) :
    Z.IsBoundFreshShape c hq E hG κ₀ m hm
      (fun p ↦ (leadingUniv (Z.freshReadingTerm m hm p) _).toBound _)
      fun p y ↦ κ₀ * (Z.freshReadingTerm m hm p).leadingWord
        (fun j ↦ E.loops[j].2.toUnitaryRep) (Z.setting.loopPath hq E) y where
  localTerm_last _ _ := rfl
  norm_constant_le _ := by
    simpa [toBound, leadingUniv, DressedLoopForm.leading] using
      (Z.setting.runBounds_nonneg c Z.run.x E hm.le).constBound
  isBoundDressed p := by
    rw [withScalars_toBound_leadingUniv]
    exact (isFullyDressed_leadingUniv _
      (Z.setting.runBoundsBeforeOperation_nonneg c Z.run.x E hm)
      fun _ _ 𝔫 ↦ Z.insertionBound_runBounds_nonneg c E hm _ _ _ 𝔫).isBoundDressed _ _
  hasProductionTheta _ _ h := (Set.notMem_empty _ h).elim
  value_eq p y _ := by
    refine Eq.trans ?_ (BoundLoopForm.value_of_forall_eq_empty
      (F := (leadingUniv (Z.freshReadingTerm m hm p) _).toBound _) (fun _ ↦ rfl) _ _ hG _ y).symm
    refine (DressedLoopForm.value_leading (a := Z.scales.spacing 0) (hG := hG) _ κ₀ y).symm.trans ?_
    refine congrArg (fun z ↦ DressedLoopForm.value _ _ _ hG z y) ?_
    exact ((congrArg (κ₀ * ·) partitionFunction_referenceGas_leadingUniv).trans
      (mul_one κ₀)).symm
  exists_regularPartIn p :=
    (Z.exists_noLargeFields_freshReadingTerm m hm p).imp fun _ h ↦
      ⟨h, regularPartIn_leadingUniv _⟩
  onTerm_eq _ _ _ := rfl
  formsLocal := (formsLocal_leadingUniv _ _ _).toBound _
  measurable_insertionAt _ _ h := (Set.notMem_empty _ h).elim

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
