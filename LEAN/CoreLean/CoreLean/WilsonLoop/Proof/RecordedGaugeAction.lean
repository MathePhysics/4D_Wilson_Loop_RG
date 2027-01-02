module

public import CoreLean.NearDataGeom
public import CoreLean.WilsonLoop.Core.DensityGaugeAction
public import CoreLean.WilsonLoop.Proof.RecordedStep
public import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The recorded outer fields transform with the gauge transformations of the label

The run of `Proof/RecordedStep.lean` records the outer variable `A'^out` of every step (Core
`lem:step-term`) and cuts the record to the outer bonds of the new label after every operation
`𝐑`.  This file proves that its terms are invariant under the gauge transformations of their
labels, with no condition on the recorded fields.

* **A step.**  A gauge transformation of the new label moves the new outer variable by the adjoint
  action at the starting site of the bond, and the older ones as the old term does.
* **An operation.**  The new term is moved through the cut of the transformation off a
  neighbourhood of the first class, so its outer variables transform by the cut.  An outer bond of
  the new label does not start in that neighbourhood, and elsewhere the cut changes nothing.

## Main definitions

* `RunData.recordedNextFactor`, `RunData.recordedCarriedFactor`: the factor carried by one step of
  the recorded run, and along it.

## Main statements

* `CoreTerm.latticeForm_stepFluct_move`: the covariance of the fields recorded by a step.
* `Label.RChoice.outerFluct_apply_eq_zero`: the cut record vanishes near the first class.
* `GaugeAction.StateCovariant.recorded_outerVariables`: the covariance of the cut record after an
  operation.
* `RunData.exists_isRunInvariant_recordedNext`, `RunData.exists_isRunInvariant_recordedRun`: one
  recorded step, and the recorded run, keep the gauge invariance of the terms.

## References

* Core, `lem:step-term`, `def:r-operation`, `thm:r-operation`, `lem:stage-invariance`,
  `thm:inductive`.  The group of a label is not in the Core (`Core/LabelGaugeGroup.lean`).
* [WL], `prop:step-identity`, `eq:carried-step`, `def:construction`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open MeasureTheory Finset Cubes Blocks

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-! ### The cut to the outer bonds -/

namespace Label

variable {ℓ : Label C n}

namespace RChoice

variable (ρ : ℓ.RChoice) {hLR : 27 < C.L * C.R n}

/-- **The points within `a_n` of the neighbourhood of the first class lie in every `Λ_i` of the new
label** (Core `def:r-operation`, `thm:r-operation`(i)): that neighbourhood is farther than `a_n`
from the rest of `Z_n`. -/
theorem mem_rLabel_Λ_of_dinf_le {x y : Site C.size} (hx : x ∈ ρ.firstNbhd)
    (hxy : dinf x y ≤ C.L ^ n) {i : ℕ} (hi : i ≤ n) : y ∈ (ℓ.rLabel ρ hLR).Λ i := by
  have hy : y ∈ ℓ.Λ n ∪ ρ.firstRegion := by
    by_contra h
    rw [mem_union, not_or] at h
    exact disjoint_left.1 ρ.disjoint_firstNbhd_siteNbhd hx
      (mem_siteNbhd.2 ⟨y, mem_sdiff.2 ⟨mem_compl.2 h.1, h.2⟩, hxy⟩)
  rcases hi.eq_or_lt with rfl | hi
  · rwa [rLabel_Λ_self]
  · rw [rLabel_Λ_of_lt _ _ hi]
    refine union_subset_union ?_ ρ.firstRegion_subset_region hy
    exact (ℓ.Λ_subset_Ω n).trans ((ℓ.toDomainSeq.Ω_anti hi).trans (ℓ.Ω_succ_subset_Λ i))

/-- **No outer bond of the new label starts near the first class**: fields cut to the outer bonds
vanish at the bonds which start there (Core `thm:r-operation`(i)). -/
theorem outerFluct_apply_eq_zero (A : ScaleForms N C.size) {x : Site C.size}
    (hx : x ∈ ρ.firstNbhd) (i : ℕ) (μ : Fin 4) :
    (ℓ.rLabel ρ hLR).outerFluct A i μ x = 0 := by
  refine ite_eq_right fun ⟨hi, h, _⟩ ↦ h ⟨ρ.mem_rLabel_Λ_of_dinf_le hx (by simp) hi.2, ?_⟩
  exact ρ.mem_rLabel_Λ_of_dinf_le hx
    ((RetainedSmallField.dinf_add_nsmul_unit_le _ _ _).trans
      (Nat.pow_le_pow_right C.L_pos (by omega))) hi.2

end RChoice

/-- **The cut to the outer bonds commutes with the adjoint action** of a gauge transformation on
the outer variables (the action of Core `lem:stage-invariance`). -/
theorem latticeForm_outerFluct_congr {A A' : ScaleForms N C.size}
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : C.latticeForm A = C.adLatticeForms u (C.latticeForm A')) :
    C.latticeForm (ℓ.outerFluct A) = C.adLatticeForms u (C.latticeForm (ℓ.outerFluct A')) := by
  funext j
  rcases le_or_gt j C.k with hj | hj
  · have hj' := congrFun h j
    rw [Scales.adLatticeForms_of_le _ _ hj] at hj' ⊢
    funext μ y
    have e := congrFun (congrFun hj' μ) y
    simp only [Scales.latticeForm_apply hj, AdF1, Label.outerFluct] at e ⊢
    split_ifs
    · exact e
    · simp [Ad]
  · rw [Scales.adLatticeForms_of_lt _ _ hj, Scales.latticeForm_of_lt hj,
      Scales.latticeForm_of_lt hj]

end Label

variable [CompactSpace G.carrier]

/-! ### Terms which record given fields -/

namespace DensityTerm.ComponentForm.GaugeAction

variable {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}
  {A : t.Field → ScaleForms N C.size}

/-- **The state of a term which records `A` transforms with the fields** (Core
`lem:stage-invariance`(ii)) if the data, the recorded fields and the pending variables do.  Nothing
is asked of the outer variables which `A` replaces. -/
theorem stateCovariant_withFluct (hA : Measurable A)
    (hd : ∀ w x, Set.EqOn (t.data (a.fieldAct w x)).toBond ((t.data x).gauge w.1).toBond
      t.label.termDataBonds)
    (hc : ∀ w x, C.latticeForm (A (a.fieldAct w x)) =
      C.adLatticeForms (fun y ↦ (w.1 y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (C.latticeForm (A x)))
    (hp : ∀ w x, t.pending (a.fieldAct w x) = t.pending x) :
    GaugeAction.StateCovariant (t := t.withFluct A hA) a :=
  ⟨hd, hc, hp⟩

/-- **The state still transforms with the fields after recording `A`** (Core
`lem:stage-invariance`(ii)) if the recorded fields transform by the adjoint action. -/
theorem StateCovariant.withFluct (h : a.StateCovariant) (hA : Measurable A)
    (hc : ∀ w x, C.latticeForm (A (a.fieldAct w x)) =
      C.adLatticeForms (fun y ↦ (w.1 y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (C.latticeForm (A x))) :
    GaugeAction.StateCovariant (t := t.withFluct A hA) a :=
  stateCovariant_withFluct hA h.data_fieldAct hc h.pending_fieldAct

/-- **A term keeps its gauge invariance after recording `A`** (Core `lem:step-term`; [WL]
`prop:step-identity`) if the recorded fields transform by the adjoint action: the integrand is
unchanged. -/
theorem IsRunInvariant.withFluct {W : t.Field → ℂ} (h : a.IsRunInvariant W) (hA : Measurable A)
    (hc : ∀ w x, C.latticeForm (A (a.fieldAct w x)) =
      C.adLatticeForms (fun y ↦ (w.1 y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (C.latticeForm (A x))) :
    GaugeAction.IsRunInvariant (t := t.withFluct A hA) a W where
  stateCovariant := h.stateCovariant.withFluct hA hc
  integrand := h.integrand
  integrand_mul := h.integrand_mul

end DensityTerm.ComponentForm.GaugeAction

variable [NeZero N]

/-! ### The fields recorded by a step -/

namespace CoreTerm

open GaugeGroup

/-- **The fields recorded by a step transform with the fields of the new term** (Core
`lem:step-term`, with the action of `lem:stage-invariance`): the new outer variable by the adjoint
action at the starting site of its bond, and the older ones as those of the old term do. -/
theorem latticeForm_stepFluct_move {t : CoreTerm C G n} (c : DensityConstants C G)
    {f : t.ComponentForm} (a : f.GaugeAction) {O : OldTestsConstants} {hk : n < C.k}
    (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
    {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
    (hT : T.HasReferenceFamilies) (hl : f.StateLocal) (ha : a.StateCovariant)
    (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (y : t.stepTermField c f T Ω R Λ) :
    C.latticeForm (t.stepFluct c f T Ω R Λ (stepTermMove c a T Ω R Λ u y)) =
      C.adLatticeForms (fun x ↦ (u.1 x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (C.latticeForm (t.stepFluct c f T Ω R Λ y)) := by
  funext j
  rcases lt_or_ge C.k j with hj | hj
  · rw [Scales.adLatticeForms_of_lt _ _ hj, Scales.latticeForm_of_lt hj,
      Scales.latticeForm_of_lt hj]
  by_cases hjn : j = n
  · subst j
    rw [Scales.adLatticeForms_of_le _ _ hj]
    funext μ x
    simp only [AdF1]
    rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj, stepFluct_self,
      stepFluct_self, fluctForm_centre, fluctForm_centre]
    by_cases hb : C.unitBond n hk (μ, x) ∈
        (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ
    · rw [Scales.fluctOnBonds_of_mem _ hb, Scales.fluctOnBonds_of_mem _ hb]
      change LieSpace.val (LieSpace.adHom c.hG (t.label.latticeGauge u.1
        ((C.unitBond n hk).symm (C.unitBond n hk (μ, x))).2) (stepTermAout y ⟨_, hb⟩)) = _
      rw [Equiv.symm_apply_apply, LieSpace.adHom_apply, LieSpace.val_adIsometry]
      rfl
    · rw [Scales.fluctOnBonds_of_notMem _ hb, Scales.fluctOnBonds_of_notMem _ hb]
      simp [Ad]
  · have e (z : t.stepTermField c f T Ω R Λ) :
        C.latticeForm (t.stepFluct c f T Ω R Λ z) j =
          C.latticeForm (t.fluct (t.stepTermBase c f T Ω R Λ z)) j :=
      Scales.latticeForm_congr (stepFluct_of_ne z (by omega))
    have h := (stateCovariant_stepTermGaugeAction c a T hΛ hT 0 hl ha).outerVariables_fieldAct u y
    rw [fieldAct_stepTermGaugeAction c a T hΛ u y hT 0] at h
    have h := congrFun h j
    rw [Scales.adLatticeForms_of_le _ _ hj] at h ⊢
    rw [e, e]
    exact h

end CoreTerm

/-! ### The cut record after an operation -/

namespace DensityTerm.ComponentForm.GaugeAction.StateCovariant

variable {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}

/-- **The outer variables of a term after an operation, cut to the outer bonds of its label,
transform under the whole group of that label** (for the operation of Core `def:r-operation`), with
no condition on the old outer variables: the cut takes the place of the hypothesis `h₀` of
`StateCovariant.rCoreForm`. -/
theorem recorded_outerVariables (h : a.StateCovariant) (hf : f.StateLocal)
    (w : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).gaugeGroup G) (y : f.RSpace P hL ρ) :
    C.latticeForm ((t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).outerFluct
        ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct (a.rFieldAct w y))) =
      C.adLatticeForms (fun x ↦ (w.1 x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (C.latticeForm ((t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).outerFluct
          ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct y))) := by
  have e : C.latticeForm ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct (a.rFieldAct w y)) =
      C.adLatticeForms (fun x ↦ ((ρ.cutGauge w).1 x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (C.latticeForm ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct y)) :=
    h.outerVariables_rCoreForm hf w y
  refine (Label.latticeForm_outerFluct_congr e).trans
    (Scales.adLatticeForms_congr fun j hj μ z ↦ ?_)
  by_cases hz : (C.cells j hj).centre z ∈ ρ.firstNbhd
  · exact .inr ((Scales.latticeForm_apply hj _ μ z).trans (ρ.outerFluct_apply_eq_zero _ hz _ _))
  · exact .inl (congrArg _ (Label.RChoice.cutGauge_apply_of_notMem hz))

/-- **The state after an operation, with the outer variables cut to the outer bonds, transforms
with its fields** (for the operation of Core `def:r-operation`), for a choice which treats small and
old components.  `StateCovariant.rCoreForm` is the statement without the cut, for old outer
variables which vanish near the first class. -/
theorem rCoreForm_outerFluct (h : a.StateCovariant) (hf : f.StateLocal)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    GaugeAction.StateCovariant (t := (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).withFluct
      (fun y ↦ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.outerFluct ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct y))
      ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _)))
      (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ) :=
  stateCovariant_withFluct _ (h.data_rCoreForm hf hρ)
    (fun w y ↦ h.recorded_outerVariables hf w y) (h.pending_rCoreForm hf)

end DensityTerm.ComponentForm.GaugeAction.StateCovariant

/-! ### The step and the operation on the terms of a density -/

namespace Density

open DensityTerm.ComponentForm

variable {ϱ : Density C G n} {c : DensityConstants C G}
  {F : ∀ i, (ϱ.term i).ComponentForm} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The step which records its outer variable keeps the gauge invariance of the terms** (Core
`lem:step-term`, `thm:step-density`; [WL] `prop:step-identity`, `eq:history-factor`), with the
factors which the step carries.  The hypotheses are those of
`exists_isRunInvariant_stepOptComponentForm`, the statement for the terms which keep the old outer
variables only.  The proof names the action, which that statement does not. -/
theorem exists_isRunInvariant_withFluct_stepOptFluct {hk : n < C.k}
    (hF : ∀ i, ∃ a : (F i).GaugeAction, a.IsRunInvariant (W i)) (hW : ∀ i, Measurable (W i))
    (hl : ∀ i, (F i).StateLocal) (hℓ : ∀ i, (ϱ.term i).label.Separated)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc) (s : ℝ)
    {σ : Option (ϱ.StepData c hk)} (hσ : ∀ τ ∈ σ, τ.FactorHyp)
    (hσF : ∀ τ ∈ σ, ∀ i, τ.componentForm i = F i) (p : ((ϱ.stepOpt σ).mulFactor s).Index) :
    ∃ a : (stepOptComponentForm s σ p).GaugeAction,
      GaugeAction.IsRunInvariant (t := (((ϱ.stepOpt σ).mulFactor s).term p).withFluct
        (ϱ.stepOptFluct σ p) (measurable_stepOptFluct σ p)) a (stepOptFactor W σ p) := by
  refine forall_stepOpt (p := fun σ p ↦ ∃ a : (stepOptComponentForm s σ p).GaugeAction,
    GaugeAction.IsRunInvariant (t := (((ϱ.stepOpt σ).mulFactor s).term p).withFluct
      (ϱ.stepOptFluct σ p) (measurable_stepOptFluct σ p)) a (stepOptFactor W σ p))
    (fun σ h p ↦ ?_) p
  obtain ⟨a, ha⟩ := hσF σ h p.1 ▸ hF p.1
  have hlp : (σ.componentForm p.1).StateLocal := hσF σ h p.1 ▸ hl p.1
  obtain ⟨-, ⟨_, hB, hN⟩, hΩ, -⟩ := hσ σ h p.1
  have hc := p.2.choice.newΛ_subset_cascadeStart
  rw [p.2.newΛ_choice] at hc
  have hi := CoreTerm.isRunInvariant_newStepTerm (T := σ.setting p.1) p.2.newΛ_choice.le
    (σ.hasReferenceFamilies p.1) hlp (hℓ p.1) hB hN (hΩ _) hc σ.threshold (hW p.1) ha
  have hm := hi.mulIntegrand (CoreTerm.measurable_historyFactor _ s)
    (CoreTerm.isInvariant_historyFactor hi.stateCovariant
      ((ϱ.term p.1).hasAxialBackground_newStepTerm c _ _ _ _ _ _ _) n.succ_pos
      (Label.step_separated _ (σ.setting p.1).hLR (hℓ p.1)) hS
      ((ϱ.term p.1).isCutoff_newStepTerm c _ _ _ _ _ _ _).eq_zero s).isAEInvariant
  refine ⟨_, hm.withFluct (measurable_stepOptFluct (some σ) p) fun w x ↦ ?_⟩
  exact (congrArg (fun z ↦ C.latticeForm (ϱ.stepOptFluct (some σ) p z))
    (CoreTerm.fieldAct_stepTermGaugeAction c a (σ.setting p.1) p.2.newΛ_choice.le w x
      (σ.hasReferenceFamilies p.1) σ.threshold)).trans
    (CoreTerm.latticeForm_stepFluct_move c a (σ.setting p.1) p.2.newΛ_choice.le
      (σ.hasReferenceFamilies p.1) hlp ha.stateCovariant w x)

/-- **The operation `𝐑` keeps the gauge invariance of a term if its outer variables are then cut to
the outer bonds of the new label** (for the operation of Core `def:r-operation`, `thm:r-operation`;
[WL] `eq:carried-step`), with the factor which the operation carries.  The hypotheses are those of
`exists_isRunInvariant_rCoreMeanFormOn`, the statement without the cut, except that nothing is
asked of the old outer variables. -/
theorem exists_isRunInvariant_rCoreMeanFormOn_outerFluct {P : ROperationParams} {J : Set ϱ.Index}
    {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {s : ℝ} {𝔱 : TransportRule G C.toScales} {R : ℝ} {L : ℕ}
    {K : MinimiserConstants G R L} {hr : G.IsLogRadius R} {hG : G.LieInput} {eMc : ℕ}
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    {a : (F p.1).GaugeAction} (ha : a.IsRunInvariant (W p.1)) (hW : Measurable (W p.1))
    (hl : (F p.1).StateLocal) (hℓ : (ϱ.term p.1).label.IsSpaced)
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hD : (D p.1).IsConstruction (S p.1) hL 𝔫 s)
    (hT : (ϱ.term p.1).IsIntegratedOutSetting P (S p.1) 𝔫 p.2.1.extend s c)
    (hpos : (ϱ.term p.1).IsPositive)
    (hint : Integrable (fun x ↦ (ϱ.term p.1).integrand x * W p.1 x) (ϱ.term p.1).measure) :
    ∃ b : (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).GaugeAction,
      GaugeAction.IsRunInvariant (t := ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).withFluct
        (fun y ↦ ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.outerFluct
          (((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).fluct y))
        ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _))) b
        (rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 W p) := by
  have hρ := p.2.2.treatsSmallOld
  have hρS := p.2.2.treated_subset
  have h : GaugeAction.IsRunInvariant
      (t := ((D p.1).rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).withFluct
        (fun y ↦ ((D p.1).rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).label.outerFluct
          (((D p.1).rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).fluct y))
        ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _)))
      (a.rCoreForm (D p.1) hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice)
      ((D p.1).rCarried hL 𝔫 p.2.1.extend s (ρ := p.2.2.choice) (W p.1)) :=
    { stateCovariant := ha.stateCovariant.rCoreForm_outerFluct hl hρ
      integrand := ha.integrand.integrand_rCoreTerm hS ha.stateCovariant hℓ.separated
        hℓ.isolatedRelics hρ hD hρS hT
      integrand_mul := GaugeAction.IsAEInvariant.integrand_mul_rCarried hS ha.stateCovariant
        hℓ.separated hℓ.isolatedRelics hρ hD hρS hT hpos hW ha.integrand_mul hint }
  exact ⟨_, h.mulIntegrand measurable_const fun _ ↦ .of_forall fun _ ↦ rfl⟩

end Density

/-! ### The recorded run -/

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-- **The factor which one recorded step carries to the new terms** ([WL] `eq:carried-step`), as
`RunData.nextFactor`: the factor of the step, then its mean over the old fields which the operation
on the recorded terms integrates. -/
def recordedNextFactor (f : ∀ i, (ϱ.term i).ComponentForm) (W : ∀ i, (ϱ.term i).Field → ℂ)
    (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ((𝔇.recordedNext f hk 𝔥 a).term p).Field → ℂ :=
  Density.rCoreMeanFactorOn (𝔇.recordedNextData f hk 𝔥 a) (𝔇.recordedOldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (Density.stepOptFactor W (𝔇.stepData f hk)) p

/-- The factor of [WL] `eq:carried-step` which a recorded step carries is measurable. -/
theorem measurable_recordedNextFactor (f : ∀ i, (ϱ.term i).ComponentForm)
    (W : ∀ i, (ϱ.term i).Field → ℂ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) : Measurable (𝔇.recordedNextFactor f W hk 𝔥 a p) :=
  Density.measurable_rCoreMeanFactorOn (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (Density.measurable_stepOptFactor W _) p

/-- **The factor which one recorded step carries keeps its bound** ([WL] `prop:step-identity`,
`eq:carried-step`), for a positive density whose step data carry bounded factors
(`Density.StepData.FactorHyp`). -/
theorem norm_recordedNextFactor_le {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {W : ∀ i, (ϱ.term i).Field → ℂ} {B : ℝ}
    (hB : ∀ i x, ‖W i x‖ ≤ B) (a : ℝ) (p : (𝔇.recordedNext f hk 𝔥 a).Index)
    (y : ((𝔇.recordedNext f hk 𝔥 a).term p).Field) :
    ‖𝔇.recordedNextFactor f W hk 𝔥 a p y‖ ≤ B :=
  have hb := Density.norm_stepOptFactor_le _ h hpos hB p.1.1
  Density.norm_rCoreMeanFactorOn_le (𝔇.recordedNextData f hk 𝔥 a) _ _ _ _ _ _
    (𝔇.isPositive_recordedFresh hpos hk a)
    ((norm_nonneg _).trans (hb ((𝔇.recordedNextData f hk 𝔥 a p.1).basePoint y))) hb y

/-- The labels of the terms after a recorded step are spaced if the old ones are (Core
`lem:labels-separated`). -/
theorem isSpaced_label_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ i, (ϱ.term i).label.IsSpaced) (a : ℝ)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) : ((𝔇.recordedNext f hk 𝔥 a).term p).label.IsSpaced :=
  Density.isSpaced_label_rCoreMeanOn (𝔇.recordedNextData f hk 𝔥 a) _
    (Density.isSpaced_label_stepOpt h (𝔇.stepData f hk)) 𝔇.hL _ 𝔇.s 𝔇.c.𝔱 p

variable {𝔇} in
/-- **A recorded step keeps the gauge invariance of the terms** (Core `lem:step-term`,
`thm:r-operation`; [WL] `prop:step-identity`, `eq:carried-step`), with the factors which it carries.
This is `exists_isRunInvariant_nextForm` for the step which records its outer variable, with no
condition on the outer variables of `ϱ`: a positive density with spaced labels, local states and
bounded factors `W`, whose step data carry bounded factors (`Density.StepData.FactorHyp`), such that
the recorded terms of `F T ϱ` are terms of a fresh density (`Density.IsIntegratedOutSetting`, see
`isIntegratedOutSetting_recordedFresh`). -/
theorem exists_isRunInvariant_recordedNext {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {W : ∀ i, (ϱ.term i).Field → ℂ}
    (hf : ∀ i, ∃ b : (f i).GaugeAction, b.IsRunInvariant (W i)) (hW : ∀ i, Measurable (W i))
    {B : ℝ} (hB : ∀ i x, ‖W i x‖ ≤ B) (hl : ∀ i, (f i).StateLocal)
    (hℓ : ∀ i, (ϱ.term i).label.IsSpaced) (hpos : ϱ.toDensityExpansion.IsPositive)
    (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc) {a : ℝ}
    (hT : (𝔇.recordedFresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1))
      (𝔇.recordedOldComponents f hk 𝔥 a) (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c)
    (p : (𝔇.recordedNext f hk 𝔥 a).Index) :
    ∃ b : (𝔇.recordedNextForm f hk 𝔥 a p).GaugeAction,
      b.IsRunInvariant (𝔇.recordedNextFactor f W hk 𝔥 a p) := by
  obtain ⟨b, hb⟩ : ∃ b : (𝔇.recordedFreshForm f hk a p.1.1).GaugeAction,
      b.IsRunInvariant (Density.stepOptFactor W (𝔇.stepData f hk) p.1.1) :=
    Density.exists_isRunInvariant_withFluct_stepOptFluct hf hW hl (fun i ↦ (hℓ i).separated) hS a
      hσ (fun _ hτ ↦ 𝔇.componentForm_eq_of_mem_stepData hτ) p.1.1
  have hTp := hT p.1.1 p.2.1
  exact Density.exists_isRunInvariant_rCoreMeanFormOn_outerFluct p hb
    (Density.measurable_stepOptFactor W _ p.1.1) (𝔇.stateLocal_recordedFreshForm hl hk a p.1.1)
    (Density.isSpaced_label_stepOpt hℓ _ p.1.1) hS
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _ p.1) hTp
    (𝔇.isPositive_recordedFresh hpos hk a p.1.1)
    (hTp.integrable.mul_bdd (Density.measurable_stepOptFactor W _ p.1.1).aestronglyMeasurable
      (.of_forall (Density.norm_stepOptFactor_le W hσ hpos hB p.1.1)))

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The factor carried along the recorded run** ([WL] `eq:carried-step`), from the factor `W₀` on
the terms of `ϱ₀`, with its measurability. -/
def recordedCarriedFactor (W₀ : ∀ i, (ϱ₀.term i).Field → ℂ) (hW₀ : ∀ i, Measurable (W₀ i)) :
    (n : ℕ) → (h : n ≤ C.k) →
      {W : ∀ i, ((𝔇.recordedRun f₀ a n h).1.term i).Field → ℂ // ∀ i, Measurable (W i)}
  | 0, _ => ⟨W₀, hW₀⟩
  | n + 1, h =>
    ⟨𝔇.recordedNextFactor _ (recordedCarriedFactor W₀ hW₀ n (Nat.le_of_succ_le h)).1 h _ (a n),
      𝔇.measurable_recordedNextFactor _ _ h _ (a n)⟩

/-- The densities of the recorded run are positive if `ϱ₀` is (Core `thm:r-operation`). -/
theorem isPositive_recordedRun (h₀ : ϱ₀.toDensityExpansion.IsPositive) :
    ∀ (n : ℕ) (h : n ≤ C.k), (𝔇.recordedRun f₀ a n h).1.toDensityExpansion.IsPositive
  | 0, _ => h₀
  | n + 1, h =>
    𝔇.isPositive_recordedNext (isPositive_recordedRun h₀ n (Nat.le_of_succ_le h)) h _ (a n)

/-- The labels of the recorded run are spaced if those of `ϱ₀` are (Core `lem:labels-separated`). -/
theorem isSpaced_label_recordedRun (h₀ : ∀ i, (ϱ₀.term i).label.IsSpaced) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.recordedRun f₀ a n h).1.Index),
      ((𝔇.recordedRun f₀ a n h).1.term i).label.IsSpaced
  | 0, _ => h₀
  | n + 1, h =>
    𝔇.isSpaced_label_recordedNext (isSpaced_label_recordedRun h₀ n (Nat.le_of_succ_le h)) (a n)

variable {f₀}

/-- The states of the recorded run are local on the fibres if those of `ϱ₀` are (Core
`def:density`(iv)). -/
theorem stateLocal_recordedRun (h₀ : ∀ i, (f₀ i).StateLocal) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.recordedRun f₀ a n h).1.Index),
      ((𝔇.recordedRun f₀ a n h).2.1 i).StateLocal
  | 0, _ => h₀
  | n + 1, h =>
    𝔇.stateLocal_recordedNextForm (stateLocal_recordedRun h₀ n (Nat.le_of_succ_le h)) h _ (a n)

/-- **The factor carried along the recorded run is bounded by the bound of the initial factor**
([WL] `prop:step-identity`), for a positive `ϱ₀`, as long as the step data carry bounded factors
(`Density.StepData.FactorHyp`). -/
theorem norm_recordedCarriedFactor_le (h₀ : ϱ₀.toDensityExpansion.IsPositive)
    {W₀ : ∀ i, (ϱ₀.term i).Field → ℂ} (hW₀ : ∀ i, Measurable (W₀ i)) {B : ℝ}
    (hB : ∀ i x, ‖W₀ i x‖ ≤ B) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.recordedRun f₀ a j (hj.le.trans h)).2.1
        (hj.trans_le h), σ.FactorHyp) →
      ∀ i x, ‖(𝔇.recordedCarriedFactor f₀ a W₀ hW₀ n h).1 i x‖ ≤ B
  | 0, _, _ => hB
  | n + 1, _, hyp =>
    𝔇.norm_recordedNextFactor_le (hyp n n.lt_succ_self) (𝔇.isPositive_recordedRun f₀ a h₀ n _)
      (norm_recordedCarriedFactor_le h₀ hW₀ hB n _ fun j hj ↦ hyp j (hj.trans n.lt_succ_self)) _

/-- **The terms of the recorded run are invariant under the gauge transformations of their labels**
(Core `lem:step-term`, `thm:inductive`; [WL] `prop:step-identity`), with the carried factor.  This
is `exists_isRunInvariant_run` for the run which records its outer variables, with no condition on
those of `ϱ₀`: if the terms of `ϱ₀` are invariant with a bounded factor `W₀`, for a positive `ϱ₀`
with spaced labels and local states, as long as the step data carry bounded factors, in the setting
of `thm:minimiser`, and the recorded terms of the densities `F T ϱ_j` are terms of fresh
densities. -/
theorem exists_isRunInvariant_recordedRun {W₀ : ∀ i, (ϱ₀.term i).Field → ℂ}
    (hW₀ : ∀ i, Measurable (W₀ i)) (hf : ∀ i, ∃ b : (f₀ i).GaugeAction, b.IsRunInvariant (W₀ i))
    {B : ℝ} (hB : ∀ i x, ‖W₀ i x‖ ≤ B) (hl : ∀ i, (f₀ i).StateLocal)
    (hℓ : ∀ i, (ϱ₀.term i).label.IsSpaced) (hpos : ϱ₀.toDensityExpansion.IsPositive) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.recordedRun f₀ a j (hj.le.trans h)).2.1
        (hj.trans_le h), σ.FactorHyp) →
      (∀ j < n, 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc) →
      (∀ j (hj : j < n), (𝔇.recordedFresh (𝔇.recordedRun f₀ a j (hj.le.trans h)).2.1
        (hj.trans_le h) (a j)).IsIntegratedOutSetting (𝔇.op (j + 1))
          (𝔇.recordedOldComponents _ (hj.trans_le h)
            (𝔇.recordedRun f₀ a j (hj.le.trans h)).2.2 (a j))
          (𝔇.c.stageNumbers (𝔇.recordedRun f₀ a j (hj.le.trans h)).1.couplings.coupling)
          𝔇.s 𝔇.c) →
      ∀ i, ∃ b : ((𝔇.recordedRun f₀ a n h).2.1 i).GaugeAction,
        b.IsRunInvariant ((𝔇.recordedCarriedFactor f₀ a W₀ hW₀ n h).1 i)
  | 0, _, _, _, _ => hf
  | n + 1, _, hσ, hS, hT =>
    exists_isRunInvariant_recordedNext
      (exists_isRunInvariant_recordedRun hW₀ hf hB hl hℓ hpos n _
        (fun j hj ↦ hσ j (hj.trans n.lt_succ_self)) (fun j hj ↦ hS j (hj.trans n.lt_succ_self))
        fun j hj ↦ hT j (hj.trans n.lt_succ_self))
      (𝔇.recordedCarriedFactor f₀ a W₀ hW₀ n _).2
      (𝔇.norm_recordedCarriedFactor_le a hpos hW₀ hB n _ fun j hj ↦ hσ j (hj.trans n.lt_succ_self))
      (𝔇.stateLocal_recordedRun a hl n _) (𝔇.isSpaced_label_recordedRun f₀ a hℓ n _)
      (𝔇.isPositive_recordedRun f₀ a hpos n _) (hσ n n.lt_succ_self) (hS n n.lt_succ_self)
      (hT n n.lt_succ_self)

end RunData

end CoreLean.WilsonLoop
