module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.StepRunActionBoundary

/-!
# The step preserves gauge invariance — `lem:step-term`, `lem:stage-invariance`(ii)

For each transformation the exceptional set on the old fibres is null. The two changes
of variables carry this statement to almost every inner field of almost every new fibre.
The argument applies separately to the original integrand and to its product with the
carried factor.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup HistoryTests DensityTerm.ComponentForm

namespace CoreTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm}
  {a : f.GaugeAction} {O : OldTestsConstants} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (hT : T.HasReferenceFamilies)
  (hl : f.StateLocal) (ha : a.StateCovariant) (hℓ : t.label.Separated)
  {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermRegular c f T Ω R Λ)
  {B : BoundaryChangeConstants} (hS : (fieldStep hT y).Hyp B O)


/-- The factors evaluated at the old field inside the inner integral of `lem:step-term`. -/
def stepRunFactor (y : t.stepTermField c f T Ω R Λ)
    (A : t.label.regionUnitBonds Ω → LieSpace c.hG) : ℂ :=
  (c.historyTests.stepFieldWeight t.label Ω T.g (stepOldField y A)
    (t.stepTermToBlock c f T Ω R Λ y) *
    c.historyTests.stepJacobianRatio t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y))
      T.g A (stepTermW y) (stepTermOutField y)) •
    f.fibreReducedIntegrand c (stepTermFibre y) (stepOldField y A)

/-- The integrand in the inner variable, including the cutoff and the domain indicator. -/
def stepRunInner (hT : T.HasReferenceFamilies) (y : t.stepTermField c f T Ω R Λ)
    (A : (Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace c.hG) : ℂ :=
  let σ := Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ
  fluctPassProduct hk (c.historyTests.ϑ n)
      (fluctMagnitude T.g (C.fluctOnBonds n hk _ (σ.innerOuterFluct c.hG Λ A (stepTermAout y))))
      (CubeGrid.refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
    (fluctDomain c.hG T.g (c.historyTests.stepRadius O n)).indicator
      (stepRunFactor y) (stepInnerFluct hT y A)

/-- The old factor on corresponding fibres at a given fluctuation. -/
def StepRunAgrees (a : f.GaugeAction)
    (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (y : t.stepTermField c f T Ω R Λ) (A : t.label.regionUnitBonds Ω → LieSpace c.hG) : Prop :=
  f.fibreReducedIntegrand c (stepTermFibre (stepTermMove c a T Ω R Λ u y))
    (t.label.latticeGauge u.1 • stepOldField y A) =
  f.fibreReducedIntegrand c (stepTermFibre y) (stepOldField y A)

include hΛ hT hl ha hℓ hy

theorem stepRunFactor_move (A : t.label.regionUnitBonds Ω → LieSpace c.hG)
    (he : StepRunAgrees a u y A) :
    stepRunFactor (stepTermMove c a T Ω R Λ u y) (stepRunAd c T u _ A) = stepRunFactor y A := by
  have hb := (stepTermGaugeAction c a T hΛ hT 0).toBlock_fieldAct u y
  rw [fieldAct_stepTermGaugeAction c a T hΛ u y hT 0] at hb
  change t.stepTermToBlock c f T Ω R Λ (stepTermMove c a T Ω R Λ u y) =
    (t.stepTermToBlock c f T Ω R Λ y).gauge (fun z ↦ u.1 ((C.cells (n + 1) hk).centre z)) at hb
  have hw := stepFieldWeight_gauge T.minimiserSetting u.2 T.g
    (stepOldField y A) (t.stepTermToBlock c f T Ω R Λ y)
  rw [stepRunFactor, stepRunFactor, stepOldField_move hΛ u hT hl ha hℓ hy, hb]
  exact congrArg₂ (fun x : ℝ ↦ fun z : ℂ ↦ x • z)
    (congrArg₂ (· * ·) hw (stepJacobianRatio_move c a T hΛ u y hT A hl ha hℓ hy)) he

include hS in
/-- The integral over the inner fields is invariant under the rotation of its variables.
The hypothesis on the old factor is needed only inside the fluctuation domain. -/
theorem regionInnerIntegral_move
    (he : ∀ᵐ A, stepInnerFluct hT y A ∈ fluctDomain c.hG T.g (c.historyTests.stepRadius O n) →
      StepRunAgrees a u y (stepInnerFluct hT y A)) :
    (∫ A, stepRunInner hT (stepTermMove c a T Ω R Λ u y) A) = ∫ A, stepRunInner hT y A := by
  let σ := Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ
  let e := stepRunAd c T u (σ.innerBonds Λ)
  have hp : MeasurePreserving e volume volume :=
    measurePreserving_lieAd c.hG (σ.innerBonds Λ)
      (v := fun x ↦ (stepUnitGauge c T u x).1) fun x ↦ (stepUnitGauge c T u x).2
  refine (hp.integral_comp e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (stepRunInner hT (stepTermMove c a T Ω R Λ u y))).symm.trans (integral_congr_ae ?_)
  filter_upwards [he] with A hA
  have hm := fluctMagnitude_move (c := c) (T := T) u
    (σ.innerOuterFluct c.hG Λ A (stepTermAout y)) T.g
  have hi := innerOuterFluct_move (c := c) (T := T) u A (stepTermAout y)
  rw [← hi] at hm
  dsimp only [stepRunInner, e]
  rw [stepTermAout_move, hm, stepInnerFluct_move hΛ u hT hl ha hℓ hy hS]
  refine congrArg (_ • ·) ?_
  by_cases h : stepInnerFluct hT y A ∈ fluctDomain c.hG T.g (c.historyTests.stepRadius O n)
  · rw [Set.indicator_of_mem ((fluctDomain_move (c := c) (T := T) u _ _ _).2 h),
      Set.indicator_of_mem h]
    exact stepRunFactor_move hΛ u hT hl ha hℓ hy _ (hA h)
  · rw [Set.indicator_of_notMem (mt (fluctDomain_move (c := c) (T := T) u _ _ _).1 h),
      Set.indicator_of_notMem h]

omit hΛ hl ha hℓ hy

variable (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B)
  (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΩ : T.ContainsBoundaryHull Ω)
  (hc : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R)
  (t' : ENNReal)

/-- The integrand in the original variables of the new term, before the Borel modification,
at a point of both integration domains. -/
theorem stepTermIntegrand_eq_stepRun (hr : y ∈ t.stepTermRegular c f T Ω R Λ)
    (ho : stepTermAout y ∈ (fieldStep hT y).outerPreDomain Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y =
      (c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre y)) T.g (stepTermW y) (stepTermOutField y) *
        (fieldStep hT y).regionOuterFactor Λ (c.historyTests.ϑ n) t'
          (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y)) •
        ∫ A, stepRunInner hT y A :=
  StepIdentitySetting.stepTermIntegrand_of_mem (T := T.componentFibre hT f (stepTermFibre y))
    (Ω := Ω) (R := R) (Λ := Λ) (t' := t') (Φ := f.fibreReducedIntegrand c (stepTermFibre y))
    (w := stepTermW y) (Vout := stepTermVout y) (Aout := stepTermAout y) hr ho

include hΛ hl ha hℓ hB hN hΩ hc

/-- **The change of variables near the boundary** (`prop:boundary-change`, `lem:step-term`).
Fix the fields except for the outer variable. Almost everywhere agreement at the old
field is carried to almost every outer variable and then to almost every inner variable. -/
theorem ae_stepTermIntegrand_move (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
    (W : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (he : W ∈ (T.componentFibre hT f φ).regularSet Ω v →
      ∀ᵐ A ∂(volume : Measure (t.label.regionUnitBonds Ω → LieSpace c.hG)).restrict
        (fluctDomain c.hG T.g (c.historyTests.stepRadius O n)),
      StepRunAgrees (c := c) (T := T) a u (φ, v, W, 0) A) :
    ∀ᵐ Y : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace c.hG,
      t.stepTermIntegrand c f T hT Ω R t' Λ (stepTermMove c a T Ω R Λ u (φ,v,W,Y)) =
        t.stepTermIntegrand c f T hT Ω R t' Λ (φ,v,W,Y) := by
  let y₀ : t.stepTermField c f T Ω R Λ := (φ,v,W,0)
  let F := t.stepTermIntegrand c f T hT Ω R t' Λ
  have hoff (z : t.stepTermField c f T Ω R Λ) (h : z ∉ t.stepTermRegular c f T Ω R Λ) :
      F z = 0 := StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet
    (T := T.componentFibre hT f (stepTermFibre z)) (Ω := Ω) (w := stepTermW z)
    (Vout := stepTermVout z) h
  by_cases hw : W ∈ (T.componentFibre hT f φ).regularSet Ω v
  swap
  · refine .of_forall fun Y ↦ ?_
    let y : t.stepTermField c f T Ω R Λ := (φ,v,W,Y)
    have h : y ∉ t.stepTermRegular c f T Ω R Λ := hw
    exact (hoff _ (mt (stepTermRegular_move c a T hΛ u y hT hl ha).1 h)).trans (hoff y h).symm
  let test := fun z : t.stepTermField c f T Ω R Λ ↦
    c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω) (stepOldField z 0)
  have hz (z : t.stepTermField c f T Ω R Λ) (h : test z = 0) : F z = 0 :=
    StepIdentitySetting.stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero
      (T := T.componentFibre hT f (stepTermFibre z)) (Ω := Ω) (w := stepTermW z)
      (Vout := stepTermVout z) h
  by_cases hp : test y₀ = 0
  · refine .of_forall fun Y ↦ ?_
    let y : t.stepTermField c f T Ω R Λ := (φ,v,W,Y)
    have h : test y = 0 := hp
    have h' := plaquetteTestProduct_stepOldField_move hΛ u hT hl ha hℓ (y := y) hw
    exact (hz _ (h'.trans h)).trans (hz y h).symm
  have hs := stepRunHyp hT hN hΩ (y := y₀) hw hp
  have hbh := T.boundaryChangeHolds hB
  have h₁ := ae_restrict_of_ae (s := boundaryDomain T.g)
    ((ae_restrict_iff' (measurableSet_fluctDomain _ _)).1 (he hw))
  have h₂ := (ae_restrict_iff' (hbh.isOpen_outerPreDomain hs Λ).measurableSet).1
    (hbh.ae_outerField hs hc h₁)
  refine h₂.mono fun Y hY ↦ ?_
  let y : t.stepTermField c f T Ω R Λ := (φ,v,W,Y)
  let z := stepTermMove c a T Ω R Λ u y
  have hy : y ∈ t.stepTermRegular c f T Ω R Λ := hw
  have hreg := (stepTermRegular_move c a T hΛ u y hT hl ha).2 hy
  have hS : (fieldStep hT y).Hyp B O := hs
  have hS' := stepRunHyp hT hN hΩ hreg
    ((plaquetteTestProduct_stepOldField_move hΛ u hT hl ha hℓ hy).trans_ne hp)
  have hiff := outerPreDomain_move hΛ u hT hl ha hℓ hy hS
  by_cases ho : stepTermAout y ∈ (fieldStep hT y).outerPreDomain Λ
  swap
  · have hzero (x : t.stepTermField c f T Ω R Λ)
        (h : stepTermAout x ∉ (fieldStep hT x).outerPreDomain Λ) : F x = 0 :=
      StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain
        (T := T.componentFibre hT f (stepTermFibre x)) (Ω := Ω) (R := R) (Λ := Λ)
        (w := stepTermW x) (Vout := stepTermVout x) (Aout := stepTermAout x) h
    exact (hzero z (mt hiff.mp ho)).trans (hzero y ho).symm
  have hi : ∀ᵐ A, stepInnerFluct hT y A ∈ fluctDomain c.hG T.g (c.historyTests.stepRadius O n) →
      StepRunAgrees a u y (stepInnerFluct hT y A) := by
    refine ((ae_restrict_iff' (isOpen_boundaryDomain T.g).measurableSet).1 (hY ho)).mono
      fun A hA hd ↦ ?_
    exact hA (hs.fluctDomain_subset_boundaryDomain
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.1
        hd).1) hd
  refine (stepTermIntegrand_eq_stepRun hT t' hreg (hiff.2 ho)).trans (Eq.trans ?_
    (stepTermIntegrand_eq_stepRun hT t' hy ho).symm)
  exact congrArg₂ (fun x : ℝ ↦ fun b : ℂ ↦ x • b)
    (congrArg₂ (· * ·) (stepOuterWeight_move c a T hΛ u y hT hl ha hℓ hy)
      (regionOuterFactor_move hΛ u hT hl ha hℓ hy hS hB hc ho t' hS'))
    (regionInnerIntegral_move hΛ u hT hl ha hℓ hy hS hi)

/-- **Almost-everywhere invariance of the new integrand** (`lem:step-term`).
The changes of variables transfer the exceptional set of the old integrand itself,
so this statement needs no integrability or boundedness hypothesis. -/
theorem isAEInvariant_newStepTerm (hi : a.IsAEInvariant t.integrand) :
    (stepTermGaugeAction c a T hΛ hT t').IsAEInvariant
      (t.newStepTerm c f T hT Ω R t' Λ).integrand := by
  intro w
  let F := t.stepTermIntegrand c f T hT Ω R t' Λ
  by_cases hm : Measurable F
  swap
  · exact .of_forall fun y ↦ (integrand_newStepTerm_of_not_measurable hm _).trans
      (integrand_newStepTerm_of_not_measurable hm y).symm
  let v : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G := w
  let M := stepTermMove c a T Ω R Λ v
  have hfield (z : t.stepTermField c f T Ω R Λ) :
      (stepTermGaugeAction c a T hΛ hT t').fieldAct w z = M z :=
    fieldAct_stepTermGaugeAction c a T hΛ v z hT t'
  have hM : Measurable M := by
    rw [← funext hfield]
    exact ((stepTermGaugeAction c a T hΛ hT t').measurePreserving_fieldAct w).measurable
  have hs : MeasurableSet {z | F (M z) = F z} := measurableSet_eq_fun (hm.comp hM) hm
  have he : ∀ᵐ z ∂t.stepTermMeasure c f T Ω R Λ, F (M z) = F z := by
    let w₀ : t.label.gaugeGroup G := ⟨v.1, Label.gaugeGroup_step_le _ _ v.2⟩
    refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
    filter_upwards [ae_fibreReducedIntegrand_stepField c a T hT hi w₀ Ω] with φ hφ
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hs)).2 ?_
    filter_upwards [hφ] with V hV
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left (measurable_prodMk_left hs))).2 ?_
    have hreg := ((T.componentFibre hT f φ).isStepReferenceFamily Ω V).measurableSet
    filter_upwards [(ae_restrict_iff' hreg).1 hV] with W hW
    exact ae_stepTermIntegrand_move hΛ v hT hl ha hℓ hB hN hΩ hc t' φ V W hW
  refine he.mono fun z hz ↦ ?_
  rw [hfield z]
  exact (integrand_newStepTerm_of_measurable hm (M z)).trans
    (hz.trans (integrand_newStepTerm_of_measurable hm z).symm)

omit ha in
/-- The same action serves for the integrand carrying `W`. The quotient is taken only
after the two integrands have been transformed (`eq:carried-step`). -/
theorem isRunInvariant_newStepTerm {W : t.Field → ℂ} (hW : Measurable W)
    (hi : a.IsRunInvariant W) :
    (stepTermGaugeAction c a T hΛ hT t').IsRunInvariant
      ((t.newStepTerm c f T hT Ω R t' Λ).divIntegrand
        (t.newStepIntegrandMul c f T hT Ω R t' Λ W)) := by
  have hu := isAEInvariant_newStepTerm hΛ hT hl hi.stateCovariant hℓ hB hN hΩ hc t' hi.integrand
  have hi' : (a.mulIntegrand W hW).IsAEInvariant (t.mulIntegrand W hW).integrand :=
    hi.integrand_mul
  have hu' := isAEInvariant_newStepTerm (t := t.mulIntegrand W hW) (c := c)
    (f := f.mulIntegrand W hW) (T := T) (a := a.mulIntegrand W hW)
    (Ω := Ω) (R := R) (Λ := Λ) hΛ hT (hl.mulIntegrand W hW)
    (hi.stateCovariant.mulIntegrand hW) hℓ hB hN hΩ hc t' hi'
  have he : (stepTermGaugeAction c a T hΛ hT t').IsAEInvariant
      (t.newStepIntegrandMul c f T hT Ω R t' Λ W) := by
    have e := funext (t.integrand_newStepTerm_mulIntegrand c f T hT Ω R t' Λ W hW)
    rw [← e]
    exact hu'
  exact ⟨stateCovariant_stepTermGaugeAction c a T hΛ hT t' hl hi.stateCovariant, hu,
    hu.comp₂ he (fun z z' ↦ z * (z' / z))⟩

end CoreTerm

namespace Density

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The step `T` keeps the gauge invariance of a term** (Core, `lem:step-term` with its proof,
"The identity of the step", and the proof of `lem:stage-invariance`(ii), "For a step at scale
`i + 1`"; [WL] `prop:step-identity`, `eq:carried-step`): if a term of `ϱ` has an action of the group
of its label on its fields with which its state transforms, and for which its integrand, and the
integrand times a factor `W`, are invariant at almost every field, then every new term which the
step makes of it has such an action of the group of the new label, in the component form which the
step makes, with the factor `⟨W⟩` which the step carries.

The hypotheses are those of the Core which concern one term and one region `Ω_{n+1}`: the numbers
satisfy the hypotheses of `prop:boundary-change` (`hB`, `hN`), `ϑ_n ≤ (π/2) C₁₂ ε_n` (`hϑ`), and the
support of the new sequence contains `Λ_n ∩ Ω₁^∼` (`hΩ`); the label is separated (`hℓ`,
`lem:labels-separated`), and the state off the Haar block reads the fields of the components (`hl`,
`def:density`(iv)).  The first four are clauses of `CoreTerm.StepFactorHyp`, whose other clause,
that `Φ` is bounded, is not asked. The proof keeps the indicator of the fluctuation domain
inside the integral, so it also works without `hϑ`. -/
theorem exists_isRunInvariant_stepComponentForm_proof (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
    {B : BoundaryChangeConstants}
    (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (σ.setting p.1).ε)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hΩ : (σ.setting p.1).ContainsBoundaryHull p.2.region)
    (hℓ : (ϱ.term p.1).label.Separated) (hl : (σ.componentForm p.1).StateLocal)
    (hW : Measurable (W p.1)) {a : (σ.componentForm p.1).GaugeAction}
    (ha : a.IsRunInvariant (W p.1)) :
    ∃ b : (stepComponentForm σ p).GaugeAction, b.IsRunInvariant (stepFactor W σ p) := by
  have hc := p.2.choice.newΛ_subset_cascadeStart
  rw [p.2.newΛ_choice] at hc
  exact ⟨_, CoreTerm.isRunInvariant_newStepTerm (T := σ.setting p.1) p.2.newΛ_choice.le
    (σ.hasReferenceFamilies p.1) hl hℓ hB hN hΩ hc σ.threshold hW ha⟩

end Density

end CoreLean.WilsonLoop
