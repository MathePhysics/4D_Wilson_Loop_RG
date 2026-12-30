module

public import CoreLean.WilsonLoop.Core.StepRunAction
public import CoreLean.WilsonLoop.Core.StepRunActionTests
public import CoreLean.WilsonLoop.Core.ChangeTermsComplex
public import CoreLean.WilsonLoop.Core.LabelBoundaryCovariance
public import CoreLean.WilsonLoop.Core.LocalisedBackgroundStep
public import CoreLean.WilsonLoop.Core.StepTermWeight
public import CoreLean.WilsonLoop.Core.StepInnerHistory
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant

/-!
# Gauge covariance of the boundary change — `prop:boundary-change`

The boundary field of the fibre transforms at the initial end of each bond. Thus the
change of variables commutes with the adjoint rotations and its derivative is conjugated.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup HistoryTests

/-- A linear change of coordinates conjugating two maps preserves their Jacobian determinant.
This also holds for the zero derivative assigned at a point of non-differentiability. -/
theorem det_fderiv_of_semiconj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] E) {F F' : E → E} (h : ∀ x, F' (e x) = e (F x))
    (x : E) : (fderiv ℝ F' (e x)).det = (fderiv ℝ F x).det := by
  let v := e.toContinuousLinearEquiv
  have h' : F' = v ∘ F ∘ v.symm := by
    funext z
    obtain ⟨z,rfl⟩ := v.surjective z
    rw [Function.comp_apply, Function.comp_apply, v.symm_apply_apply]
    exact h z
  refine LinearMap.det_eq_of_semiconj (B := (fderiv ℝ F x).toLinearMap)
    (B' := (fderiv ℝ F' (e x)).toLinearMap) e fun z ↦ ?_
  change v (fderiv ℝ F x z) = fderiv ℝ F' (v x) (v z)
  rw [h', ContinuousLinearEquiv.fderiv_comp_comp_symm_apply, v.symm_apply_apply, v.symm_apply_apply]

/-- The single bond map of `prop:boundary-change` commutes with conjugation of both
the fluctuation and the boundary field. -/
theorem boundaryBondMap_ad {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {β : Type*} {H H' : β → LieSpace hG} {b : β} (v : G.carrier)
    (he : H' b = LieSpace.adIsometry hG v.2 (H b)) (g ϑ : ℝ) (Sb Tb : Set β)
    (X : LieSpace hG) :
    boundaryBondMap g ϑ Sb Tb H' b (LieSpace.adIsometry hG v.2 X) =
      LieSpace.adIsometry hG v.2 (boundaryBondMap g ϑ Sb Tb H b X) := by
  by_cases hb : b ∈ Sb
  · rw [boundaryBondMap_of_mem hb, boundaryBondMap_of_mem hb, he]
    have hw : boundaryWeight g ϑ Tb b (LieSpace.adIsometry hG v.2 X) =
        boundaryWeight g ϑ Tb b X := by
      simp only [boundaryWeight, boundaryRho_adIsometry]
    rw [hw, boundaryShift, boundaryShift, map_smul, ← map_smul, ← map_smul, ← map_neg,
      LieSpace.psi, LieSpace.psi, LieSpace.val_adIsometry, LieSpace.val_adIsometry,
      ← Ad_psi, LieSpace.proj_Ad]
  · rw [boundaryBondMap_of_notMem hb, boundaryBondMap_of_notMem hb]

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


include hΛ hl ha hℓ hy in
theorem background_fieldStep_move :
    (fieldStep hT (stepTermMove c a T Ω R Λ u y)).background =
      (fieldStep hT y).background.gauge u.1 := by
  have hz := (stepTermRegular_move c a T hΛ u y hT hl ha).2 hy
  have h (z : t.stepTermField c f T Ω R Λ) (h : z ∈ t.stepTermRegular c f T Ω R Λ) :
      (fieldStep hT z).background =
        c.historyTests.stepMinimiserAt t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre z)) (stepTermW z) (stepTermOutField z) :=
    (T.componentFibre hT f (stepTermFibre z)).background_fibreStep (σ := .ofCascade Ω R Λ)
      (w := stepTermW z) (Vout := stepTermVout z) h
  rw [h _ hz, h _ hy]
  exact stepMinimiserAt_move c a T hΛ u y hT hl ha hℓ hy

include hΛ hl ha hℓ hy hS

/-- The boundary field of the fibre transforms by conjugation at the initial end
(`lem:boundary-covariance`(i)). The mixed data are regular by the localised background theorem. -/
theorem boundaryField_move (b : Fin 4 × Site (C.cellNum n)) :
    (fieldStep hT (stepTermMove c a T Ω R Λ u y)).boundaryField b =
      LieSpace.adIsometry c.hG (t.label.latticeGauge u.1 b.2).2
        ((fieldStep hT y).boundaryField b) := by
  let P := T.minimiserSetting.boundaryParams
  let ℓ := t.label.step (.ofCascade Ω R Λ) T.hLR
  change ℓ.stepBoundaryFieldLie P n hk (fieldStep hT (stepTermMove c a T Ω R Λ u y)).background b =
    LieSpace.adIsometry c.hG (t.label.latticeGauge u.1 b.2).2
      (ℓ.stepBoundaryFieldLie P n hk (fieldStep hT y).background b)
  rw [background_fieldStep_move hΛ u hT hl ha hℓ hy]
  by_cases hb : b ∈ ℓ.stepBoundaryBonds n hk
  swap
  · rw [Label.stepBoundaryFieldLie_of_notMem hb, Label.stepBoundaryFieldLie_of_notMem hb, map_zero]
  have hM := T.minimiserSetting.minimiserHyp_boundarySeq ℓ (n := n) (hnk := hk) le_rfl
    (P := P) rfl
  have hreg : IsRegularData P.hr (ℓ.boundarySeq P n hk) (ℓ.boundaryRegion n)
      (ℓ.boundaryData P n hk (fieldStep hT y).background) P.a₁v :=
    (fieldStep hT y).isRegularData_mixedData T.minimiserSetting T.isOldTestsConstants
      hS.toLocalisedBackgroundHyp
  have he := Label.stepBoundaryField_gauge (F := (fieldStep hT y).background)
    (σ := .ofCascade Ω R Λ) (hLR := T.hLR)
    (P := P) hM.two_mul_L_le hM.containsLayerBlocks hM.containsΩOneBonds hM.minimalOrbit
    c.minimiser.a₁v_pos.le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst
    hreg u.1 (μ := b.1) (x := (C.cells n hk.le).centre b.2) hb
  exact (congrArg (LieSpace.proj P.hG) he).trans (LieSpace.proj_Ad (u.1
    ((C.cells n hk.le).centre b.2)).2 _)

/-- The change of variables near the boundary intertwines the rotations on the full set
of fluctuation bonds (`prop:boundary-change`). -/
theorem change_move (A : t.label.regionUnitBonds Ω → LieSpace c.hG) :
    (fieldStep hT (stepTermMove c a T Ω R Λ u y)).change
        (stepRunAd c T u (t.label.regionUnitBonds Ω) A) =
      stepRunAd c T u (t.label.regionUnitBonds Ω) ((fieldStep hT y).change A) := by
  funext b
  rw [BoundaryChangeStep.change_eq_boundaryChange, BoundaryChangeStep.change_eq_boundaryChange]
  exact boundaryBondMap_ad (H := fun d ↦ (fieldStep hT y).boundaryField
      (C.bondOfUnitBond n hk (t.label.regionUnitBonds Ω) d))
    (H' := fun d ↦ (fieldStep hT (stepTermMove c a T Ω R Λ u y)).boundaryField
      (C.bondOfUnitBond n hk (t.label.regionUnitBonds Ω) d)) (b := b)
    (stepUnitGauge c T u b.1.2) (boundaryField_move hΛ u hT hl ha hℓ hy hS _) _ _ _ _ _

omit hΛ hl ha hℓ hy hS in
theorem norm_val_stepRunAd {D : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))}
    (A : D → LieSpace c.hG) (b : D) :
    ‖LieSpace.val (stepRunAd c T u D A b)‖ = ‖LieSpace.val (A b)‖ := by
  rw [stepRunAd, lieAd_apply, LieSpace.val_adIsometry, G.opNorm_Ad (stepUnitGauge c T u b.1.2).2]

omit hΛ hl ha hℓ hy hS in
theorem fluctDomain_move {D : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))}
    (A : D → LieSpace c.hG) (g r : ℝ) :
    stepRunAd c T u D A ∈ fluctDomain c.hG g r ↔ A ∈ fluctDomain c.hG g r := by
  simp only [mem_fluctDomain, norm_val_stepRunAd]

omit hΛ hl ha hℓ hy hS in
theorem fluctMagnitude_move {D : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))}
    (A : D → LieSpace c.hG) (g : ℝ) :
    fluctMagnitude g (C.fluctOnBonds n hk D (stepRunAd c T u D A)) =
      fluctMagnitude g (C.fluctOnBonds n hk D A) := by
  funext b
  by_cases hb : C.unitBond n hk b ∈ D
  · rw [fluctMagnitude, fluctMagnitude, Scales.fluctOnBonds_of_mem _ hb,
      Scales.fluctOnBonds_of_mem _ hb, norm_val_stepRunAd]
  · rw [fluctMagnitude, fluctMagnitude, Scales.fluctOnBonds_of_notMem _ hb,
      Scales.fluctOnBonds_of_notMem _ hb]

omit hΛ hl ha hℓ hy hS in
theorem extendFluct_move {D D' : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))}
    (h : D ⊆ D') (A : D → LieSpace c.hG) :
    extendFluct c.hG h (stepRunAd c T u D A) = stepRunAd c T u D' (extendFluct c.hG h A) := by
  funext b
  by_cases hb : b.1 ∈ D
  · rw [extendFluct_apply_of_mem h _ hb, stepRunAd, stepRunAd, lieAd_apply, lieAd_apply,
      extendFluct_apply_of_mem h _ hb]
  · rw [extendFluct_apply_of_notMem h _ hb, stepRunAd, lieAd_apply,
      extendFluct_apply_of_notMem h _ hb, map_zero]

omit hΛ hl ha hℓ hy hS in
theorem innerOuterFluct_move
    (X : (Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace c.hG)
    (Y : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace c.hG) :
    (Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct c.hG Λ
      (stepRunAd c T u _ X) (stepRunAd c T u _ Y) =
    stepRunAd c T u _ ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct c.hG Λ X Y) := by
  rw [Label.StepChoice.innerOuterFluct, Label.StepChoice.innerOuterFluct,
    extendFluct_move, extendFluct_move, map_add]

theorem preDomain_move (A : t.label.regionUnitBonds Ω → LieSpace c.hG) :
    stepRunAd c T u _ A ∈ (fieldStep hT (stepTermMove c a T Ω R Λ u y)).preDomain ↔
      A ∈ (fieldStep hT y).preDomain := by
  have he (z : t.stepTermField c f T Ω R Λ) (X : t.label.regionUnitBonds Ω → LieSpace c.hG) :
      X ∈ (fieldStep hT z).preDomain ↔ (∀ b, T.g * ‖LieSpace.val (X b)‖ < 1 / 64) ∧
        ∀ b, T.g * ‖LieSpace.val ((fieldStep hT z).change X b)‖ < 1 / 160 := by
    rw [BoundaryChangeStep.preDomain, stepPreDomain_eq]
    rfl
  rw [he, he]
  refine and_congr (forall_congr' fun b ↦ ?_) (forall_congr' fun b ↦ ?_)
  · rw [norm_val_stepRunAd]
  · have h := congrFun (change_move hΛ u hT hl ha hℓ hy hS A) b
    exact iff_of_eq (congrArg (fun r : ℝ ↦ T.g * r < 1 / 160)
      ((congrArg (fun x : LieSpace c.hG ↦ ‖LieSpace.val x‖) h).trans
        (norm_val_stepRunAd u _ b)))

omit hΛ hl ha hℓ hy hS in
theorem stepTermAout_move :
    stepTermAout (stepTermMove c a T Ω R Λ u y) = stepRunAd c T u _ (stepTermAout y) := rfl

theorem outerPreDomain_move :
    stepTermAout (stepTermMove c a T Ω R Λ u y) ∈
      (fieldStep hT (stepTermMove c a T Ω R Λ u y)).outerPreDomain Λ ↔
        stepTermAout y ∈ (fieldStep hT y).outerPreDomain Λ := by
  rw [stepTermAout_move, BoundaryChangeStep.outerPreDomain, Set.mem_preimage,
    BoundaryChangeStep.outerPreDomain, Set.mem_preimage]
  erw [extendFluct_move, preDomain_move hΛ u hT hl ha hℓ hy hS]
  rfl

theorem outerField_move :
    (fieldStep hT (stepTermMove c a T Ω R Λ u y)).outerField Λ
        (stepTermAout (stepTermMove c a T Ω R Λ u y)) =
      stepRunAd c T u _ ((fieldStep hT y).outerField Λ (stepTermAout y)) := by
  let h := (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ
  have he := (congrArg (fieldStep hT (stepTermMove c a T Ω R Λ u y)).change
    (extendFluct_move u h (stepTermAout y))).trans
      (change_move hΛ u hT hl ha hℓ hy hS _)
  funext b
  exact congrFun he (bondInclusion h b)

theorem stepInnerFluct_move
    (A : (Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace c.hG) :
    stepInnerFluct hT (stepTermMove c a T Ω R Λ u y) (stepRunAd c T u _ A) =
      stepRunAd c T u _ (stepInnerFluct hT y A) := by
  refine Eq.trans ?_ (innerOuterFluct_move u A ((fieldStep hT y).outerField Λ (stepTermAout y)))
  exact congrArg ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct c.hG Λ
    (stepRunAd c T u _ A)) (outerField_move hΛ u hT hl ha hℓ hy hS)

omit hΛ hl ha hℓ hy hS in
theorem stepRunHyp (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΩ : T.ContainsBoundaryHull Ω) (hy' : y ∈ t.stepTermRegular c f T Ω R Λ)
    (hp : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
      (stepOldField y 0) ≠ 0) : (fieldStep hT y).Hyp B O := by
  let S := T.componentFibre hT f (stepTermFibre y)
  exact S.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (w := stepTermW y)
    (Vout := stepTermVout y) (S.boundaryChangeParams hN _
      ((S.containsBoundaryHull_iff_stepOuter_subset _).2
        ((T.containsBoundaryHull_iff_stepOuter_subset _).1 hΩ))) hy' hp

include hT in
omit hS in
theorem stepOldField_move (A : t.label.regionUnitBonds Ω → LieSpace c.hG) :
    stepOldField (stepTermMove c a T Ω R Λ u y) (stepRunAd c T u _ A) =
      (stepOldField y A).gauge (fun z ↦ u.1 ((C.cells n hk.le).centre z)) :=
  stepField_move c a T hΛ u y hT A hl ha hℓ hy

include hT in
omit hS in
theorem plaquetteTestProduct_stepOldField_move :
    c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
        (stepOldField (stepTermMove c a T Ω R Λ u y) 0) =
      c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω) (stepOldField y 0) := by
  have he := stepOldField_move hΛ u hT hl ha hℓ hy 0
  rw [map_zero] at he
  rw [he, plaquetteTestProduct_gauge]

variable (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B)
  (hc : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R)
  (ho : stepTermAout y ∈ (fieldStep hT y).outerPreDomain Λ)

include hB hc ho

omit hΛ hl ha hℓ in
/-- Read the local deviation product as the original deviation product at zero inner
field by `prop:boundary-change`(iii). -/
theorem localDeviationProduct_stepOldField
    (hd : (fieldStep hT y).outerField Λ (stepTermAout y) ∈
      fluctDomain c.hG T.g (c.historyTests.stepRadius O n)) :
    let S := fieldStep hT y
    localDeviationProduct hk c.historyTests.κs (c.historyTests.ϑ n) T.g
        (C.fluctOnBonds n hk _ (stepTermAout y)) S.localisedField S.referenceField S.testCubes =
      c.historyTests.deviationTestProduct n hk
        (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newS
          (stepOldField y (stepInnerFluct hT y 0)) := by
  let σ := Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ
  let X := extendFluct c.hG (σ.outerBonds_subset_stepUnitBonds Λ) (stepTermAout y)
  have he : (fieldStep hT y).change X = stepInnerFluct hT y 0 := by
    refine ((fieldStep hT y).change_extendFluct_outer hc (stepTermAout y)).trans ?_
    exact (σ.innerOuterFluct_zero_left ((fieldStep hT y).outerField Λ (stepTermAout y))).symm
  have hi : stepInnerFluct hT y 0 ∈ fluctDomain c.hG T.g (c.historyTests.stepRadius O n) :=
    σ.innerOuterFluct_mem_fluctDomain_iff.2
      ⟨zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n), hd⟩
  have hf : (fieldStep hT y).IsStepField
      ((fieldStep hT y).fluct ((fieldStep hT y).change X))
        (stepOldField y (stepInnerFluct hT y 0)) := by
    rw [he]
    exact (T.componentFibre hT f (stepTermFibre y)).stepField_isStepField σ
      (w := stepTermW y) (Vout := stepTermVout y) hy hi
  refine Eq.trans ?_ ((T.boundaryChangeHolds hB).deviationTestProduct_eq hS
    (A' := X) ho hf).symm
  have e : (fieldStep hT y).fluct X = C.fluctOnBonds n hk _ (stepTermAout y) :=
    Scales.fluctOnBonds_extendFluct _ _
  rw [e]
  rfl

/-- The outer factor of the new term, including the determinant of the boundary change
and the local deviation tests, is invariant (`prop:boundary-change`, `lem:step-term`). -/
theorem regionOuterFactor_move (t' : ENNReal)
    (hS' : (fieldStep hT (stepTermMove c a T Ω R Λ u y)).Hyp B O) :
    let z := stepTermMove c a T Ω R Λ u y
    (fieldStep hT z).regionOuterFactor Λ (c.historyTests.ϑ n) t'
        (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout z) =
      (fieldStep hT y).regionOuterFactor Λ (c.historyTests.ϑ n) t'
        (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) := by
  let z := stepTermMove c a T Ω R Λ u y
  let S := fieldStep hT y
  let S' := fieldStep hT z
  let σ := Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ
  let d : Set (σ.outerBonds Λ → LieSpace c.hG) :=
    fluctDomain c.hG T.g (c.historyTests.stepRadius O n)
  let Y := stepTermAout y
  let Z := stepTermAout z
  let ext := extendFluct c.hG (σ.outerBonds_subset_stepUnitBonds Λ)
  have hdet : (fderiv ℝ S'.change (ext Z)).det = (fderiv ℝ S.change (ext Y)).det := by
    have he : ext Z = stepRunAd c T u _ (ext Y) := extendFluct_move u _ _
    rw [he]
    have h := @det_fderiv_of_semiconj (t.label.regionUnitBonds Ω → LieSpace c.hG)
      inferInstance inferInstance inferInstance (stepRunAd c T u (t.label.regionUnitBonds Ω))
      (fieldStep hT y).change (fieldStep hT (stepTermMove c a T Ω R Λ u y)).change
    have e := change_move hΛ u hT hl ha hℓ hy hS
    exact h e (ext Y)
  have hiff : S'.outerField Λ Z ∈ d ↔ S.outerField Λ Y ∈ d := by
    have he := outerField_move hΛ u hT hl ha hℓ hy hS
    change S'.outerField Λ Z = stepRunAd c T u _ (S.outerField Λ Y) at he
    rw [he]
    exact fluctDomain_move u _ _ _
  let X := (t.label.regionInnerCubes Ω \ R) \ CubeGrid.refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ
  let t₀ := c.historyTests.ϑ n
  change |(fderiv ℝ S'.change (ext Z)).det| *
      S'.regionChangeWeight t₀ t' X R Λ (C.fluctOnBonds n hk _ Z) *
      d.indicator (fun _ ↦ (1 : ℝ)) (S'.outerField Λ Z) =
    |(fderiv ℝ S.change (ext Y)).det| *
      S.regionChangeWeight t₀ t' X R Λ (C.fluctOnBonds n hk _ Y) *
      d.indicator (fun _ ↦ (1 : ℝ)) (S.outerField Λ Y)
  by_cases hd : S.outerField Λ Y ∈ d
  swap
  · rw [Set.indicator_of_notMem (mt hiff.mp hd), Set.indicator_of_notMem hd, mul_zero, mul_zero]
  rw [Set.indicator_of_mem (hiff.mpr hd), Set.indicator_of_mem hd, hdet]
  have hmag : fluctMagnitude T.g (C.fluctOnBonds n hk _ Z) =
      fluctMagnitude T.g (C.fluctOnBonds n hk _ Y) := fluctMagnitude_move (c := c) (T := T) u Y T.g
  have hdev : localDeviationProduct hk c.historyTests.κs t₀ T.g (C.fluctOnBonds n hk _ Z)
      S'.localisedField S'.referenceField S'.testCubes =
      localDeviationProduct hk c.historyTests.κs t₀ T.g (C.fluctOnBonds n hk _ Y)
        S.localisedField S.referenceField S.testCubes := by
    have hz := (stepTermRegular_move c a T hΛ u y hT hl ha).2 hy
    have ho' := (outerPreDomain_move hΛ u hT hl ha hℓ hy hS).2 ho
    refine (localDeviationProduct_stepOldField hT hz hS' hB hc ho' (hiff.mpr hd)).trans
      (Eq.trans ?_ (localDeviationProduct_stepOldField hT hy hS hB hc ho hd).symm)
    have he := stepInnerFluct_move hΛ u hT hl ha hℓ hy hS 0
    rw [map_zero] at he
    rw [he, stepOldField_move hΛ u hT hl ha hℓ hy]
    exact deviationTestProduct_gauge T.minimiserSetting u.2 _
  let weight (m : Fin 4 × Site (C.cellNum n) → ENNReal) (p : ℝ) :=
    C.regionIndicator hk Ω R t' Λ m *
      (fluctPassProduct hk t₀ m X * fluctFailProduct hk t₀ m R * p)
  exact congrArg (fun b ↦ |(fderiv ℝ S.change (ext Y)).det| * b * (1 : ℝ))
    (congrArg₂ weight hmag hdev)

end CoreTerm

end CoreLean.WilsonLoop
