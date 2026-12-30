module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.HistoryFactorGauge

/-!
# Gauge action on the fields of a step — `lem:step-term`, `lem:stage-invariance`(ii)

The variables attached to one component carry the product of the old actions, the two
translations of the exterior Haar variables and the adjoint rotations of the outer variables.
The action on the old integrand is transported to the fluctuation coordinates fibre by fibre.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open MeasureTheory

namespace CoreTerm

open GaugeGroup DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {n : ℕ} {t : CoreTerm C G n} (c : DensityConstants C G) {f : t.ComponentForm}
  (a : f.GaugeAction) {O : OldTestsConstants} {hk : n < C.k}
  (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The action on one variable in the measure of `lem:step-term`. The two ends of a bond
act on a Haar variable. Only the initial end acts on a fluctuation. -/
def stepVarAct (a : f.GaugeAction) (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr
    c.hG c.eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) : ∀ i : t.StepVarIndex Ω R Λ,
      (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G →* Equiv.Perm (t.StepVar c f Ω R Λ i)
  | .inl Y => (a.act Y).comp (Subgroup.inclusion (Label.gaugeGroup_step_le _ _))
  | .inr (.inl b) =>
    { toFun := fun u ↦ (Equiv.mulLeft (t.label.latticeGauge u.1 b.1.2)).trans
        (Equiv.mulRight (t.label.latticeGauge u.1 (b.1.2 + unit _ b.1.1))⁻¹)
      map_one' := by
        apply Equiv.ext
        intro x
        change (1 : G.carrier) * x * 1⁻¹ = x
        simp
      map_mul' := by
        intro u v
        apply Equiv.ext
        intro x
        let y := b.1.2 + unit _ b.1.1
        let U := t.label.latticeGauge u.1
        let V := t.label.latticeGauge v.1
        change U b.1.2 * V b.1.2 * x * (U y * V y)⁻¹ =
          U b.1.2 * (V b.1.2 * x * (V y)⁻¹) * (U y)⁻¹
        simp only [mul_inv_rev, mul_assoc] }
  | .inr (.inr b) =>
    { toFun := fun u ↦ (LieSpace.adHom c.hG
        (t.label.latticeGauge u.1 ((C.unitBond n hk).symm b).2)).toEquiv
      map_one' := by
        change (LieSpace.adHom c.hG 1).toEquiv = _
        rw [map_one]
        rfl
      map_mul' := by
        intro u v
        let y := ((C.unitBond n hk).symm b).2
        change (LieSpace.adHom c.hG (t.label.latticeGauge u.1 y *
          t.label.latticeGauge v.1 y)).toEquiv = _
        rw [map_mul]
        rfl }

omit [NeZero N] [CompactSpace G.carrier] in
theorem measurable_adHom_apply (hG : G.LieInput) {α : Type*} [MeasurableSpace α]
    {v : α → G.carrier} {A : α → LieSpace hG} (hv : Measurable v) (hA : Measurable A) :
    Measurable fun x ↦ LieSpace.adHom hG (v x) (A x) := by
  have e (x : α) : LieSpace.adHom hG (v x) (A x) =
      LieSpace.proj hG (Ad (v x) (LieSpace.val (A x))) := by
    rw [LieSpace.adHom_apply, ← LieSpace.val_adIsometry (v x).2, LieSpace.proj_val]
  simp_rw [e]
  refine (LieSpace.proj hG).continuous_of_finiteDimensional.measurable.comp ?_
  have h₁ : Measurable fun x ↦ ((v x).1 : Matrix (Fin N) (Fin N) ℂ) :=
    (Units.continuous_val.comp continuous_subtype_val).measurable.comp hv
  have h₂ : Measurable fun x ↦ (((v x).1)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val :=
    (Units.continuous_val.comp (continuous_subtype_val.inv)).measurable.comp hv
  exact (h₁.mul (LieSpace.continuous_val.measurable.comp hA)).mul h₂

theorem measurable_stepVarAct : ∀ i : t.StepVarIndex Ω R Λ,
    Measurable fun p : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G ×
      t.StepVar c f Ω R Λ i ↦ stepVarAct c a T Ω R Λ i p.1 p.2
  | .inl Y => (a.measurable_act Y).comp
      ((show Measurable fun p : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G × f.Φ Y ↦
        (⟨p.1.1, Label.gaugeGroup_step_le _ _ p.1.2⟩ : t.label.gaugeGroup G) from
          Measurable.subtype_mk (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd)
  | .inr (.inl b) => by
    have ev (x : Site (C.cellNum n)) :
        Measurable fun p : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G × G.carrier ↦
          t.label.latticeGauge p.1.1 x :=
      (measurable_pi_apply ((C.cells n hk.le).centre x)).comp
        (measurable_subtype_coe.comp measurable_fst)
    exact ((ev b.1.2).mul measurable_snd).mul (ev (b.1.2 + unit _ b.1.1)).inv
  | .inr (.inr b) => by
    have ev : Measurable fun p : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G ×
        LieSpace c.hG ↦ t.label.latticeGauge p.1.1 ((C.unitBond n hk).symm b).2 :=
      (measurable_pi_apply ((C.cells n hk.le).centre ((C.unitBond n hk).symm b).2)).comp
        (measurable_subtype_coe.comp measurable_fst)
    exact measurable_adHom_apply c.hG ev measurable_snd

theorem measurePreserving_stepVarAct (i : t.StepVarIndex Ω R Λ)
    (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) :
    MeasurePreserving (stepVarAct c a T Ω R Λ i u) (t.stepVarMeasure c f Ω R Λ i)
      (t.stepVarMeasure c f Ω R Λ i) := by
  rcases i with Y | (b | b)
  · exact a.measurePreserving_act Y ⟨u.1, Label.gaugeGroup_step_le _ _ u.2⟩
  · exact (measurePreserving_mul_right (haar G)
      (t.label.latticeGauge u.1 (b.1.2 + unit _ b.1.1))⁻¹).comp
        (measurePreserving_mul_left (haar G) (t.label.latticeGauge u.1 b.1.2))
  · exact (LieSpace.adHom c.hG (t.label.latticeGauge u.1
      ((C.unitBond n hk).symm b).2)).measurePreserving

/-- The product action on a component of the new label (`lem:stage-invariance`(ii)). -/
def stepComponentAct (a : f.GaugeAction) (T : c.historyTests.StepIdentitySetting O c.minimiser
    c.hr c.hG c.eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx)
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G →*
      Equiv.Perm (∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i) where
  toFun u := Equiv.piCongrRight fun i ↦ stepVarAct c a T Ω R Λ i.1 u
  map_one' := by
    apply Equiv.ext
    intro x
    funext i
    exact Equiv.congr_fun (map_one (stepVarAct c a T Ω R Λ i.1)) (x i)
  map_mul' u v := by
    apply Equiv.ext
    intro x
    funext i
    exact Equiv.congr_fun (map_mul (stepVarAct c a T Ω R Λ i.1) u v) (x i)

theorem stepComponentAct_of_eq_one (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (hu : ∀ x ∈ siteNbhd ((C.pi (n + 1) hk).unionSites X) (C.L ^ (n + 1)), u.1 x = 1)
    (φ) : stepComponentAct c a T Ω R Λ X u φ = φ := by
  have hL := Nat.pow_le_pow_right C.L_pos n.le_succ
  have he {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X))
      {y} (hy : y ∈ bondEnds b) : t.label.latticeGauge u.1 y = 1 :=
    hu _ (siteNbhd_mono Finset.Subset.rfl hL
      (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hb hy))
  funext ⟨i, hi⟩
  rcases i with Y | (b | b)
  · have hY := (t.stepVarComponent_inl_eq_iff c T Ω R Λ X.2).1 hi
    exact a.act_of_eq_one Y ⟨u.1, Label.gaugeGroup_step_le _ _ u.2⟩
      (fun x hx ↦ hu x (siteNbhd_mono hY hL hx)) (φ ⟨_, hi⟩)
  · have hb := (t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).1 hi
    let x : G.carrier := φ ⟨_, hi⟩
    change t.label.latticeGauge u.1 b.1.2 * x *
      (t.label.latticeGauge u.1 (b.1.2 + unit _ b.1.1))⁻¹ = x
    rw [he hb (Sym2.mem_mk_left _ _), he hb (Sym2.mem_mk_right _ _), inv_one, one_mul, mul_one]
  · have hb := (t.stepVarComponent_inr_inr_eq_iff c T Ω R Λ X.2).1 hi
    change LieSpace.adHom c.hG (t.label.latticeGauge u.1 ((C.unitBond n hk).symm b).2)
      (φ ⟨_, hi⟩) = _
    rw [he hb (Sym2.mem_mk_left _ _), map_one]
    rfl

/-- The simultaneous transformation before grouping variables by component, as in the proof
of `lem:stage-invariance`(ii). -/
def stepTermMove (a : f.GaugeAction) (T : c.historyTests.StepIdentitySetting O c.minimiser
    c.hr c.hG c.eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (y : t.stepTermField c f T Ω R Λ) : t.stepTermField c f T Ω R Λ :=
  (fun Y ↦ a.act Y ⟨u.1, Label.gaugeGroup_step_le _ _ u.2⟩ (y.1 Y),
    t.label.latticeGauge u.1 • y.2.1,
    (t.label.step (.ofCascade Ω R Λ) T.hLR).latticeGauge u.1 • y.2.2.1,
    fun b ↦ LieSpace.adHom c.hG (t.label.latticeGauge u.1 ((C.unitBond n hk).symm b).2)
      (y.2.2.2 b))

variable {Ω R Λ} (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) (y : t.stepTermField c f T Ω R Λ)

theorem stepTermSplit_move :
    t.stepTermSplit c f T hΛ (stepTermMove c a T Ω R Λ u y) =
      ((t.label.step (.ofCascade Ω R Λ) T.hLR).latticeGauge u.1 •
        (t.stepTermSplit c f T hΛ y).1,
      fun X ↦ stepComponentAct c a T Ω R Λ X u ((t.stepTermSplit c f T hΛ y).2 X)) := by
  apply Prod.ext
  · have h {m : ℕ} {B B' : Finset (Fin 4 × Site m)} (e : B = B')
        (v : GaugeTransform G.carrier m) (W : B → G.carrier) :
        MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier) (Finset.equivOfEq e) (v • W) =
          v • MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier) (Finset.equivOfEq e) W := by
      subst e
      rfl
    exact h (Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR).symm _ (stepTermW y)
  · funext X ⟨i, hi⟩
    rcases i with Y | (b | b) <;> rfl

/-- The completed exterior field need only transform off the bonds replaced by the step. -/
theorem stepTermOutField_move :
    stepTermOutField (stepTermMove c a T Ω R Λ u y) ∈
      GField.extensions (C.stepBonds hk Ω) (t.label.latticeGauge u.1 • stepTermOutField y) := by
  refine GField.mem_extensions.2 fun b hb ↦ ?_
  unfold stepTermOutField
  by_cases h : b ∈ t.label.stepOutBonds Ω
  · rw [GField.glue_of_mem h, GaugeTransform.smul_apply, GField.glue_of_mem h]
    rfl
  · rw [GField.glue_of_notMem h, GaugeTransform.smul_apply, GField.glue_of_notMem h]
    exact a.rest_act ⟨u.1, Label.gaugeGroup_step_le _ _ u.2⟩ y.1 b
      (fun h' ↦ h ((Label.mem_stepOutBonds _).2 ⟨h', hb⟩))

theorem stepTermRest_move {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hb : b ∉ (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds) :
    t.stepTermRest c f T hΛ (fun X ↦ stepComponentAct c a T Ω R Λ X u
      ((t.stepTermSplit c f T hΛ y).2 X)) b.1 b.2 =
    ((t.label.step (.ofCascade Ω R Λ) T.hLR).latticeGauge u.1 •
      t.stepTermRest c f T hΛ (t.stepTermSplit c f T hΛ y).2) b.1 b.2 := by
  have e := congrArg Prod.snd (stepTermSplit_move c a T hΛ u y)
  dsimp only at e
  rw [← e, stepTermRest_stepTermSplit, stepTermRest_stepTermSplit]
  rw [Label.haarBonds_step] at hb
  refine (c.historyTests.stepAverage_apply_congr_of_notMem_coarse
    (stepTermOutField_move c a T u y) hb).trans ?_
  exact congrFun (congrFun (stepAverage_gauge c.hr C.toScales n hk (stepTermOutField y)
    u.1) b.1) b.2

variable (hT : T.HasReferenceFamilies) (t' : ENNReal)

/-- The action of the group of the new label on the fields of the new term of
`lem:step-term`. Each component carries the product action on its own variables. -/
def stepTermGaugeAction (a : f.GaugeAction) (T : c.historyTests.StepIdentitySetting O
    c.minimiser c.hr c.hG c.eMc t.label hk)
    (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
    (hT : T.HasReferenceFamilies) (t' : ENNReal) :
    (t.newStepTermComponentForm c f T hΛ hT t').GaugeAction where
  act := stepComponentAct c a T Ω R Λ
  measurable_act X := Measurable.of_eval fun i ↦
    (measurable_stepVarAct c a T Ω R Λ i.1).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  measurePreserving_act X w := measurePreserving_pi
    (fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦ t.stepVarMeasure c f Ω R Λ i)
    (fun i ↦ t.stepVarMeasure c f Ω R Λ i) (fun i ↦ measurePreserving_stepVarAct c a T Ω R Λ i w)
  act_of_eq_one := stepComponentAct_of_eq_one c a T Ω R Λ
  rest_act w φ b hb := by
    obtain ⟨z, hz⟩ := (t.stepTermSplit c f T hΛ).surjective (1, φ)
    have h := stepTermRest_move c a T hΛ w z hb
    rw [hz] at h
    exact h
  weight_act _ _ _ _ := rfl

theorem fieldAct_stepTermGaugeAction :
    (stepTermGaugeAction c a T hΛ hT t').fieldAct u y = stepTermMove c a T Ω R Λ u y := by
  apply (t.stepTermSplit c f T hΛ).injective
  rw [stepTermSplit_move]
  exact (stepTermGaugeAction c a T hΛ hT t').split_fieldAct u y

/-- The state of the new term is covariant (`lem:stage-invariance`(ii)). Below the old
top layer, the old data at the transformed base point may be read at any point of its fibre. -/
theorem stateCovariant_stepTermGaugeAction (hl : f.StateLocal) (ha : a.StateCovariant) :
    (stepTermGaugeAction c a T hΛ hT t').StateCovariant := by
  let old (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G) : t.label.gaugeGroup G :=
    ⟨w.1, Label.gaugeGroup_step_le _ _ w.2⟩
  have he (w : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
      (z : t.stepTermField c f T Ω R Λ) :
      (f.split (t.stepTermBase c f T Ω R Λ (stepTermMove c a T Ω R Λ w z))).2 =
        (f.split (a.fieldAct (old w) (t.stepTermBase c f T Ω R Λ z))).2 := by
    rw [a.split_fieldAct]
    simp only [stepTermBase, split_fibrePoint]
    rfl
  refine ⟨fun w z ↦ ?_, fun w z ↦ ?_, fun w z ↦ ?_⟩
  · have ht := (stepTermGaugeAction c a T hΛ hT t').toBlock_fieldAct w z
    rw [fieldAct_stepTermGaugeAction c a T hΛ w z hT t'] at ht ⊢
    change Set.EqOn (t.stepTermData c f T Ω R Λ (stepTermMove c a T Ω R Λ w z)).toBond
      ((t.stepTermData c f T Ω R Λ z).gauge w.1).toBond
      (t.label.step (.ofCascade Ω R Λ) T.hLR).termDataBonds
    rintro ⟨j, b⟩ hb
    have hj : j ≤ n + 1 := hb.1
    rcases hj.lt_or_eq with hj | rfl
    · rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj | rfl
      · have hb' : (⟨j,b⟩ : C.toScales.Bond) ∈ t.label.termDataBonds := by
          refine ⟨hj.le, fun hi ↦ ?_⟩
          have h := hb.2 hi
          dsimp only at h ⊢
          rwa [Label.step_Ω_of_ne _ _ (by omega)] at h
        have hd := ha.data_fieldAct (old w) (t.stepTermBase c f T Ω R Λ z) hb'
        have h := congrFun (hl.data_eq _ _ (he w z)) j
        rw [Function.update_of_ne hj.ne] at h
        simp only [Data.toBond_apply, Data.gauge_apply_of_le _ _ (hj.le.trans hk.le),
          stepTermData, HistoryTests.stepNewData, Data.withStep_of_lt hj]
        simp only [Data.toBond_apply, Data.gauge_apply_of_le _ _ (hj.le.trans hk.le)] at hd
        exact (congrFun (congrFun h b.1) b.2).trans hd
      · have h := hb.2 hk.le
        dsimp only at h
        rw [Label.step_Ω_succ] at h
        simp only [Data.toBond_apply, Data.gauge_apply_of_le _ _ hk.le, stepTermData,
          HistoryTests.stepNewData, Data.withStep_self]
        exact GField.mem_extensions.1 (stepTermOutField_move c a T w z) _ h
    · simp only [Data.toBond_apply, Data.gauge_apply_of_le _ _ hk, stepTermData,
        HistoryTests.stepNewData, Data.withStep_succ]
      exact congrFun (congrFun ht b.1) b.2
  · rw [fieldAct_stepTermGaugeAction c a T hΛ w z hT t']
    exact (congrArg C.toScales.latticeForm (hl.fluct_eq _ _ (he w z))).trans
      (ha.outerVariables_fieldAct (old w) _)
  · rw [fieldAct_stepTermGaugeAction c a T hΛ w z hT t']
    exact (hl.pending_eq _ _ (he w z)).trans (ha.pending_fieldAct (old w) _)

/-- The old reduced integrand on the fibre of the transformed component fields agrees
with the original one at almost every Haar field (`lem:step-term`). The density of the
component measure accounts for fibres of weight zero. -/
theorem ae_fibreReducedIntegrand_smul (ha : a.IsAEInvariant t.integrand)
    (w : t.label.gaugeGroup G) :
    ∀ᵐ φ ∂f.componentMeasure, ∀ᵐ v ∂(Measure.pi fun _ : t.haarBonds ↦ haar G),
      f.fibreReducedIntegrand c (fun X ↦ a.act X w (φ X))
          (t.label.latticeGauge w.1 • GField.glue t.haarBonds v (f.rest φ)) =
        f.fibreReducedIntegrand c φ (GField.glue t.haarBonds v (f.rest φ)) := by
  have hred : a.IsAEInvariant (t.reducedIntegrand c) :=
    ha.comp₂ (a.isInvariant_comp_toBlock fun u V ↦
      c.historyTests.labelTest_gauge t.label V u).isAEInvariant fun z s ↦ z / (s : ℂ)
  filter_upwards [f.ae_ae_fibrePoint (hred w)] with φ hφ
  filter_upwards [hφ] with v hv
  have he := a.glue_smul_rest_act w (v, φ)
  dsimp only at he
  rw [← he, fibreReducedIntegrand_glue, fibreReducedIntegrand_glue, he]
  have hw (V : GField G (C.cellNum n)) :
      f.totalWeight (fun X ↦ a.act X w (φ X)) (t.label.latticeGauge w.1 • V) =
        f.totalWeight φ V := Finset.prod_congr rfl fun X _ ↦ a.weight_act X w V _
  rw [hw]
  by_cases h : f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ)) = 0
  · rw [h, zero_smul, zero_smul]
  rw [← hv h, GaugeAction.fieldAct, split_fibrePoint]

/-- **The invariance of the old integrand at the fluctuation coordinates** of
`thm:step-identity`. The null set may depend on the transformation. -/
theorem ae_fibreReducedIntegrand_stepField (ha : a.IsAEInvariant t.integrand)
    (w : t.label.gaugeGroup G) (Ω : t.label.newRegions hk) :
    ∀ᵐ φ ∂f.componentMeasure,
    ∀ᵐ v : t.label.stepOutBonds Ω → G.carrier ∂(Measure.pi fun _ ↦ haar G),
    ∀ᵐ W ∂(Measure.pi fun _ ↦ haar G).restrict ((T.componentFibre hT f φ).regularSet Ω v),
    ∀ᵐ A ∂(volume : Measure (t.label.regionUnitBonds Ω → LieSpace c.hG)).restrict
        (fluctDomain c.hG T.g (c.historyTests.stepRadius O n)),
      let V := c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData φ) T.g A W
        ((T.componentFibre hT f φ).outField Ω v)
      f.fibreReducedIntegrand c (fun X ↦ a.act X w (φ X)) (t.label.latticeGauge w.1 • V) =
        f.fibreReducedIntegrand c φ V := by
  filter_upwards [ae_fibreReducedIntegrand_smul c a ha w] with φ hφ
  exact (T.componentFibre hT f φ).ae_stepField Ω (p := fun V ↦
    f.fibreReducedIntegrand c (fun X ↦ a.act X w (φ X)) (t.label.latticeGauge w.1 • V) =
      f.fibreReducedIntegrand c φ V) hφ
open HistoryTests

include hΛ hT in
/-- The new data transform on every bond read by the new sequence. -/
theorem stepTermData_move (hl : f.StateLocal) (ha : a.StateCovariant) :
    Set.EqOn (t.stepTermData c f T Ω R Λ (stepTermMove c a T Ω R Λ u y)).toBond
      ((t.stepTermData c f T Ω R Λ y).gauge u.1).toBond
      ((t.label.stepSeq T.hLR Ω).dataBonds (n + 1)) := by
  have h := (stateCovariant_stepTermGaugeAction c a T hΛ hT 0 hl ha).data_fieldAct u y
  rw [fieldAct_stepTermGaugeAction c a T hΛ u y hT 0] at h
  exact h

include hΛ hT in
/-- The regularity domain of `thm:step-identity` is invariant. -/
theorem stepTermRegular_move (hl : f.StateLocal) (ha : a.StateCovariant) :
    stepTermMove c a T Ω R Λ u y ∈ t.stepTermRegular c f T Ω R Λ ↔
      y ∈ t.stepTermRegular c f T Ω R Λ :=
  (DomainSeq.isRegularData_congr_of_eqOn_dataBonds (Label.stepSeq_Ω_add_two Ω)
    (stepTermData_move c a T hΛ u y hT hl ha)).trans
      (isRegularData_gauge_iff c.hr _ (T.W Ω).sites _ u.1 _)

include hΛ hT in
/-- On the regularity domain, the minimiser of the new data transforms by the fine
gauge transformation (`lem:stage-invariance`(ii)). -/
theorem stepMinimiserAt_move (hl : f.StateLocal) (ha : a.StateCovariant)
    (hℓ : t.label.Separated) (hy : y ∈ t.stepTermRegular c f T Ω R Λ) :
    let z := stepTermMove c a T Ω R Λ u y
    c.historyTests.stepMinimiserAt t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre z))
        (stepTermW z) (stepTermOutField z) =
      (c.historyTests.stepMinimiserAt t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y))
        (stepTermW y) (stepTermOutField y)).gauge u.1 := by
  have hS := T.minimiserSetting
  have hU := hS.minimiserHyp hS.eMc_le_eM (t.label.stepSeq T.hLR Ω) (T.W Ω)
  have hε := (T.isOldTestsConstants.isC₈Choice.newDataConstant_le_a₁v hS.L_eq T.hyp.numbers
    (T.oldTestsParams (.ofCascade Ω R Λ))).trans_eq hS.a₁v_eq.symm
  have hreg : IsRegularData c.hr (t.label.stepSeq T.hLR Ω) (T.W Ω).sites
      (t.stepTermData c f T Ω R Λ y) (c.historyTests.newDataConstant T.ε) := hy
  refine (DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds
    (𝔱 := c.historyTests.𝔱) (a₀v := c.a₀v) (a₁v := c.a₁v) (hr := c.hr) (hG := c.hG)
    (Label.stepSeq_Ω_add_two Ω) (stepTermData_move c a T hΛ u y hT hl ha)
    hU.containsΩOneBonds).trans ?_
  refine DomainSeq.stepBackgroundField_gauge hU.two_mul_L_le hU.containsLayerBlocks
    hU.containsΩOneBonds hU.minimalOrbit hU.a₁v_nonneg (hreg.mono hε) u.1 ?_
  intro F hF
  have he := t.label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  have hax := Label.isAxialGauge_gauge (Label.step_separated (.ofCascade Ω R Λ) T.hLR hℓ)
    u.2 (𝔱 := c.historyTests.𝔱) (hr := c.hr) (F := F)
  rw [he] at hax
  exact hax hF

/-- The gauge transformation of the unit lattice in `thm:step-identity`. -/
def stepUnitGauge (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (x : Site (C.L * C.cellNum (n + 1))) : G.carrier :=
  t.label.latticeGauge u.1 (x.cast (C.L_mul_cellNum_succ (j := n) (by omega)))

/-- The adjoint rotation of the variables of any set of bonds in the unit lattice. -/
def stepRunAd (u : (t.label.step (.ofCascade Ω R Λ) T.hLR).gaugeGroup G)
    (B : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1)))) :
    (B → LieSpace c.hG) ≃ₗ[ℝ] (B → LieSpace c.hG) :=
  lieAd c.hG B (v := fun x ↦ (stepUnitGauge c T u x).1) (fun x ↦ (stepUnitGauge c T u x).2)

theorem stepTermOutField_cast {μ : Fin 4} {x : Site (C.L * C.cellNum (n + 1))}
    (hb : (μ, x) ∉ (t.label.stepCoordinateSets T.hLR Ω).fine) :
    (stepTermOutField (stepTermMove c a T Ω R Λ u y)).cast
        (C.L_mul_cellNum_succ (j := n) (by omega)).symm μ x =
      ((stepTermOutField y).cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm).gauge
        (stepUnitGauge c T u) μ x := by
  have h : (C.unitBond n hk).symm (μ, x) ∉ C.stepBonds hk Ω := by
    rw [← t.label.unitBond_mem_fine_stepCoordinateSets_iff T.hLR, Equiv.apply_symm_apply]
    exact hb
  have he := GField.mem_extensions.1 (stepTermOutField_move c a T u y) _ h
  let v := fun z ↦ u.1 ((C.cells n hk.le).centre z)
  have e := GField.cast_gauge (C.L_mul_cellNum_succ (j := n) (by omega)).symm (stepTermOutField y) v
  refine Eq.trans ?_ (congrFun (congrFun e μ) x)
  rw [GField.cast_apply_eq, GField.cast_apply_eq]
  exact he

include hΛ hT in
theorem stepReference_move (hl : f.StateLocal) (ha : a.StateCovariant)
    (hℓ : t.label.Separated) (hy : y ∈ t.stepTermRegular c f T Ω R Λ) :
    let z := stepTermMove c a T Ω R Λ u y
    c.historyTests.stepReference t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre z))
        (stepTermW z) (stepTermOutField z) =
      (c.historyTests.stepReference t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y))
        (stepTermW y) (stepTermOutField y)).gauge (stepUnitGauge c T u) := by
  have he := stepMinimiserAt_move c a T hΛ u y hT hl ha hℓ hy
  dsimp only at he ⊢
  funext μ x
  by_cases hb : (μ, x) ∈ (t.label.stepCoordinateSets T.hLR Ω).fine
  · rw [HistoryTests.stepReference_apply_of_mem_fine _ hb, GField.gauge,
      HistoryTests.stepReference_apply_of_mem_fine _ hb, stepEvaluationFieldAt_eq_fieldAverage,
      stepEvaluationFieldAt_eq_fieldAverage, he, fieldAverage_gauge, GField.cast_gauge]
    rfl
  · rw [HistoryTests.stepReference_apply_of_notMem_fine _ hb, GField.gauge,
      HistoryTests.stepReference_apply_of_notMem_fine _ hb]
    exact stepTermOutField_cast c a T u y hb

variable (A : t.label.regionUnitBonds Ω → LieSpace c.hG)

theorem stepScaledFluct_move :
    c.historyTests.stepScaledFluct t.label T.hLR Ω T.g (stepRunAd c T u _ A) =
      stepRunAd c T u _ (c.historyTests.stepScaledFluct t.label T.hLR Ω T.g A) := by
  funext b
  rw [stepRunAd, stepRunAd, lieAd_apply, stepScaledFluct_apply, stepScaledFluct_apply,
    lieAd_apply, map_smul]

include hΛ hT in
/-- The fluctuation coordinates on a fibre transform by the induced gauge transformation
on the old lattice (`thm:step-identity`, `eq:step-field`). -/
theorem stepField_move (hl : f.StateLocal) (ha : a.StateCovariant)
    (hℓ : t.label.Separated) (hy : y ∈ t.stepTermRegular c f T Ω R Λ) :
    let z := stepTermMove c a T Ω R Λ u y
    c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre z))
        T.g (stepRunAd c T u _ A) (stepTermW z) (stepTermOutField z) =
      t.label.latticeGauge u.1 • c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y)) T.g A (stepTermW y) (stepTermOutField y) := by
  have he := stepReference_move c a T hΛ u y hT hl ha hℓ hy
  dsimp only at he ⊢
  rw [stepField, stepField, he, stepScaledFluct_move]
  have hcast (V : GField G (C.L * C.cellNum (n + 1))) :
      (V.gauge (stepUnitGauge c T u)).cast (C.L_mul_cellNum_succ (j := n) (by omega)) =
        t.label.latticeGauge u.1 • V.cast (C.L_mul_cellNum_succ (j := n) (by omega)) := by
    rw [GField.cast_gauge]
    simp only [stepUnitGauge, Site.cast_cast_symm]
    rfl
  rw [← hcast]
  refine congrArg (GField.cast _) ?_
  funext μ x
  by_cases hb : (μ, x) ∈ (t.label.stepCoordinateSets T.hLR Ω).fine
  · rw [GField.glue_of_mem hb, GField.gauge, GField.glue_of_mem hb]
    exact fluctCoord_gauge _ (stepUnitGauge c T u) _ _
  · rw [GField.glue_of_notMem hb, GField.gauge, GField.glue_of_notMem hb]
    exact stepTermOutField_cast c a T u y hb

include hΛ hT in
/-- The Jacobian ratio in `thm:step-identity` is unchanged, including its denominator. -/
theorem stepJacobianRatio_move (hl : f.StateLocal) (ha : a.StateCovariant)
    (hℓ : t.label.Separated) (hy : y ∈ t.stepTermRegular c f T Ω R Λ) :
    let z := stepTermMove c a T Ω R Λ u y
    c.historyTests.stepJacobianRatio t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre z))
        T.g (stepRunAd c T u _ A) (stepTermW z) (stepTermOutField z) =
      c.historyTests.stepJacobianRatio t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y)) T.g A (stepTermW y) (stepTermOutField y) := by
  have he := stepReference_move c a T hΛ u y hT hl ha hℓ hy
  dsimp only at he ⊢
  rw [stepJacobianRatio, stepJacobianRatio, he, stepScaledFluct_move, GField.toConfig_gauge]
  have h (B : (t.label.stepCoordinateSets T.hLR Ω).starBonds → LieSpace c.hG) :=
    fluctJacobian_gauge (r := c.r) (S := t.label.stepCoordinateSets T.hLR Ω)
      (u := fun x ↦ (stepUnitGauge c T u x).1) (fun x ↦ (stepUnitGauge c T u x).2)
      (c.historyTests.stepReference t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y))
        (stepTermW y) (stepTermOutField y)).toConfig B
  exact congrArg₂ (fun x y : ℝ ↦ x / y) (h _) (by
    have h0 := h 0
    rw [map_zero] at h0
    exact h0)

include hΛ hT in
/-- The exterior weight of `thm:step-identity` transforms with the reference field. -/
theorem stepOuterWeight_move (hl : f.StateLocal) (ha : a.StateCovariant)
    (hℓ : t.label.Separated) (hy : y ∈ t.stepTermRegular c f T Ω R Λ) :
    let z := stepTermMove c a T Ω R Λ u y
    c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre z))
        T.g (stepTermW z) (stepTermOutField z) =
      c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y)) T.g (stepTermW y) (stepTermOutField y) := by
  have he := stepReference_move c a T hΛ u y hT hl ha hℓ hy
  have h := (stepTermGaugeAction c a T hΛ hT 0).toBlock_fieldAct u y
  rw [fieldAct_stepTermGaugeAction c a T hΛ u y hT 0] at h
  change t.stepTermToBlock c f T Ω R Λ (stepTermMove c a T Ω R Λ u y) =
    (t.stepTermToBlock c f T Ω R Λ y).gauge (fun z ↦ u.1 ((C.cells (n + 1) hk).centre z)) at h
  unfold stepTermToBlock at h
  dsimp only at he ⊢
  rw [stepOuterWeight, stepOuterWeight, he, h, regionTest_gauge, GField.toConfig_gauge,
    centralFactor_gauge (u := fun x ↦ (stepUnitGauge c T u x).1)
      (fun x ↦ (stepUnitGauge c T u x).2)]


end CoreTerm

end CoreLean.WilsonLoop
