module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.StepOuterVariable

/-!
# The step reads the live data — Core `lem:step-term`

A step replaces the layer `n` of the data of a label by the block field. The other layers enter the
minimal configuration, the regularity and the coordinates of the step only at the bonds where the
label has its data (`Label.termDataBonds`), and the fixed field enters only off the region
`Ω_{n+1}`. This file states these facts for two families of data and two fixed fields at once.

## Main definitions

* `Label.oldDataBonds`: the bonds of the layers below `n` at which a label of order `n` has data.

## Main statements

* `HistoryTests.eqOn_stepNewData`: the data of the new sequence, on the bonds of the new label.
* `HistoryTests.StepIdentitySetting.stepPreimageWeight_withData_congr`: the weight of one region at
  a field `V_n` reads the old data at `Label.oldDataBonds` only, and no fixed field but `V_n`.
* `HistoryTests.StepIdentitySetting.readsStepOuter_withData`: a map that returns the outer variable
  for the setting at the live data and the field itself returns it for the setting of a fibre.
* `HistoryTests.StepIdentitySetting.reads_spec`, `reads_unique`: a map that returns the outer
  variable is determined on the image of the coordinates, where the plaquette tests pass.

## References

* Core `lem:step-term`, `thm:step-identity`, `lem:old-tests`, `prop:boundary-change`(ii),
  `thm:fluctuation-coordinates`, `def:density`(i).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- The bonds of the layers below `n` at which a label of order `n` has its data
(`Label.termDataBonds`). A step overwrites the layer `n` by the block field (Core
`lem:old-tests`(ii)). -/
def Label.oldDataBonds (ℓ : Label C n) : Set C.toScales.Bond :=
  {b ∈ ℓ.termDataBonds | b.1 < n}

/-- The live data agree with the data on the old layers (Core `def:density`(i)), whatever field
stands at the layer `n`. -/
theorem Label.eqOn_liveData_update (ℓ : Label C n) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    Set.EqOn V.toBond (ℓ.liveData (Function.update V n Vn)).toBond ℓ.oldDataBonds := by
  rintro ⟨j, b⟩ ⟨hb, hj⟩
  rw [Label.liveData_apply_of_mem _ hb, Data.toBond_apply, Data.toBond_apply,
    Function.update_of_ne (Nat.ne_of_lt hj)]

variable [CompactSpace G.carrier]

/-! ### The objects of the step at two families of data -/

namespace HistoryTests

variable {H : HistoryTests C G} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk} {V V' : Data G C.toScales}
  {Vo Vo' : GField G (C.cellNum n)} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
  (hV : Set.EqOn V.toBond V'.toBond ℓ.oldDataBonds)
  (h : Vo' ∈ GField.extensions (C.stepBonds hk Ω) Vo)
include hV h

/-- The data of the new sequence agree at the bonds of the new label if the old data agree on the
old layers and the fields `V^{out}_n` agree off `𝖻(Ω_{n+1})` (Core `lem:step-term`). -/
theorem eqOn_stepNewData :
    Set.EqOn (H.stepNewData ℓ hLR Ω V w Vo).toBond (H.stepNewData ℓ hLR Ω V' w Vo').toBond
      ((ℓ.stepSeq hLR Ω).dataBonds (n + 1)) := by
  rintro ⟨j, b⟩ ⟨hj, hb⟩
  simp only [Data.toBond_apply, stepNewData]
  rcases Nat.lt_trichotomy j n with hjn | rfl | hjn
  · rw [Data.withStep_of_lt hjn, Data.withStep_of_lt hjn]
    refine hV (x := ⟨j, b⟩) ⟨⟨hjn.le, fun hi ↦ ?_⟩, hjn⟩
    rw [← Label.stepSeq_Ω_of_ne (hLR := hLR) Ω (show j + 1 ≠ n + 1 by omega)]
    exact hb hi
  · rw [Data.withStep_self, Data.withStep_self]
    refine (h b ?_).symm
    rw [CubeSystem.stepBonds, ← Label.stepSeq_Ω_succ (hLR := hLR)]
    exact hb hk.le
  · obtain rfl : j = n + 1 := le_antisymm hj hjn
    rw [Data.withStep_succ, Data.withStep_succ, H.stepNewField_congr h]

/-- The set `𝒲` of the step (Core `thm:step-identity`) reads the same old data. -/
theorem mem_stepRegularSet_congr {W : Finset (Site C.size)} {ε : ℝ} :
    w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo ↔ w ∈ H.stepRegularSet ℓ hLR Ω W V' ε Vo' :=
  DomainSeq.isRegularData_congr_of_eqOn_dataBonds (Label.stepSeq_Ω_add_two Ω)
    (eqOn_stepNewData hV h)

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  (S : (ℓ.stepSeq hLR Ω).Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂)
include hR₂

/-- The minimal configuration of a fibre (Core `lem:old-tests`(ii)) reads the same old data. -/
theorem stepMinimiserAt_congr_data :
    H.stepMinimiserAt ℓ hLR Ω S.sites V w Vo = H.stepMinimiserAt ℓ hLR Ω S.sites V' w Vo' :=
  DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds (Label.stepSeq_Ω_add_two Ω)
    (eqOn_stepNewData hV h) (S.containsΩOneBonds hR₂)

/-- The field `V^{(n)}_W` (Core `eq:evaluation-field`) reads the same old data. -/
theorem stepEvaluationFieldAt_congr_data :
    H.stepEvaluationFieldAt ℓ hLR Ω S.sites V w Vo =
      H.stepEvaluationFieldAt ℓ hLR Ω S.sites V' w Vo' := by
  rw [stepEvaluationFieldAt_eq_fieldAverage, stepEvaluationFieldAt_eq_fieldAverage,
    stepMinimiserAt_congr_data hV h S hR₂]

/-- The field `eq:step-field` of the Core reads the same old data. -/
theorem stepField_congr_data (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepField ℓ hLR Ω S.sites V g A w Vo = H.stepField ℓ hLR Ω S.sites V' g A w Vo' := by
  have hc := ℓ.cast_mem_extensions_fine_stepCoordinateSets (hLR := hLR)
    (GField.mem_extensions_comm.1 h)
  have hr : H.stepReference ℓ hLR Ω S.sites V w Vo = H.stepReference ℓ hLR Ω S.sites V' w Vo' :=
    evaluationReference_congr (stepEvaluationFieldAt_congr_data hV h S hR₂) hc
  rw [stepField, stepField, hr]
  congr 1
  exact GField.glue_congr_right _ fun μ x hx ↦ hc (μ, x) hx

end HistoryTests

/-! ### The change of variables at two families of data -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {V V' : Data G C.toScales}
  {Vn Vn' : GField G (C.cellNum n)}

/-- The change of variables `Ψ_{n+1}` and its domain read the data through the minimal
configuration of the step (Core `def:boundary-field`, `prop:boundary-change`), so they read the old
data on the old layers. -/
theorem outerPreDomain_outerField_congr_data (hR₂ : 0 < R₂)
    (hV : Set.EqOn V.toBond V'.toBond ℓ.oldDataBonds) (hVn : Vn = Vn')
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (S.withData V Vn).outerPreDomain Λ = (S.withData V' Vn').outerPreDomain Λ ∧
      (S.withData V Vn).outerField Λ = (S.withData V' Vn').outerField Λ := by
  subst hVn
  have hm : H.stepMinimiser ℓ σ S.hLR S.W.sites V Vn =
      H.stepMinimiser ℓ σ S.hLR S.W.sites V' Vn := by
    rw [stepMinimiser_eq_stepMinimiserAt, stepMinimiser_eq_stepMinimiserAt]
    exact stepMinimiserAt_congr_data hV (GField.self_mem_extensions _ _)
      (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂
  have hb : H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites V Vn =
      H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites V' Vn := by
    rw [stepBoundaryChangeField, hm, stepBoundaryChangeField]
  have hc : (S.withData V Vn).change = (S.withData V' Vn).change :=
    congrArg (C.stepBoundaryChange n hk (ℓ.stepUnitBonds σ) S.g (H.ϑ n).toReal _ _) hb
  have hd : (S.withData V Vn).preDomain = (S.withData V' Vn).preDomain :=
    congrArg (C.stepBoundaryPreDomain n hk (ℓ.stepUnitBonds σ) S.g (H.ϑ n).toReal _ _) hb
  exact ⟨congrArg (extendFluct _ _ ⁻¹' ·) hd, funext fun A ↦ funext fun u ↦
    congrFun (congrFun hc _) _⟩

end HistoryTests.BoundaryChangeStep

/-! ### The setting of a step at two families of data -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

section Data

variable {T} (hT : T.HasReferenceFamilies) {V V' : Data G C.toScales}
  {F Vn : GField G (C.cellNum n)} {Ω : ℓ.newRegions hk}

/-- The weight of a region at a field `V_n` reads the old data on the old layers, and the fixed
field may be replaced by `V_n` (Core `def:step-weights`, `lem:step-term`), for a field which is the
fixed field off the Haar bonds. -/
theorem stepPreimageWeight_withData_congr (hV : Set.EqOn V.toBond V'.toBond ℓ.oldDataBonds)
    (hF : Vn ∈ GField.extensions ℓ.haarBonds F)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx) :
    (T.withData V F (hT _ _)).stepPreimageWeight Ω R t' Λ Vn =
      (T.withData V' Vn (hT _ _)).stepPreimageWeight Ω R t' Λ Vn := by
  have he : GField.glue (ℓ.stepOutBonds Ω) (GField.restrict (ℓ.stepOutBonds Ω) Vn) Vn ∈
      GField.extensions (C.stepBonds hk Ω)
        (GField.glue (ℓ.stepOutBonds Ω) (GField.restrict (ℓ.stepOutBonds Ω) Vn) F) := by
    rw [GField.glue_restrict]
    exact (T.withData V F (hT _ _)).mem_extensions_outField_restrict Ω hF
  have hA : (T.withData V F (hT _ _)).stepFluctAt Ω Vn =
      (T.withData V' Vn (hT _ _)).stepFluctAt Ω Vn := by
    have hE := stepEvaluationFieldAt_congr_data (H := H) (w := T.stepCoarseAt Ω Vn) hV he (T.W Ω)
      K.R₂_pos
    exact funext fun b ↦ congrArg (fun E : GField G (C.cellNum n) ↦ T.g⁻¹ • logChart H.cubeTest.hG
      (Vn ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 *
        (E ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2)⁻¹)) hE
  have hI : Vn ∈ (T.withData V F (hT _ _)).stepImage Ω ↔
      Vn ∈ (T.withData V' Vn (hT _ _)).stepImage Ω := by
    refine and_congr (mem_stepRegularSet_congr hV he) (and_congr (by rw [hA]; rfl) ?_)
    rw [hA]
    exact Eq.congr_left (stepField_congr_data hV he (T.W Ω) K.R₂_pos _ _)
  by_cases hm : Vn ∈ (T.withData V F (hT _ _)).stepImage Ω
  · rw [stepPreimageWeight_of_mem _ _ hm, stepPreimageWeight_of_mem _ _ (hI.1 hm), hA]
    rfl
  · rw [stepPreimageWeight_of_notMem _ _ hm, stepPreimageWeight_of_notMem _ _ (mt hI.2 hm)]

/-- A map that returns the outer variable for the setting at the live data and the field itself
returns it for the setting at the data and the fixed field of a fibre (Core
`prop:boundary-change`(ii), `lem:step-term`): the objects of the step are the same. -/
theorem readsStepOuter_withData {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
    {a : (Data G C.toScales × GField G (C.cellNum n)) × GField G (C.cellNum n) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ha : ∀ V F, (T.withData V F (hT _ _)).ReadsStepOuter Ω R Λ fun Vn ↦ a ((V, F), Vn))
    {V₀ : GField G (C.cellNum n) → Data G C.toScales}
    (hV₀ : ∀ Vn, Set.EqOn V.toBond (V₀ Vn).toBond ℓ.oldDataBonds) (F : GField G (C.cellNum n)) :
    (T.withData V F (hT _ _)).ReadsStepOuter Ω R Λ fun Vn ↦ a ((V₀ Vn, Vn), Vn) := by
  intro Vout w hw hP Aout hA Ain hdom
  dsimp only
  generalize hVn : H.stepField ℓ (T.withData V F (hT _ _)).hLR Ω
    ((T.withData V F (hT _ _)).W Ω).sites (T.withData V F (hT _ _)).V (T.withData V F (hT _ _)).g
    ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
      (((T.withData V F (hT _ _)).fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout))
    w ((T.withData V F (hT _ _)).outField Ω Vout) = Vn
  have hext : Vn ∈ GField.extensions (C.stepBonds hk Ω) (GField.glue (ℓ.stepOutBonds Ω) Vout F) :=
    hVn ▸ stepField_mem_extensions _ _
  have hout : GField.glue (ℓ.stepOutBonds Ω) Vout Vn = Vn := by
    funext μ y
    by_cases hb : (μ, y) ∈ ℓ.stepOutBonds Ω
    · rw [GField.glue_of_mem hb, hext (μ, y) (ℓ.mem_stepOutBonds.1 hb).2, GField.glue_of_mem hb]
    · rw [GField.glue_of_notMem hb]
  have he : GField.glue (ℓ.stepOutBonds Ω) Vout Vn ∈
      GField.extensions (C.stepBonds hk Ω) (GField.glue (ℓ.stepOutBonds Ω) Vout F) := by
    rwa [hout]
  have hfield (A) := stepField_congr_data (H := H) (w := w) (hV₀ Vn) he (T.W Ω) K.R₂_pos T.g A
  let S := (T.withData V F (hT _ _)).fibreStep (.ofCascade Ω R Λ) w Vout
  have hout' := S.outerPreDomain_outerField_congr_data K.R₂_pos (hV₀ Vn) (hfield 0) Λ
  have hpre' : S.outerPreDomain Λ =
      ((T.withData (V₀ Vn) Vn (hT _ _)).fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ :=
    hout'.1
  have hfld : S.outerField Λ Aout =
      ((T.withData (V₀ Vn) Vn (hT _ _)).fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout :=
    congrFun hout'.2 Aout
  have hP' : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      ((T.withData (V₀ Vn) Vn (hT _ _)).fibreField Ω w
        ((T.withData (V₀ Vn) Vn (hT _ _)).outField Ω Vout)) ≠ 0 :=
    fun h0 ↦ hP ((congrArg (H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)) (hfield 0)).trans h0)
  have key := ha (V₀ Vn) Vn Vout w ((mem_stepRegularSet_congr (hV₀ Vn) he).1 hw) hP' Aout
    (hpre' ▸ hA) Ain (hfld ▸ hdom)
  rw [← hfld] at key
  exact (congrArg (fun U ↦ a ((V₀ Vn, Vn), U)) (hVn.symm.trans (hfield _))).trans key

end Data

/-- At a fluctuation of the domain, a map that returns the outer variable takes the value
`A'^out ∈ 𝒜'_out` whose image under `Ψ_{n+1}` is the outer part of the fluctuation (Core
`prop:boundary-change`(ii)). -/
theorem reads_spec {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk Ω R) {a : GField G (C.cellNum n) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ha : T.ReadsStepOuter Ω R Λ a) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ∃ Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ,
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout =
        BoundaryChangeStep.restrictOuter (σ := .ofCascade Ω R Λ) Λ A ∧
      a (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = Aout := by
  have hΛ' : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region
      (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  let S := T.fibreStep (.ofCascade Ω R Λ) w Vout
  have hyp := T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  have hmem : A ∈ S.change '' S.preDomain := by
    rw [((T.boundaryChangeHolds hB).isDiffeomorphOn S hyp).image_eq]
    exact hyp.fluctDomain_subset_boundaryDomain hA
  obtain ⟨A', hA', he⟩ := hmem
  obtain ⟨⟨Aout, Ain⟩, rfl⟩ :=
    ((Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerOuterEquiv S.P.hG Λ).surjective A'
  have hm : (Aout, Ain) ∈ S.outerPreDomain Λ ×ˢ boundaryDomain S.g := by
    rw [← S.innerOuterEquiv_preimage_preDomain hΛ']
    exact hA'
  rw [Label.StepChoice.innerOuterEquiv_apply, S.change_innerOuterFluct hΛ'] at he
  subst he
  exact ⟨Aout, hm.1, (BoundaryChangeStep.restrictOuter_innerOuterFluct _ _).symm,
    ha Vout w hw hP Aout hm.1 Ain hA⟩

/-- Two maps that return the outer variable agree on the image of the coordinates, where the
plaquette tests of `Ω^{∼2}_{n+1}` do not vanish at the reference field (Core
`prop:boundary-change`(ii): `Ψ_{n+1}` is injective). -/
theorem reads_unique {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk Ω R) {a a' : GField G (C.cellNum n) →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (ha : T.ReadsStepOuter Ω R Λ a) (ha' : T.ReadsStepOuter Ω R Λ a')
    {Vn : GField G (C.cellNum n)} (hV : Vn ∈ T.stepImage Ω)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω (T.stepCoarseAt Ω Vn) (T.outField Ω (GField.restrict _ Vn))) ≠ 0) :
    a Vn = a' Vn := by
  have hΛ' : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region
      (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  obtain ⟨A₁, h₁, e₁, f₁⟩ := T.reads_spec hB hN hΛn hR hΛ ha hV.1 hP hV.2.1
  obtain ⟨A₂, h₂, e₂, f₂⟩ := T.reads_spec hB hN hΛn hR hΛ ha' hV.1 hP hV.2.1
  have hyp := T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn)
    hV.1 hP
  rw [hV.2.2] at f₁ f₂
  rw [f₁, f₂, (T.boundaryChangeHolds hB).injOn_outerField hyp hΛ' h₁ h₂ (e₁.trans e₂.symm)]

variable {T}

/-- Where the weight of a region does not vanish at `V_n`, the plaquette tests of `Ω^{∼2}_{n+1}` do
not vanish at the reference field of its coordinates (Core `def:step-weights`,
`thm:fluctuation-coordinates`(i)): the two fields have the same averages. -/
theorem plaquetteTestProduct_fibreField_ne_zero {Ω : ℓ.newRegions hk}
    {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    {Vn : GField G (C.cellNum n)} (h : T.stepPreimageWeight Ω R t' Λ Vn ≠ 0) :
    Vn ∈ T.stepImage Ω ∧ H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω (T.stepCoarseAt Ω Vn) (T.outField Ω (GField.restrict _ Vn))) ≠ 0 := by
  have hI : Vn ∈ T.stepImage Ω := by_contra fun h' ↦ h (T.stepPreimageWeight_of_notMem Ω h')
  refine ⟨hI, ?_⟩
  rw [T.stepPreimageWeight_of_mem Ω hI] at h
  have ht := (stepTestsPass_of_stepRegionWeight_ne_zero (σ := ⟨Ω, ∅, empty_subset _, ∅⟩)
    (left_ne_zero_of_mul h)).plaquetteTestProduct_ne_zero
  have hp := T.isStepCoordinatePoint_stepRadius hI.1
  have e := H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_le Ω hI.2.1)
  rw [hI.2.2] at e
  rw [plaquetteTestProduct, H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_zero_le Ω),
    ← e]
  exact ht

/-- The integrand of a new term reads the function `Φ` of the old term on the fibre only, at the
fields which are the fixed field off the Haar bonds (Core `lem:step-term`, `eq:step-field`). -/
theorem stepTermIntegrand_congr_of_extensions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ Φ' : GField G (C.cellNum n) → E} (h : ∀ V ∈ GField.extensions ℓ.haarBonds T.F, Φ V = Φ' V)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = T.stepTermIntegrand Ω R t' Λ Φ' w Vout Aout := by
  have hF : (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) =
      fun A ↦ T.fluctFactor Ω Φ' A w (T.outField Ω Vout) := by
    funext A
    rw [fluctFactor, fluctFactor, stepFluctFactor, stepFluctFactor, h _ fun b hb ↦ ?_]
    rw [stepField_mem_extensions T.g A b fun hb' ↦ hb (ℓ.stepBonds_subset_haarBonds Ω hb')]
    exact GField.glue_of_notMem fun hb' ↦ hb (ℓ.mem_stepOutBonds.1 hb').1
  unfold stepTermIntegrand
  split_ifs
  · exact congrArg (fun p ↦ (_ : ℝ) • (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ
      (H.ϑ n) ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator p) Aout) hF
  · rfl

end HistoryTests.StepIdentitySetting

end CoreLean.WilsonLoop
