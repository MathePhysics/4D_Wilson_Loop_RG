module

public import CoreLean.WilsonLoop.Proof.MatchedRun
public import CoreLean.WilsonLoop.Proof.RouteTransportTerms

/-!
# The joint law at an inactive operation

Core `def:treated-components` rules out treatment at an inactive order. In particular this
holds through order three. The fresh density of Core `thm:step-density` then has just one
choice of orientations and classes per term.

## Main statements

* `Density.sameRecordedLaw_rCoreMeanOn_of_eq_empty` preserves the key, block field, background
  and recorded fluctuations in law when the sets of eligible components are empty.
* `ParameterConstants.TubeSetting.sameJointLaw_markedHistory_succ_of_not_isActive` applies this
  to the history in [WL] `thm:densities` after the cut of the fluctuation record.
* `StepFrame.IsOperationOf.exists_equiv_key_of_not_isActive` matches terms by their keys.
* `StepFrame.exists_isOperationOf_sameRecordedLaw_of_not_isActive` chooses an operation
  preserving the recorded law by keeping the old integrand.
* `StepFrame.Run.exists_isOperationOf_sameJointLaw_of_not_isActive` makes this choice
  on the fresh density of a run.

## Implementation notes

Core `thm:r-operation` uses the unchanged weight when no component can be treated.
`IsOperationOf.integral_eq` tests only the block field, and `IsOperationTermOf` leaves the
integrand free. We make the choice of integrand explicit for the joint law.

## References

Core `def:treated-components`, `def:r-operation`, `thm:r-operation`, `eq:r-exponentiation`,
`lem:step-term`, `eq:step-exponent`, `lem:step-gluing`, `thm:step-density`. [WL] `thm:densities`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- The inequalities on the old order and start depth in Core `def:treated-components`
exclude every order through three. -/
theorem OperationParams.not_isActive_of_le_three (P : OperationParams) (C : CubeSystem) {n : ℕ}
    (hn : n ≤ 3) : ¬ P.IsActive C n := by
  rintro ⟨h₁, N₀, h₂, h₃, -⟩
  simp only [OperationParams.oldOrder] at h₁
  omega

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N} {hn : n ≤ C.k}

/-- If no component is treated, the new data of Core `def:r-operation` are the old data
at every layer. -/
theorem Label.RChoice.newData_of_treated_eq_empty {ℓ : Label C n} {ρ : ℓ.RChoice}
    (h : ρ.treated = ∅) (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) :
    ρ.newData V Vn = V := by
  funext j
  by_cases hj : j = n
  · subst j
    funext μ y
    exact newData_self_of_notMem (by simp [region_eq_empty_of_treated_eq_empty h])
  · exact newData_of_ne hj

/-- There is at most one orientation and class choice on the empty set
(Core `def:r-operation`). -/
theorem Label.subsingleton_operationChoices {ℓ : Label C n} {P : OperationParams}
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (hS : S = ∅) :
    Subsingleton (ℓ.Orientations S × ℓ.SmallOldChoice P S) := by
  subst S
  refine ⟨fun p q ↦ Prod.ext (funext fun x ↦ isEmptyElim x) ?_⟩
  exact SmallOldChoice.ext
    ((RChoice.treated_eq_empty p.2.treatable_eq).trans
      (RChoice.treated_eq_empty q.2.treatable_eq).symm)
    ((RChoice.first_eq_empty p.2.treatable_eq).trans
      (RChoice.first_eq_empty q.2.treatable_eq).symm)

/-- Reindexing by keys and projecting the weighted measures onto the old fields suffices
for equality of recorded laws (Core `thm:r-operation`). -/
theorem MarkedDensity.sameRecordedLaw_of_equiv {d d' : MarkedDensity C G n hn}
    (e : d'.density.Index ≃ d.density.Index) (hk : ∀ i, d'.key i = d.key (e i))
    (h : ∀ i, ∃ π : (d'.density.term i).Field → (d.density.term (e i)).Field,
      MeasurePreserving π (d'.density.term i).weighted (d.density.term (e i)).weighted ∧
      ∀ y, (d'.density.term i).blockBackground y =
        (d.density.term (e i)).blockBackground (π y) ∧
        (d'.density.term i).fluct y = (d.density.term (e i)).fluct (π y)) :
    d'.SameRecordedLaw (fun _ _ ↦ 1) d fun _ _ ↦ 1 :=
  .of_equiv e hk (fun i ↦ (d.density.term i).measurable_blockBackground.prodMk
    (d.density.term i).measurable_fluct) (fun _ ↦ measurable_const) fun i ↦
    (h i).imp fun _ hπ ↦ ⟨hπ.1, fun y ↦ ⟨Prod.ext (hπ.2 y).1 (hπ.2 y).2, rfl⟩⟩

/-- Cutting the record to the surviving outer bonds changes neither the key nor the joint
law in [WL] `thm:densities`, for any loop on the fields. -/
theorem MarkedDensity.sameJointLaw_cutOuter (d : MarkedDensity C G n hn)
    (W : ∀ i, (d.density.term i).Field → ℂ) :
    (MarkedDensity.mk d.density.cutOuter d.marks).SameJointLaw W d W := by
  exact fun _ _ _ ↦ rfl

variable [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) {ρ : t.label.RChoice}

/-- No coordinates have to be supplied to read the old field if the first class is empty
(Core `thm:r-operation`(v)). -/
theorem oldPoint_eq_basePoint (h : ρ.first = ∅) (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.oldPoint y β = D.basePoint y := by
  unfold oldPoint basePoint
  congr 2
  funext X hX
  simp [h] at hX

/-- With empty first class the law of the old fields in Core `thm:r-operation`(v) is
the image of the reference measure with just the old component densities. -/
theorem measurePreserving_basePoint_of_first_eq_empty
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (h : ρ.first = ∅) :
    MeasurePreserving D.basePoint ((f.rRefMeasure P hL ρ r).withDensity
      fun y ↦ (f.weightAt (D.basePoint y) : ℝ≥0∞)) t.measure := by
  have : IsEmpty ↥ρ.first := ⟨fun X ↦ by simpa [h] using X.2⟩
  have hm := D.map_oldPoint (hL := hL) (r := r) hρ (S := fun _ ↦ Set.univ)
    fun X ↦ isEmptyElim X
  have hb := D.measurable_basePoint hL ρ
  have hw : Measurable fun y : f.RSpace P hL ρ ↦ (f.weightAt (D.basePoint y) : ℝ≥0∞) :=
    (f.measurable_weightAt.comp hb).coe_nnreal_ennreal
  simp only [Set.mem_univ, implies_true, Set.ofPred_true, Measure.restrict_univ,
    lawDensity, density, Fintype.prod_empty, one_mul, D.oldPoint_eq_basePoint hL h] at hm
  have hfst : ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).map Prod.fst =
      f.rRefMeasure P hL ρ r := by
    rw [Measure.map_fst_prod, coordMeasure, Measure.pi_empty_univ, one_smul]
  refine ⟨hb, ?_⟩
  rw [← hfst, ← Measure.map_withDensity_comp _ measurable_fst hw,
    Measure.map_map hb measurable_fst]
  exact hm

/-- The old block field is unchanged if no component is treated (Core `def:r-operation`). -/
theorem toBlock_basePoint_of_treated_eq_empty (h : ρ.treated = ∅) (y : f.RSpace P hL ρ) :
    t.toBlock (D.basePoint y) = D.rBlock y := by
  funext μ z
  exact D.toBlock_basePoint_eq y (b := (μ, z)) (by simp [h]) (by simp [h])

/-- Both constructions of Core `thm:r-operation` read the same pair of fields when
no component is treated and the original background is that of the label. -/
theorem blockBackground_basePoint_of_treated_eq_empty [NeZero N] (h : ρ.treated = ∅)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (ht : ∀ x, t.backgroundField x = t.label.backgroundField c.cubeTest 𝔱 (t.data x))
    (y : f.RSpace P hL ρ) :
    t.blockBackground (D.basePoint y) =
      (D.rBlock y, (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).backgroundField
        c.cubeTest 𝔱 (ρ.newData (t.data (D.basePoint y)) (D.rBlock y))) := by
  rw [CoreTerm.blockBackground, ht, D.toBlock_basePoint_of_treated_eq_empty hL h,
    Label.RChoice.newData_of_treated_eq_empty h, Label.rLabel_eq_self_of_treated_eq_empty h]

/-- With no eligible components, the weighted measure of the integrated term of Core
`def:r-operation` projects to the original weighted measure under `basePoint`. -/
theorem measurePreserving_basePoint_rIntegratedTerm (𝔫 : StageNumbers C G) (s : ℝ)
    (h : ρ.treatable = ∅) :
    MeasurePreserving D.basePoint (D.rIntegratedTerm hL 𝔫 r s ρ).weighted t.weighted := by
  have ht := Label.RChoice.treated_eq_empty h
  have hf := Label.RChoice.first_eq_empty h
  have : IsEmpty ↥ρ.first := ⟨fun X ↦ by simpa [hf] using X.2⟩
  have hρ : ρ.TreatsSmallOld P.toOperationParams := fun X hX ↦ by simp [ht] at hX
  have hb := D.measurePreserving_basePoint_of_first_eq_empty hL r hρ hf
  have hw : Measurable fun y : f.RSpace P hL ρ ↦ (f.weightAt (D.basePoint y) : ℝ≥0∞) :=
    (f.measurable_weightAt.comp hb.measurable).coe_nnreal_ennreal
  have hp := t.measurable_posPart.coe_nnreal_ennreal
  have hm : D.rMeasure hL 𝔫 r s ρ = f.rRefMeasure P hL ρ r := by
    rw [rMeasure_eq_withDensity]
    refine Eq.trans (congrArg _ (funext fun y ↦ ?_)) withDensity_one
    rw [D.prod_fieldDensity 𝔫 r s hρ]
    simp [ht]
  have hi := D.ae_relicIndicator_eq_one hL 𝔫 r s ρ
  rw [hm] at hi
  refine ⟨hb.measurable, ?_⟩
  change Measure.map D.basePoint ((D.rMeasure hL 𝔫 r s ρ).withDensity _) =
    t.measure.withDensity _
  rw [hm, ← hb.map_eq, ← Measure.map_withDensity_comp _ hb.measurable hp,
    ← withDensity_mul _ hw (hp.comp hb.measurable)]
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [hi] with y hy
  change ((D.rIntegrand hL 𝔫 r s t.integrand y).re.toNNReal : ℝ≥0∞) =
    (f.weightAt (D.basePoint y) : ℝ≥0∞) * (t.posPart (D.basePoint y) : ℝ≥0∞)
  rw [rIntegrand, coordMeasure, Measure.pi_of_empty, integral_dirac]
  simp [rWeight, rFactor, hy, hf, ht, h, Label.rBoxDensity, CoreTerm.rDecompositionWeight,
    lawDensity, density, D.oldPoint_eq_basePoint hL hf, ExpansionTerm.posPart,
    mul_comm _ (f.weightAt _ : ℝ), Real.toNNReal_mul]

/-- Core `thm:r-operation`(v) keeps the old component densities on an empty set of
eligible components. Thus the density of the new term is the old density at the old field.
The components of the two labels are matched by their sets; no sum over the empty first
class is formed. -/
theorem rWeightTotal_eq_weightAt_basePoint [NeZero N] {𝔫 : StageNumbers C G} {s : ℝ}
    {w : f.RWeights P ρ} (hw : D.IsOperationWeights hL r 𝔫 s w) (h : ρ.treatable = ∅)
    (y : f.RSpace P hL ρ) : D.rWeightTotal w y = f.weightAt (D.basePoint y) := by
  have hf := Label.RChoice.first_eq_empty h
  have hX (X : t.label.largeComponents) :
      X.1 ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents :=
    Label.mem_largeComponents_rLabel.2 ⟨X.2, by simp [hf]⟩
  refine Fintype.prod_bijective (fun Y ↦ ⟨Y.1,
      ((Label.mem_largeComponents_rLabel (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2).1⟩)
    ⟨fun Y Y' hY ↦ Subtype.ext (Subtype.mk.inj hY), fun X ↦ ⟨⟨X.1, hX X⟩, Subtype.coe_eta X _⟩⟩
    _ _ fun Y ↦ ?_
  obtain ⟨hY, hYf⟩ := Label.mem_largeComponents_rLabel.1 Y.2
  have hφ : (f.split (D.basePoint y)).2 ⟨Y.1, hY⟩ = (y.2 Y).1 := by
    rw [basePoint, split_fibrePoint]
    exact RFields.joinAt_of_notMem y.2
      (fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) hY hYf
  rw [hw.kept y Y (by simp [h])]
  exact congrArg _ hφ.symm

/-- Core `thm:r-operation`(v) keeps the old component densities on an empty set of
eligible components. Thus the new reference measure with the prescribed component
densities projects to the old measure, before either integrand is inserted. -/
theorem measurePreserving_basePoint_of_isOperationWeights [NeZero N]
    {𝔫 : StageNumbers C G} {s : ℝ} {w : f.RWeights P ρ}
    (hw : D.IsOperationWeights hL r 𝔫 s w) (h : ρ.treatable = ∅) :
    MeasurePreserving D.basePoint ((f.rRefMeasure P hL ρ r).withDensity
      fun y ↦ (D.rWeightTotal w y : ℝ≥0∞)) t.measure := by
  have hf := Label.RChoice.first_eq_empty h
  have hρ : ρ.TreatsSmallOld P.toOperationParams :=
    fun X hX ↦ by simp [Label.RChoice.treated_eq_empty h] at hX
  simp_rw [D.rWeightTotal_eq_weightAt_basePoint hL r hw h]
  exact D.measurePreserving_basePoint_of_first_eq_empty hL r hρ hf

/-- With no eligible components, the old component weights pulled back by the projection
on the component fields satisfy Core `thm:r-operation`(v). -/
theorem exists_isOperationWeights_of_eq_empty [NeZero N] (𝔫 : StageNumbers C G)
    (s : ℝ) (h : ρ.treatable = ∅) :
    ∃ w : f.RWeights P ρ, D.IsOperationWeights hL r 𝔫 s w := by
  let w : f.RWeights P ρ :=
    { weight := fun Y V φ ↦ f.weight Y V φ.1
      measurable_weight := fun Y ↦ (f.measurable_weight Y).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      weight_bounded := fun Y φ ↦ f.weight_bounded Y φ.1
      weight_congr := fun Y V V' φ ↦ f.weight_congr Y V V' φ.1 }
  have he := Label.RChoice.treated_eq_empty h
  refine ⟨w, fun _ _ hY ↦ ?_, fun y Y _ ↦ ?_, fun _ _ hY ↦ ?_⟩
  · simp [h] at hY
  · rw [D.toBlock_basePoint_of_treated_eq_empty hL he]
  · simp [he] at hY

end DensityTerm.ComponentForm.ROperationData

variable [NeZero N]

namespace Density

omit [CompactSpace G.carrier] [NeZero N] in
/-- An empty set of eligible components leaves the retained marks unchanged
(Core `lem:operation-gluing`). -/
theorem retainedMark_of_eq_empty {ϱ : Density C G n} (𝔥 : ϱ.TermMarks hn) {P : ROperationParams}
    {S : ϱ.ComponentSets} {i : ϱ.Index} (hS : S i = ∅)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    ϱ.retainedMark hn 𝔥 P S i p = 𝔥 i := by
  have hf := Label.RChoice.first_eq_empty (p.2.treatable_eq.trans hS)
  funext q
  rw [retainedMark_of_not_first (by simp [hf]), Label.operationIndex_of_eq_empty _ _ hS]

/-- With no eligible components and no terms dropped, the mean of Core `def:r-operation`
preserves the law including the fluctuation record. The background formula is assumed
here (expected from Core `lem:step-term`, verified below for the fresh density). -/
theorem sameRecordedLaw_rCoreMeanOn_of_eq_empty {ϱ : Density C G n} {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index}
    (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (𝔥 : ϱ.TermMarks hn) (hJ : ∀ i, i ∈ J) (hS : ∀ i, S i = ∅)
    (ht : ∀ i x, (ϱ.term i).backgroundField x =
      (ϱ.term i).label.backgroundField c.cubeTest 𝔱 ((ϱ.term i).data x)) :
    (MarkedDensity.mk (rCoreMeanOn D S hL 𝔫 s c 𝔱)
      (fun p ↦ ϱ.retainedMark hn 𝔥 P S p.1.1 p.2)).SameRecordedLaw
        (fun _ _ ↦ 1) ⟨ϱ, 𝔥⟩ fun _ _ ↦ 1 := by
  let e : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index ≃ ϱ.Index :=
    { toFun := fun p ↦ p.1.1
      invFun := fun i ↦ ⟨⟨i, hJ i⟩, fun _ ↦ 1, default⟩
      left_inv := fun p ↦ Sigma.ext rfl (heq_of_eq
        ((Label.subsingleton_operationChoices (hS p.1.1)).elim _ _))
      right_inv := fun _ ↦ rfl }
  refine MarkedDensity.sameRecordedLaw_of_equiv e (fun p ↦ ?_) (fun p ↦ ?_)
  · exact Prod.ext (p.2.2.rLabel_eq_self (hS p.1) (C.lt_L_mul_R_of_le_L hL n))
      (retainedMark_of_eq_empty 𝔥 (hS p.1) p.2)
  · obtain ⟨i, r, ρ⟩ := p
    have h := ρ.treatable_eq.trans (hS i)
    have hw : (ϱ.term i).label.orientationWeight (S i) = 1 := by
      simp [Label.orientationWeight_eq, hS]
    change ∃ π : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).Field → (ϱ.term i).Field, _
    have he : (rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩ =
        (D i).rCoreTerm hL 𝔫 r.extend s c 𝔱 ρ.choice := by
      rw [term_rCoreMeanOn, hw, Complex.ofReal_one]
      exact CoreTerm.mulIntegrand_one _
    rw [he]
    refine ⟨(D i).basePoint (hL := hL) (ρ := ρ.choice), ?_, fun y ↦ ⟨?_, ?_⟩⟩
    · exact (D i).measurePreserving_basePoint_rIntegratedTerm hL r.extend 𝔫 s h
    · exact ((D i).blockBackground_basePoint_of_treated_eq_empty hL
        (Label.RChoice.treated_eq_empty h) c 𝔱 (ht i) y).symm
    · exact (D i).fluct_rCoreTerm hL 𝔫 r.extend s c 𝔱 ρ.choice y

end Density

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- The operation of a history may treat no component at an inactive order (Core
`def:treated-components`). -/
theorem historyOldComponents_eq_empty_of_not_isActive (hk : n < S.k)
    (ha : ¬ (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1))
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n hk.le) hk (historyCoeff β x n)).Index) :
    S.historyOldComponents 𝔇 β x n hk i = ∅ :=
  Finset.subset_empty.mp ((Density.markedOldComponents_subset i).trans
    (Label.smallOldComponents_eq_empty_of_not_isActive ha).subset)

/-- **No term of the densities of a history is dropped at an inactive order** (Core
`def:treated-components`, `thm:r-operation`(i)): there are no old fields to integrate. -/
theorem hasROperationData_of_not_isActive (hk : n < S.k)
    (ha : ¬ (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1)) :
    𝔇.HasROperationData (S.historyForm 𝔇 β x n hk.le) hk (S.historyMarks 𝔇 β x n hk.le)
      (historyCoeff β x n) := by
  intro i
  have : Nonempty ((𝔇.fresh (S.historyForm 𝔇 β x n hk.le) hk (historyCoeff β x n)).term i).Field :=
    Density.nonempty_field_term_stepOpt (S.nonempty_field_historyDensity 𝔇 β x hk.le) _ i
  exact DensityTerm.ComponentForm.HasROperationData.of_eq_empty _
    (S.historyOldComponents_eq_empty_of_not_isActive 𝔇 β x hk ha i)

end ParameterConstants.TubeSetting

/-- The operation in [WL] `thm:densities` preserves the fresh joint law at every inactive
order. Core `lem:step-term` supplies the background by construction. -/
theorem ParameterConstants.TubeSetting.sameJointLaw_markedHistory_succ_of_not_isActive
    {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (hk : n < S.k)
    (ha : ¬ (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1)) :
    (S.markedHistory 𝔇 β x (n + 1) hk).SameJointLaw (fun _ _ ↦ 1)
      (S.markedFresh 𝔇 β x n hk) fun _ _ ↦ 1 := by
  let f := S.historyForm 𝔇 β x n hk.le
  let a := historyCoeff β x n
  let m := S.historyMarks 𝔇 β x n hk.le
  have h := Density.sameRecordedLaw_rCoreMeanOn_of_eq_empty (𝔇.nextData f hk m a)
    (𝔇.oldComponents f hk m a) 𝔇.hL
    (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hk.le).couplings.coupling)
    𝔇.s 𝔇.c 𝔇.c.𝔱
    (𝔇.freshMarks f hk (S.markedHistory 𝔇 β x n hk.le).marks a)
    (S.hasROperationData_of_not_isActive 𝔇 β x hk ha)
    (S.historyOldComponents_eq_empty_of_not_isActive 𝔇 β x hk ha) (fun i y ↦ by
      rw [CoreTerm.backgroundField_eq, 𝔇.hasAxialBackground_term_fresh f hk a i
        (Nat.succ_pos n), Label.backgroundField_eq])
  exact h.sameJointLaw

omit [NeZero N] in
/-- The small and old components of an indexed term form the empty set at an inactive
order (Core `def:treated-components`). -/
theorem IndexedDensity.oldComponents_eq_empty_of_not_isActive
    (d : IndexedDensity C G n hn) {P : ROperationParams} (ha : ¬ P.IsActive C n)
    (i : d.density.Index) : d.oldComponents P i = ∅ := by
  classical
  exact Finset.subset_empty.mp ((Finset.filter_subset _ _).trans
    (Label.smallOldComponents_eq_empty_of_not_isActive ha).subset)

/-- In the absence of eligible components the part in Core
`eq:r-exponentiation` has exactly the original expansion term. -/
theorem Density.toExpansionTerm_rOperationMean_of_eq_empty
    (d : Density C G n) (P : ROperationParams) (S : d.ComponentSets)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (i : d.Index) (hS : S i = ∅)
    (p : (d.term i).label.Orientations (S i) ×
      (d.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    ((d.rOperationMean P S hL 𝔫 s c 𝔱).term ⟨i, p⟩).toExpansionTerm =
      (d.term i).toExpansionTerm := by
  obtain ⟨r, ρ⟩ := p
  have hw : (d.term i).label.orientationWeight (S i) = 1 := by
    simp [Label.orientationWeight_eq, hS]
  have ht := Label.RChoice.treated_eq_empty (ρ.treatable_eq.trans hS)
  have heq : (d.rOperationMean P S hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩ =
      (d.term i).rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱 ρ.choice := by
    rw [rOperationMean_term, hw, Complex.ofReal_one]
    exact CoreTerm.mulIntegrand_one _
  rw [heq, CoreTerm.toExpansionTerm_rOperationCoreTerm,
    CoreTerm.toExpansionTerm_rOperationTerm_choice,
    ht, Finset.toList_empty, Label.rComponentsTerm_nil]
  have hdec (r' : Finset (C.pi n (d.term i).label.ord_le).Idx → SignedPerm (Fin 4)) :
      (d.term i).rDecompositionTerm P hL 𝔫 r' s (S i) ∅ = d.term i := by
    rw [hS, CoreTerm.rDecompositionTerm]
    have he : (fun x ↦ ((d.term i).rDecompositionWeight P hL 𝔫 r' s ∅ ∅ x : ℂ)) = 1 := by
      funext x
      simp [CoreTerm.rDecompositionWeight]
    exact ((d.term i).mulIntegrand_congr _ measurable_const he).trans (CoreTerm.mulIntegrand_one _)
  rw [hdec]

namespace StepFrame

variable {Φ : StepFrame C G} {K : StepConsts G} {op : ℕ → ROperationParams}
  {hL : 28 ≤ C.L} {ν : LumpedNumbers} {d d' : IndexedDensity C G n hn}

/-- Every inactive operation matches the new terms bijectively to the old ones, preserving
the label and marks (Core `thm:r-operation`(i), `lem:operation-gluing`). -/
theorem IsOperationOf.exists_equiv_key_of_not_isActive (H : Φ.IsOperationOf hL K op ν d d')
    (ha : ¬ (op n).IsActive C n) :
    ∃ e : d'.density.Index ≃ d.density.Index,
      ∀ i, d'.toMarkedDensity.key i = d.toMarkedDensity.key (e i) := by
  have hs := d.oldComponents_eq_empty_of_not_isActive ha
  choose p _ hm hp using H.exists_part
  have hidx (i) : d'.index i = d.index (p i).1 :=
    (hm i).trans (Density.retainedMark_of_eq_empty d.index (hs _) (p i).2)
  have hb : Function.Bijective (fun i ↦ (p i).1) := by
    constructor
    · exact fun i j h ↦ d'.injective_index ((hidx i).trans
        ((congrArg d.index h).trans (hidx j).symm))
    · intro i
      obtain ⟨j, hj⟩ := H.exists_term ⟨i, fun _ ↦ 1, default⟩
      exact ⟨j, d.injective_index ((hidx j).symm.trans
        (hj.trans (Density.retainedMark_of_eq_empty d.index (P := op n) (hs i) _)))⟩
  refine ⟨Equiv.ofBijective _ hb, fun i ↦ Prod.ext ?_ (hidx i)⟩
  obtain ⟨D, w, F, hF, A, T, hT, -, -, -, he⟩ := hp i
  exact (congrArg (fun u : FormedTerm C G n ↦ u.1.label) he).trans
    ((p i).2.2.rLabel_eq_self (hs _) (C.lt_L_mul_R_of_le_L hL n))

/-- The sum over the parts of Core `eq:r-exponentiation` with a fixed index consists
of a single term at an inactive order. -/
theorem finsum_operationIndex_of_not_isActive
    (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers)
    (d : IndexedDensity C G n hn) (ha : ¬ (op n).IsActive C n)
    (i : d.density.Index) (F : GField G (C.cellNum n) → ℂ) :
    ∑ᶠ p ∈ {p | operationIndex d (op n) p = d.index i},
      ((d.density.rOperationMean (op n) (d.oldComponents (op n)) hL (Φ.c.stageNumbers Φ.s.g)
        ν Φ.c Φ.c.historyTests.𝔱).term p).complexIntegral F =
    (d.density.term i).complexIntegral F := by
  have hs := d.oldComponents_eq_empty_of_not_isActive ha
  have he : {p | operationIndex d (op n) p = d.index i} = {⟨i, fun _ ↦ 1, default⟩} := by
    ext ⟨j, p⟩
    rw [Set.mem_ofPred_eq, operationIndex_eq_retainedMark, Density.retainedMark_of_eq_empty
      d.index (hs j), Set.mem_singleton_iff]
    constructor
    · intro h
      obtain rfl := d.injective_index h
      exact Sigma.ext rfl (heq_of_eq ((Label.subsingleton_operationChoices (hs j)).elim _ _))
    · exact fun h ↦ congrArg d.index (congrArg Sigma.fst h)
  rw [he, finsum_mem_singleton]
  exact congrArg (fun t ↦ ExpansionTerm.complexIntegral t F)
    (d.density.toExpansionTerm_rOperationMean_of_eq_empty (op n) _ hL _ _ _ _ i (hs i) _)

/-- For any operation at an inactive order, the terms with matching indices have the
same integrals against tests of the block field (Core `thm:r-operation`). -/
theorem IsOperationOf.complexIntegral_eq_of_not_isActive (H : Φ.IsOperationOf hL K op ν d d')
    (ha : ¬ (op n).IsActive C n) {i : d.density.Index} {j : d'.density.Index}
    (h : d'.index j = d.index i) (F : GField G (C.cellNum n) → ℝ)
    (hF : Measurable F) (hb : ∃ b, ∀ V, |F V| ≤ b) :
    (d'.density.term j).complexIntegral (fun V ↦ (F V : ℂ)) =
      (d.density.term i).complexIntegral (fun V ↦ (F V : ℂ)) := by
  rw [H.integral_eq j F hF hb, h]
  exact Φ.finsum_operationIndex_of_not_isActive hL op ν d ha i _

/-- Choosing the old integrand in Core `thm:r-operation` gives the required term with
the old label, measure, integrand and fields under the projection to the old fields. -/
private theorem exists_isOperationTermOf_of_eq_empty
    (Φ : StepFrame C G) (hL : 28 ≤ C.L) (K : StepConsts G) (op : ℕ → ROperationParams)
    (ν : LumpedNumbers) (D₀ : DensityCouplings N C) (t : FormedTerm C G n)
    (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4))
    (ρ : t.1.label.RChoice) (h : ρ.treatable = ∅) (hne : Nonempty t.1.Field)
    (ht : ∀ x, t.1.backgroundField x =
      t.1.label.backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱 (t.1.data x)) :
    ∃ u, Φ.IsOperationTermOf hL K op ν D₀ t r ρ u ∧ u.1.label = t.1.label ∧
      ∃ π : u.1.Field → t.1.Field, MeasurePreserving π u.1.measure t.1.measure ∧
        ∀ y, u.1.integrand y = t.1.integrand (π y) ∧
          u.1.blockBackground y = t.1.blockBackground (π y) ∧
          u.1.fluct y = t.1.fluct (π y) := by
  have he := Label.RChoice.treated_eq_empty h
  obtain ⟨D, -⟩ := DensityTerm.ComponentForm.HasROperationData.of_eq_empty
    (P := op n) (hL := hL) (𝔫 := Φ.c.stageNumbers Φ.s.g) (s := ν.smallness) t.2 h
  obtain ⟨w, hw⟩ := D.exists_isOperationWeights_of_eq_empty hL r (Φ.c.stageNumbers Φ.s.g)
    ν.smallness h
  let A : TermAction N C (DensityTerm.ComponentForm.ROperationData.RPending t.2 (op n) ρ) :=
    { t.1.action with
      B := fun j hj ↦ (t.1.action.B j hj).mapPending Prod.fst
      relic := fun q hq ↦ (t.1.action.relic q hq).mapPending Prod.fst }
  have hm := D.measurePreserving_basePoint_of_isOperationWeights hL r hw h
  have hF := t.1.measurable_integrand.comp hm.measurable
  have hT := hm.measurable t.1.measurableSet_history
  let u : FormedTerm C G n :=
    ⟨D.rNewTerm hL r Φ.c w _ hF A _ hT, D.rNewForm hL r Φ.c w _ hF A _ hT⟩
  refine ⟨u, ?_, ?_, D.basePoint (hL := hL) (ρ := ρ), ?_, ?_⟩
  · refine ⟨D, w, _, hF, A, _, hT, hw, ?_, ?_, rfl⟩
    · exact ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hy ↦ hy⟩
    · exact fun _ _ hX ↦ by simp [he] at hX
  · exact Label.rLabel_eq_self_of_treated_eq_empty he (C.lt_L_mul_R_of_le_L hL n)
  · exact hm
  · intro y
    refine ⟨rfl, ?_, D.fluct_rNewTerm hL r Φ.c w _ hF A _ hT y⟩
    exact (D.blockBackground_basePoint_of_treated_eq_empty hL he Φ.c Φ.c.historyTests.𝔱
      ht y).symm

/-- When Core `def:treated-components` rules out treatment, the integrand in Core
`thm:r-operation` can be chosen so that the recorded law is unchanged.
Nonempty fields and the formula for the background are assumed here
(expected from Core `lem:step-term`, verified below for a step in a run). -/
theorem exists_isOperationOf_sameRecordedLaw_of_not_isActive
    (Φ : StepFrame C G) (hL : 28 ≤ C.L) (K : StepConsts G) (op : ℕ → ROperationParams)
    (ν : LumpedNumbers) (d : IndexedDensity C G n hn) (ha : ¬ (op n).IsActive C n)
    (hne : ∀ i, Nonempty (d.density.term i).Field)
    (ht : ∀ i x, (d.density.term i).backgroundField x =
      (d.density.term i).label.backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱
        ((d.density.term i).data x)) :
    ∃ d', Φ.IsOperationOf hL K op ν d d' ∧
      d'.toMarkedDensity.SameRecordedLaw (fun _ _ ↦ 1) d.toMarkedDensity fun _ _ ↦ 1 := by
  have hs := d.oldComponents_eq_empty_of_not_isActive ha
  let p (i : d.density.Index) : (d.density.term i).label.Orientations (d.oldComponents (op n) i) ×
      (d.density.term i).label.SmallOldChoice (op n).toOperationParams (d.oldComponents (op n) i) :=
    (fun _ ↦ 1, default)
  have he (i) : (p i).2.choice.treatable = ∅ := (p i).2.treatable_eq.trans (hs i)
  choose u hu hℓ hfield using fun i ↦
    Φ.exists_isOperationTermOf_of_eq_empty hL K op ν d.density.couplings (d.formed i)
      (p i).1.extend (p i).2.choice (he i) (hne i) (ht i)
  dsimp only [IndexedDensity.formed] at hfield
  let d' : IndexedDensity C G n hn :=
    { d with
      density := { d.density with term := fun i ↦ (u i).1 }
      form := fun i ↦ (u i).2 }
  refine ⟨d', ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun q ↦ ?_, fun i F hF _ ↦ ?_, rfl, fun _ _ _ ↦ rfl⟩
    · exact ⟨⟨i, p i⟩, Label.RChoice.first_eq_empty (he i),
        (Density.retainedMark_of_eq_empty d.index (hs i) (p i)).symm, hu i⟩
    · exact ⟨q.1, (Density.retainedMark_of_eq_empty d.index (hs q.1) q.2).symm⟩
    · refine Eq.trans ?_ (Φ.finsum_operationIndex_of_not_isActive hL op ν d ha i _).symm
      obtain ⟨π, hm, hp⟩ := hfield i
      have htest : Measurable fun x ↦ (d.density.term i).integrand x •
          (F ((d.density.term i).toBlock x) : ℂ) :=
        (d.density.term i).measurable_integrand.smul
          (Complex.measurable_ofReal.comp (hF.comp (d.density.term i).measurable_toBlock))
      unfold ExpansionTerm.complexIntegral
      rw [← hm.map_eq]
      refine Eq.trans ?_ (integral_map (μ := (u i).1.measure)
        hm.measurable.aemeasurable htest.aestronglyMeasurable).symm
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        congrArg₂ (· • ·) (hp y).1
          (congrArg (fun z ↦ (F z : ℂ)) (congrArg Prod.fst (hp y).2.1)))
  · refine MarkedDensity.sameRecordedLaw_of_equiv (Equiv.refl d.density.Index)
      (fun i ↦ Prod.ext (hℓ i) rfl) fun i ↦ ?_
    obtain ⟨π, hm, hp⟩ := hfield i
    refine ⟨π, ⟨hm.measurable, ?_⟩, fun y ↦ (hp y).2⟩
    have hw := (d.density.term i).measurable_posPart.coe_nnreal_ennreal
    change Measure.map π (u i).1.weighted = (d.density.term i).weighted
    unfold ExpansionTerm.weighted
    rw [← hm.map_eq]
    refine Eq.trans ?_ (Measure.map_withDensity_comp (u i).1.measure hm.measurable hw)
    refine congrArg (Measure.map π) (congrArg (Measure.withDensity _) (funext fun y ↦ ?_))
    exact congrArg (fun z : ℂ ↦ (z.re.toNNReal : ℝ≥0∞)) (hp y).1

/-- After a step of Core `thm:step-density` on terms with fields, the operation at an
inactive order can be chosen to preserve the joint law for [WL] `thm:densities`. -/
theorem IsStepOf.exists_isOperationOf_sameJointLaw_of_not_isActive {hk : n < C.k}
    {a : ℝ} {old : IndexedDensity C G n hk.le} {fresh : IndexedDensity C G (n + 1) hk}
    (H : Φ.IsStepOf hk K a old fresh) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams)
    (ν : LumpedNumbers) (ha : ¬ (op (n + 1)).IsActive C (n + 1))
    (hne : ∀ i, Nonempty (old.density.term i).Field) :
    ∃ d', Φ.IsOperationOf hL K op ν fresh d' ∧
      d'.toMarkedDensity.SameJointLaw (fun _ _ ↦ 1) fresh.toMarkedDensity fun _ _ ↦ 1 := by
  obtain ⟨π, hπ, -, -⟩ := H.exists_index
  have hfield (i) : Nonempty (fresh.density.term i).Field ∧
      ∀ x, (fresh.density.term i).backgroundField x =
        (fresh.density.term i).label.backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱
          ((fresh.density.term i).data x) := by
    obtain ⟨δ, hδ⟩ := hπ i
    change Nonempty (fresh.formed i).1.Field ∧ ∀ x, (fresh.formed i).1.backgroundField x =
      (fresh.formed i).1.label.backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱
        ((fresh.formed i).1.data x)
    rw [hδ]
    have := hne (π i).1
    exact ⟨⟨((old.form (π i).1).nonempty_fields.some, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0)⟩,
      fun _ ↦ rfl⟩
  obtain ⟨d', hd', h⟩ := Φ.exists_isOperationOf_sameRecordedLaw_of_not_isActive hL K op ν
    fresh ha (fun i ↦ (hfield i).1) (fun i ↦ (hfield i).2)
  exact ⟨d', hd', h.sameJointLaw⟩

/-- For each inactive order of a run in Core `thm:inductive`, there is an operation
on its fresh density preserving the joint law. This chooses only that operation,
without asserting that the choice extends to a run. -/
theorem Run.exists_isOperationOf_sameJointLaw_of_not_isActive
    (R : Φ.Run op hL ν K n hn) {j : ℕ} (hj : j < n) (ha : ¬ (op (j + 1)).IsActive C (j + 1)) :
    ∃ u, Φ.IsOperationOf hL K op ν (R.fresh j hj) u ∧
      u.toMarkedDensity.SameJointLaw (fun _ _ ↦ 1) (R.fresh j hj).toMarkedDensity
        fun _ _ ↦ 1 := by
  apply (R.isStepOf j hj).exists_isOperationOf_sameJointLaw_of_not_isActive hL op ν ha
  cases j with
  | zero =>
    rw [R.zero]
    exact fun _ ↦ ⟨fun _ _ ↦ (1 : G.carrier)⟩
  | succ j =>
    intro i
    obtain ⟨p, -, -, D, w, F, hF, A, T, hT, -, -, -, hu⟩ :=
      (R.isOperationOf j hj.le).exists_part i
    change Nonempty ((R.after (j + 1) hj.le).formed i).1.Field
    rw [hu]
    exact ⟨(fun _ ↦ 1, fun Y ↦
      (D.base ⟨Y, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩, fun _ ↦ 1))⟩

end StepFrame

end CoreLean.WilsonLoop
