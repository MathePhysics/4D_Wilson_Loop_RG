module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Proof.DressedFormTransfer
import CoreLean.NearDataGeom
import CoreLean.WilsonLoop.Core.BoxWeightLocality
import CoreLean.WilsonLoop.Core.RelicLayer

/-!
# Recording fluctuation fields on densities — Core `def:density`

## Main definitions

* `Label.IsOuterBond`, `Label.outerFluct`: the outer bonds of a label and the record cut to them.
* `Density.withFluct` replaces the fluctuation fields in the states of a density.
* `Density.stepOptFluct` reads the step with the previous terms' own fields.
* `CoreTerm.cutOuter` and `Density.cutOuter` restrict the record to the label's outer bonds.

## Main statements

Recording preserves the expansion and commutes with the history factor. The step reading
is constant on fibres and preserves component locality for component-local input forms.
Cutting the record preserves both locality properties.

## Implementation notes

The component forms use the original split. Only the fluctuation fields change.

## References

* Core `def:density`(iv), `lem:step-term`, `def:preparatory-tests`(iv), `thm:r-operation`(v).
* [WL] `eq:history-factor`, `sec:collar-groups`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

section Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-- **The outer bonds of a label** (Core `def:label`, `thm:r-operation`(v)): the bonds of index
`1 ≤ i ≤ n`, from `x` in the direction `μ`, with an end outside `Λ_i` and no end in a relic region
of the order `i`.  They are the bonds on which `Label.outerFluct` keeps the record.  The Core also
asks that the ends lie in `Ω_i`.  This is not asked here, as the field which a step records is zero
on the other bonds (`CoreTerm.fluctForm`). -/
def Label.IsOuterBond (ℓ : Label C n) (i : ℕ) (μ : Fin 4) (x : Site C.size) : Prop :=
  (1 ≤ i ∧ i ≤ n) ∧ ¬ (x ∈ ℓ.Λ i ∧ x + C.L ^ (i - 1) • unit _ μ ∈ ℓ.Λ i) ∧
    ¬ ∃ r ∈ ℓ.relicsAt i, x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2

instance Label.instDecidableIsOuterBond (ℓ : Label C n) (i : ℕ) (μ : Fin 4) (x : Site C.size) :
    Decidable (ℓ.IsOuterBond i μ x) :=
  inferInstanceAs (Decidable ((1 ≤ i ∧ i ≤ n) ∧
    ¬ (x ∈ ℓ.Λ i ∧ x + C.L ^ (i - 1) • unit _ μ ∈ ℓ.Λ i) ∧
    ¬ ∃ r ∈ ℓ.relicsAt i, x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2))

/-- Cut the stored fields to the outer bonds of the label ([WL] `sec:collar-groups`), those of
`Label.IsOuterBond` (Core `def:label`, `thm:r-operation`(v)). The step field itself
is extended by zero off the bonds of the step by `CoreTerm.fluctForm`. -/
def Label.outerFluct (ℓ : Label C n) (A : ScaleForms N C.size) : ScaleForms N C.size :=
  fun i μ x ↦ if ℓ.IsOuterBond i μ x then A i μ x else 0

/-- On the outer bonds the cut keeps the record. -/
theorem Label.IsOuterBond.outerFluct_apply {ℓ : Label C n} {i : ℕ} {μ : Fin 4} {x : Site C.size}
    (h : ℓ.IsOuterBond i μ x) (A : ScaleForms N C.size) : ℓ.outerFluct A i μ x = A i μ x :=
  ite_eq_left h

/-- Off the outer bonds the cut record vanishes. -/
theorem Label.outerFluct_apply_of_not_isOuterBond {ℓ : Label C n} {i : ℕ} {μ : Fin 4}
    {x : Site C.size} (h : ¬ ℓ.IsOuterBond i μ x) (A : ScaleForms N C.size) :
    ℓ.outerFluct A i μ x = 0 :=
  ite_eq_right h

/-- Two records have the same cut if they agree on the outer bonds. -/
theorem Label.outerFluct_congr {ℓ : Label C n} {A A' : ScaleForms N C.size}
    (h : ∀ i μ x, ℓ.IsOuterBond i μ x → A i μ x = A' i μ x) :
    ℓ.outerFluct A = ℓ.outerFluct A' := by
  funext i μ x
  by_cases hb : ℓ.IsOuterBond i μ x
  · rw [hb.outerFluct_apply, hb.outerFluct_apply, h i μ x hb]
  · rw [outerFluct_apply_of_not_isOuterBond hb, outerFluct_apply_of_not_isOuterBond hb]

/-- The cut of a cut record is the same record. -/
@[simp]
theorem Label.outerFluct_outerFluct (ℓ : Label C n) (A : ScaleForms N C.size) :
    ℓ.outerFluct (ℓ.outerFluct A) = ℓ.outerFluct A :=
  outerFluct_congr fun _ _ _ h ↦ h.outerFluct_apply A

/-- Cutting to the bonds of [WL] `sec:collar-groups` is measurable for a fixed label. -/
theorem Label.measurable_outerFluct (ℓ : Label C n) :
    Measurable (ℓ.outerFluct : ScaleForms N C.size → ScaleForms N C.size) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun μ ↦ Measurable.of_eval fun x ↦ ?_
  unfold Label.outerFluct
  split_ifs
  · fun_prop
  · exact measurable_const

/-- On the label without large fields every bond is cut ([WL] `sec:collar-groups`). -/
theorem Label.outerFluct_eq_zero (ℓ : Label C n) (h : ℓ = Label.top C n ℓ.ord_le)
    (A : ScaleForms N C.size) : ℓ.outerFluct A = 0 := by
  funext i μ x
  refine ite_eq_right fun ⟨hi, hx, _⟩ ↦ hx ?_
  rw [Label.eq_top_iff.1 h i hi.2]
  exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- The outer variable of the step to `i` is cut on every bond meeting a relic of order
`i` (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem Label.outerFluct_eq_zero_of_relic {ℓ : Label C n} (A : ScaleForms N C.size)
    {i : ℕ} {Y : Finset (Site C.size)} (hr : (i, Y) ∈ ℓ.relics) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y) :
    ℓ.outerFluct A i μ x = 0 := by
  exact ite_eq_right fun ⟨_, _, h⟩ ↦ h ⟨(i, Y), Label.mem_relicsAt.mpr ⟨hr, rfl⟩, hx⟩

/-- On a formed label, every bond meeting a relic loses its outer coordinate through
the relic's order (Core `def:label`, `thm:r-operation`(v)). At earlier indices both ends
lie in the small-field region by `lem:relic-reach`(i). -/
theorem Label.Formation.outerFluct_eq_zero_of_relic {ℓ : Label C n} (f : ℓ.Formation)
    (A : ScaleForms N C.size) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    {i : ℕ} (hi : i ≤ r.1) {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2) :
    ℓ.outerFluct A i μ x = 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · exact Label.outerFluct_eq_zero_of_relic A hr hx
  refine ite_eq_right fun ⟨_, h, _⟩ ↦ h ?_
  have hΛ : ℓ.Ω r.1 ⊆ ℓ.Λ i :=
    (ℓ.toDomainSeq.Ω_anti hi).trans (ℓ.Ω_succ_subset_Λ i)
  have hnear {a b : Site C.size} (hb : b ∈ r.2)
      (hab : Blocks.dinf a b ≤ C.M * C.R r.1 * C.L ^ r.1) : a ∈ ℓ.Ω r.1 :=
    (f.distGE_relic_compl r hr).mem_of_dinf_le (C.one_le_M_mul_R_mul_pow r.1) hb hab
  have hd := (RetainedSmallField.dinf_add_nsmul_unit_le x (C.L ^ (i - 1)) μ).trans
    ((Nat.pow_le_pow_right C.L_pos (by omega : i - 1 ≤ r.1)).trans (C.pow_le_M_mul_R_mul_pow _))
  rcases hx with hx | hx
  · exact ⟨hΛ (ℓ.relic_subset_Ω r hr hx), hΛ (hnear hx (by rwa [Blocks.dinf_comm]))⟩
  · exact ⟨hΛ (hnear hx hd), hΛ (ℓ.relic_subset_Ω r hr hx)⟩

end Label

section Density
variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- On the new terms of Core `def:step-operation`, read the old coordinates at the base
point and record the outer variable of the step at index `n + 1`. This is the update
of `CoreTerm.stepFluct` with an arbitrary previous reading. -/
def Density.stepOptReading (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → ScaleForms N C.size
  | none => fun p ↦ p.elim
  | some σ => fun p (y : (ϱ.term p.1).stepTermField c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ) ↦
      Function.update (A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ y)) (n + 1) (CoreTerm.fluctForm hk _ (CoreTerm.stepTermAout y))

/-- The update of the outer fields in Core `def:step-operation` preserves measurability. -/
theorem Density.measurable_stepOptReading {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
    (hA : ∀ i, Measurable (A i)) (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (Density.stepOptReading A σ p) :=
  Density.forall_stepOpt (p := fun σ p ↦ Measurable (Density.stepOptReading A σ p)) fun σ _ p ↦
    (measurable_update' (a := n + 1) (X := fun _ ↦ Form1 N C.size)).comp
      (((hA p.1).comp ((ϱ.term p.1).measurable_stepTermBase c (σ.componentForm p.1)
        (σ.setting p.1) p.2.region p.2.R p.2.newΛ)).prodMk
        ((CoreTerm.measurable_fluctForm hk _).comp CoreTerm.measurable_stepTermAout))

end Density

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Density

/-- Record measurable fluctuation fields on each term of a density (Core `def:density`). -/
abbrev withFluct (ϱ : Density C G n) (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size)
    (hA : ∀ i, Measurable (A i)) : Density C G n where
  Index := ϱ.Index
  term i := (ϱ.term i).withFluct (A i) (hA i)
  couplings := ϱ.couplings

variable {ϱ : Density C G n} {A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size}
  {hA : ∀ i, Measurable (A i)}

@[simp]
theorem couplings_withFluct : (ϱ.withFluct A hA).couplings = ϱ.couplings := rfl

@[simp]
theorem fluct_term_withFluct (i) : ((ϱ.withFluct A hA).term i).fluct = A i := rfl

/-- The factor of [WL] `eq:history-factor` commutes with recording. -/
theorem withFluct_mulFactor (a : ℝ) :
    (ϱ.mulFactor a).withFluct A hA = (ϱ.withFluct A hA).mulFactor a := rfl

/-- Recording leaves the expansion in Core `lem:step-term` unchanged. -/
@[simp]
theorem toDensityExpansion_withFluct :
    (ϱ.withFluct A hA).toDensityExpansion = ϱ.toDensityExpansion := rfl

variable [CompactSpace G.carrier]

/-- The component forms of Core `def:density`(iv) use the unchanged underlying terms. -/
def formWithFluct (f : ∀ i, (ϱ.term i).ComponentForm) :
    ∀ i, ((ϱ.withFluct A hA).term i).ComponentForm := f

variable [NeZero N] {c : DensityConstants C G} {hk : n < C.k}

/-- The hypotheses for integrating out the first class in Core `thm:r-operation`(v)
only read the label, data, block field, measure and integrand. -/
theorem IsIntegratedOutSetting.withFluct {P : ROperationParams} {S : ϱ.ComponentSets}
    {𝔫 : StageNumbers C G} {s : ℝ} (h : ϱ.IsIntegratedOutSetting P S 𝔫 s c) :
    (ϱ.withFluct A hA).IsIntegratedOutSetting P S 𝔫 s c := fun i r ↦
  ⟨(h i r).toHistoryTests_eq, (h i r).hasStageField, (h i r).freshTest_ne_zero,
    (h i r).isBoxWeightMeasurable, (h i r).integrable⟩

/-- The fluctuation fields of Core `lem:step-term` on the terms of the optional step. -/
abbrev stepOptFluct (ϱ : Density C G n) :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) →
      ((ϱ.stepOpt σ).term p).Field → ScaleForms N C.size :=
  stepOptReading (fun i ↦ (ϱ.term i).fluct)

/-- On a term of Core `lem:step-term`, updating the old fluctuation fields gives exactly
`CoreTerm.stepFluct`. -/
theorem stepOptReading_eq_stepFluct (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) (some σ) p =
      (ϱ.term p.1).stepFluct c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ := rfl

/-- With the previous term's own fields, the reading is the update of Core `lem:step-term`. -/
theorem stepOptReading_eq_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    stepOptReading (fun i ↦ (ϱ.term i).fluct) σ = ϱ.stepOptFluct σ := rfl

/-- The record of Core `lem:step-term` is measurable on each field space. -/
theorem measurable_stepOptFluct (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (ϱ.stepOptFluct σ p) :=
  measurable_stepOptReading (fun i ↦ (ϱ.term i).measurable_fluct) σ

/-- The step of Core `lem:step-term` with its outer field, or the empty density when
there are no step data. Packaging the update lets us substitute the optional data. -/
abbrev stepOptWithFluct (ϱ : Density C G n) (σ : Option (ϱ.StepData c hk)) : Density C G (n + 1) :=
  (ϱ.stepOpt σ).withFluct (ϱ.stepOptFluct σ) (measurable_stepOptFluct σ)

section Reading

variable (A) (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
  (y : (ϱ.term p.1).stepTermField c (σ.componentForm p.1) (σ.setting p.1)
    p.2.region p.2.R p.2.newΛ)

/-- Core `lem:step-term` records the new outer variable at index `n + 1`. -/
theorem stepOptReading_self :
    stepOptReading A (some σ) p y (n + 1) =
      CoreTerm.fluctForm hk _ (CoreTerm.stepTermAout y) :=
  Function.update_self ..

/-- At every other index the reading in Core `lem:step-term` is inherited at the base point. -/
theorem stepOptReading_of_ne {i : ℕ} (hi : i ≠ n + 1) :
    stepOptReading A (some σ) p y i =
      A p.1 ((ϱ.term p.1).stepTermBase c (σ.componentForm p.1) (σ.setting p.1)
        p.2.region p.2.R p.2.newΛ y) i :=
  Function.update_of_ne hi ..

end Reading

end Density

section Locality

variable [CompactSpace G.carrier]

section Transfer

variable {t : CoreTerm C G n} {A : t.Field → ScaleForms N C.size}
  {f : t.ComponentForm}

namespace DensityTerm.ComponentForm

/-- Locality on fibres in Core `def:density`(iv) is preserved if the new fields are
constant on each fibre. -/
theorem StateLocal.withFluct (h : f.StateLocal) (hA : Measurable A)
    (hl : ∀ x y, (f.split x).2 = (f.split y).2 → A x = A y) :
    StateLocal (t := t.withFluct A hA) f where
  data_eq := h.data_eq
  data_congr := h.data_congr
  fluct_eq := hl
  pending_eq := h.pending_eq

/-- Component locality for Core `def:preparatory-tests`(iv) is preserved if each bond
reads only the components it meets. -/
theorem ComponentLocal.withFluct (h : f.ComponentLocal) (hA : Measurable A)
    (hl : ∀ x y j (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j)), f.AgreeAt x y hj b →
      C.latticeForm (A x) j b.1 b.2 = C.latticeForm (A y) j b.1 b.2) :
    ComponentLocal (t := t.withFluct A hA) f :=
  ⟨h.data_eq, hl⟩

end DensityTerm.ComponentForm

namespace CoreTerm

/-- Averaging off the domains in Core `lem:step-term` is a condition on data. -/
theorem HasAveragedData.withFluct {κ : ℝ} {hr : G.IsLogRadius κ} (h : t.HasAveragedData hr)
    (hA : Measurable A) : (t.withFluct A hA).HasAveragedData hr :=
  ⟨h.hasAveragedData, h.data_self⟩

/-- The last stage field in Core `thm:r-operation` is formed from the data. -/
theorem HasStageField.withFluct {P : ROperationParams} {𝔫 : StageNumbers C G}
    (h : t.HasStageField P 𝔫) (hA : Measurable A) :
    (t.withFluct A hA).HasStageField P 𝔫 := h

variable [NeZero N] {c : DensityConstants C G}

/-- The history and test support of Core `def:density`(iv) are unchanged. -/
theorem HasHistorySupport.withFluct (h : t.HasHistorySupport c)
    (hA : Measurable A) : (t.withFluct A hA).HasHistorySupport c := h

/-- The tests of the fresh density in Core `lem:box-tests` are unchanged. -/
theorem HasFreshTests.withFluct {P : OperationParams} (h : t.HasFreshTests c P)
    (hA : Measurable A) : (t.withFluct A hA).HasFreshTests c P := h

end CoreTerm

end Transfer

variable [NeZero N]

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- The fields of Core `lem:step-term` are constant on each fibre of the fresh form.
The split stores both the old fibre and the new outer variable. -/
theorem stepOptFluct_eq_of_split_eq (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (p : (ϱ.stepOpt σ).Index) (x y : ((ϱ.stepOpt σ).term p).Field)
    (h : ((stepOptComponentForm a σ p).split x).2 = ((stepOptComponentForm a σ p).split y).2) :
    ϱ.stepOptFluct σ p x = ϱ.stepOptFluct σ p y := by
  cases σ with
  | none => exact p.elim
  | some σ =>
    rw [← stepOptReading_eq_stepOptFluct, stepOptReading_eq_stepFluct σ p]
    obtain ⟨hφ, -, hA⟩ := (CoreTerm.stepTermSplit_snd_eq_iff p.2.newΛ_choice.le).1 h
    exact congrArg₂ (fun φ A ↦ Function.update
      ((ϱ.term p.1).fluct ((σ.componentForm p.1).fibrePoint φ 1)) (n + 1)
      (CoreTerm.fluctForm hk _ A)) hφ hA

/-- At scale `n` the split of Core `lem:step-term` assigns each outer variable to the
component its bond meets. Off the outer bonds the variable is extended by zero. -/
theorem stepOptReading_self_eq_of_agreeAt (A : ∀ i, (ϱ.term i).Field → ScaleForms N C.size)
    (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) (x y : ((ϱ.step σ).term p).Field)
    (b : Fin 4 × Site (C.cellNum n)) (h : (stepComponentForm σ p).AgreeAt x y hk.le b) :
    C.latticeForm (stepOptReading A (some σ) p x) n b.1 b.2 =
      C.latticeForm (stepOptReading A (some σ) p y) n b.1 b.2 := by
  rw [Scales.latticeForm_apply hk.le, Scales.latticeForm_apply hk.le,
    stepOptReading_self A σ p x, stepOptReading_self A σ p y,
    CoreTerm.fluctForm_centre, CoreTerm.fluctForm_centre]
  by_cases hb : C.unitBond n hk b ∈
      (Label.StepChoice.ofCascade p.2.region p.2.R p.2.newΛ).outerBonds p.2.newΛ
  · have hX := (ϱ.term p.1).stepVarComponent_mem_largeComponents c (σ.setting p.1)
      p.2.newΛ_choice.le (.inr (.inr ⟨_, hb⟩))
    have hbX := ((ϱ.term p.1).stepVarComponent_inr_inr_eq_iff c (σ.setting p.1)
      p.2.region p.2.R p.2.newΛ hX).1 rfl
    rw [Equiv.symm_apply_apply] at hbX
    have he := ((CoreTerm.stepTermSplit_snd_apply_eq_iff p.2.newΛ_choice.le
      (X := ⟨_, hX⟩)).1 (h ⟨_, hX⟩ hbX)).2.2 ⟨_, hb⟩ rfl
    rw [Scales.fluctOnBonds_of_mem _ hb, Scales.fluctOnBonds_of_mem _ hb, he]
  · rw [Scales.fluctOnBonds_of_notMem _ hb, Scales.fluctOnBonds_of_notMem _ hb]

/-- At all scales the variables read by Core `def:preparatory-tests`(iv) respect agreement
on the components met by the bond, provided the previous fields did. -/
theorem stepOptFluct_eq_of_agreeAt (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (hf : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ComponentLocal)
    (p : (ϱ.stepOpt σ).Index) (x y : ((ϱ.stepOpt σ).term p).Field)
    (j : ℕ) (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j))
    (h : (stepOptComponentForm a σ p).AgreeAt x y hj b) :
    C.latticeForm (ϱ.stepOptFluct σ p x) j b.1 b.2 =
      C.latticeForm (ϱ.stepOptFluct σ p y) j b.1 b.2 := by
  rw [← stepOptReading_eq_stepOptFluct]
  cases σ with
  | none => exact p.elim
  | some σ =>
    by_cases hjn : j = n
    · subst j
      exact stepOptReading_self_eq_of_agreeAt _ σ p x y b h
    have hi : j + 1 ≠ n + 1 := Nat.succ_ne_succ_iff.mpr hjn
    have he := (componentLocal_stepComponentForm σ p (hf σ rfl p.1)).outerVariables_eq
      x y j hj b h
    change C.latticeForm (((ϱ.step σ).term p).fluct x) j b.1 b.2 =
      C.latticeForm (((ϱ.step σ).term p).fluct y) j b.1 b.2 at he
    rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj] at he
    rw [Scales.latticeForm_apply hj, Scales.latticeForm_apply hj,
      stepOptReading_of_ne _ σ p x hi, stepOptReading_of_ne _ σ p y hi]
    exact he

end Density

end Locality

section Cut

variable (t : CoreTerm C G n)

/-- Keep only the fluctuation fields on the outer bonds of the label after
Core `thm:r-operation`(v). -/
def CoreTerm.cutOuter : CoreTerm C G n :=
  t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
    (t.label.measurable_outerFluct.comp t.measurable_fluct)

@[simp]
theorem CoreTerm.toDensityTerm_cutOuter : t.cutOuter.toDensityTerm = t.toDensityTerm := rfl

@[simp]
theorem CoreTerm.fluct_cutOuter (x : t.Field) :
    t.cutOuter.fluct x = t.label.outerFluct (t.fluct x) := rfl

/-- Apply the cut of Core `thm:r-operation`(v) separately to each term's record. -/
def Density.cutOuter (ϱ : Density C G n) : Density C G n :=
  { ϱ with term i := (ϱ.term i).cutOuter }

@[simp]
theorem Density.couplings_cutOuter (ϱ : Density C G n) :
    ϱ.cutOuter.couplings = ϱ.couplings := rfl

@[simp]
theorem Density.toDensityExpansion_cutOuter (ϱ : Density C G n) :
    ϱ.cutOuter.toDensityExpansion = ϱ.toDensityExpansion := rfl

@[simp]
theorem Density.fluct_term_cutOuter (ϱ : Density C G n) (i : ϱ.Index) (x : (ϱ.term i).Field) :
    (ϱ.cutOuter.term i).fluct x = (ϱ.term i).label.outerFluct ((ϱ.term i).fluct x) :=
  (ϱ.term i).fluct_cutOuter x

end Cut

variable [CompactSpace G.carrier] {t : CoreTerm C G n}

/-- Cutting the record after Core `thm:r-operation`(v) leaves the averaged data unchanged. -/
theorem CoreTerm.HasAveragedData.cutOuter {κ : ℝ} {hr : G.IsLogRadius κ}
    (h : t.HasAveragedData hr) : t.cutOuter.HasAveragedData hr :=
  h.withFluct _

/-- The cut preserves the history and test support of Core `def:density`(iv). -/
theorem CoreTerm.HasHistorySupport.cutOuter [NeZero N] {c : DensityConstants C G}
    (h : t.HasHistorySupport c) : t.cutOuter.HasHistorySupport c :=
  h.withFluct _

namespace DensityTerm.ComponentForm

variable {f : t.ComponentForm}

/-- Cutting the record after Core `thm:r-operation`(v) preserves equality on fibres. -/
theorem StateLocal.cutOuter (h : f.StateLocal) : StateLocal (t := t.cutOuter) f :=
  h.withFluct _ fun x y he ↦ congrArg t.label.outerFluct (h.fluct_eq x y he)

/-- Restricting to the outer bonds after Core `thm:r-operation`(v) preserves component
locality since the cut is fixed by the label. -/
theorem ComponentLocal.cutOuter (h : f.ComponentLocal) :
    ComponentLocal (t := t.cutOuter) f := by
  refine h.withFluct _ fun x y j hj b hb ↦ ?_
  have he := h.outerVariables_eq x y j hj b hb
  rw [CoreTerm.outerVariables_eq_latticeForm, CoreTerm.outerVariables_eq_latticeForm] at he
  simp only [Scales.latticeForm_apply hj, Label.outerFluct] at he ⊢
  rw [he]

/-- Fibre locality for the explicit outer record of Core `thm:r-operation`(v). -/
theorem StateLocal.outerFluct (h : f.StateLocal) :
    StateLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f :=
  h.cutOuter

/-- Component locality for the explicit outer record of Core `thm:r-operation`(v). -/
theorem ComponentLocal.outerFluct (h : f.ComponentLocal) :
    ComponentLocal (t := t.withFluct (fun x ↦ t.label.outerFluct (t.fluct x))
      (t.label.measurable_outerFluct.comp t.measurable_fluct)) f :=
  h.cutOuter

end DensityTerm.ComponentForm

end CoreLean.WilsonLoop
