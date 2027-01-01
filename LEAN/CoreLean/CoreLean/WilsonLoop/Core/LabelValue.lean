module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.OpenPos
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PointDensity

/-!
# The trivial label and the value of a labelled part of a density at a block field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`) calls
*trivial term* `ℓ₀` the term with `Ω_j = Λ_j = 𝕋` for every `j`; "its reference data, the trivial
field, lie in the support of all its test functions".  The flat values of the dressed loops
(`lem:flat-values`, `eq:flat-value-ratio`) and the recovery of the step factor (the paragraph
before `eq:recover-step`) read the densities of the construction on it: Supplement
`S-prop:flat-values` lets `N_j[F](1; ℓ₀)` be "the density, with respect to the Haar measure of
`V_j`, of the part of [`N_j[F]`] which carries the label `ℓ₀`, at `V_j = 1`".  This file provides
these notions for the densities of the Core.

## Main statements and definitions

* `Label.eq_top_iff`: a label is the label without large fields (`Label.top`, the label of `ℓ₀`)
  iff its regions `Λ_j` are the whole torus: `Ω_j = 𝕋`, `S_j = ∅` and the absence of relic regions
  follow.
* `Label.step_eq_top_iff`, `Label.rLabel_eq_top`: the label of `ℓ₀` comes by a step only from the
  label of `ℓ₀` with `Λ_{n+1} = 𝕋`, and the `𝐑`-operation keeps it.
* `Label.noLargeFields_iff_eq_top`: a label has no large fields iff it is the label of `ℓ₀`.
* `Density.label_term_step_eq_top_iff`: the terms of `T ϱ` with the label of `ℓ₀`.
* `Density.labelPart ϱ ℓ`: the part of `ϱ` which carries the label `ℓ`, as a set function (the sum
  of the complex measures of the terms with the label `ℓ`).
* `Density.HasLabelValue ϱ ℓ V v`: that part has the density `v` with respect to the Haar measure
  at the block field `V` (`MeasureTheory.HasDensityAt`); `Density.labelValue ϱ ℓ V`: that density
  (`MeasureTheory.densityAt`).
* `Density.hasLabelValue_of_unique`, `Density.labelValue_eq_of_unique`: when one term carries the
  label and its block field is a measure-preserving coordinate of its fields ("the operation `𝐓_j`
  holds no integrations", [WL] the proof of `lem:flat-values`), the value is its integrand at the
  field over `V`, if that is continuous there.
* `DensityTerm.blockEquiv`: a term with the label of `ℓ₀` (no region of large fields) and a
  component form has its block field as a measure-preserving coordinate of its fields.
* `CoreTerm.blockEquiv_mulIntegrand_symm_apply`, `CoreTerm.blockEquiv_mulFactor_symm_apply`: a
  further factor of the integrand, such as the factor of a history, keeps the block coordinate.
* `Density.hasLabelValue_of_forall`, `Density.hasLabelValue_top`: when every term with the label
  has such a coordinate, the value is the sum of the values at `V` of representatives of their
  integrands continuous at `V`; for the label of `ℓ₀` every term with a component form has one.
* `Density.exists_hasLabelValue_top_pos`: the value of the part with the label of `ℓ₀` is a
  positive number when the densities of the terms are positive, their integrands have
  representatives continuous at the field over `V` and one of them is continuous and positive
  there.

## Implementation notes

* **The label, not the index.**  The terms of a density are indexed more finely than by their
  labels (the choices of a step, the orientations of the `𝐑`-operation, see `Density.step`,
  `Density.rOperationMean`), and the `𝐑`-operation can give the label of `ℓ₀` to a part of a term
  with large fields, all of whose components it treats in the first class.  [WL]'s term `ℓ₀` is
  the part of the density with that label, the sum over all these terms (`labelPart`).
* **The value at a block field** is the density of a measure at a point, which is defined only
  through a limit; `labelValue` is the limit of the averages over the sets shrinking to `V`, the
  value of the density wherever it is continuous (`ContinuousAt.hasDensityAt_setIntegral`).
  Statements about the value are made with `HasLabelValue`, which asserts that the limit exists,
  so that they never speak of the junk value of `labelValue`.

## References

* [WL] `sec:reference-gas`, `lem:flat-values`, `eq:flat-value-ratio`, the paragraph before
  `eq:recover-step`; Supplement `S-prop:flat-values`.
* Core `def:label`, `def:step-regions`, the new label after `lem:r-integrals`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem}

/-! ### The label of the trivial term -/

namespace Label

variable {n : ℕ}

/-- **A label is the label without large fields iff its regions `Λ_j` are the torus** ([WL]
`sec:reference-gas`: "the trivial term `ℓ₀` is the term with `Ω_j = Λ_j = 𝕋` for every `j`"):
`Λ_j ⊆ Ω_j` gives `Ω_j = 𝕋`, `S_j ∩ Λ_j = ∅` gives `S_j = ∅`, and a relic region, a nonempty set
of the region `Z_m` of large fields, cannot exist. -/
theorem eq_top_iff {ℓ : Label C n} : ℓ = top C n ℓ.ord_le ↔ ∀ j ≤ n, ℓ.Λ j = univ := by
  refine ⟨fun h j hj ↦ by rw [h]; simp [hj], fun h ↦ ?_⟩
  have hΩ : ∀ j ≤ n, ℓ.Ω j = univ := fun j hj ↦ eq_univ_of_forall fun x ↦
    ℓ.Λ_subset_Ω j (by rw [h j hj]; exact mem_univ x)
  ext1
  · funext j
    by_cases hj : j ≤ n
    · simp [hΩ j hj, hj]
    · simp [ℓ.Ω_of_lt j (by omega), hj]
  · funext j
    by_cases hj : j ≤ n
    · simp [h j hj, hj]
    · simp [ℓ.Λ_of_lt j (by omega), hj]
  · funext j
    by_cases hj : j ≤ n
    · have hd := ℓ.disjoint_S_Λ j
      rw [h j hj] at hd
      exact eq_empty_of_forall_notMem fun x hx ↦ disjoint_left.1 hd hx (mem_univ x)
    · rw [ℓ.S_of_lt j (by omega), top_S]
  · refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    have hX := ℓ.relic_disjoint_Λ p hp
    rw [h p.1 (ℓ.relic_scale p hp).2] at hX
    obtain ⟨x, hx⟩ := (ℓ.relic_box p hp).nonempty
    exact disjoint_left.1 hX hx (mem_univ x)

/-- **The step forms the label without large fields exactly from the label without large fields,
with `Λ_{n+1} = 𝕋`** (Core, the remark after `def:step-regions`; [WL] `sec:reference-gas`): then
`Ω_{n+1} = 𝕋` and `S_{n+1} = ∅` follow (`eq_top_iff`). -/
theorem step_eq_top_iff {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    ℓ.step σ hLR = top C (n + 1) hk ↔ ℓ = top C n ℓ.ord_le ∧ σ.newΛ = univ := by
  rw [eq_top_iff, eq_top_iff, ← (C.r (n + 1) hk).unionSites_inj, CubeGrid.unionSites_univ]
  have hΛ : ∀ j, (ℓ.step σ hLR).Λ j =
      Function.update ℓ.Λ (n + 1) ((C.r (n + 1) hk).unionSites σ.newΛ) j := fun _ ↦ rfl
  simp only [hΛ]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨h, h'⟩ j hj ↦ ?_⟩
  · simpa [Function.update_of_ne (show j ≠ n + 1 by omega)] using h j (by omega)
  · simpa using h (n + 1) le_rfl
  · rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact h j (by omega)
    · rw [Function.update_self, h']

/-- **The `𝐑`-operation keeps the label without large fields** (Core, the new label after
`lem:r-integrals`: the regions `Λ_j` only grow). -/
theorem rLabel_eq_top {ℓ : Label C n} {hn : n ≤ C.k} (h : ℓ = top C n hn) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) : rLabel ρ hLR = top C n hn := by
  refine eq_top_iff.2 fun j hj ↦ eq_univ_of_forall fun x ↦ ?_
  have hΛ : ℓ.Λ j = univ := by rw [h]; simp [hj]
  simp only [rLabel]
  split_ifs <;> simp [hΛ]

/-- **A label has no large fields iff it is the label of `ℓ₀`** ([WL] `sec:identity`: "the term
`ℓ₀` is the one whose large-field region `Z_{K'}` is empty; by the nesting it has
`Ω_j = Λ_j = 𝕋` for every `j ≤ K'`"; `noLargeFields_iff_Z_eq_empty`). -/
theorem noLargeFields_iff_eq_top {ℓ : Label C n} : ℓ.NoLargeFields ↔ ℓ = top C n ℓ.ord_le := by
  rw [eq_top_iff]
  exact ⟨fun h _ hj ↦ h.Λ_eq_univ hj, fun h ↦ h n le_rfl⟩

/-- The label of `ℓ₀` has no large fields at its order. -/
theorem Z_eq_empty_of_eq_top {ℓ : Label C n} {hn : n ≤ C.k} (h : ℓ = top C n hn) : ℓ.Z n = ∅ := by
  rw [h]
  exact top_Z le_rfl

/-- **Without large fields at the order `n` every bond of `T^{(n)}` is Haar distributed** (Core,
`def:density`(iv)): a bond which is not has an end in `Z_n`
(`mem_bondsMeeting_Z_of_notMem_haarBonds`). -/
theorem haarBonds_eq_univ_of_Z_eq_empty {ℓ : Label C n} (h : ℓ.Z n = ∅) : ℓ.haarBonds = univ :=
  eq_univ_of_forall fun _ ↦ by_contra fun hb ↦ by
    simpa [h] using mem_bondsMeeting_Z_of_notMem_haarBonds hb

/-- Without large fields at the order `n` there are no components. -/
theorem isEmpty_largeComponents_of_Z_eq_empty {ℓ : Label C n} (h : ℓ.Z n = ∅) :
    IsEmpty ℓ.largeComponents :=
  ⟨fun X ↦ by simpa [largeComponents_eq_empty_of_Z_eq_empty h] using X.2⟩

/-- Without large fields at the order `n` there are no bonds off the Haar distributed bonds. -/
theorem isEmpty_notMem_haarBonds_of_Z_eq_empty {ℓ : Label C n} (h : ℓ.Z n = ∅) :
    IsEmpty {b // b ∉ ℓ.haarBonds} :=
  ⟨fun b ↦ b.2 (by simp [haarBonds_eq_univ_of_Z_eq_empty h])⟩

end Label

/-! ### The terms with the label of the trivial term -/

namespace CoreTerm

variable {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- A further factor of the integrand keeps the label. -/
@[simp]
theorem label_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).label = t.label :=
  rfl

/-- The factor of a history keeps the label. -/
@[simp]
theorem label_mulFactor (c : ℝ) : (t.mulFactor c).label = t.label :=
  rfl

end CoreTerm

/-- The Haar measure of the gauge fields charges the nonempty open sets (`Measure.pi` of Haar
measures). -/
instance isOpenPosMeasure_haarField {G : GaugeGroup N} [CompactSpace G.carrier] (m : ℕ)
    [NeZero m] : (haarField G m).IsOpenPosMeasure := by
  unfold haarField
  infer_instance

/-! ### The block coordinate of a term without large fields -/

namespace DensityTerm

variable {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : DensityTerm C G n)
  (h : t.label.Z n = ∅) (hf : Nonempty t.ComponentForm)

/-- **The block field is a coordinate of the fields of a term without large fields** (Core,
`def:density`(iv) at `Z_n = ∅`; [WL], the proof of `lem:flat-values`: "on the trivial term the
operation `𝐓_j` holds no integrations"): every bond is Haar distributed and there are no components,
so the splitting of a component form is a measurable equivalence of the fields with the gauge
fields of `T^{(n)}`, which is the map to `V_n` (`coe_blockEquiv`) and carries the measure of the
term to the Haar measure (`measurePreserving_blockEquiv`).  Being the map to `V_n`, it does not
depend on the component form from which it is built: it asks only that the term have one. -/
noncomputable def blockEquiv : t.Field ≃ᵐ GField G (C.cellNum n) :=
  haveI := Label.isEmpty_largeComponents_of_Z_eq_empty h
  haveI := Label.isEmpty_notMem_haarBonds_of_Z_eq_empty h
  hf.some.split.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.ofUniqueOfUnique _ _)).trans (GField.splitEquiv t.haarBonds).symm)

variable {t}

/-- The block coordinate is the map to `V_n`. -/
@[simp]
theorem coe_blockEquiv : ⇑(t.blockEquiv h hf) = t.toBlock := by
  have := Label.isEmpty_notMem_haarBonds_of_Z_eq_empty h
  funext x
  rw [hf.some.toBlock_eq, GField.glue_eq_splitEquiv_symm]
  exact congrArg (GField.splitEquiv t.haarBonds).symm (Prod.ext rfl (Subsingleton.elim _ _))

/-- **The field over a block field `V`** is the field whose block field is `V`. -/
theorem blockEquiv_symm_eq_iff {V : GField G (C.cellNum n)} {x : t.Field} :
    (t.blockEquiv h hf).symm V = x ↔ t.toBlock x = V := by
  rw [MeasurableEquiv.symm_apply_eq, coe_blockEquiv, eq_comm]

/-- The block field of the field over `V` is `V`. -/
@[simp]
theorem toBlock_blockEquiv_symm (V : GField G (C.cellNum n)) :
    t.toBlock ((t.blockEquiv h hf).symm V) = V :=
  (blockEquiv_symm_eq_iff h hf).1 rfl

/-- The block coordinate carries the measure of the term to the Haar measure. -/
theorem measurePreserving_blockEquiv :
    MeasurePreserving (t.blockEquiv h hf) t.measure (haarField G (C.cellNum n)) := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty h
  have := Label.isEmpty_notMem_haarBonds_of_Z_eq_empty h
  -- with no components the density `∏_X w_X` is `1`
  have hs := hf.some.measurePreserving_split
  simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.coe_one] at hs
  rw [show (fun _ ↦ (1 : ENNReal)) = 1 from rfl, withDensity_one] at hs
  refine (GField.measurePreserving_splitEquiv G t.haarBonds).symm.comp
    (((MeasurePreserving.id _).prod ⟨(MeasurableEquiv.ofUniqueOfUnique _ _).measurable, ?_⟩).comp
      hs)
  rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac'
    (MeasurableEquiv.ofUniqueOfUnique _ _).measurable]
  exact congrArg _ (Subsingleton.elim _ _)

end DensityTerm

namespace CoreTerm

variable {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

/-- **A further factor of the integrand keeps the block coordinate** (`DensityTerm.blockEquiv`):
both coordinates are the map to `V_n`, which the factor does not change, whatever the component
forms (`DensityTerm.blockEquiv_symm_eq_iff`). -/
-- Stated once here: the proof term elaborated inline at a use site, with the terms of a step,
-- timed out in `whnf`.
theorem blockEquiv_mulIntegrand_symm_apply (g : t.Field → ℂ) (hg : Measurable g)
    (h : t.label.Z n = ∅) (hf : Nonempty (t.mulIntegrand g hg).ComponentForm)
    (hf' : Nonempty t.ComponentForm) (V : GField G (C.cellNum n)) :
    ((t.mulIntegrand g hg).blockEquiv h hf).symm V = (t.blockEquiv h hf').symm V :=
  (DensityTerm.blockEquiv_symm_eq_iff (t := (t.mulIntegrand g hg).toDensityTerm) h hf).2
    (DensityTerm.toBlock_blockEquiv_symm h hf' V)

/-- **The factor of a history keeps the block coordinate**
(`blockEquiv_mulIntegrand_symm_apply`). -/
theorem blockEquiv_mulFactor_symm_apply (a : ℝ) (h : t.label.Z n = ∅)
    (hf : Nonempty (t.mulFactor a).ComponentForm) (hf' : Nonempty t.ComponentForm)
    (V : GField G (C.cellNum n)) :
    ((t.mulFactor a).blockEquiv h hf).symm V = (t.blockEquiv h hf').symm V :=
  t.blockEquiv_mulIntegrand_symm_apply _ _ h hf hf' V

end CoreTerm

/-! ### The density of a term at a point of its block coordinate -/

namespace ExpansionTerm

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The complex measure of a term in block coordinates** ([WL] `eq:term-integral`, proof of
`lem:flat-values`). If the block map is a measure-preserving equivalence `e` and the integrand
`F` is integrable, the complex measure of each measurable set is the integral of `F ∘ e⁻¹`
over that set against `μ`. -/
theorem complexMeasure_eq_setIntegral_of_measurePreserving
    (t : ExpansionTerm X) (e : t.Field ≃ᵐ X)
    (he : ∀ y, t.toBlock y = e y) (hμ : MeasurePreserving e t.measure μ)
    (hF : Integrable t.integrand t.measure) {s : Set X} (hs : MeasurableSet s) :
    t.complexMeasure s = ∫ x in s, t.integrand (e.symm x) ∂μ := by
  rw [complexMeasure_apply _ hF hs, funext he,
    ← hμ.setIntegral_preimage_emb e.measurableEmbedding]
  simp only [MeasurableEquiv.symm_apply_apply]

end

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ]

/-- **The density of a term without integrations at a point** ([WL], the proof of
`lem:flat-values`): if the map to the block field is a measure-preserving coordinate `e` of the
fields and the integrand is integrable, the complex measure `𝐓[F]` of the term has at `x` the
density `g x` for every function `g` almost everywhere equal to `F ∘ e⁻¹` and continuous at `x`.
With `g = F ∘ e⁻¹` this is the value of the integrand at `e⁻¹ x`, when it is continuous there. -/
theorem hasDensityAt_complexMeasure (t : ExpansionTerm X) (e : t.Field ≃ᵐ X)
    (he : ∀ y, t.toBlock y = e y) (hμ : MeasurePreserving e t.measure μ)
    (hF : Integrable t.integrand t.measure) {g : X → ℂ}
    (hg : (fun x ↦ t.integrand (e.symm x)) =ᵐ[μ] g) {x : X} (hc : ContinuousAt g x) :
    HasDensityAt t.complexMeasure μ x (g x) := by
  have hm : Measurable fun x ↦ t.integrand (e.symm x) :=
    t.measurable_integrand.comp e.symm.measurable
  refine (hasDensityAt_congr fun s hs ↦ ?_).2
    (hc.hasDensityAt_setIntegral (hm.aestronglyMeasurable.congr hg).stronglyMeasurableAtFilter)
  rw [t.complexMeasure_eq_setIntegral_of_measurePreserving e he hμ hF hs]
  exact setIntegral_congr_ae hs (hg.mono fun _ h _ ↦ h)

end ExpansionTerm

namespace Density

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} (ϱ : Density C G n)

/-- **The terms of `T ϱ` with the label of `ℓ₀`** (Core, `eq:step-term`): the new terms
`(Ω_{n+1}, 𝖱, Λ_{n+1})` of the terms of `ϱ` with the label of `ℓ₀` whose region `Λ_{n+1}` is the
torus (`Label.step_eq_top_iff`). -/
theorem label_term_step_eq_top_iff {c : DensityConstants C G} {hk : n < C.k}
    (σ : ϱ.StepData c hk) (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    ((ϱ.step σ).term ⟨i, q⟩).label = Label.top C (n + 1) hk ↔
      (ϱ.term i).label = Label.top C n (ϱ.term i).label.ord_le ∧
        q.newΛ = univ := by
  rw [label_term_step, Label.step_eq_top_iff, Label.StepTermIndex.newΛ_choice]

/-! ### The part with a label and its value at a block field -/

/-- **The part of a density which carries a label** (Supplement `S-prop:flat-values`: "the part of
it which carries the label `ℓ₀`"), as a set function: the sum of the complex measures
`𝐓_i[F_i]` of the terms with the label `ℓ`.  The index type is countable; the sum is the value of
the part where the measures of the terms are summable on the set, which the bounds of the
densities of the construction give (Core `thm:inductive`), and `0` elsewhere (`tsum`). -/
def labelPart (ℓ : Label C n) (s : Set (GField G (C.cellNum n))) : ℂ :=
  ∑' i : {i : ϱ.Index // (ϱ.term i).label = ℓ}, (ϱ.term i).complexMeasure s

/-- **The part with a label has the value `v` at a block field** (Supplement `S-prop:flat-values`,
`N_j[F](V; ℓ) = v`): the density at `V` of `labelPart ϱ ℓ` with respect to the Haar measure is `v`
(`MeasureTheory.HasDensityAt`). -/
def HasLabelValue (ℓ : Label C n) (V : GField G (C.cellNum n)) (v : ℂ) : Prop :=
  HasDensityAt (ϱ.labelPart ℓ) (haarField G (C.cellNum n)) V v

/-- **The value of the part with a label at a block field** (Supplement `S-prop:flat-values`,
`N_j[F](1; ℓ₀)`: "the density, with respect to the Haar measure of `V_j`, of the part of it which
carries the label `ℓ₀`, at `V_j = 1`"): the density at `V` of `labelPart ϱ ℓ` with respect to the
Haar measure (`MeasureTheory.densityAt`); it is `v` when the part has the value `v`
(`HasLabelValue.labelValue_eq`), and junk when it has none. -/
def labelValue (ℓ : Label C n) (V : GField G (C.cellNum n)) : ℂ :=
  densityAt (ϱ.labelPart ℓ) (haarField G (C.cellNum n)) V

variable {ϱ}

omit [NeZero N] in
theorem HasLabelValue.labelValue_eq {ℓ : Label C n} {V : GField G (C.cellNum n)} {v : ℂ}
    (h : ϱ.HasLabelValue ℓ V v) : ϱ.labelValue ℓ V = v :=
  HasDensityAt.densityAt_eq h

variable (ϱ)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The part with a label carried by a single term is the measure of that term. -/
theorem labelPart_of_unique {ℓ : Label C n} {i₀ : ϱ.Index}
    (h : ∀ i, (ϱ.term i).label = ℓ ↔ i = i₀) (s : Set (GField G (C.cellNum n))) :
    ϱ.labelPart ℓ s = (ϱ.term i₀).complexMeasure s :=
  tsum_eq_single (f := fun i : {i : ϱ.Index // (ϱ.term i).label = ℓ} ↦ (ϱ.term i).complexMeasure s)
    ⟨i₀, (h i₀).2 rfl⟩ fun j hj ↦ absurd (Subtype.ext ((h j.1).1 j.2)) hj

omit [NeZero N] in
/-- **The value at a block field of a part carried by one term without integrations** ([WL], the
proof of `lem:flat-values`: "on the trivial term the operation `𝐓_j` holds no integrations"): if
one term carries the label `ℓ` and its block field is a measure-preserving coordinate `e` of its
fields, the part has at `V` the value of the integrand at the field `e⁻¹ V`, if the integrand is
integrable and continuous there. -/
theorem hasLabelValue_of_unique {ℓ : Label C n} {i₀ : ϱ.Index}
    (h : ∀ i, (ϱ.term i).label = ℓ ↔ i = i₀)
    (e : (ϱ.term i₀).Field ≃ᵐ GField G (C.cellNum n)) (he : ∀ x, (ϱ.term i₀).toBlock x = e x)
    (hμ : MeasurePreserving e (ϱ.term i₀).measure (haarField G (C.cellNum n)))
    (hF : Integrable (ϱ.term i₀).integrand (ϱ.term i₀).measure) {V : GField G (C.cellNum n)}
    (hc : ContinuousAt (fun V ↦ (ϱ.term i₀).integrand (e.symm V)) V) :
    ϱ.HasLabelValue ℓ V ((ϱ.term i₀).integrand (e.symm V)) :=
  (hasDensityAt_congr fun s _ ↦ ϱ.labelPart_of_unique h s).2
    ((ϱ.term i₀).toExpansionTerm.hasDensityAt_complexMeasure e he hμ hF EventuallyEq.rfl hc)

omit [NeZero N] in
/-- **The value at a block field of a part carried by one term without integrations**
(`hasLabelValue_of_unique`). -/
theorem labelValue_eq_of_unique {ℓ : Label C n} {i₀ : ϱ.Index}
    (h : ∀ i, (ϱ.term i).label = ℓ ↔ i = i₀)
    (e : (ϱ.term i₀).Field ≃ᵐ GField G (C.cellNum n)) (he : ∀ x, (ϱ.term i₀).toBlock x = e x)
    (hμ : MeasurePreserving e (ϱ.term i₀).measure (haarField G (C.cellNum n)))
    (hF : Integrable (ϱ.term i₀).integrand (ϱ.term i₀).measure) {V : GField G (C.cellNum n)}
    (hc : ContinuousAt (fun V ↦ (ϱ.term i₀).integrand (e.symm V)) V) :
    ϱ.labelValue ℓ V = (ϱ.term i₀).integrand (e.symm V) :=
  (ϱ.hasLabelValue_of_unique h e he hμ hF hc).labelValue_eq

omit [NeZero N] in
/-- **The value at a block field of a part carried by finitely many terms without integrations**
(Supplement `S-prop:flat-values`; [WL], the proof of `lem:flat-values`): if the block field of every
term with the label `ℓ` is a measure-preserving coordinate `e i` of its fields and its integrand is
integrable, the part has at `V` the value `∑ i, g i V` for all functions `g i` almost everywhere
equal to the integrands read in these coordinates, `F_i ∘ (e i)⁻¹`, and continuous at `V`.  The
terms are indexed more finely than by their labels, so that several may carry one label (see the
module docstring); with one, and `g = F ∘ e⁻¹`, this is `hasLabelValue_of_unique`.

The integrands are asked to have representatives continuous at `V`, not to be continuous there:
an integrand may read data which are determined only almost everywhere (the densities of the
integrals of the `𝐑`-operation, `ROperationData.IsConstruction`), and its value at the single
field `V` is then not determined by them. -/
theorem hasLabelValue_of_forall {ℓ : Label C n}
    [Fintype {i : ϱ.Index // (ϱ.term i).label = ℓ}]
    (e : ∀ i : {i : ϱ.Index // (ϱ.term i).label = ℓ},
      (ϱ.term i).Field ≃ᵐ GField G (C.cellNum n))
    (he : ∀ (i : {i : ϱ.Index // (ϱ.term i).label = ℓ}) y, (ϱ.term i).toBlock y = e i y)
    (hμ : ∀ i : {i : ϱ.Index // (ϱ.term i).label = ℓ},
      MeasurePreserving (e i) (ϱ.term i).measure (haarField G (C.cellNum n)))
    (hF : ∀ i : {i : ϱ.Index // (ϱ.term i).label = ℓ},
      Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (g : {i : ϱ.Index // (ϱ.term i).label = ℓ} → GField G (C.cellNum n) → ℂ)
    (hg : ∀ i : {i : ϱ.Index // (ϱ.term i).label = ℓ},
      (fun V ↦ (ϱ.term i).integrand ((e i).symm V)) =ᵐ[haarField G (C.cellNum n)] g i)
    {V : GField G (C.cellNum n)} (hc : ∀ i, ContinuousAt (g i) V) :
    ϱ.HasLabelValue ℓ V (∑ i, g i V) := by
  refine (hasDensityAt_congr fun s _ ↦ ?_).2 (HasDensityAt.finsetSum fun i _ ↦
    (ϱ.term i).toExpansionTerm.hasDensityAt_complexMeasure (e i) (he i) (hμ i) (hF i) (hg i)
      (hc i))
  rw [labelPart, tsum_fintype]

variable {hn : n ≤ C.k} (f : ∀ i, (ϱ.term i).ComponentForm)

omit [NeZero N] in
/-- **The value of the part with the label of `ℓ₀` at a block field** (Supplement
`S-prop:flat-values`, `N_j[F](V; ℓ₀)`; [WL], the proof of `lem:flat-values`: "on the trivial term
the operation `𝐓_j` holds no integrations"): the block field of a term with the label of `ℓ₀` is a
measure-preserving coordinate of its fields (`DensityTerm.blockEquiv`), and the part
has at `V` the value `∑ i, g i V` for all functions `g i` almost everywhere equal to the integrands
of these terms read in that coordinate and continuous at `V` (`hasLabelValue_of_forall`), if the
integrands are integrable. -/
theorem hasLabelValue_top [Fintype {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}]
    (hF : ∀ i, (ϱ.term i).label = Label.top C n hn →
      Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (g : {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn} → GField G (C.cellNum n) → ℂ)
    (hg : ∀ i : {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}, (fun V ↦ (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top i.2) ⟨f i⟩).symm V)) =ᵐ[haarField G _]
        g i)
    {V : GField G (C.cellNum n)} (hc : ∀ i, ContinuousAt (g i) V) :
    ϱ.HasLabelValue (Label.top C n hn) V (∑ i, g i V) :=
  ϱ.hasLabelValue_of_forall (fun i ↦ (ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top i.2) ⟨f i⟩)
    (fun _ y ↦ congrFun (DensityTerm.coe_blockEquiv _ _).symm y)
    (fun _ ↦ DensityTerm.measurePreserving_blockEquiv _ _) (fun i ↦ hF i i.2) g hg hc

open scoped ComplexOrder in
variable (hn) in
/-- **A term with the label of `ℓ₀` is continuous on a region and positive at a block field** ([WL]
`sec:reference-gas`: the term of the trivial term, whose "reference data, the trivial field, lie in
the support of all its test functions"): some term with the label of `ℓ₀` and a component form has,
read in its block coordinate (`DensityTerm.blockEquiv`), an integrand continuous at every block
field of the set `U` and positive at `V`.  With `V ∈ U` it is the hypothesis on one term of
`exists_hasLabelValue_top_pos`.

The set `U` is the region on which the continuity is carried from one order to the next: the step
integrates the old term over the fibres of the new block field, which leave every neighbourhood of
the trivial field, so that the continuity at the trivial field alone is not carried
(`HistoryTests.StepIdentitySetting.fibreReach`).  Its complement plays the part of a closed set off
which the term is continuous and which the fibres meet in a null set. -/
def HasContinuousPositiveTopTerm (U : Set (GField G (C.cellNum n))) (V : GField G (C.cellNum n)) :
    Prop :=
  ∃ i, ∃ h : (ϱ.term i).label = Label.top C n hn, ∃ hf : Nonempty (ϱ.term i).ComponentForm,
    (∀ W ∈ U, ContinuousAt (fun V ↦ (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)) W) ∧
    0 < (ϱ.term i).integrand (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)

omit [NeZero N] in
/-- A term continuous on a region is continuous on a smaller one. -/
theorem HasContinuousPositiveTopTerm.mono {U U' : Set (GField G (C.cellNum n))}
    {V : GField G (C.cellNum n)} (h : ϱ.HasContinuousPositiveTopTerm hn U V) (hU : U' ⊆ U) :
    ϱ.HasContinuousPositiveTopTerm hn U' V :=
  let ⟨i, hi, hf, hc, hpos⟩ := h
  ⟨i, hi, hf, fun W hW ↦ hc W (hU hW), hpos⟩

open scoped ComplexOrder in
omit [NeZero N] in
/-- **The part of a positive density with the label of `ℓ₀` has a positive value at a block field**
([WL] `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) > 0`) if the integrands of its terms are integrable and
have representatives continuous at that field (`hasLabelValue_top`), and one of them is itself
continuous and positive there (`HasContinuousPositiveTopTerm` on a set `U ∋ V`).  That one agrees
with its representative at the field (`ContinuousAt.eq_of_ae_eq`: the Haar measure charges the open
sets); the representatives of the
others are nonnegative there, since the integrands are nonnegative and the nonnegative complex
numbers are a closed set (`ContinuousAt.mem_of_ae_mem`). -/
theorem exists_hasLabelValue_top_pos [Finite ϱ.Index] (hpos : ϱ.toDensityExpansion.IsPositive)
    (hF : ∀ i, (ϱ.term i).label = Label.top C n hn →
      Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {V : GField G (C.cellNum n)}
    (hc : ∀ i (h : (ϱ.term i).label = Label.top C n hn), ∃ g : GField G (C.cellNum n) → ℂ,
      (fun V ↦ (ϱ.term i).integrand
        (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) ⟨f i⟩).symm V))
        =ᵐ[haarField G _] g ∧ ContinuousAt g V)
    {U : Set (GField G (C.cellNum n))} (h₀ : ϱ.HasContinuousPositiveTopTerm hn U V)
    (hV : V ∈ U) : ∃ r : ℝ, 0 < r ∧ ϱ.HasLabelValue (Label.top C n hn) V r := by
  have := Fintype.ofFinite {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}
  choose g hg hgc using hc
  have hv := ϱ.hasLabelValue_top f hF (fun i ↦ g i i.2) (fun i ↦ hg i i.2) fun i ↦ hgc i i.2
  set v := ∑ i : {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}, g i i.2 V
  obtain ⟨i₀, h, _, hc₀, hi₀⟩ := h₀
  have hnn : ∀ i : {i : ϱ.Index // (ϱ.term i).label = Label.top C n hn}, 0 ≤ g i i.2 V :=
    fun i ↦ (hgc i i.2).mem_of_ae_mem (μ := haarField G _) isClosed_Ici
      ((hg i i.2).mono fun _ h ↦ h ▸ hpos i.1 _)
  have hv0 : 0 < v := Finset.sum_pos' (fun i _ ↦ hnn i)
    ⟨⟨i₀, h⟩, Finset.mem_univ _, ((hc₀ V hV).eq_of_ae_eq (hgc i₀ h) (hg i₀ h)) ▸ hi₀⟩
  exact ⟨v.re, (Complex.pos_iff.1 hv0).1, by rwa [← Complex.eq_re_of_ofReal_le hv0.le]⟩

end Density

end WilsonLoop

end CoreLean
