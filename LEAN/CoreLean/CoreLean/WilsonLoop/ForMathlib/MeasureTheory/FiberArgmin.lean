module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
public import CoreLean.WilsonLoop.ForMathlib.Topology.FiberArgmin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Separation.GDelta

/-!
# Measurability of the observable at the minimisers over the fibres of a closed relation

Let `R ⊆ X × Y` be a closed relation into a compact space `Y`, `A : Y → γ` a continuous cost and
`φ : Y → β` a continuous observable. The largest value of `φ` over the minimisers of `A` on the
fibre of `R` over `x` (`SetRel.fiberArgminSup`, `SetRel.fiberArgminSupOrTop`) is a Borel
function of `x`. No measurable selection of minimisers is needed: by
`SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop` it is a countable infimum of the largest
values of `φ` over strict sublevel sets, and `{x | t < R.fiberSublevelSup A φ c x}` is the
preimage under `R` of an open set, a countable union of closed sets when `Y` is perfectly normal.

## Main results

* `SetRel.measurableSet_preimage`: if `Y` is compact and perfectly normal (e.g. compact
  metrisable) and `R` is closed, the preimage under `R` of an open set is Borel (an `F_σ`).
* `SetRel.measurable_fiberSublevelSup`, `SetRel.measurable_fiberArgminSupOrTop`,
  `SetRel.measurable_fiberArgminSup`: Borel measurability in the parameter.
* `SetRel.measurable_of_mem_fiberArgmin`: when the minimiser over every parameter is unique and
  `X`, `Y` are Polish, a map picking it is measurable (by the Borel graph theorem
  `measurable_of_measurableSet_graph`).

## Implementation notes

These are Mathlib candidates, for a new file `Mathlib/MeasureTheory/Constructions/Argmin.lean`
(or with the topological part in `Mathlib/Topology/Semicontinuity/Argmin.lean`).

## References

* [C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, 3rd ed., Springer 2006],
  §18.3 (the measurable maximum theorem).

In the project they give the Borel measurability of the plaquette test of the Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii), `eq:plaquette-test`),
`CoreLean.WilsonLoop.measurable_cubeTest`, with `X` the space of gauge fields, `Y` the compact
space of configurations, `R` the closed graph of the constraints, `A` the action and `φ` the
plaquette observable.
-/

@[expose] public section

open Set

variable {X Y γ β : Type*}

namespace SetRel

section Measurability

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [PerfectlyNormalSpace Y] {R : SetRel X Y}

/-- If `Y` is compact and perfectly normal (e.g. compact metrisable) and `R ⊆ X × Y` is closed,
then the preimage under `R` of an open set `V ⊆ Y`, the set of `x` whose fibre meets `V`, is
Borel: it is a countable union of closed sets. -/
theorem measurableSet_preimage (hR : IsClosed R) {V : Set Y} (hV : IsOpen V) :
    MeasurableSet (R.preimage V) := by
  obtain ⟨F, hF, hVF⟩ := isGδ_iff_eq_iInter_nat.1 hV.isClosed_compl.isGδ
  rw [← compl_compl V, hVF, compl_iInter, preimage_iUnion]
  exact .iUnion fun n ↦ (isClosed_preimage hR (hF n).isClosed_compl).measurableSet

variable [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {φ : Y → β}

/-- The largest value of a lower semicontinuous observable over the points of the fibre where an
upper semicontinuous cost is below a level is Borel measurable in the parameter. -/
theorem measurable_fiberSublevelSup [Preorder γ] {A : Y → γ} (hR : IsClosed R)
    (hA : UpperSemicontinuous A) (hφ : LowerSemicontinuous φ) (c : γ) :
    Measurable (R.fiberSublevelSup A φ c) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have h : R.fiberSublevelSup A φ c ⁻¹' Ioi t = R.preimage (A ⁻¹' Iio c ∩ φ ⁻¹' Ioi t) := by
    ext x
    simp only [fiberSublevelSup, Set.mem_preimage, mem_Ioi, lt_iSup_iff, mem_ofPred_eq,
      SetRel.mem_preimage, mem_inter_iff, mem_Iio, exists_prop]
    exact ⟨fun ⟨y, ⟨hy, hyc⟩, hyt⟩ ↦ ⟨y, ⟨hyc, hyt⟩, hy⟩,
      fun ⟨y, ⟨hyc, hyt⟩, hy⟩ ↦ ⟨y, ⟨hy, hyc⟩, hyt⟩⟩
  rw [h]
  exact measurableSet_preimage hR ((hA.isOpen_preimage c).inter (hφ.isOpen_preimage t))

variable [CompleteLinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [DenselyOrdered γ]
  [TopologicalSpace.SeparableSpace γ] [DenselyOrdered β] {A : Y → γ}

/-- **Measurability of the observable at the minimisers.** If `Y` is compact and perfectly
normal (e.g. compact metrisable), `R` is closed, the cost `A` is continuous and does not take
the value `⊤`, and the observable `φ` is continuous, then the largest value of `φ` over the
minimisers, `⊤` on an empty fibre, is Borel measurable in the parameter. -/
theorem measurable_fiberArgminSupOrTop (hR : IsClosed R) (hA : Continuous A)
    (hA_top : ∀ y, A y ≠ ⊤) (hφ : Continuous φ) : Measurable (R.fiberArgminSupOrTop A φ) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense γ
  have hm (d : γ) : MeasurableSet {x | R.fiberInf A x < d} := by
    have h : {x | R.fiberInf A x < d} = R.preimage (A ⁻¹' Iio d) := by
      ext x
      simp only [mem_ofPred_eq, fiberInf_lt_iff, SetRel.mem_preimage, Set.mem_preimage, mem_Iio]
      exact exists_congr fun y ↦ and_comm
    rw [h]
    exact measurableSet_preimage hR (isOpen_Iio.preimage hA)
  have h : R.fiberArgminSupOrTop A φ = fun x ↦
      ⨅ d ∈ D, {x | R.fiberInf A x < d}.piecewise (R.fiberSublevelSup A φ d) (fun _ ↦ ⊤) x := by
    funext x
    rw [← iInf_fiberSublevelSup_eq_fiberArgminSupOrTop hR hA.lowerSemicontinuous hA_top
      hφ.upperSemicontinuous x]
    have hp (d : γ) :
        {x | R.fiberInf A x < d}.piecewise (R.fiberSublevelSup A φ d) (fun _ ↦ ⊤) x =
          ⨅ (_ : R.fiberInf A x < d), R.fiberSublevelSup A φ d x := by
      by_cases hd : R.fiberInf A x < d
      · rw [piecewise_eq_of_mem _ _ _ hd, iInf_pos hd]
      · rw [piecewise_eq_of_notMem _ _ _ hd, iInf_neg hd]
    simp only [hp]
    refine le_antisymm (le_iInf₂ fun d _ ↦ le_iInf fun hd ↦ iInf₂_le d hd) ?_
    refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨d, hdD, hmd, hdc⟩ := hDd.exists_between hc
    exact (iInf₂_le d hdD).trans <| (iInf_le _ hmd).trans (monotone_fiberSublevelSup x hdc.le)
  rw [h]
  exact Measurable.biInf D hDc fun d _ ↦
    (measurable_fiberSublevelSup hR hA.upperSemicontinuous hφ.lowerSemicontinuous d).piecewise
      (hm d) measurable_const

/-- **Measurability of the observable at the minimisers.** Under the hypotheses of
`measurable_fiberArgminSupOrTop`, the largest value of `φ` over the minimisers, `⊥` on an empty
fibre, is Borel measurable in the parameter. -/
theorem measurable_fiberArgminSup (hR : IsClosed R) (hA : Continuous A) (hA_top : ∀ y, A y ≠ ⊤)
    (hφ : Continuous φ) : Measurable (R.fiberArgminSup A φ) := by
  classical
  have h : R.fiberArgminSup A φ = R.dom.piecewise (R.fiberArgminSupOrTop A φ) (fun _ ↦ ⊥) := by
    funext x
    by_cases hx : x ∈ R.dom
    · rw [piecewise_eq_of_mem _ _ _ hx, fiberArgminSupOrTop_of_nonempty hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact fiberArgminSup_eq_bot (not_nonempty_iff_eq_empty.1 hx)
  rw [h]
  exact (measurable_fiberArgminSupOrTop hR hA hA_top hφ).piecewise
    (isClosed_dom hR).measurableSet measurable_const

end Measurability

section UniqueMinimiser

variable [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [CompactSpace Y]
  [CompleteLinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [SecondCountableTopology γ]
  [MeasurableSpace γ] [BorelSpace γ] {R : SetRel X Y} {A : Y → γ}

/-- **Measurability of a unique minimiser.** Let `X` be Polish, `Y` compact Polish, `R` closed
and `A` continuous. If the minimiser over every parameter is unique, then a map `s` which picks
it over the domain of `R`, and is a constant `y₀` off it, is measurable. -/
theorem measurable_of_mem_fiberArgmin (hR : IsClosed R) (hA : Continuous A)
    (huniq : ∀ x, (R.fiberArgmin A x).Subsingleton) {s : X → Y} {y₀ : Y}
    (hs : ∀ x, (Prod.mk x ⁻¹' R).Nonempty → s x ∈ R.fiberArgmin A x)
    (hs₀ : ∀ x, ¬(Prod.mk x ⁻¹' R).Nonempty → s x = y₀) : Measurable s := by
  have hm : Measurable (R.fiberInf A) :=
    (lowerSemicontinuous_fiberInf hR hA.lowerSemicontinuous).measurable
  have h : s.graph = (R ∩ {p | A p.2 ≤ R.fiberInf A p.1}) ∪ R.domᶜ ×ˢ {y₀} := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ R.dom
    · have hy : y ∈ R.fiberArgmin A x ↔ (x, y) ∈ R ∧ A y ≤ R.fiberInf A x := by
        rw [fiberArgmin_eq]
        exact .rfl
      simp only [Function.mem_graph, mem_union, mem_inter_iff, mem_ofPred_eq, mem_prod,
        mem_compl_iff, hx, not_true_eq_false, false_and, or_false, ← hy]
      exact ⟨fun h ↦ h ▸ hs x hx, fun h ↦ huniq x (hs x hx) h⟩
    · have hxR : (x, y) ∉ R := fun h ↦ hx ⟨y, h⟩
      simp only [Function.mem_graph, mem_union, mem_inter_iff, mem_ofPred_eq, mem_prod,
        mem_compl_iff, hx, not_false_eq_true, true_and, hxR, false_and, false_or,
        mem_singleton_iff, hs₀ x hx]
      exact eq_comm
  refine measurable_of_measurableSet_graph ?_
  rw [h]
  exact (hR.measurableSet.inter (measurableSet_le (hA.measurable.comp measurable_snd)
    (hm.comp measurable_fst))).union ((isClosed_dom hR).measurableSet.compl.prod
      (measurableSet_singleton y₀))

end UniqueMinimiser

end SetRel
