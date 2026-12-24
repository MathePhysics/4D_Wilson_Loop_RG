module

public import CoreLean.WilsonLoop.Core.LoopWordIrrep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Continuity
public import CoreLean.WilsonLoop.Lattice.GField
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section

/-!
# Continuity and smoothness of the words of the loops in the transports and the insertions

The words of `Core/LoopWord.lean` depend continuously, for the operator norms, on the transports
of the arcs: the word of a loop (`CoreLean.WilsonLoop.continuous_loopWord`), the word of the loops
(`CoreLean.WilsonLoop.continuous_loopsWord`) and the word of a family
(`CoreLean.WilsonLoop.continuous_familyLoopsWord`); they are even analytic, `C^ω`, in the
transports (`CoreLean.WilsonLoop.contDiff_familyLoopsWord`).  Hence the word of a family is jointly
continuous in the transports and the insertions
(`Continuous.familyLoopsWord_apply`), and strongly measurable at strongly measurable transports
and insertions (`MeasureTheory.AEStronglyMeasurable.familyLoopsWord_apply`), as the integrals of
[WL] `eq:pre-grouping` over the fields need.  At the data of [WL], with the transports of a gauge
field along paths (in [WL] the arcs of the loops), the word is a continuous function of the field
for insertions which depend continuously on it
(`CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_hol`), and a measurable one for
insertions which are only measurable, as some are in [WL] `sec:large-field-step`
(`CoreLean.WilsonLoop.Ensemble.aestronglyMeasurable_familyLoopsWord_hol`).

## Main statements

* `CoreLean.WilsonLoop.contDiff_loopWord`, `CoreLean.WilsonLoop.contDiff_loopsWord`,
  `CoreLean.WilsonLoop.contDiff_familyLoopsWord`: the words are `C^m` in the transports for every
  `m`, including `m = ω`.
* `CoreLean.WilsonLoop.continuous_loopWord`, `CoreLean.WilsonLoop.continuous_loopsWord`,
  `CoreLean.WilsonLoop.continuous_familyLoopsWord`: the words are continuous in the transports.
* `Continuous.familyLoopsWord_apply`: `x ↦ w_{T x}(Y x)` is continuous for continuous transports
  `T` and insertions `Y`.
* `MeasureTheory.StronglyMeasurable.familyLoopsWord_apply`,
  `MeasureTheory.AEStronglyMeasurable.familyLoopsWord_apply`: the same for (almost everywhere)
  strongly measurable `T` and `Y`.
* `CoreLean.WilsonLoop.Ensemble.continuous_toHom_hol`,
  `CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_hol`: the transports along paths, and
  the word with them, depend continuously on the gauge field;
  `CoreLean.WilsonLoop.Ensemble.aestronglyMeasurable_familyLoopsWord_hol`,
  `CoreLean.WilsonLoop.Ensemble.measurable_familyLoopsWord_hol`: the word is measurable in the
  field for measurable insertions.
* `CoreLean.WilsonLoop.Ensemble.continuous_arcTransport`,
  `CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_arc`,
  `CoreLean.WilsonLoop.Ensemble.aestronglyMeasurable_familyLoopsWord_arc`: the same along the arcs
  of the loops between the intervals.

## Implementation notes

* The algebras are any normed algebras, as in `Core/LoopWord.lean`; no finite dimension is used.
* The smoothness in the transports rests on that of the interleaved product
  (`ContinuousMultilinearMap.contDiff_mkPiAlgebraFinInterleave`), on the composition of
  continuous multilinear maps being continuous multilinear in the inner maps
  (`ContinuousMultilinearMap.compContinuousMultilinearMapLRight`) and on the contraction with the
  insertions being continuous linear
  (`ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProductGlueAlongL`).
* `PiTensorProduct` carries no `MeasurableSpace`, so measurability of tensor-valued insertions is
  strong measurability, which for second-countable spaces is Borel measurability.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c) and `eq:pre-grouping`.
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section LoopWord

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra 𝕜 𝒜] {n : ℕ}

/-- **The word of a loop depends smoothly, indeed analytically, on the transports**: it is `C^m`
for every `m`, including `m = ω`, for the operator norm (`ContDiff.analyticOnNhd` gives
`AnalyticOnNhd` from the case `m = ω`). -/
theorem contDiff_loopWord (τ : 𝒜 →L[𝕜] 𝕜) {m : WithTop ℕ∞} :
    ContDiff 𝕜 m (loopWord τ : (Fin (n + 1) → 𝒜) → _) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 _ 𝒜 𝕜 τ).contDiff.comp
    (ContinuousMultilinearMap.contDiff_mkPiAlgebraFinInterleave 𝕜)

/-- **The word of a loop depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_loopWord (τ : 𝒜 →L[𝕜] 𝕜) :
    Continuous (loopWord τ : (Fin (n + 1) → 𝒜) → _) :=
  (contDiff_loopWord τ (m := 0)).continuous

end LoopWord

section LoopsWord

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)]

/-- **The word of the loops depends smoothly, indeed analytically, on the transports.** -/
theorem contDiff_loopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) {m : WithTop ℕ∞} :
    ContDiff 𝕜 m (loopsWord τ : (∀ c, Fin (n c + 1) → 𝒜 c) → _) :=
  (ContinuousMultilinearMap.compContinuousMultilinearMapLRight
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 κ 𝕜)).contDiff.comp <|
    contDiff_pi.2 fun c ↦ (contDiff_loopWord (τ c)).comp (contDiff_apply 𝕜 _ c)

/-- **The word of the loops depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_loopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) :
    Continuous (loopsWord τ : (∀ c, Fin (n c + 1) → 𝒜 c) → _) :=
  (contDiff_loopsWord τ (m := 0)).continuous

variable [DecidableEq κ] {α : Type*}

/-- **The word of a family depends smoothly, indeed analytically, on the transports**: it is the
word of the loops followed by the continuous linear contraction with the insertions
(`ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProductGlueAlongL`).  For `m = ω`,
`ContDiff.analyticOnNhd` gives `AnalyticOnNhd 𝕜 (fun T ↦ familyLoopsWord τ T b 𝔐) Set.univ`. -/
theorem contDiff_familyLoopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (b : α → Finset (Σ c, Fin (n c)))
    (𝔐 : Finset α) {m : WithTop ℕ∞} :
    ContDiff 𝕜 m fun T : ∀ c, Fin (n c + 1) → 𝒜 c ↦ familyLoopsWord τ T b 𝔐 := by
  have h (T : ∀ c, Fin (n c + 1) → 𝒜 c) : familyLoopsWord τ T b 𝔐 =
      ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProductGlueAlongL 𝕜
        (fun p : Σ c, Fin (n c) ↦ 𝒜 p.1) 𝕜 b 𝔐 (loopsWord τ T) :=
    (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProductGlueAlongL_apply b 𝔐 _).symm
  simp only [h]
  exact (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProductGlueAlongL 𝕜 _ 𝕜 b
    𝔐).contDiff.comp (contDiff_loopsWord τ)

/-- **The word of a family depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_familyLoopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (b : α → Finset (Σ c, Fin (n c)))
    (𝔐 : Finset α) : Continuous fun T : ∀ c, Fin (n c + 1) → 𝒜 c ↦ familyLoopsWord τ T b 𝔐 :=
  (contDiff_familyLoopsWord τ b 𝔐 (m := 0)).continuous

/-- **The word of a family is jointly continuous in the transports and the insertions**: for
transports `T x` and insertions `Y x` depending continuously on a parameter `x`, the word
`w_{T x}(Y x)` depends continuously on `x` ([WL] `eq:pre-grouping`: the words are integrated over
the fields). -/
@[fun_prop]
theorem _root_.Continuous.familyLoopsWord_apply {X : Type*} [TopologicalSpace X]
    {T : X → ∀ c, Fin (n c + 1) → 𝒜 c} (hT : Continuous T) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    {Y : X → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1} (hY : Continuous Y) :
    Continuous fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x) :=
  ((continuous_familyLoopsWord τ b 𝔐).comp hT).eval hY

/-! #### Measurability

The insertions of [WL] are not always continuous in the field: of the dependence of some bound
groups on the field "we know only that it is measurable" ([WL] `sec:large-field-step`).  The word
is then strongly measurable, by the joint continuity.  `PiTensorProduct` carries no
`MeasurableSpace`, so the measurability of tensor-valued insertions is stated as strong
measurability; for second-countable spaces it is Borel measurability
(`Measurable.stronglyMeasurable`, `StronglyMeasurable.measurable`). -/

variable {X : Type*} [MeasurableSpace X] {T : X → ∀ c, Fin (n c + 1) → 𝒜 c}
  {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} {Y : X → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1}

/-- The word of a family as a function of the pair (transports, insertions) is continuous. -/
theorem continuous_familyLoopsWord_uncurry (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    Continuous fun p : (∀ c, Fin (n c + 1) → 𝒜 c) × (∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1) ↦
      familyLoopsWord τ p.1 b 𝔐 p.2 :=
  continuous_fst.familyLoopsWord_apply τ continuous_snd

/-- **The word of a family at strongly measurable transports and insertions is strongly
measurable.** -/
theorem _root_.MeasureTheory.StronglyMeasurable.familyLoopsWord_apply
    (hT : MeasureTheory.StronglyMeasurable T) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hY : MeasureTheory.StronglyMeasurable Y) :
    MeasureTheory.StronglyMeasurable fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x) :=
  (continuous_familyLoopsWord_uncurry τ b 𝔐).comp_stronglyMeasurable (f := fun x ↦ (T x, Y x))
    (hT.prodMk hY)

/-- **The word of a family at almost everywhere strongly measurable transports and insertions is
almost everywhere strongly measurable** ([WL] `eq:pre-grouping`, with insertions that are only
measurable in the field). -/
@[fun_prop]
theorem _root_.MeasureTheory.AEStronglyMeasurable.familyLoopsWord_apply
    {μ : MeasureTheory.Measure X} (hT : MeasureTheory.AEStronglyMeasurable T μ)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hY : MeasureTheory.AEStronglyMeasurable Y μ) :
    MeasureTheory.AEStronglyMeasurable (fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x)) μ :=
  (continuous_familyLoopsWord_uncurry τ b 𝔐).comp_aestronglyMeasurable (f := fun x ↦ (T x, Y x))
    (hT.prodMk hY)

end LoopsWord

/-! ### At the data of [WL]: the transports of a gauge field along paths -/

namespace Ensemble

open MeasureTheory

open scoped Matrix.Norms.L2Operator

variable {N n m : ℕ} {G : GaugeGroup N} (E : Ensemble n G) {k : Fin E.loops.length → ℕ}
  {α : Type*} {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}

/-- **The transports along paths depend continuously on the gauge field**: `V ↦ π_c(V(γ_{c,j}))`
for paths `γ_{c,j}`. -/
@[continuity]
theorem continuous_toHom_hol (γ : ∀ c, Fin (k c + 1) → List (Bond m)) :
    Continuous fun (V : GField G m) (c : Fin E.loops.length) (j : Fin (k c + 1)) ↦
      (E.loops[c].2.toHom (V.hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) :=
  continuous_pi fun c ↦ continuous_pi fun _ ↦
    E.loops[c].2.continuous_toMatrix.comp (GField.continuous_hol _)

/-- **The word with the transports of a gauge field along paths is continuous in the field**,
for insertions `Y V` depending continuously on the field ([WL] `eq:pre-grouping`; in [WL] the
paths are the arcs of the loops between the insertions,
`CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_arc`). -/
theorem continuous_familyLoopsWord_hol (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    {Y : GField G m → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ} (hY : Continuous Y) :
    Continuous fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) :=
  (E.continuous_toHom_hol γ).familyLoopsWord_apply _ hY

/-- **The word with the transports of a gauge field along paths is almost everywhere strongly
measurable in the field**, for insertions which are ([WL] `eq:pre-grouping`, with the insertions of
`sec:large-field-step` that are only measurable in the field). -/
theorem aestronglyMeasurable_familyLoopsWord_hol [OpensMeasurableSpace (GField G m)]
    {μ : Measure (GField G m)} (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    {Y : GField G m → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}
    (hY : AEStronglyMeasurable Y μ) :
    AEStronglyMeasurable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V)) μ :=
  (E.continuous_toHom_hol γ).aestronglyMeasurable.familyLoopsWord_apply _ hY

/-- **The word with the transports of a gauge field along paths is measurable in the field**, for
strongly measurable insertions. -/
theorem measurable_familyLoopsWord_hol [OpensMeasurableSpace (GField G m)]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    {Y : GField G m → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}
    (hY : StronglyMeasurable Y) :
    Measurable fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) :=
  ((E.continuous_toHom_hol γ).stronglyMeasurable.familyLoopsWord_apply _ hY).measurable

/-! #### The arcs of the loops between the intervals -/

variable {r : ℕ} (S : ∀ c, ArcSplitting (refinePath r (E.loops[c]'c.2).1.bonds) (k c))

/-- **The transports along the arcs depend continuously on the gauge field.** -/
@[continuity, fun_prop]
theorem continuous_arcTransport : Continuous fun V : GField G (r * n) ↦ E.arcTransport S V :=
  E.continuous_toHom_hol fun c j ↦ (S c).arc j

/-- **The word with the transports along the arcs is continuous in the gauge field**, for
insertions `Y V` depending continuously on the field ([WL] `eq:pre-grouping`). -/
theorem continuous_familyLoopsWord_arc {Y : GField G (r * n) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ} (hY : Continuous Y) :
    Continuous fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Y V) :=
  E.continuous_familyLoopsWord_hol (fun c j ↦ (S c).arc j) hY

/-- **The word with the transports along the arcs is almost everywhere strongly measurable in the
gauge field**, for insertions which are ([WL] `eq:pre-grouping`, `sec:large-field-step`). -/
theorem aestronglyMeasurable_familyLoopsWord_arc [OpensMeasurableSpace (GField G (r * n))]
    {μ : Measure (GField G (r * n))} {Y : GField G (r * n) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}
    (hY : AEStronglyMeasurable Y μ) :
    AEStronglyMeasurable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Y V))
      μ :=
  E.aestronglyMeasurable_familyLoopsWord_hol (fun c j ↦ (S c).arc j) hY

end Ensemble

end CoreLean.WilsonLoop
