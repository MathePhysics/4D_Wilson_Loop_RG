module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Multiplication by the indicator function of a set, on `Lp`

For a measurable set `s` of a measure space, `f ↦ 𝟙_s f` is a continuous linear map of
`Lp E p μ`, the Hölder product with the element `𝟙_s` of `L^∞` (`ContinuousLinearMap.holderL`).
No finiteness of the measure is needed: the indicator of a measurable set is in `L^∞` for every
measure.
On `L²` it is the orthogonal projection onto the functions vanishing off `s`.

## Main definitions

* `MeasureTheory.Lp.indicatorL 𝕜 E p μ hs`: the operator `f ↦ 𝟙_s f` on `Lp E p μ`.

## Main statements

* `MeasureTheory.Lp.coeFn_indicatorL`: `𝟙_s f` is a.e. the indicator of `f`.
* `MeasureTheory.Lp.sum_indicatorL`: the multiplications by the indicators of a finite measurable
  partition sum to the identity.
* `MeasureTheory.Lp.isStarProjection_indicatorL`: on `L²` it is an orthogonal projection.

A Mathlib candidate, for `Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

noncomputable section

namespace MeasureTheory

namespace Lp

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {s : Set α}

section NormedSpace

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {μ : Measure α}

variable (𝕜 μ) in
/-- The indicator `𝟙_s` of a measurable set, as an element of `L^∞`. -/
def indicatorLinfty (hs : MeasurableSet s) : Lp 𝕜 ∞ μ :=
  ((memLp_top_const (1 : 𝕜)).indicator hs.nullMeasurableSet).toLp _

theorem coeFn_indicatorLinfty (hs : MeasurableSet s) :
    indicatorLinfty 𝕜 μ hs =ᵐ[μ] s.indicator fun _ ↦ (1 : 𝕜) :=
  MemLp.coeFn_toLp _

variable (𝕜 E p μ) in
/-- **Multiplication by the indicator function of a measurable set** `s` on `Lp E p μ`: the Hölder
product `f ↦ 𝟙_s • f` with the element `𝟙_s` of `L^∞` (`coeFn_indicatorL`). -/
def indicatorL (hs : MeasurableSet s) : Lp E p μ →L[𝕜] Lp E p μ :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜).holderL μ ∞ p p (indicatorLinfty 𝕜 μ hs)

theorem coeFn_indicatorL (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorL 𝕜 E p μ hs f =ᵐ[μ] s.indicator f := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p) (ContinuousLinearMap.lsmul 𝕜 𝕜)
    (indicatorLinfty 𝕜 μ hs) f, coeFn_indicatorLinfty (𝕜 := 𝕜) (μ := μ) hs]
    with x hx h1
  rw [indicatorL, ContinuousLinearMap.holderL_apply_apply, hx, h1]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- Multiplying twice by the indicator of `s` is multiplying once. -/
theorem indicatorL_indicatorL (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorL 𝕜 E p μ hs (indicatorL 𝕜 E p μ hs f) = indicatorL 𝕜 E p μ hs f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorL (𝕜 := 𝕜) hs (indicatorL 𝕜 E p μ hs f),
    coeFn_indicatorL (𝕜 := 𝕜) hs f] with x hx h1
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs, h1]

theorem isIdempotentElem_indicatorL (hs : MeasurableSet s) :
    IsIdempotentElem (indicatorL 𝕜 E p μ hs) :=
  ContinuousLinearMap.ext fun f ↦ indicatorL_indicatorL hs f

/-- **Multiplications by the indicators of a finite measurable partition sum to the identity.** -/
theorem sum_indicatorL {ι : Type*} [Fintype ι] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hu : ⋃ i, s i = Set.univ) :
    ∑ i, indicatorL 𝕜 E p μ (hs i) = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ indicatorL 𝕜 E p μ (hs i) f,
    ae_all_iff.2 fun i ↦ coeFn_indicatorL (𝕜 := 𝕜) (hs i) f] with x hx hi
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ x)
  rw [hx, one_apply_eq_self]
  simp only [hi]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
    (Set.disjoint_left.1 (hd hij.symm) hj) _) (by simp), Set.indicator_of_mem hj]

end NormedSpace

section InnerProductSpace

variable [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure α}

/-- **On `L²`, multiplication by the indicator of `s` is an orthogonal projection**, onto the
functions which vanish off `s`. -/
theorem isStarProjection_indicatorL [CompleteSpace E] (hs : MeasurableSet s) :
    IsStarProjection (indicatorL 𝕜 E 2 μ hs) := by
  refine ⟨isIdempotentElem_indicatorL hs, ?_⟩
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun f g ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorL (𝕜 := 𝕜) hs f, coeFn_indicatorL (𝕜 := 𝕜) hs g] with x hf hg
  rw [hf, hg]
  by_cases hxs : x ∈ s <;> simp [hxs]

end InnerProductSpace

end Lp

end MeasureTheory
