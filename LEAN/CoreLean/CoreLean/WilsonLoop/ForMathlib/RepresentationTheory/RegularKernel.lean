module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelOperator
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsContinuous
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Right translations and continuous kernels

A continuous kernel invariant under simultaneous right translation gives an intertwiner
of the right regular representation. If two rows differ, some function in the range
distinguishes the two points. This is the analytic input to Peter–Weyl point separation.

## Main definitions

* `Representation.rightRegularL2` acts by right translation on `L²(G, μ)`.

## Main statements

* `Representation.isIntertwiningMap_kernelOperator`
* `Representation.exists_rightRegularL2_kernelOperator_ne`

## Implementation notes

The right regular action and its continuity and unitarity adapt `rightRegular`,
`continuous_rightTranslateL2_apply` and `isContinuousUnitary_rightRegular` from
`PeterWeyl.Basic`. The intertwining argument adapts `convolutionC_rightTranslateL2`
and `convolutionOperator_rightTranslateL2` from `PeterWeyl.ConvolutionOperator` to
`MeasureTheory.kernelOperator`. These modules of `Libraries/PeterWeyl` are independent
of CoreLean.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]

/-- Right translation on `L²(G, μ)`, with `(R_g f) x = f (x * g)` almost everywhere. -/
def rightRegularL2 : Representation ℂ G (Lp ℂ 2 μ) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mul_right μ g)).toLinearMap
  map_one' := by
    ext1 f
    change Lp.compMeasurePreserving (· * (1 : G)) _ f = f
    simpa only [mul_one] using! Lp.compMeasurePreserving_id_apply f
  map_mul' g h := by
    ext1 f
    change Lp.compMeasurePreserving (· * (g * h)) _ f = _
    simpa only [Function.comp_def, mul_assoc] using! Lp.compMeasurePreserving_comp_apply f
      (measurePreserving_mul_right μ h) (measurePreserving_mul_right μ g)

/-- Right translation on `L²` is precomposition by the measure-preserving right action. -/
theorem rightRegularL2_apply (g : G) (f : Lp ℂ 2 μ) :
    rightRegularL2 μ g f =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) f := rfl

theorem coeFn_rightRegularL2 (g : G) (f : Lp ℂ 2 μ) :
    rightRegularL2 μ g f =ᵐ[μ] fun x ↦ f (x * g) := by
  rw [rightRegularL2_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- Right invariance makes right translations unitary. -/
theorem isUnitary_rightRegularL2 : (rightRegularL2 μ).IsUnitary :=
  fun g f f' ↦
    (Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mul_right μ g)).inner_map_map f f'

/-- The right regular action is strongly continuous. -/
theorem isContinuous_rightRegularL2 [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] :
    (rightRegularL2 μ).IsContinuous where
  continuous_apply f :=
    Continuous.compMeasurePreservingLp (g := fun g : G ↦ ContinuousMap.mulRight g)
      continuous_const
      (ContinuousMap.mk (fun p : G × G ↦ p.2 * p.1) (by fun_prop)).curry.continuous
      (fun g ↦ measurePreserving_mul_right μ g) ENNReal.ofNat_ne_top

variable [CompactSpace G] [IsFiniteMeasure μ]

/-- Right translation commutes with the inclusion of continuous functions. -/
theorem rightRegularL2_toLp (g : G) (f : C(G, ℂ)) :
    rightRegularL2 μ g (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ (f.comp (ContinuousMap.mulRight g)) :=
  rfl

/-- A continuous kernel invariant under simultaneous right translation defines an
intertwiner of the regular representation. -/
theorem isIntertwiningMap_kernelOperator (k : C(G × G, ℂ))
    (hk : ∀ g x y, k (x * g, y * g) = k (x, y)) :
    (rightRegularL2 μ).IsIntertwiningMap (rightRegularL2 μ) (kernelOperator μ k).toLinearMap := by
  constructor
  intro g f
  simp only [ContinuousLinearMap.coe_coe, kernelOperator_apply, rightRegularL2_toLp]
  congr 1
  ext x
  change kernelOperatorC μ k (rightRegularL2 μ g f) x = kernelOperatorC μ k f (x * g)
  rw [kernelOperatorC_apply, kernelOperatorC_apply]
  refine Eq.trans ?_ (integral_mul_right_eq_self (fun y ↦ k (x * g, y) * f y) g)
  apply integral_congr_ae
  filter_upwards [coeFn_rightRegularL2 μ g f] with y hy
  rw [hk, hy]

/-- If a right translation moves a row of the kernel, it moves some vector in the
range of the integral operator. Evaluation on the range recovers the rows by duality. -/
theorem exists_rightRegularL2_kernelOperator_ne [μ.IsOpenPosMeasure] (k : C(G × G, ℂ))
    {g x y : G} (h : k (x * g, y) ≠ k (x, y)) :
    ∃ f, rightRegularL2 μ g (kernelOperator μ k f) ≠ kernelOperator μ k f := by
  by_contra! he
  have hrow : k.kernelRow (x * g) = k.kernelRow x := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
    apply ext_inner_right ℂ
    intro f
    have hf := he f
    rw [kernelOperator_apply, rightRegularL2_toLp, ContinuousMap.toLp_inj] at hf
    exact DFunLike.congr_fun hf x
  apply h
  exact (starRingEnd ℂ).injective (DFunLike.congr_fun hrow y)

end Representation
