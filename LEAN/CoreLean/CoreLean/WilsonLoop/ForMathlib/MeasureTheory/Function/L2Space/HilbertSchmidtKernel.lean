module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertBasisCountable
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.HilbertSchmidtNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Hilbert–Schmidt norm of an integral operator

An operator `A : L²(ν) → L²(μ)` given by a square-integrable kernel,
`(A f)(x) = ∫ a(x, y) f(y) dν(y)`, has the Hilbert–Schmidt norm of the kernel:
`‖A‖²_HS = ∫∫ |a(x, y)|² dμ(x) dν(y)` (`ContinuousLinearMap.hilbertSchmidtNormSq_eq_lintegral`).
In a countable Hilbert basis `(eᵢ)` of `L²(ν)`, `(A eᵢ)(x) = ⟪ā(x, ·), eᵢ⟫` for almost every `x`,
and Parseval's identity in `L²(ν)` gives `∑ᵢ ‖A eᵢ‖² = ∫ ‖a(x, ·)‖² dμ(x)`.

## Main statements

* `ENNReal.fact_two_ne_top`: the instance `Fact (2 ≠ ∞)`, so that `L²` of a finite measure on
  a countably generated σ-algebra is separable.
* `MeasureTheory.eLpNorm_two_sq`: `‖f‖₂² = ∫ ‖f‖²`.
* `ContinuousLinearMap.hilbertSchmidtNormSq_eq_lintegral`: the Hilbert–Schmidt norm of an integral
  operator with a square-integrable kernel is the `L²` norm of the kernel.

## Implementation notes

The computation goes through `ContinuousLinearMap.hilbertSchmidtNormSq_eq_tsum_hilbertBasis` (the
Hilbert–Schmidt norm in a Hilbert basis, `sorry`) in a countable Hilbert basis, which exists when
`L²(ν)` is separable (`Orthonormal.countable`), for instance for a finite measure on a
countably generated σ-algebra (`MeasureTheory.Lp.SecondCountableTopology`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

open scoped ENNReal InnerProductSpace ComplexConjugate

/-- `2 ≠ ∞`, as an instance: with `Fact (1 ≤ 2)`, it makes the space `L²` of a separable measure
second countable (`MeasureTheory.Lp.SecondCountableTopology`). -/
instance ENNReal.fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) :=
  ⟨ENNReal.ofNat_ne_top⟩

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- **The square of the `L²` seminorm** is the integral of the square of the norm. -/
theorem eLpNorm_two_sq {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end MeasureTheory

namespace ContinuousLinearMap

variable {X Y 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} [SFinite ν]

/-- **The Hilbert–Schmidt norm of an integral operator is the `L²` norm of its kernel**: if
`(A f)(x) = ∫ a(x, y) f(y) dν(y)` for almost every `x`, for every `f ∈ L²(ν)`, with a
square-integrable kernel `a` and a separable `L²(ν)`, then `‖A‖²_HS = ∫∫ |a|²`.  Goes through
`hilbertSchmidtNormSq_eq_tsum_hilbertBasis` (`sorry`). -/
theorem hilbertSchmidtNormSq_eq_lintegral [TopologicalSpace.SeparableSpace (Lp 𝕜 2 ν)]
    (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) {a : X × Y → 𝕜} (ha : MemLp a 2 (μ.prod ν))
    (hA : ∀ f : Lp 𝕜 2 ν, A f =ᵐ[μ] fun x ↦ ∫ y, a (x, y) * f y ∂ν) :
    A.hilbertSchmidtNormSq = ∫⁻ p, ‖a p‖ₑ ^ 2 ∂μ.prod ν := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  have := b.orthonormal.countable
  have hnorm (f : Lp 𝕜 2 μ) : (‖f‖₊ : ℝ≥0∞) ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    rw [← eNorm_eq_nnNorm, Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable f)]
  rw [hilbertSchmidtNormSq_eq_tsum_hilbertBasis b, tsum_congr fun i ↦ hnorm (A (b i)),
    ← lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2,
    lintegral_prod _ (ha.aestronglyMeasurable.eNorm.pow_const 2)]
  -- almost every section of the kernel is square integrable
  have hfin : ∫⁻ x, ∫⁻ y, ‖a (x, y)‖ₑ ^ 2 ∂ν ∂μ < ∞ := by
    rw [← lintegral_prod _ (ha.aestronglyMeasurable.eNorm.pow_const 2),
      ← eLpNorm_two_sq ha.aestronglyMeasurable]
    exact ENNReal.pow_lt_top ha.eLpNorm_lt_top
  have hsec : ∀ᵐ x ∂μ, MemLp (fun y ↦ conj (a (x, y))) 2 ν := by
    filter_upwards [ae_lt_top' (ha.aestronglyMeasurable.eNorm.pow_const 2).lintegral_prod_right'
      hfin.ne, ha.aestronglyMeasurable.prodMk_left] with x hx hxm
    have h : eLpNorm (fun y ↦ conj (a (x, y))) 2 ν ^ 2 < ∞ := by
      rw [eLpNorm_two_sq (RCLike.continuous_conj.comp_aestronglyMeasurable hxm)]
      simpa only [RCLike.eNorm_conj] using hx
    exact lt_top_iff_ne_top.2 fun htop ↦ by simp [htop] at h
  refine lintegral_congr_ae ?_
  filter_upwards [hsec, ae_all_iff.2 fun i ↦ hA (b i)] with x hx hAx
  -- Parseval's identity for the section `ā(x, ·)`
  have hinner (i : w) : A (b i) x = conj ⟪b i, hx.toLp _⟫_𝕜 := by
    rw [hAx i, ← inner_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  simp_rw [hinner, RCLike.eNorm_conj, b.tsum_enorm_inner_sq, Lp.eNorm_def,
    eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp] with y hy
  rw [hy, RCLike.eNorm_conj]

end ContinuousLinearMap
