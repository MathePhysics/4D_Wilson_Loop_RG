module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Star

/-!
# Integral operators with continuous kernels on `L²`

Let `X` be a compact space with its Borel σ-algebra, `μ` a finite measure on `X`, and
`k : C(X × X, ℂ)` a continuous kernel.  This file defines the integral operator
`(K f) x = ∫ k (x, y) * f y ∂μ(y)` on `L²(X, μ)` and proves that it is a compact operator.

The operator is factored through continuous functions.  The value `(K f) x` is the `L²` inner
product of the kernel row `y ↦ conj (k (x, y))` with `f` (`kernelOperatorC_apply`), so it is a
continuous linear functional of `f`, which depends continuously on `x` in operator norm.  Hence
`K f` is a continuous function, linear and bounded in `f`, and the images of a bounded set are
equicontinuous.  The Arzelà–Ascoli theorem then shows that `K` is compact from `L²` to `C(X, ℂ)`,
and so also from `L²` to `L²`.

## Main definitions

* `ContinuousMap.kernelRow k x : C(X, ℂ)`: the row `y ↦ conj (k (x, y))`.
* `MeasureTheory.kernelOperatorC μ k : Lp ℂ 2 μ →L[ℂ] C(X, ℂ)`: the integral operator with values in
  continuous functions.
* `MeasureTheory.kernelOperator μ k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`: the integral operator on `L²`.

## Main statements

* `MeasureTheory.kernelOperatorC_apply`: `(K f) x = ∫ k (x, y) * f y ∂μ(y)`.
* `MeasureTheory.coeFn_kernelOperator`: the same formula almost everywhere for the operator on `L²`.
* `MeasureTheory.kernelOperator_smul`: the integral operator is linear in the kernel.
* `MeasureTheory.isCompactOperator_kernelOperator`: the integral operator is compact.

## Implementation notes

This is the argument of the convolution operators of upstream's library `LEAN/Libraries/PeterWeyl`
(`PeterWeyl.convolutionOperator`, a library on another toolchain which `CoreLean` does not import),
for a general continuous kernel on a compact space: the convolution by `φ` on a compact group is
the kernel `k (x, y) = φ (x * y⁻¹)`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

namespace ContinuousMap

/-- The row `y ↦ conj (k (x, y))` of a continuous kernel, so that the integral operator of `k` is
`(K f) x = ⟪kernelRow k x, f⟫` in `L²` (`MeasureTheory.kernelOperatorC_apply`). -/
def kernelRow (k : C(X × X, ℂ)) (x : X) : C(X, ℂ) :=
  star (k.curry x)

omit [CompactSpace X] in
@[simp]
theorem kernelRow_apply (k : C(X × X, ℂ)) (x y : X) : k.kernelRow x y = conj (k (x, y)) :=
  rfl

/-- The kernel rows depend continuously on the row index, for the topology of uniform
convergence. -/
theorem continuous_kernelRow (k : C(X × X, ℂ)) : Continuous k.kernelRow :=
  continuous_star.comp k.curry.continuous

end ContinuousMap

namespace MeasureTheory

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The continuous linear functional `f ↦ (K f) x = ⟪kernelRow k x, f⟫` on `L²(X, μ)`. -/
def kernelFunctional (k : C(X × X, ℂ)) (x : X) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (k.kernelRow x))

/-- The kernel functional depends continuously on `x` in operator norm. -/
theorem continuous_kernelFunctional (k : C(X × X, ℂ)) : Continuous (kernelFunctional μ k) :=
  (innerSL ℂ).continuous.comp
    ((ContinuousMap.toLp (E := ℂ) 2 μ ℂ).continuous.comp k.continuous_kernelRow)

/-- The integral operator of a continuous kernel, with values in continuous functions:
`(K f) x = ∫ k (x, y) * f y ∂μ(y)` (`kernelOperatorC_apply`). -/
def kernelOperatorC (k : C(X × X, ℂ)) : Lp ℂ 2 μ →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨fun x ↦ kernelFunctional μ k x f,
        (continuous_kernelFunctional μ k).clm_apply continuous_const⟩
      map_add' := fun f f' ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp } <| by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_kernelFunctional μ k)).isBounded.exists_norm_le
    refine ⟨max C 0, fun f ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_⟩
    exact ((kernelFunctional μ k x).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((hC _ ⟨x, rfl⟩).trans (le_max_left _ _)) (norm_nonneg f))

theorem kernelOperatorC_apply_eq_kernelFunctional (k : C(X × X, ℂ)) (f : Lp ℂ 2 μ) (x : X) :
    kernelOperatorC μ k f x = kernelFunctional μ k x f :=
  rfl

/-- **The integral formula**: `(K f) x = ∫ k (x, y) * f y ∂μ(y)`. -/
theorem kernelOperatorC_apply (k : C(X × X, ℂ)) (f : Lp ℂ 2 μ) (x : X) :
    kernelOperatorC μ k f x = ∫ y, k (x, y) * f y ∂μ := by
  rw [kernelOperatorC_apply_eq_kernelFunctional, kernelFunctional, innerSL_apply_apply,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (k.kernelRow x)] with y hy
  rw [hy, RCLike.inner_apply, ContinuousMap.kernelRow_apply, Complex.conj_conj, mul_comm]

/-- The integral operator of a continuous kernel on `L²(X, μ)`: the composite of
`kernelOperatorC μ k` with the inclusion `ContinuousMap.toLp` of the continuous functions. -/
def kernelOperator (k : C(X × X, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (kernelOperatorC μ k)

theorem kernelOperator_apply (k : C(X × X, ℂ)) (f : Lp ℂ 2 μ) :
    kernelOperator μ k f = ContinuousMap.toLp 2 μ ℂ (kernelOperatorC μ k f) :=
  rfl

/-- **The integral formula on `L²`**: `K f = ∫ k (·, y) * f y ∂μ(y)` almost everywhere. -/
theorem coeFn_kernelOperator (k : C(X × X, ℂ)) (f : Lp ℂ 2 μ) :
    kernelOperator μ k f =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * f y ∂μ := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (kernelOperatorC μ k f)] with x hx
  rw [kernelOperator_apply, hx, kernelOperatorC_apply]

/-- The integral operator is linear in the kernel: `K_{c k} = c K_k`. -/
theorem kernelOperator_smul (c : ℂ) (k : C(X × X, ℂ)) :
    kernelOperator μ (c • k) = c • kernelOperator μ k := by
  ext1 f
  rw [smul_apply, kernelOperator_apply, kernelOperator_apply, ← map_smul]
  congr 1
  ext x
  simp only [kernelOperatorC_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- The images under the integral operator of a bounded set of `L²` functions are
equicontinuous. -/
theorem equicontinuous_kernelOperatorC_of_isBounded (k : C(X × X, ℂ)) {s : Set (Lp ℂ 2 μ)}
    (hs : Bornology.IsBounded s) : Equicontinuous fun f : s ↦ ⇑(kernelOperatorC μ k f) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hs
  intro x₀
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun x ↦ ‖kernelFunctional μ k x₀ - kernelFunctional μ k x‖ * r) ?_ _
    (Eventually.of_forall fun x f ↦ ?_)
  · have h : Tendsto (fun x ↦ ‖kernelFunctional μ k x₀ - kernelFunctional μ k x‖ * r) (𝓝 x₀)
        (𝓝 (‖kernelFunctional μ k x₀ - kernelFunctional μ k x₀‖ * r)) :=
      (tendsto_const_nhds.sub ((continuous_kernelFunctional μ k).tendsto x₀)).norm.mul_const r
    simpa using h
  · rw [dist_eq_norm, kernelOperatorC_apply_eq_kernelFunctional,
      kernelOperatorC_apply_eq_kernelFunctional, ← sub_apply]
    exact ((kernelFunctional μ k x₀ - kernelFunctional μ k x).le_opNorm f).trans
      (mul_le_mul_of_nonneg_left (hr f f.2) (norm_nonneg _))

/-- **Compactness of the integral operator with values in continuous functions**, by the
Arzelà–Ascoli theorem. -/
theorem isCompactOperator_kernelOperatorC (k : C(X × X, ℂ)) :
    IsCompactOperator (kernelOperatorC μ k) := by
  set S := kernelOperatorC μ k
  let e := ContinuousMap.linearIsometryBoundedOfCompact X ℂ ℂ
  let A : Set (X →ᵇ ℂ) := e '' (S '' Metric.closedBall 0 1)
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖S‖)
      (isCompact_closedBall 0 ‖S‖) A ?_ ?_
    · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right,
        ContinuousMap.linearIsometryBoundedOfCompact_apply_apply]
      calc ‖S f x‖ ≤ ‖S f‖ := (S f).norm_coe_le_norm x
        _ ≤ ‖S‖ * ‖f‖ := S.le_opNorm f
        _ ≤ ‖S‖ := mul_le_of_le_one_right (norm_nonneg _) (by simpa using hf)
    · intro x₀ U hU
      filter_upwards [equicontinuous_kernelOperatorC_of_isBounded μ k
        (Metric.isBounded_closedBall (x := 0) (r := 1)) x₀ U hU] with x hx
      rintro ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩
      exact hx ⟨f, hf⟩
  exact (isCompactOperator_iff_image_closedBall_subset_compact
    (S : Lp ℂ 2 μ →ₗ[ℂ] C(X, ℂ)) one_pos).2
    ⟨e.symm '' closure A, hA.image e.symm.continuous, by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨e (S f), subset_closure ⟨S f, ⟨f, hf, rfl⟩, rfl⟩, e.symm_apply_apply _⟩⟩

/-- **The integral operator of a continuous kernel is compact** on `L²(X, μ)`. -/
theorem isCompactOperator_kernelOperator (k : C(X × X, ℂ)) :
    IsCompactOperator (kernelOperator μ k) :=
  (isCompactOperator_kernelOperatorC μ k).continuous_comp (ContinuousMap.toLp 2 μ ℂ).continuous

end MeasureTheory
