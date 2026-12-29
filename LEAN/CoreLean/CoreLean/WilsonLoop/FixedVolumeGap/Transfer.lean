module

public import CoreLean.WilsonLoop.FixedVolumeGap.Torus
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelHilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues
public import CoreLean.WilsonLoop.ForMathlib.Data.Fin.Tuple.NeZero
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.L2Space.InfiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The transfer operator of the Wilson action

The one-step transfer operator `T` of the lattice gauge theory in the time direction ([FV], the
setting, fv:48): an integral operator on the square-integrable functions of the spatial bonds of
a periodic lattice with sides `m`, whose kernel integrates the temporal bonds between two time
slices, with half the spatial action on each face:

`T(U, U') = e^{-β S(U)/2} ∫ ∏_x dW(x) exp(-β ∑_{x, i} s(W(x) U'_i(x) W(x + e_i)⁻¹ U_i(x)⁻¹))
  e^{-β S(U')/2}`,

where `S` is the Wilson action of the spatial lattice and `W(x)` is the temporal bond at `x`.  The
argument of `s` is the plaquette `p_{0i}(x)` of the lattice with one more direction, the time
direction `0`, between the slice `U` and the next slice `U'`.

## Main definitions

* `CoreLean.WilsonLoop.temporalAction U U' W`: the action of the temporal plaquettes between two
  slices.
* `CoreLean.WilsonLoop.transferKernel G m β`: the continuous kernel `T(U, U')`.
* `CoreLean.WilsonLoop.transfer G m β`: the transfer operator on `L²` of the spatial fields.
* `CoreLean.WilsonLoop.gaugeTransformL2 G m u`: the gauge transformation `f ↦ f(·^u)` of `L²`.
* `CoreLean.WilsonLoop.gaugeInvariantL2 G m`: the gauge-invariant functions, the space of [FV].

## Main statements

* `CoreLean.WilsonLoop.not_finiteDimensional_torusHaar`: for an infinite group the space `L²` of
  the fields is infinite-dimensional.
* `CoreLean.WilsonLoop.isCompactOperator_transfer`: the transfer operator is compact.
* `CoreLean.WilsonLoop.transfer_isPositive` (`sorry`, [FV] fv:48): it is positive for `β ≥ 0`.
* `CoreLean.WilsonLoop.traceNorm_transfer_pow` (`sorry`, [FV] fv:48): `Tr T^k = Z(k, m)`, the
  partition function of the lattice with time side `k` and spatial sides `m`.
* `CoreLean.WilsonLoop.transfer_apply_mem_gaugeInvariantL2`,
  `CoreLean.WilsonLoop.transfer_eq_zero_of_mem_orthogonal` (`sorry`): `T` maps into the
  gauge-invariant functions and vanishes on their orthogonal complement.

## Implementation notes

[FV] takes `T` on the *gauge-invariant* square-integrable functions (`gaugeInvariantL2`).  Here
`T` is the integral operator of the same kernel on all of `L²` of the spatial fields.  The kernel
is invariant under a gauge transformation of either slice (the temporal bonds absorb it, by the
invariance of the Haar measure), so `T` maps into the gauge-invariant functions
(`transfer_apply_mem_gaugeInvariantL2`) and vanishes on their orthogonal complement
(`transfer_eq_zero_of_mem_orthogonal`): it is the operator of [FV] extended by `0`, and it has the
same singular values and the same traces of its powers.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] {d : ℕ} (m : Fin d → ℕ)
  [∀ i, NeZero (m i)]

/-- The action of the temporal plaquettes between the slice `U` and the next slice `U'`, with the
temporal bonds `W(x)` from `x` in the first slice to `x` in the second:
`∑_{x, i} s(W(x) U'_i(x) W(x + e_i)⁻¹ U_i(x)⁻¹)`.  The argument of `s` is the plaquette
`p_{0i}(x) = U_0(x) U_i(x + e_0) U_0(x + e_i)⁻¹ U_i(x)⁻¹` of the lattice with the time
direction `0`. -/
def temporalAction (U U' : TorusField G m) (W : TorusSite m → G.carrier) : ℝ :=
  ∑ x : TorusSite m, ∑ i : Fin d,
    wilsonTerm (W x * U' i x * (W (x + TorusSite.unit i))⁻¹ * (U i x)⁻¹)

omit [CompactSpace G.carrier] in
theorem continuous_temporalAction :
    Continuous fun p : (TorusField G m × TorusField G m) × (TorusSite m → G.carrier) ↦
      temporalAction G m p.1.1 p.1.2 p.2 := by
  unfold temporalAction
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  exact continuous_wilsonTerm.comp (by fun_prop)

/-- The value of the transfer kernel: `T(U, U') = e^{-β S(U)/2} ∫ e^{-β A_0(U, U', W)} dW
e^{-β S(U')/2}`, with the temporal action `A_0` (`temporalAction`) and one Haar measure per
temporal bond ([FV] fv:48). -/
def transferKernelFun (β : ℝ) (p : TorusField G m × TorusField G m) : ℝ :=
  Real.exp (-(β / 2) * p.1.action) *
    (∫ W, Real.exp (-β * temporalAction G m p.1 p.2 W) ∂Measure.pi fun _ ↦ haar G) *
    Real.exp (-(β / 2) * p.2.action)

theorem continuous_transferKernelFun (β : ℝ) : Continuous (transferKernelFun G m β) := by
  have hI : Continuous fun p : TorusField G m × TorusField G m ↦
      ∫ W, Real.exp (-β * temporalAction G m p.1 p.2 W) ∂Measure.pi fun _ ↦ haar G := by
    have hc : Continuous (Function.uncurry fun (p : TorusField G m × TorusField G m)
        (W : TorusSite m → G.carrier) ↦ Real.exp (-β * temporalAction G m p.1 p.2 W)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_temporalAction G m))
    have h := continuous_parametric_integral_of_continuous
      (μ := Measure.pi fun _ : TorusSite m ↦ haar G) hc isCompact_univ
    simpa only [Measure.restrict_univ] using h
  unfold transferKernelFun
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (TorusField.continuous_action.comp continuous_fst))).mul hI).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (TorusField.continuous_action.comp continuous_snd)))

/-- **The transfer kernel** `T(U, U')` of the Wilson action on the spatial lattice with sides `m`
at the coupling `β` ([FV] fv:48), as a continuous function of the two slices. -/
def transferKernel (β : ℝ) : C(TorusField G m × TorusField G m, ℂ) :=
  ⟨fun p ↦ (transferKernelFun G m β p : ℂ),
    Complex.continuous_ofReal.comp (continuous_transferKernelFun G m β)⟩

@[simp]
theorem transferKernel_apply (β : ℝ) (p : TorusField G m × TorusField G m) :
    transferKernel G m β p = transferKernelFun G m β p :=
  rfl

/-- **The transfer operator** `T` of the Wilson action at the coupling `β`: the integral operator of
`transferKernel` on `L²` of the spatial fields with the product `dU` of the Haar measures
([FV] fv:48).  See the module docstring for the gauge-invariant subspace. -/
def transfer (β : ℝ) : Lp ℂ 2 (torusHaar G m) →L[ℂ] Lp ℂ 2 (torusHaar G m) :=
  kernelOperator (torusHaar G m) (transferKernel G m β)

/-- **The space of the transfer operator is infinite-dimensional** for an infinite group and a
lattice of positive dimension: the fields form an infinite Hausdorff space, and the measure `dU`
charges every nonempty open set (`MeasureTheory.L2.not_finiteDimensional`). -/
theorem not_finiteDimensional_torusHaar [Infinite G.carrier] [NeZero d] :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (torusHaar G m)) :=
  L2.not_finiteDimensional _

/-- **The transfer operator is compact**: its kernel is continuous on a compact space. -/
theorem isCompactOperator_transfer (β : ℝ) : IsCompactOperator (transfer G m β) :=
  isCompactOperator_kernelOperator _ _

/-- **The transfer operator is positive** for `β ≥ 0` ([FV] fv:48: "positive and self-adjoint by
Wilson reflection positivity", citing [I] l. 3569; equivalently [WL]
`lem:lattice-reflection-positivity`, `CoreLean.WilsonLoop.Reflection.expect_mul_conj_pullback`).
The kernel is real and symmetric, and of positive type: `exp (β Re tr (A B⁻¹))` is a kernel of
positive type on the compact group for `β ≥ 0`.  Lattice and functional analysis; no estimate of
the construction is needed. -/
theorem transfer_isPositive {β : ℝ} (hβ : 0 ≤ β) : (transfer G m β).IsPositive := by
  sorry

/-- **The traces of the powers of the transfer operator are partition functions**
([FV] fv:48: `Tr T_K^{lR/h_K} = Z_K(X_l)`): for `k ≥ 1`, `Tr T^k = Z(k, m)`, the partition function
of the lattice with time side `k` and spatial sides `m`, the time direction being `0`.  For the
positive operator `T` (`β ≥ 0`, `transfer_isPositive`) the trace norm is the trace.  Lattice and
functional analysis: the kernel of `T^k` is the `k`-fold composite of the kernel
(`transfer_pow`), and its integral on the diagonal is `Z(k, m)` by Fubini.  For `k = 2j` this is
the case `f = 1` of the transfer-matrix identity (`lintegral_transferKernelPow_mul`), once
`Tr T^{2j} = ‖T^j‖²_HS` (`T` positive) and `‖T^j‖²_HS = ∫∫ |T^j(U, V)|²`
(`hilbertSchmidtNormSq_kernelOperator`). -/
theorem traceNorm_transfer_pow {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) [NeZero k] :
    ((transfer G m β) ^ k).traceNorm =
      ENNReal.ofReal (torusPartitionFn G (Fin.cons k m : Fin (d + 1) → ℕ) β) := by
  -- planned: `‖T^j‖²_HS = ∫∫ |T^j(U, V)|²`, the kernel of `T^j` being continuous
  have _ := MeasureTheory.hilbertSchmidtNormSq_kernelOperator (torusHaar G m)
  sorry

/-! ### The gauge-invariant functions -/

/-- The gauge transformation `f ↦ f(·^u)` of the square-integrable functions of the spatial
fields, a linear isometry since the measure `dU` is gauge invariant
(`measurePreserving_gauge`). -/
def gaugeTransformL2 (u : TorusSite m → G.carrier) :
    Lp ℂ 2 (torusHaar G m) →ₗᵢ[ℂ] Lp ℂ 2 (torusHaar G m) :=
  Lp.compMeasurePreservingₗᵢ ℂ (·.gauge u) (measurePreserving_gauge G m u)

/-- **The gauge-invariant square-integrable functions** of the spatial fields, the space on which
[FV] (fv:48) takes the transfer operator: the functions fixed by every gauge transformation. -/
def gaugeInvariantL2 : Submodule ℂ (Lp ℂ 2 (torusHaar G m)) :=
  ⨅ u : TorusSite m → G.carrier,
    LinearMap.ker ((gaugeTransformL2 G m u).toLinearMap - LinearMap.id)

theorem mem_gaugeInvariantL2 {f : Lp ℂ 2 (torusHaar G m)} :
    f ∈ gaugeInvariantL2 G m ↔ ∀ u, gaugeTransformL2 G m u f = f := by
  simp [gaugeInvariantL2, sub_eq_zero]

/-- **The transfer operator maps into the gauge-invariant functions** ([FV] fv:48).  The kernel is
gauge invariant in its first slice, `T(U^u, U') = T(U, U')`: the spatial action is gauge invariant,
and the temporal action of `(U^u, U', W)` is that of `(U, U', u⁻¹ W)` (each temporal plaquette is
conjugated by `u(x)`), so the left invariance of the Haar measures of the temporal bonds removes
`u`.  Lattice and measure theory. -/
theorem transfer_apply_mem_gaugeInvariantL2 (β : ℝ) (f : Lp ℂ 2 (torusHaar G m)) :
    transfer G m β f ∈ gaugeInvariantL2 G m := by
  sorry

/-- **The transfer operator vanishes on the orthogonal complement of the gauge-invariant
functions** ([FV] fv:48).  The kernel is gauge invariant in its second slice, as in
`transfer_apply_mem_gaugeInvariantL2`, so `T f = T (f(·^u))` for every gauge transformation `u`, and
`T f = T (P f)` for the average `P` of the gauge transformations over the Haar measure, the
orthogonal projection onto the gauge-invariant functions.  With
`transfer_apply_mem_gaugeInvariantL2`, `T` is the operator of [FV] on `gaugeInvariantL2` extended by
`0`: it has the same singular values and the same traces of its powers.  Lattice and measure
theory. -/
theorem transfer_eq_zero_of_mem_orthogonal (β : ℝ) {f : Lp ℂ 2 (torusHaar G m)}
    (hf : f ∈ (gaugeInvariantL2 G m)ᗮ) : transfer G m β f = 0 := by
  sorry

end WilsonLoop

end CoreLean
