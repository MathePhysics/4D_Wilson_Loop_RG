module

public import CoreLean.WilsonLoop.FixedVolumeGap.Gibbs
public import CoreLean.WilsonLoop.FixedVolumeGap.Slice
public import CoreLean.WilsonLoop.FixedVolumeGap.Transfer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelComp

/-!
# The kernels of the powers of the transfer operator, and the transfer-matrix identity

The kernel of `T^j`, `j ≥ 1`, is the `j`-fold composite of the transfer kernel
(`transferKernelPow`, `transfer_pow`).  It is real and symmetric (`transferKernelPow_swap`): the
substitution `W ↦ W⁻¹` of the temporal bonds exchanges the two slices of the temporal action,
since `s(V⁻¹) = s(V)` and `s` is a class function.

**The transfer-matrix identity** ([FV] fv:48, fv:278: "closing two half-periods"): composing
`j` steps from the slice `U` to the slice `V` and `j'` steps back around the time circle gives the
Wilson weight of the lattice with time side `j + j'` and spatial sides `m`, with one Haar
probability on every bond:

`∫∫ f(U, V) T^j(U, V) T^{j'}(V, U) dU dV = ∫ f(U(0), U(j)) e^{-β S(U)} dU`
(`lintegral_transferKernelPow_mul`, `sorry`), that is `Z(j + j', m) 𝔼_{j + j', m} f(U(0), U(j))`
(`lintegral_transferKernelPow_mul_eq_torusGibbs`).

The case `f = 1` is `∫∫ T^j(U, V) T^{j'}(V, U) = Z(j + j', m)`, the trace of `T^{j + j'}` when
`T` is trace class (`traceNorm_transfer_pow`); with the Hilbert–Schmidt norm of an integral
operator it gives [FV]'s computation of `‖[P_{m,K}, B_K]‖²_HS` (fv:278), and it is also the
identity behind `eq:restricted` and `eq:fluxtrace`.

## Main definitions

* `CoreLean.WilsonLoop.transferKernelReal G m β`: the transfer kernel as a real continuous kernel.
* `CoreLean.WilsonLoop.transferKernelPow G m β j`: the kernel of `T^j`.

## Main statements

* `CoreLean.WilsonLoop.transferKernelFun_swap`, `CoreLean.WilsonLoop.transferKernelPow_swap`: the
  kernels are symmetric.
* `CoreLean.WilsonLoop.transfer_pow`: `T^j` is the integral operator of the kernel of `T^j`.
* `CoreLean.WilsonLoop.lintegral_transferKernelPow_mul` (`sorry`): the transfer-matrix identity.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] {d : ℕ} (m : Fin d → ℕ)
  [∀ i, NeZero (m i)]

omit [CompactSpace G.carrier] in
/-- The temporal action of the slices `(U', U)` is that of `(U, U')` with the inverse temporal
bonds: `s(W(x)⁻¹ U'_i(x) W(x + e_i) U_i(x)⁻¹) = s(W(x) U_i(x) W(x + e_i)⁻¹ U'_i(x)⁻¹)`, the first
being conjugate to the inverse of the second. -/
theorem temporalAction_inv (U U' : TorusField G m) (W : TorusSite m → G.carrier) :
    temporalAction G m U U' W⁻¹ = temporalAction G m U' U W := by
  unfold temporalAction
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (W⁻¹) x * U' i x * ((W⁻¹) (x + TorusSite.unit i))⁻¹ * (U i x)⁻¹ =
      (W x)⁻¹ * (W x * U i x * (W (x + TorusSite.unit i))⁻¹ * (U' i x)⁻¹)⁻¹ * (W x)⁻¹⁻¹ := by
    simp only [Pi.inv_apply]
    group
  rw [h, wilsonTerm_mul_mul_inv, wilsonTerm_inv]

/-- **The transfer kernel is symmetric**: `T(U', U) = T(U, U')`, by the substitution `W ↦ W⁻¹` of
the temporal bonds, which preserves their Haar measures (`temporalAction_inv`). -/
theorem transferKernelFun_swap (β : ℝ) (p : TorusField G m × TorusField G m) :
    transferKernelFun G m β p.swap = transferKernelFun G m β p := by
  have hinv : MeasurePreserving (fun W : TorusSite m → G.carrier ↦ W⁻¹)
      (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) :=
    measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_inv (haar G)
  have hI : ∫ W, Real.exp (-β * temporalAction G m p.2 p.1 W) ∂Measure.pi (fun _ ↦ haar G) =
      ∫ W, Real.exp (-β * temporalAction G m p.1 p.2 W) ∂Measure.pi (fun _ ↦ haar G) := by
    rw [← hinv.integral_comp (MeasurableEquiv.inv _).measurableEmbedding]
    simp_rw [temporalAction_inv]
  simp only [transferKernelFun, Prod.fst_swap, Prod.snd_swap, hI]
  ring

/-- **The transfer kernel** `T(U, U')` as a real continuous kernel (`transferKernelFun`). -/
def transferKernelReal (β : ℝ) : C(TorusField G m × TorusField G m, ℝ) :=
  ⟨transferKernelFun G m β, continuous_transferKernelFun G m β⟩

@[simp]
theorem transferKernelReal_apply (β : ℝ) (p : TorusField G m × TorusField G m) :
    transferKernelReal G m β p = transferKernelFun G m β p :=
  rfl

/-- **The kernel of `T^j`**, `j ≥ 1`: the `j`-fold composite of the transfer kernel, integrating
the `j - 1` intermediate slices (`transfer_pow`). -/
def transferKernelPow (β : ℝ) (j : ℕ) : C(TorusField G m × TorusField G m, ℝ) :=
  kernelPow (torusHaar G m) (transferKernelReal G m β) j

/-- **The kernel of `T^j` is symmetric**: `T^j(V, U) = T^j(U, V)`. -/
theorem transferKernelPow_swap (β : ℝ) (j : ℕ) (p : TorusField G m × TorusField G m) :
    transferKernelPow G m β j p.swap = transferKernelPow G m β j p :=
  kernelPow_swap _ (transferKernelFun_swap G m β) j p

/-- The complex kernel of `T^j` is the real one. -/
theorem kernelPow_transferKernel (β : ℝ) (j : ℕ) (p : TorusField G m × TorusField G m) :
    kernelPow (torusHaar G m) (transferKernel G m β) j p = transferKernelPow G m β j p :=
  kernelPow_ofReal _ (fun _ ↦ rfl) j p

/-- **`T^j` is the integral operator of the kernel of `T^j`**, for `j ≥ 1`. -/
theorem transfer_pow (β : ℝ) {j : ℕ} (hj : j ≠ 0) :
    transfer G m β ^ j = kernelOperator (torusHaar G m) (kernelPow (torusHaar G m)
      (transferKernel G m β) j) :=
  (kernelOperator_kernelPow _ _ hj).symm

/-- **The transfer-matrix identity** ([FV] fv:48, fv:278, "closing two half-periods"): for
`j, j' ≥ 1` with `j + j' = n` and every measurable `f ≥ 0` of two spatial fields,
`∫∫ f(U, V) T^j(U, V) T^{j'}(V, U) dU dV = ∫ f(U(0), U(j)) e^{-β S(U)} dU`, the integral on the
right over the fields of the lattice with time side `n` and spatial sides `m`, with one Haar
probability per bond.

The field `U` of the lattice with sides `(n, m)` is its slices `U(t)` and its temporal bonds
`W_t(x) = U_0(t, x)`, `t ∈ ℤ/n`; its action is `∑_t (S(U(t)) + A_0(U(t), U(t + 1), W_t))`
(`temporalAction`), so its weight is `∏_t T(U(t), U(t + 1))` once the temporal bonds are
integrated; integrating the slices `1, …, j - 1` and `j + 1, …, n - 1` composes the kernels into
`T^j(U(0), U(j)) T^{j'}(U(j), U(0))`.  Lattice and measure theory (Fubini). -/
theorem lintegral_transferKernelPow_mul (β : ℝ) {n j j' : ℕ} [NeZero n] (hj : j ≠ 0)
    (hj' : j' ≠ 0) (hn : j + j' = n) {f : TorusField G m × TorusField G m → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p * ENNReal.ofReal (transferKernelPow G m β j p * transferKernelPow G m β j' p.swap)
        ∂(torusHaar G m).prod (torusHaar G m) =
      ∫⁻ U, f (U.slice 0, U.slice (j : ZMod n)) * ENNReal.ofReal (Real.exp (-β * U.action))
        ∂torusHaar G (Fin.cons n m : Fin (d + 1) → ℕ) := by
  sorry

/-- **The transfer-matrix identity, with the Gibbs measure**: for `j, j' ≥ 1` with `j + j' = n`,
`∫∫ f(U, V) T^j(U, V) T^{j'}(V, U) dU dV = Z(n, m) 𝔼_{n, m} f(U(0), U(j))`
(`lintegral_transferKernelPow_mul`). -/
theorem lintegral_transferKernelPow_mul_eq_torusGibbs (β : ℝ) {n j j' : ℕ} [NeZero n]
    (hj : j ≠ 0) (hj' : j' ≠ 0) (hn : j + j' = n) {f : TorusField G m × TorusField G m → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p * ENNReal.ofReal (transferKernelPow G m β j p * transferKernelPow G m β j' p.swap)
        ∂(torusHaar G m).prod (torusHaar G m) =
      ENNReal.ofReal (torusPartitionFn G (Fin.cons n m : Fin (d + 1) → ℕ) β) *
        ∫⁻ U, f (U.slice 0, U.slice (j : ZMod n))
          ∂torusGibbs G (Fin.cons n m : Fin (d + 1) → ℕ) β := by
  have hZ := torusPartitionFn_pos G (Fin.cons n m : Fin (d + 1) → ℕ) β
  have hfU : Measurable fun U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ) ↦
      f (U.slice 0, U.slice (j : ZMod n)) :=
    hf.comp ((TorusField.continuous_slice 0).measurable.prodMk
      (TorusField.continuous_slice _).measurable)
  have hw : Measurable fun U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ) ↦
      ENNReal.ofReal (Real.exp (-β * U.action)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul TorusField.continuous_action)).measurable
  rw [lintegral_transferKernelPow_mul G m β hj hj' hn hf, torusGibbs, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hw hfU, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hZ.le, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one, one_mul]
  simp only [Pi.mul_apply, mul_comm]

end WilsonLoop

end CoreLean
