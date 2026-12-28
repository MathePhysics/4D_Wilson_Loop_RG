module

public import CoreLean.WilsonLoop.FixedVolumeGap.Gibbs
public import CoreLean.WilsonLoop.FixedVolumeGap.Slice
public import CoreLean.WilsonLoop.FixedVolumeGap.Transfer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelComp
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiCurry
public import Mathlib.MeasureTheory.Integral.Pi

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
(`lintegral_transferKernelPow_mul`), that is `Z(j + j', m) 𝔼_{j + j', m} f(U(0), U(j))`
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
* `CoreLean.WilsonLoop.TorusField.action_eq_sum_slice`: the Wilson action, slice by slice.
* `CoreLean.WilsonLoop.measurePreserving_slice_temporal`: `dU`, slice by slice.
* `CoreLean.WilsonLoop.lintegral_transferKernelPow_mul`: the transfer-matrix identity, from the two
  statements above and the composition of a kernel around a cycle
  (`MeasureTheory.lintegral_mul_prod_kernel_cycle`, `sorry`).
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

omit [CompactSpace G.carrier] [∀ i, NeZero (m i)] in
/-- The temporal plaquette `p_{0, i + 1}(t, x)` of the lattice with sides `(n, m)` is the
plaquette of the temporal action between the slices `t` and `t + 1`. -/
theorem TorusField.plaq_zero_succ {n : ℕ} (U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ))
    (t : ZMod n) (x : TorusSite m) (i : Fin d) :
    U.plaq 0 i.succ (TorusSite.cons t x) = U.temporal t x * U.slice (t + 1) i x *
      (U.temporal t (x + TorusSite.unit i))⁻¹ * (U.slice t i x)⁻¹ := by
  simp [TorusField.plaq, TorusSite.cons_add_one, TorusSite.cons_add_unit]

omit [CompactSpace G.carrier] in
/-- **The action slice by slice**: the action of a field of the lattice with sides `(n, m)` is the
sum over the times `t` of the spatial action of the slice `U(t)` and of the temporal action
between the slices `U(t)` and `U(t + 1)` through the temporal bonds `W_t`:
`S(U) = ∑_t (S(U(t)) + A_0(U(t), U(t + 1), W_t))`. -/
theorem TorusField.action_eq_sum_slice {n : ℕ} [NeZero n]
    (U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ)) :
    U.action = ∑ t : ZMod n, ((U.slice t).action +
      temporalAction G m (U.slice t) (U.slice (t + 1)) (U.temporal t)) := by
  let e : ZMod n × TorusSite m ≃ TorusSite (Fin.cons n m : Fin (d + 1) → ℕ) :=
    Equiv.mk (fun q ↦ TorusSite.cons q.1 q.2) (fun z ↦ (TorusSite.time z, TorusSite.tail z))
      (fun _ ↦ rfl) TorusSite.cons_self_tail
  have he (q : ZMod n × TorusSite m) : e q = TorusSite.cons q.1 q.2 := rfl
  rw [TorusField.action, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [TorusField.action, temporalAction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [he, Fin.sum_univ_succ, ite_false, Fin.succ_pos, ite_true,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add, TorusField.plaq_zero_succ,
    ← TorusField.plaq_slice, Finset.sum_add_distrib]
  exact add_comm _ _

/-- **Functions on the sites, slice by slice**: `g ↦ ((t, x) ↦ g(t, x))` carries the product
over the sites of the lattice with sides `(n, m)` of a measure `ν` to the product over the times of
the products over the sites of the slice. -/
theorem TorusSite.measurePreserving_curry_cons {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] (n : ℕ) [NeZero n] :
    MeasurePreserving
      (fun g : TorusSite (Fin.cons n m : Fin (d + 1) → ℕ) → Y ↦ fun t x ↦ g (TorusSite.cons t x))
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ ν) := by
  have h := (measurePreserving_curry fun (_ : ZMod n) (_ : TorusSite m) ↦ ν).comp
    ((measurePreserving_piCongrLeft (α := fun _ ↦ Y) (fun _ ↦ ν)
      (TorusSite.consEquiv (n₀ := n) (m := m))).symm _)
  exact h

/-- **The measure `dU`, slice by slice**: the map from a field of the lattice with sides `(n, m)`
to its slices `U(t)` and its temporal bonds `W_t` carries `dU` to the product of the measures `dU`
of the `n` slices and of the Haar measures of the temporal bonds.  The bonds of the lattice are
the spatial bonds of the slices and the temporal bonds, each once, and `dU` is the product of one
Haar probability per bond. -/
theorem measurePreserving_slice_temporal (n : ℕ) [NeZero n] :
    MeasurePreserving
      (fun U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ) ↦
        ((fun t ↦ U.slice t), fun t ↦ U.temporal t))
      (torusHaar G (Fin.cons n m : Fin (d + 1) → ℕ))
      ((Measure.pi fun _ : ZMod n ↦ torusHaar G m).prod
        (Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ haar G)) := by
  have hsite := TorusSite.measurePreserving_curry_cons (m := m) (haar G) n
  -- the temporal bonds, and the spatial bonds of each direction
  have hA := measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ Measure.pi fun _ : TorusSite (Fin.cons n m : Fin (d + 1) → ℕ) ↦
      haar G) 0
  -- the spatial bonds of each direction, slice by slice, then direction by direction
  have hC := (measurePreserving_piComm
    fun (_ : Fin d) (_ : ZMod n) ↦ Measure.pi fun _ : TorusSite m ↦ haar G).comp
      (measurePreserving_pi _ _ fun _ : Fin d ↦ hsite)
  have h := Measure.measurePreserving_swap.comp ((hsite.prod hC).comp hA)
  unfold torusHaar
  convert h using 1
  funext U
  simp only [Function.comp_apply, Prod.map_apply, Prod.swap_prod_mk,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero,
    MeasurableEquiv.coe_piComm]
  rfl

/-- The transfer kernel is nonnegative. -/
theorem transferKernelFun_nonneg (β : ℝ) (p : TorusField G m × TorusField G m) :
    0 ≤ transferKernelFun G m β p := by
  unfold transferKernelFun
  have := integral_nonneg (μ := Measure.pi fun _ : TorusSite m ↦ haar G)
    fun W ↦ (Real.exp_pos (-β * temporalAction G m p.1 p.2 W)).le
  positivity

/-- The weight `e^{-β S(U)/2} e^{-β A_0(U, U', W)} e^{-β S(U')/2}` of one time step, whose
integral over the temporal bonds `W` is the transfer kernel. -/
private def stepWeight (β : ℝ) (U U' : TorusField G m) (W : TorusSite m → G.carrier) : ℝ :=
  Real.exp (-(β / 2) * U.action) * Real.exp (-β * temporalAction G m U U' W) *
    Real.exp (-(β / 2) * U'.action)

omit [CompactSpace G.carrier] in
private theorem continuous_stepWeight (β : ℝ) :
    Continuous fun q : (TorusField G m × TorusField G m) × (TorusSite m → G.carrier) ↦
      stepWeight G m β q.1.1 q.1.2 q.2 := by
  unfold stepWeight
  have hS := TorusField.continuous_action (G := G) (n := m)
  have hA := continuous_temporalAction G m
  fun_prop

omit [CompactSpace G.carrier] in
private theorem measurable_stepWeight (β : ℝ) :
    Measurable fun q : (TorusField G m × TorusField G m) × (TorusSite m → G.carrier) ↦
      stepWeight G m β q.1.1 q.1.2 q.2 := by
  -- instance search does not find these product instances unaided
  have : OpensMeasurableSpace (TorusField G m × TorusField G m) := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace ((TorusField G m × TorusField G m) × (TorusSite m → G.carrier)) :=
    Prod.opensMeasurableSpace
  exact (continuous_stepWeight G m β).measurable

omit [CompactSpace G.carrier] in
private theorem continuous_stepWeight_apply (β : ℝ) (U U' : TorusField G m) :
    Continuous (stepWeight G m β U U') := by
  have hA : Continuous fun W ↦ temporalAction G m U U' W := by
    have h := (continuous_temporalAction G m).comp (Continuous.prodMk_right (U, U'))
    exact h
  unfold stepWeight
  fun_prop

private theorem integral_stepWeight (β : ℝ) (U U' : TorusField G m) :
    ∫ W, stepWeight G m β U U' W ∂Measure.pi (fun _ ↦ haar G) =
      transferKernelFun G m β (U, U') := by
  simp only [stepWeight, transferKernelFun, integral_mul_const, integral_const_mul]

omit [CompactSpace G.carrier] in
/-- **The Wilson weight of a field is the product of the weights of its time steps**:
`e^{-β S(U)} = ∏_t e^{-β S(U(t))/2} e^{-β A_0(U(t), U(t + 1), W_t)} e^{-β S(U(t + 1))/2}`. -/
private theorem exp_action_eq_prod_stepWeight (β : ℝ) {n : ℕ} [NeZero n]
    (U : TorusField G (Fin.cons n m : Fin (d + 1) → ℕ)) :
    Real.exp (-β * U.action) =
      ∏ t, stepWeight G m β (U.slice t) (U.slice (t + 1)) (U.temporal t) := by
  have hshift : ∏ t : ZMod n, Real.exp (-(β / 2) * (U.slice (t + 1)).action) =
      ∏ t : ZMod n, Real.exp (-(β / 2) * (U.slice t).action) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hstep (t : ZMod n) : Real.exp (-β * ((U.slice t).action +
      temporalAction G m (U.slice t) (U.slice (t + 1)) (U.temporal t))) =
      Real.exp (-(β / 2) * (U.slice t).action) * Real.exp (-(β / 2) * (U.slice t).action) *
        Real.exp (-β * temporalAction G m (U.slice t) (U.slice (t + 1)) (U.temporal t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp only [stepWeight, TorusField.action_eq_sum_slice, Finset.mul_sum, Real.exp_sum, hstep,
    Finset.prod_mul_distrib, hshift]
  ring

/-- **The transfer-matrix identity** ([FV] fv:48, fv:278, "closing two half-periods"): for
`j, j' ≥ 1` with `j + j' = n` and every measurable `f ≥ 0` of two spatial fields,
`∫∫ f(U, V) T^j(U, V) T^{j'}(V, U) dU dV = ∫ f(U(0), U(j)) e^{-β S(U)} dU`, the integral on the
right over the fields of the lattice with time side `n` and spatial sides `m`, with one Haar
probability per bond.

The field `U` of the lattice with sides `(n, m)` is its slices `U(t)` and its temporal bonds
`W_t`, `t ∈ ℤ/n` (`measurePreserving_slice_temporal`); its action is
`∑_t (S(U(t)) + A_0(U(t), U(t + 1), W_t))` (`TorusField.action_eq_sum_slice`), so its weight is
`∏_t T(U(t), U(t + 1))` once the temporal bonds are integrated; integrating the slices other than
`U(0)` and `U(j)` composes the kernels into `T^j(U(0), U(j)) T^{j'}(U(j), U(0))`
(`lintegral_mul_prod_kernel_cycle`). -/
theorem lintegral_transferKernelPow_mul (β : ℝ) {n j j' : ℕ} [NeZero n] (hj : j ≠ 0)
    (hj' : j' ≠ 0) (hn : j + j' = n) {f : TorusField G m × TorusField G m → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p * ENNReal.ofReal (transferKernelPow G m β j p * transferKernelPow G m β j' p.swap)
        ∂(torusHaar G m).prod (torusHaar G m) =
      ∫⁻ U, f (U.slice 0, U.slice (j : ZMod n)) * ENNReal.ofReal (Real.exp (-β * U.action))
        ∂torusHaar G (Fin.cons n m : Fin (d + 1) → ℕ) := by
  set H : (ZMod n → TorusField G m) × (ZMod n → TorusSite m → G.carrier) → ℝ≥0∞ := fun q ↦
    f (q.1 0, q.1 (j : ZMod n)) *
      ENNReal.ofReal (∏ t, stepWeight G m β (q.1 t) (q.1 (t + 1)) (q.2 t))
  have hH : Measurable H := by
    refine (hf.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk
      ((measurable_pi_apply _).comp measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun t _ ↦ ?_))
    have h := (measurable_stepWeight G m β).comp
      (f := fun q : (ZMod n → TorusField G m) × (ZMod n → TorusSite m → G.carrier) ↦
        ((q.1 t, q.1 (t + 1)), q.2 t)) (by fun_prop)
    exact h
  have hc (Us : ZMod n → TorusField G m) :
      Continuous fun Ws : ZMod n → TorusSite m → G.carrier ↦
        ∏ t, stepWeight G m β (Us t) (Us (t + 1)) (Ws t) :=
    continuous_finsetProd _ fun t _ ↦
      (continuous_stepWeight_apply G m β _ _).comp (continuous_apply t)
  -- integrating the temporal bonds turns each step weight into the transfer kernel
  have hW (Us : ZMod n → TorusField G m) :
      ∫⁻ Ws, ENNReal.ofReal (∏ t, stepWeight G m β (Us t) (Us (t + 1)) (Ws t))
          ∂(Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ haar G) =
        ∏ t, ENNReal.ofReal (transferKernelReal G m β (Us t, Us (t + 1))) := by
    have hint := (hc Us).integrable_of_hasCompactSupport (.of_compactSpace _)
      (μ := Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ haar G)
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ haar G]
        fun Ws ↦ ∏ t, stepWeight G m β (Us t) (Us (t + 1)) (Ws t) :=
      .of_forall fun Ws ↦ Finset.prod_nonneg fun t _ ↦ by unfold stepWeight; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_fintype_prod_eq_prod (fun t ↦ stepWeight G m β (Us t) (Us (t + 1))),
      ENNReal.ofReal_prod_of_nonneg fun t _ ↦ integral_nonneg fun W ↦ by
        unfold stepWeight; positivity]
    simp only [integral_stepWeight, transferKernelReal_apply]
  symm
  calc ∫⁻ U, f (U.slice 0, U.slice (j : ZMod n)) * ENNReal.ofReal (Real.exp (-β * U.action))
        ∂torusHaar G (Fin.cons n m : Fin (d + 1) → ℕ)
      = ∫⁻ U, H ((fun t ↦ U.slice t), fun t ↦ U.temporal t)
          ∂torusHaar G (Fin.cons n m : Fin (d + 1) → ℕ) := by
        simp only [H, exp_action_eq_prod_stepWeight]
    _ = ∫⁻ Us, ∫⁻ Ws, H (Us, Ws)
          ∂(Measure.pi fun _ : ZMod n ↦ Measure.pi fun _ : TorusSite m ↦ haar G)
          ∂(Measure.pi fun _ : ZMod n ↦ torusHaar G m) := by
        rw [(measurePreserving_slice_temporal G m n).lintegral_comp hH,
          lintegral_prod _ hH.aemeasurable]
    _ = ∫⁻ Us, f (Us 0, Us (j : ZMod n)) *
          ∏ t, ENNReal.ofReal (transferKernelReal G m β (Us t, Us (t + 1)))
          ∂(Measure.pi fun _ : ZMod n ↦ torusHaar G m) := by
        refine lintegral_congr fun Us ↦ ?_
        simp only [H]
        rw [lintegral_const_mul _ (hc Us).measurable.ennreal_ofReal, hW]
    _ = _ := lintegral_mul_prod_kernel_cycle _ (transferKernelFun_nonneg G m β) hj hj' hn hf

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
