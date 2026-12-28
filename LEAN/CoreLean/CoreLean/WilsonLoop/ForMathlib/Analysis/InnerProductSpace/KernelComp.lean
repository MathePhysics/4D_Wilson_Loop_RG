module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelOperator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.ZMod.Defs

/-!
# Composition and powers of continuous kernels

Let `X` be a compact second-countable space with its Borel σ-algebra and `μ` a finite measure on
`X`.  The composite of two continuous kernels is `(k₁ ∘ k₂)(x, z) = ∫ k₁(x, y) k₂(y, z) dμ(y)`, a
continuous kernel (`MeasureTheory.kernelComp`), and the integral operator of the composite is the
composite of the integral operators (`MeasureTheory.kernelOperator_kernelComp`), by Fubini.  The
`n`-th power `kernelPow μ k n` (`n ≥ 1`) is the kernel of the `n`-th power of the integral
operator of `k` (`MeasureTheory.kernelOperator_kernelPow`).

## Main definitions

* `MeasureTheory.kernelComp μ k₁ k₂`: the composite kernel.
* `MeasureTheory.kernelPow μ k n`: the `n`-fold composite of `k` with itself, for `n ≥ 1`.

## Main statements

* `MeasureTheory.kernelComp_assoc`: composition of kernels is associative.
* `MeasureTheory.kernelPow_add`: `k^{m + n} = k^m ∘ k^n` for `m, n ≥ 1`.
* `MeasureTheory.kernelPow_swap`: the powers of a symmetric kernel are symmetric.
* `MeasureTheory.kernelPow_ofReal`: the powers of a real kernel are real.
* `MeasureTheory.lintegral_mul_prod_kernel_cycle` (`sorry`): integrating a closed chain weighted by
  a kernel composes the kernel along its two arcs.
* `MeasureTheory.kernelOperator_kernelComp`, `MeasureTheory.kernelOperator_kernelPow`: the
  integral operator of a composite (a power) is the composite (the power) of the operators.

## Implementation notes

The kernels take values in any `RCLike` field, so that a real kernel and its complex form have
the same powers (`kernelPow_ofReal`); the integral operators are those of
`MeasureTheory.kernelOperator`, on `L²(X, μ; ℂ)`.  There is no kernel of the identity operator,
and `kernelPow μ k 0` is the junk value `0`.  Second countability makes the continuous functions
on `X × X` measurable for the product σ-algebra, as Fubini's theorem needs.
-/

@[expose] public section

noncomputable section

open Function

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {𝕜 : Type*} [RCLike 𝕜]

/-- **The composite** `(k₁ ∘ k₂)(x, z) = ∫ k₁(x, y) k₂(y, z) dμ(y)` of two continuous kernels:
the kernel of the composite of their integral operators (`kernelOperator_kernelComp`). -/
def kernelComp (k₁ k₂ : C(X × X, 𝕜)) : C(X × X, 𝕜) where
  toFun p := ∫ y, k₁ (p.1, y) * k₂ (y, p.2) ∂μ
  continuous_toFun := by
    have h₁ : Continuous fun q : X × X × X ↦ k₁ (q.1, q.2.2) * k₂ (q.2.2, q.2.1) :=
      (k₁.continuous.comp (by fun_prop)).mul (k₂.continuous.comp (by fun_prop))
    obtain ⟨C, hC⟩ := (isCompact_range h₁).isBounded.exists_norm_le
    refine continuous_of_dominated (bound := fun _ ↦ C)
      (fun p ↦ (h₁.comp (by fun_prop : Continuous fun y : X ↦ (p.1, p.2, y))).aestronglyMeasurable)
      (fun p ↦ .of_forall fun y ↦ hC _ ⟨(p.1, p.2, y), rfl⟩) (integrable_const C)
      (.of_forall fun y ↦ h₁.comp (by fun_prop : Continuous fun p : X × X ↦ (p.1, p.2, y)))

@[simp]
theorem kernelComp_apply (k₁ k₂ : C(X × X, 𝕜)) (p : X × X) :
    kernelComp μ k₁ k₂ p = ∫ y, k₁ (p.1, y) * k₂ (y, p.2) ∂μ :=
  rfl

/-- **Composition of kernels is associative**, by Fubini. -/
theorem kernelComp_assoc (k₁ k₂ k₃ : C(X × X, 𝕜)) :
    kernelComp μ (kernelComp μ k₁ k₂) k₃ = kernelComp μ k₁ (kernelComp μ k₂ k₃) := by
  ext ⟨x, w⟩
  simp only [kernelComp_apply]
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _))
  exact (k₁.continuous.comp (by fun_prop)).mul
    ((k₂.continuous.comp (by fun_prop)).mul (k₃.continuous.comp (by fun_prop)))

/-- The composite of the transposed kernels is the transpose of the composite (for commuting
values). -/
theorem kernelComp_comp_prodSwap (k₁ k₂ : C(X × X, 𝕜)) :
    (kernelComp μ k₁ k₂).comp ContinuousMap.prodSwap =
      kernelComp μ (k₂.comp ContinuousMap.prodSwap) (k₁.comp ContinuousMap.prodSwap) := by
  ext ⟨x, z⟩
  simp [mul_comm]

/-- **The powers of a continuous kernel**: `kernelPow μ k n` is the `n`-fold composite of `k`,
the kernel of the `n`-th power of its integral operator for `n ≥ 1`
(`kernelOperator_kernelPow`); `kernelPow μ k 0 = 0` is a junk value. -/
def kernelPow (k : C(X × X, 𝕜)) : ℕ → C(X × X, 𝕜)
  | 0 => 0
  | 1 => k
  | n + 2 => kernelComp μ (kernelPow k (n + 1)) k

@[simp]
theorem kernelPow_zero (k : C(X × X, 𝕜)) : kernelPow μ k 0 = 0 :=
  rfl

@[simp]
theorem kernelPow_one (k : C(X × X, 𝕜)) : kernelPow μ k 1 = k :=
  rfl

theorem kernelPow_succ (k : C(X × X, 𝕜)) {n : ℕ} (hn : n ≠ 0) :
    kernelPow μ k (n + 1) = kernelComp μ (kernelPow μ k n) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

/-- `k^{m + n} = k^m ∘ k^n` for `m, n ≥ 1`. -/
theorem kernelPow_add (k : C(X × X, 𝕜)) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    kernelPow μ k (m + n) = kernelComp μ (kernelPow μ k m) (kernelPow μ k n) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn'
    · exact kernelPow_succ μ k hm
    · rw [← add_assoc, kernelPow_succ μ k (by omega), ih hn', kernelComp_assoc,
        ← kernelPow_succ μ k hn']

theorem kernelPow_succ' (k : C(X × X, 𝕜)) {n : ℕ} (hn : n ≠ 0) :
    kernelPow μ k (n + 1) = kernelComp μ k (kernelPow μ k n) := by
  rw [add_comm, kernelPow_add μ k one_ne_zero hn, kernelPow_one]

/-- **The powers of a symmetric kernel are symmetric**: if `k(y, x) = k(x, y)`, then
`k^n(y, x) = k^n(x, y)`. -/
theorem kernelPow_swap {k : C(X × X, 𝕜)} (hk : ∀ p, k p.swap = k p) (n : ℕ) (p : X × X) :
    kernelPow μ k n p.swap = kernelPow μ k n p := by
  have hk' : k.comp ContinuousMap.prodSwap = k := ContinuousMap.ext hk
  suffices h : (kernelPow μ k n).comp ContinuousMap.prodSwap = kernelPow μ k n from
    DFunLike.congr_fun h p
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact hk'
    · rw [kernelPow_succ μ k hn, kernelComp_comp_prodSwap, hk', ih, ← kernelPow_succ' μ k hn,
        kernelPow_succ μ k hn]

/-- **The powers of a real kernel are real**: if `k' = k` as functions to `𝕜`, `k` real, then
`k'^n = k^n`. -/
theorem kernelPow_ofReal {k : C(X × X, ℝ)} {k' : C(X × X, 𝕜)} (h : ∀ p, k' p = k p) (n : ℕ)
    (p : X × X) : kernelPow μ k' n p = kernelPow μ k n p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact h p
    · simp only [kernelPow_succ μ _ hn, kernelComp_apply, ih, h, ← RCLike.ofReal_mul,
        integral_ofReal]

/-- **Composition of a kernel around a cycle**: for a nonnegative continuous kernel `k`,
`j, j' ≥ 1` with `j + j' = n` and a measurable `g ≥ 0`, integrating the points of a closed chain
`x : ℤ/n → X`, weighted by `∏_t k(x_t, x_{t+1})`, composes the kernel along the two arcs from
`x_0` to `x_j` and back:
`∫ g(x_0, x_j) ∏_t k(x_t, x_{t+1}) dμ^n(x) = ∫∫ g(x, y) k^j(x, y) k^{j'}(y, x) dμ(x) dμ(y)`.
By induction on the arcs, with Fubini at each step (`kernelPow_succ`); not yet proved. -/
theorem lintegral_mul_prod_kernel_cycle {k : C(X × X, ℝ)} (hk : ∀ p, 0 ≤ k p) {n j j' : ℕ}
    [NeZero n] (hj : j ≠ 0) (hj' : j' ≠ 0) (hn : j + j' = n) {g : X × X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : ZMod n → X, g (x 0, x (j : ZMod n)) * ∏ t, ENNReal.ofReal (k (x t, x (t + 1)))
        ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ p, g p * ENNReal.ofReal (kernelPow μ k j p * kernelPow μ k j' p.swap) ∂μ.prod μ := by
  sorry

/-! ### The integral operators -/

/-- **The integral operator of a composite kernel is the composite of the integral operators**,
by Fubini. -/
theorem kernelOperator_kernelComp (k₁ k₂ : C(X × X, ℂ)) :
    kernelOperator μ (kernelComp μ k₁ k₂) = kernelOperator μ k₁ ∘L kernelOperator μ k₂ := by
  ext1 f
  rw [ContinuousLinearMap.comp_apply, kernelOperator_apply, kernelOperator_apply]
  congr 1
  ext x
  have hf : Integrable f μ := (Lp.memLp f).integrable one_le_two
  rw [kernelOperatorC_apply, kernelOperatorC_apply]
  calc ∫ z, kernelComp μ k₁ k₂ (x, z) * f z ∂μ
      = ∫ z, ∫ y, k₁ (x, y) * (k₂ (y, z) * f z) ∂μ ∂μ := by
        simp_rw [kernelComp_apply, ← integral_mul_const, mul_assoc]
    _ = ∫ y, ∫ z, k₁ (x, y) * (k₂ (y, z) * f z) ∂μ ∂μ := by
        refine integral_integral_swap ?_
        have hc : Continuous fun p : X × X ↦ k₁ (x, p.2) * k₂ (p.2, p.1) :=
          (k₁.continuous.comp (by fun_prop)).mul (k₂.continuous.comp (by fun_prop))
        obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
        have h := (hf.comp_fst μ).bdd_mul (c := C) hc.aestronglyMeasurable
          (.of_forall fun p ↦ hC _ ⟨p, rfl⟩)
        simpa only [uncurry_def, mul_assoc] using h
    _ = ∫ y, k₁ (x, y) * ContinuousMap.toLp 2 μ ℂ (kernelOperatorC μ k₂ f) y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (kernelOperatorC μ k₂ f)]
          with y hy
        rw [hy, kernelOperatorC_apply, integral_const_mul]

/-- **The integral operator of a power of a kernel is the power of the integral operator**, for
`n ≥ 1`. -/
theorem kernelOperator_kernelPow (k : C(X × X, ℂ)) {n : ℕ} (hn : n ≠ 0) :
    kernelOperator μ (kernelPow μ k n) = kernelOperator μ k ^ n := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn'
    · simp
    · rw [kernelPow_succ μ k hn', kernelOperator_kernelComp, ih hn', pow_succ]
      rfl

end MeasureTheory
