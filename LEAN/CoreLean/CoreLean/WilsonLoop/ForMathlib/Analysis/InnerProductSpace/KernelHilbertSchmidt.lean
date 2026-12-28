module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelOperator
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.L2Space.HilbertSchmidtKernel
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.LpSpace.IndicatorMul

/-!
# The Hilbert–Schmidt norm of an integral operator with a continuous kernel

Let `X` be a compact second-countable space with its Borel σ-algebra, `μ` a finite measure, and
`K` the integral operator of a continuous kernel `k` on `L²(X, μ)`.

* `MeasureTheory.hilbertSchmidtNormSq_kernelOperator`: `‖K‖²_HS = ∫∫ |k|²`.
* `MeasureTheory.hilbertSchmidtNormSq_indicatorL_mul_sub_mul_indicatorL`: the commutator
  `[𝟙_s, K]` of `K` with the multiplication by the indicator of a measurable set `s` is the
  integral operator of the kernel `(𝟙_s(x) - 𝟙_s(y)) k(x, y)`, and
  `‖[𝟙_s, K]‖²_HS = ∫∫_{exactly one of x, y in s} |k(x, y)|²`.

The second is the form in which [FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:278)
computes the commutator of a magnetic projection with the half-period operator.  Both go through
`ContinuousLinearMap.hilbertSchmidtNormSq_eq_lintegral`, hence through
`ContinuousLinearMap.hilbertSchmidtNormSq_eq_tsum_hilbertBasis` (`sorry`).
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [SecondCountableTopology X] [BorelSpace X] in
/-- A kernel which is measurable for the product σ-algebra and bounded by a continuous kernel is
square integrable. -/
theorem memLp_two_of_continuous_mul {a : X × X → ℂ} (ha : AEStronglyMeasurable a (μ.prod μ))
    (k : C(X × X, ℂ)) (hak : ∀ p, ‖a p‖ ≤ ‖k p‖) : MemLp a 2 (μ.prod μ) := by
  obtain ⟨C, hC⟩ := (isCompact_range k.continuous).isBounded.exists_norm_le
  exact MemLp.of_bound ha C (.of_forall fun p ↦ (hak p).trans (hC _ ⟨p, rfl⟩))

/-- **The Hilbert–Schmidt norm of the integral operator of a continuous kernel** is the `L²` norm
of the kernel. -/
theorem hilbertSchmidtNormSq_kernelOperator (k : C(X × X, ℂ)) :
    (kernelOperator μ k).hilbertSchmidtNormSq = ∫⁻ p, ‖k p‖ₑ ^ 2 ∂μ.prod μ :=
  (kernelOperator μ k).hilbertSchmidtNormSq_eq_lintegral
    (memLp_two_of_continuous_mul μ k.continuous.aestronglyMeasurable k fun _ ↦ le_rfl)
    (coeFn_kernelOperator μ k)

/-- **The commutator of an integral operator with the multiplication by an indicator**:
`[𝟙_s, K]` has the kernel `(𝟙_s(x) - 𝟙_s(y)) k(x, y)`, which vanishes unless exactly one of `x`,
`y` lies in `s`, so `‖[𝟙_s, K]‖²_HS = ∫∫_{¬(x ∈ s ↔ y ∈ s)} |k(x, y)|²`. -/
theorem hilbertSchmidtNormSq_indicatorL_mul_sub_mul_indicatorL {s : Set X} (hs : MeasurableSet s)
    (k : C(X × X, ℂ)) :
    (Lp.indicatorL ℂ ℂ 2 μ hs * kernelOperator μ k -
        kernelOperator μ k * Lp.indicatorL ℂ ℂ 2 μ hs).hilbertSchmidtNormSq =
      ∫⁻ p, {p : X × X | ¬ (p.1 ∈ s ↔ p.2 ∈ s)}.indicator (fun p ↦ ‖k p‖ₑ ^ 2) p ∂μ.prod μ := by
  set χ : X → ℂ := s.indicator 1
  have hχ : Measurable χ := measurable_const.indicator hs
  have hχ_eq {x y : X} (h : x ∈ s ↔ y ∈ s) : χ x - χ y = 0 := by
    by_cases hx : x ∈ s <;> simp [χ, hx, h.1, mt h.2]
  have hχ_ne {x y : X} (h : ¬ (x ∈ s ↔ y ∈ s)) : ‖χ x - χ y‖ = 1 := by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp_all [χ]
  have hχ_le (x y : X) : ‖χ x - χ y‖ ≤ 1 := by
    by_cases h : x ∈ s ↔ y ∈ s
    · simp [hχ_eq h]
    · exact (hχ_ne h).le
  set a : X × X → ℂ := fun p ↦ (χ p.1 - χ p.2) * k p
  have ha : MemLp a 2 (μ.prod μ) := by
    refine memLp_two_of_continuous_mul μ ?_ k fun p ↦ ?_
    · exact (((hχ.comp measurable_fst).sub (hχ.comp measurable_snd)).aestronglyMeasurable).mul
        k.continuous.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le _ _)
  rw [ContinuousLinearMap.hilbertSchmidtNormSq_eq_lintegral _ ha]
  · refine lintegral_congr fun p ↦ ?_
    by_cases h : p.1 ∈ s ↔ p.2 ∈ s
    · simp [a, hχ_eq h, h]
    · rw [Set.indicator_of_mem (by exact h)]
      simp only [a]
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, hχ_ne h, one_mul]
  · classical
    intro f
    have hf : Integrable f μ := (Lp.memLp f).integrable one_le_two
    filter_upwards [Lp.coeFn_sub (Lp.indicatorL ℂ ℂ 2 μ hs (kernelOperator μ k f))
        (kernelOperator μ k (Lp.indicatorL ℂ ℂ 2 μ hs f)),
      Lp.coeFn_indicatorL (𝕜 := ℂ) hs (kernelOperator μ k f),
      coeFn_kernelOperator μ k f, coeFn_kernelOperator μ k (Lp.indicatorL ℂ ℂ 2 μ hs f)]
      with x hsub hind hK hK'
    have hind' : ∫ y, k (x, y) * (Lp.indicatorL ℂ ℂ 2 μ hs f) y ∂μ =
        ∫ y, k (x, y) * (χ y * f y) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_indicatorL (𝕜 := ℂ) hs f] with y hy
      rw [hy]
      by_cases hys : y ∈ s <;> simp [χ, hys]
    obtain ⟨C, hC⟩ := (isCompact_range k.continuous).isBounded.exists_norm_le
    have hkx : Continuous fun y ↦ k (x, y) := k.continuous.comp (by fun_prop)
    have hk : Integrable (fun y ↦ k (x, y) * f y) μ :=
      hf.bdd_mul (c := C) hkx.aestronglyMeasurable (.of_forall fun y ↦ hC _ ⟨(x, y), rfl⟩)
    have hk' : Integrable (fun y ↦ k (x, y) * (χ y * f y)) μ := by
      have h := hf.bdd_mul (c := C) (f := fun y ↦ k (x, y) * χ y)
        (hkx.aestronglyMeasurable.mul hχ.aestronglyMeasurable) (.of_forall fun y ↦ by
          rw [norm_mul]
          refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC _ ⟨(x, y), rfl⟩)
          by_cases hys : y ∈ s <;> simp [χ, hys])
      simpa only [mul_assoc] using h
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hsub, Pi.sub_apply, hind,
      Set.indicator_apply, hK, hK', hind']
    have hχx : (if x ∈ s then ∫ y, k (x, y) * f y ∂μ else 0) = χ x * ∫ y, k (x, y) * f y ∂μ := by
      by_cases hxs : x ∈ s <;> simp [χ, hxs]
    rw [hχx, ← integral_const_mul, ← integral_sub (hk.const_mul _) hk']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [a]
    ring

end MeasureTheory
