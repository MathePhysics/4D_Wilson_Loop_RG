import CoreLean.WilsonLoop.Proof.Haar

/-!
# The lattice theory as a probability measure

The expectation `CoreLean.WilsonLoop.expect` of the lattice theory ([WL] `eq:lattice-measure`) is
defined as a quotient of two integrals with respect to the product `dU` of the Haar measures.
This file shows that it is the integral with respect to a probability measure, the *Gibbs
measure* `Z⁻¹ exp (-β A(U)) dU`, and derives the elementary properties of the expectation.

## Main definitions

* `CoreLean.WilsonLoop.gibbsWeight`: the weight `exp (-β A(U))`.
* `CoreLean.WilsonLoop.partitionFunction`: the number `Z = ∫ exp (-β A(U)) dU`.
* `CoreLean.WilsonLoop.gibbsMeasure`: the probability measure `μ_{K,g₀}` of
  [WL] `eq:lattice-measure`.

## Main results

* `CoreLean.WilsonLoop.partitionFunction_pos`: `Z > 0`.
* `CoreLean.WilsonLoop.expect_eq_integral`: the expectation is the integral with respect to the
  Gibbs measure.
* `CoreLean.WilsonLoop.norm_expect_le`: `|𝔼[f]| ≤ C` if `|f| ≤ C`.
* `CoreLean.WilsonLoop.expect_comp_smul`: the expectation is gauge invariant.
* `CoreLean.WilsonLoop.expect_conj`: `𝔼[f̄]` is the complex conjugate of `𝔼[f]`
  ([WL] `lem:lattice-invariance`, second assertion).

## Implementation notes

* No sign is required of `β`: the action is continuous on the compact space of the gauge
  fields, so that the weight is bounded and bounded away from zero for every real `β`.
-/

open MeasureTheory

open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace CoreLean

variable {N n : ℕ}

/-- The summand of the action for a plaquette is a continuous function of the configuration. -/
theorem continuous_actionTerm [NeZero n] (μ ν : Fin 4) (x : Site n) :
    Continuous fun U : Config N n ↦ actionTerm U μ ν x := by
  unfold actionTerm ntr reW
  simp only [plaq_eq]
  fun_prop

/-- The action is a continuous function of the configuration. -/
theorem continuous_action [NeZero n] : Continuous (action : Config N n → ℂ) := by
  unfold action
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · exact continuous_actionTerm μ ν x
  · exact continuous_const

namespace WilsonLoop

variable (G : GaugeGroup N) [NeZero n]

/-- The weight `exp (-β A(U))` of the lattice theory at `β = g₀⁻²`
([WL] `eq:lattice-measure`). -/
def gibbsWeight (β : ℝ) (V : GField G n) : ℝ := Real.exp (-β * (action V.toConfig).re)

variable {G} in
theorem gibbsWeight_pos (β : ℝ) (V : GField G n) : 0 < gibbsWeight G β V := Real.exp_pos _

theorem continuous_gibbsWeight (β : ℝ) : Continuous (gibbsWeight G (n := n) β) := by
  unfold gibbsWeight
  have := (continuous_action (N := N) (n := n)).comp (GField.continuous_toConfig (G := G))
  fun_prop

variable [CompactSpace G.carrier]

theorem integrable_gibbsWeight (β : ℝ) : Integrable (gibbsWeight G β) (haarField G n) :=
  (continuous_gibbsWeight G β).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The partition function `Z = ∫ exp (-β A(U)) dU` ([WL] `eq:lattice-measure`). -/
def partitionFunction (G : GaugeGroup N) [CompactSpace G.carrier] (n : ℕ) [NeZero n] (β : ℝ) :
    ℝ := ∫ V, gibbsWeight G β V ∂haarField G n

/-- The partition function is positive. -/
theorem partitionFunction_pos (β : ℝ) : 0 < partitionFunction G n β := by
  unfold partitionFunction
  refine (integral_pos_iff_support_of_nonneg (fun V ↦ (gibbsWeight_pos β V).le)
    (integrable_gibbsWeight G β)).2 ?_
  have : Function.support (gibbsWeight G (n := n) β) = Set.univ :=
    Set.eq_univ_of_forall fun V ↦ (gibbsWeight_pos β V).ne'
  simp [this]

/-- The probability measure `μ(dU) = Z⁻¹ exp (-β A(U)) dU` of the lattice theory at
`β = g₀⁻²` ([WL] `eq:lattice-measure`). -/
def gibbsMeasure (G : GaugeGroup N) [CompactSpace G.carrier] (n : ℕ) [NeZero n] (β : ℝ) :
    Measure (GField G n) :=
  ENNReal.ofReal (partitionFunction G n β)⁻¹ •
    (haarField G n).withDensity fun V ↦ ((gibbsWeight G β V).toNNReal : ℝ≥0∞)

/-- The integral with respect to the Gibbs measure in terms of the measure `dU`. -/
theorem integral_gibbsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : ℝ)
    (f : GField G n → E) :
    ∫ V, f V ∂gibbsMeasure G n β =
      (partitionFunction G n β)⁻¹ • ∫ V, gibbsWeight G β V • f V ∂haarField G n := by
  have hZ := partitionFunction_pos G (n := n) β
  rw [gibbsMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_smul (continuous_gibbsWeight G β).measurable.real_toNNReal,
    ENNReal.toReal_ofReal (inv_nonneg.2 hZ.le)]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (gibbsWeight_pos β _).le]

instance (β : ℝ) : IsProbabilityMeasure (gibbsMeasure G n β) := by
  refine ⟨?_⟩
  have hZ := partitionFunction_pos G (n := n) β
  have h := integral_gibbsMeasure G β fun _ : GField G n ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  rw [← partitionFunction, inv_mul_cancel₀ hZ.ne'] at h
  have hfin : IsFiniteMeasure (gibbsMeasure G n β) := by
    unfold gibbsMeasure
    have : IsFiniteMeasure ((haarField G n).withDensity
        fun V ↦ ((gibbsWeight G β V).toNNReal : ℝ≥0∞)) :=
      isFiniteMeasure_withDensity_ofReal (integrable_gibbsWeight G β).2
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  simpa [integral_const, Measure.real, ENNReal.toReal_eq_one_iff] using h

/-- The expectation of the lattice theory is the integral with respect to the Gibbs measure. -/
theorem expect_eq_integral (β : ℝ) (f : GField G n → ℂ) :
    expect G n β f = ∫ V, f V ∂gibbsMeasure G n β := by
  rw [integral_gibbsMeasure]
  unfold expect partitionFunction gibbsWeight
  simp only [div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]

/-- `|𝔼[f]| ≤ C` for a function with `|f| ≤ C`. -/
theorem norm_expect_le (β : ℝ) {f : GField G n → ℂ} {C : ℝ} (hf : ∀ V, ‖f V‖ ≤ C) :
    ‖expect G n β f‖ ≤ C := by
  rw [expect_eq_integral]
  simpa using norm_integral_le_of_norm_le_const (μ := gibbsMeasure G n β)
    (Filter.Eventually.of_forall hf)

/-- The expectation of a constant. -/
@[simp]
theorem expect_const (β : ℝ) (c : ℂ) : expect G n β (fun _ ↦ c) = c := by
  simp [expect_eq_integral]

/-- `𝔼[f̄]` is the complex conjugate of `𝔼[f]` ([WL] `lem:lattice-invariance`). -/
theorem expect_conj (β : ℝ) (f : GField G n → ℂ) :
    expect G n β (fun V ↦ conj (f V)) = conj (expect G n β f) := by
  simp only [expect_eq_integral, integral_conj]

/-- A continuous function is integrable with respect to the Gibbs measure. -/
theorem _root_.Continuous.integrable_gibbsMeasure {E : Type*} [NormedAddCommGroup E] (β : ℝ)
    {f : GField G n → E} (hf : Continuous f) : Integrable f (gibbsMeasure G n β) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A bounded measurable function is integrable with respect to the Gibbs measure. -/
theorem integrable_gibbsMeasure_of_bound (β : ℝ) {f : GField G n → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ V, ‖f V‖ ≤ C) : Integrable f (gibbsMeasure G n β) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- The expectation is additive on integrable functions. -/
theorem expect_add (β : ℝ) {f g : GField G n → ℂ} (hf : Integrable f (gibbsMeasure G n β))
    (hg : Integrable g (gibbsMeasure G n β)) :
    expect G n β (fun V ↦ f V + g V) = expect G n β f + expect G n β g := by
  simp only [expect_eq_integral, integral_add hf hg]

/-- The expectation commutes with subtraction on integrable functions. -/
theorem expect_sub (β : ℝ) {f g : GField G n → ℂ} (hf : Integrable f (gibbsMeasure G n β))
    (hg : Integrable g (gibbsMeasure G n β)) :
    expect G n β (fun V ↦ f V - g V) = expect G n β f - expect G n β g := by
  simp only [expect_eq_integral, integral_sub hf hg]

/-- The expectation commutes with the multiplication by a constant. -/
theorem expect_const_mul (β : ℝ) (c : ℂ) (f : GField G n → ℂ) :
    expect G n β (fun V ↦ c * f V) = c * expect G n β f := by
  simp only [expect_eq_integral, integral_const_mul]

/-- The expectation commutes with the multiplication by a constant. -/
theorem expect_mul_const (β : ℝ) (f : GField G n → ℂ) (c : ℂ) :
    expect G n β (fun V ↦ f V * c) = expect G n β f * c := by
  simp only [expect_eq_integral, integral_mul_const]

/-- The expectation commutes with finite sums of integrable functions. -/
theorem expect_finset_sum (β : ℝ) {ι : Type*} (s : Finset ι) {f : ι → GField G n → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (gibbsMeasure G n β)) :
    expect G n β (fun V ↦ ∑ i ∈ s, f i V) = ∑ i ∈ s, expect G n β (f i) := by
  simp only [expect_eq_integral, integral_finsetSum s hf]

/-! ### Gauge invariance -/

omit [CompactSpace G.carrier] in
/-- The weight `exp (-β A(U))` is gauge invariant (Core `lem:action`(ii)). -/
@[simp]
theorem gibbsWeight_smul (β : ℝ) (u : GaugeTransform G.carrier n) (V : GField G n) :
    gibbsWeight G β (u • V) = gibbsWeight G β V := by
  rw [gibbsWeight, GField.toConfig_smul_eq_gauge, action_gauge, gibbsWeight]

/-- `𝔼[F ∘ u] = 𝔼[F]` for every gauge transformation `u` and every function `F` of the gauge
field: the measure `dU` and the action are gauge invariant. -/
theorem expect_comp_smul (β : ℝ) (u : GaugeTransform G.carrier n) (f : GField G n → ℂ) :
    expect G n β (fun V ↦ f (u • V)) = expect G n β f := by
  unfold expect
  congr 1
  simpa only [GField.toConfig_smul_eq_gauge, action_gauge] using
    (measurePreserving_smul (G := G) u).integral_comp (MeasurableEquiv.smul u).measurableEmbedding
    fun V ↦ (Real.exp (-β * (action V.toConfig).re) : ℂ) * f V

end WilsonLoop

end CoreLean
