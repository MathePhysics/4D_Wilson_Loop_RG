module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous one-parameter groups in a Banach algebra are exponentials

A *one-parameter group* in a ring `𝔸` is a map `φ : ℝ → 𝔸` with `φ 0 = 1` and
`φ (s + t) = φ s * φ t`.  In a complete normed `ℝ`-algebra every continuous one-parameter group is
`t ↦ exp (t • D)` for a unique `D`, its generator `D = φ'(0)`.  For `𝔸 = M_n(ℂ)` this is
Theorem 2.14 of Hall, *Lie Groups, Lie Algebras, and Representations*.

## Main results

* `eq_of_forall_exp_smul_eq`: the generator `D` of `t ↦ exp (t • D)` is unique.
* `hasDerivAt_of_map_add_of_hasDerivAt_zero`: a one-parameter group with a derivative `D` at
  `0` has the derivative `φ t * D` at every `t`.
* `eq_exp_smul_of_map_add`: a one-parameter group with a derivative `D` at `0` is
  `t ↦ exp (t • D)`.
* `exists_hasDerivAt_zero_of_continuous_of_map_add`: a continuous one-parameter group has a
  derivative at `0`.
* `eq_exp_smul_deriv_of_continuous_of_map_add`, `exists_eq_exp_smul_of_continuous_of_map_add`:
  a continuous one-parameter group is `t ↦ exp (t • φ'(0))`.

## Implementation notes

The proof of differentiability avoids logarithms.  Let `F u = ∫₀ᵘ φ`.  The group law gives
`φ t * F h = F (t + h) - F t`.  Since `F` has derivative `φ 0 = 1` at `0` and the units of `𝔸`
form an open set, `h⁻¹ • F h` is a unit for some `h ≠ 0`, and then
`φ t = h⁻¹ • (F (t + h) - F t) * (h⁻¹ • F h)⁻¹` is differentiable, because `F` is (the
fundamental theorem of calculus).  Then `t ↦ φ t * exp (-t • D)` has derivative `0`, so it is
constant.

A Mathlib candidate, next to `hasDerivAt_exp_smul_const` in
`Mathlib/Analysis/SpecialFunctions/Exponential.lean`.  Mathlib has the converse direction for
unitary groups, `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`.

The same theorem, with the same proof, is `YM.Work.C18.eq_exponential` in OpenAI's Yang–Mills
release (`refs/OpenAI-YM-20261028/YM/Work/C18.lean`), which cannot be imported here.  Upstream's
`LieGroupExponential` library proves the analogue of `eq_exp_smul_of_map_add` for a Lie group in
Mathlib's sense (`LieGroupExponential.eq_exp_smul_of_map_add`), where differentiability is part
of the hypotheses, and assumes the existence of the differential of a continuous representation
as the literature axiom `LieGroupExponential.Literature.exists_isDifferential`
(`Literature/ContinuousRepresentation.lean`); for matrix groups that axiom follows from
`exists_eq_exp_smul_of_continuous_of_map_add`.

## References

* B. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Theorem 2.14.
-/

@[expose] public section

open Filter Topology NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {φ : ℝ → 𝔸} {D : 𝔸}

/-- A one-parameter group `φ (s + t) = φ s * φ t` with a derivative `D` at `0` has the derivative
`φ t * D` at every `t`. -/
theorem hasDerivAt_of_map_add_of_hasDerivAt_zero (hadd : ∀ s t, φ (s + t) = φ s * φ t)
    (hD : HasDerivAt φ D 0) (t : ℝ) : HasDerivAt φ (φ t * D) t := by
  have h : HasDerivAt (fun u ↦ φ t * φ (u - t)) (φ t * D) t :=
    (HasDerivAt.comp_sub_const t t (by simpa using hD)).const_mul (φ t)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  change φ u = φ t * φ (u - t)
  rw [← hadd, add_sub_cancel]

variable [CompleteSpace 𝔸]

/-- An element is determined by its one-parameter group `t ↦ exp (t • D)`: it is the derivative
at `0`. -/
theorem eq_of_forall_exp_smul_eq {D' : 𝔸} (h : ∀ t : ℝ, exp (t • D) = exp (t • D')) : D = D' := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
  rw [funext h] at h1
  simpa using h1.unique (hasDerivAt_exp_smul_const (𝕂 := ℝ) D' (0 : ℝ))

/-- A one-parameter group `φ` with a derivative `D` at `0` is `t ↦ exp (t • D)`. -/
theorem eq_exp_smul_of_map_add (h0 : φ 0 = 1) (hadd : ∀ s t, φ (s + t) = φ s * φ t)
    (hD : HasDerivAt φ D 0) (t : ℝ) : φ t = exp (t • D) := by
  have hψ (u : ℝ) : HasDerivAt (fun u ↦ φ u * exp (u • -D)) 0 u := by
    convert (hasDerivAt_of_map_add_of_hasDerivAt_zero hadd hD u).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-D) u) using 1
    simp [mul_assoc]
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hψ u).differentiableAt)
    (fun u ↦ (hψ u).deriv) t 0
  simp only [zero_smul, exp_zero, mul_one, h0] at hc
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have e : exp (t • -D) * exp (t • D) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (((Commute.refl D).smul_left t).smul_right t).neg_left,
      neg_add_cancel, exp_zero]
  calc φ t = φ t * (exp (t • -D) * exp (t • D)) := by rw [e, mul_one]
    _ = exp (t • D) := by rw [← mul_assoc, hc, one_mul]

/-- A continuous one-parameter group has a derivative at `0`. -/
theorem exists_hasDerivAt_zero_of_continuous_of_map_add (hφ : Continuous φ) (h0 : φ 0 = 1)
    (hadd : ∀ s t, φ (s + t) = φ s * φ t) : ∃ D, HasDerivAt φ D 0 := by
  set F : ℝ → 𝔸 := fun u ↦ ∫ s in (0)..u, φ s
  have hF (u : ℝ) : HasDerivAt F (φ u) u := (hφ.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hmul (t h : ℝ) : φ t * F h = F (t + h) - F t := by
    have e := (ContinuousLinearMap.mul ℝ 𝔸 (φ t)).intervalIntegral_comp_comm
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) 0 h)
    simp only [ContinuousLinearMap.mul_apply', ← hadd] at e
    simp only [F]
    rw [← e, intervalIntegral.integral_comp_add_left (f := φ) t, add_zero,
      intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
        (hφ.intervalIntegrable _ _)]
  obtain ⟨h, hh, hu⟩ : ∃ h : ℝ, h ≠ 0 ∧ IsUnit (h⁻¹ • F h) := by
    have hs := hasDerivAt_iff_tendsto_slope.1 (hF 0)
    rw [h0] at hs
    obtain ⟨h, hu, hh⟩ :=
      ((hs.eventually (Units.isOpen.mem_nhds isUnit_one)).and self_mem_nhdsWithin).exists
    exact ⟨h, hh, by simpa [slope_def_module, F] using hu⟩
  have hd : HasDerivAt (fun t ↦ h⁻¹ • (F (t + h) - F t) * Ring.inverse (h⁻¹ • F h))
      (h⁻¹ • (φ (0 + h) - φ 0) * Ring.inverse (h⁻¹ • F h)) 0 :=
    (((HasDerivAt.comp_add_const 0 h (hF (0 + h))).sub (hF 0)).const_smul h⁻¹).mul_const _
  refine ⟨_, hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)⟩
  change φ t = h⁻¹ • (F (t + h) - F t) * Ring.inverse (h⁻¹ • F h)
  rw [← hmul, ← mul_smul_comm, Ring.mul_inverse_cancel_right _ _ hu]

/-- A continuous one-parameter group `φ` is `t ↦ exp (t • φ'(0))` (Hall, Theorem 2.14). -/
theorem eq_exp_smul_deriv_of_continuous_of_map_add (hφ : Continuous φ) (h0 : φ 0 = 1)
    (hadd : ∀ s t, φ (s + t) = φ s * φ t) (t : ℝ) : φ t = exp (t • deriv φ 0) := by
  obtain ⟨D, hD⟩ := exists_hasDerivAt_zero_of_continuous_of_map_add hφ h0 hadd
  rw [hD.deriv]
  exact eq_exp_smul_of_map_add h0 hadd hD t

/-- A continuous one-parameter group is `t ↦ exp (t • D)` for some `D` (Hall, Theorem 2.14). -/
theorem exists_eq_exp_smul_of_continuous_of_map_add (hφ : Continuous φ) (h0 : φ 0 = 1)
    (hadd : ∀ s t, φ (s + t) = φ s * φ t) : ∃ D, ∀ t, φ t = exp (t • D) :=
  ⟨_, eq_exp_smul_deriv_of_continuous_of_map_add hφ h0 hadd⟩
