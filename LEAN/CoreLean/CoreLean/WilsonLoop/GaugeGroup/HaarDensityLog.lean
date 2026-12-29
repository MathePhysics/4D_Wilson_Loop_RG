module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Even
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.IsBigO
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityAnalytic

/-!
# The Haar density error in the box integral

## Main statements

* `exists_abs_log_haarDensity_div_le` bounds the logarithmic error for one bond.
* `exists_abs_sum_log_haarDensity_div_le` bounds the sum on the cut-off by
  `C D a²` for `D` bonds and `a = M₀ ε`.

## Implementation notes

Upstream's `RetainedUnit.haarDensity_neg` gives evenness. Use `haarDensity_neg` and
`analyticAt_haarDensity` on `LieSpace`, transporting along `LieSpace.equivLieSub` to
take the radius and the quadratic bound in the operator norm of the cut-off.

## References

* Core `lem:haar-density` and `prop:box-denominator`, “The integral”.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

/-- The logarithm of the density relative to its central value is quadratically small in
the operator norm near zero (Core `prop:box-denominator`, `lem:haar-density`). -/
theorem exists_abs_log_haarDensity_div_le :
    ∃ C > 0, ∃ r > 0, ∀ X : LieSpace hG, ‖LieSpace.val X‖ ≤ r →
      |Real.log (haarDensity hG X / haarDensityZero hG)| ≤ C * ‖LieSpace.val X‖ ^ 2 := by
  let e := LieSpace.equivLieSub hG
  let f := haarDensity hG ∘ e.symm
  have hf : ContDiffAt ℝ 2 f 0 :=
    ((analyticAt_haarDensity (zero_mem_chartBall hG)).comp_of_eq
      (e.symm.analyticAt 0) (map_zero _)).contDiffAt
  have he : ∀ᶠ x in 𝓝 0, f (-x) = f x := by
    have h := (isOpen_chartBall hG).mem_nhds (zero_mem_chartBall hG)
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact h)] with x hx
    exact (congrArg (haarDensity hG) (map_neg e.symm x)).trans (haarDensity_neg hG hx)
  have h₀ : f 0 ≠ 0 := by
    simpa [f, haarDensityZero] using (haarDensityZero_pos hG).ne'
  have h₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (hf.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (n := 2) (by norm_num)
  obtain ⟨C, hC, h⟩ :=
    ((h₂.isBigO_sub_of_eventually_even hd he).log_div hf.continuousAt h₀).exists_pos
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h.bound
  refine ⟨C, hC, r, hr, fun X hX ↦ ?_⟩
  have hx : e X ∈ Metric.closedBall 0 r := by simpa [e] using hX
  simpa [f, e, haarDensityZero, Real.norm_eq_abs] using hb hx

/-- The Haar term of `η_E` in Core `prop:box-denominator`. Take `X b = g • B̂ b` and
`a = M₀ ε`. The constants are independent of the finite set of bonds and the scales. -/
theorem exists_abs_sum_log_haarDensity_div_le :
    ∃ C > 0, ∃ r > 0, ∀ {ι : Type*} [Fintype ι] {a : ℝ}, a ≤ r →
      ∀ X : ι → LieSpace hG, (∀ b, ‖LieSpace.val (X b)‖ ≤ 2 * a) →
        |∑ b, Real.log (haarDensity hG (X b) / haarDensityZero hG)| ≤
          C * Fintype.card ι * a ^ 2 := by
  obtain ⟨C, hC, r, hr, h⟩ := exists_abs_log_haarDensity_div_le hG
  refine ⟨4 * C, by positivity, r / 2, by positivity, ?_⟩
  intro ι _ a ha X hX
  calc
    _ ≤ ∑ b, |Real.log (haarDensity hG (X b) / haarDensityZero hG)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : ι, C * (2 * a) ^ 2 := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      exact (h (X b) ((hX b).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hX b) 2) hC.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CoreLean.WilsonLoop
