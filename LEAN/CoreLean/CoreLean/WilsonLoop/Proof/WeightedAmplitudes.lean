module

public import CoreLean.WilsonLoop.Proof.StoppingRates
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The amplitudes against the powers of the cube sizes

The amplitudes `𝔞_j` and `𝔢̄(g_j)` of the steps ([WL] `def:amplitude`, `sec:large-field-step`)
are at most a constant times `ĝ_j² (1 + log ĝ_j⁻²)^{6p₀}`, and the cube sizes `R_j` are at most a
power of `log ĝ_j⁻²`.  So `R_j^n 𝔞_j` and `R_j^n 𝔢̄(g_j)` are small for every fixed `n` at small
coupling, uniformly in the tube, the order, the history and the step.  [WL] uses this in the
recovery of the step factor, where `𝔞_j + (M R_j)² 𝔢̄(g_j)` has to be small (before
`eq:recover-step`).

## Main statements

* `PreCouplingConstants.eventually_R_pow_mul_sq_mul_log_lt`: `R_j^n A ĝ_j² (1 + log ĝ_j⁻²)^q < ε`.
* `PreCouplingConstants.eventually_R_pow_mul_amplitudes_lt`: `R_j^n 𝔞_j < ε` and
  `R_j^n 𝔢̄(g_j) < ε` along every history.

## Implementation notes

The constants `C`, those of the class and the power `n` are fixed before `γ`.  The constant of
`ParameterConstants.TubeSetting.exists_run_amplitudes_le_sq_mul_log` is chosen after `PC`, which
contains `γ`, and cannot be used to choose `γ`.  Here it comes from
`exists_amplitudes_le_sq_mul_log`, where it depends on `A₁`, `p₀` and `c_τ` only.

## References

* [WL] `eq:class-parameters`, `def:amplitude`, `eq:amplitude-bound`, `eq:operation-root`,
  `eq:recover-step`, `cor:remainder-sum`, `app:constants`.
-/

public section

namespace CoreLean.WilsonLoop.PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **`ĝ_j²` beats every power of `R_j` and of `log ĝ_j⁻²` for small `γ`**: for constants `C`, `A`,
`q ≥ 0`, `n` fixed before `γ` and `ε > 0`, `R_j^n A ĝ_j² (1 + log ĝ_j⁻²)^q < ε` for all the tube
settings and all `j`, since `R_j ≤ L (log ĝ_j⁻²)^r` ([WL] `lem:tube-cubes`, `app:constants`). -/
theorem eventually_R_pow_mul_sq_mul_log_lt (A : ℝ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (n : ℕ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ,
      (S.cubeSystem.R j : ℝ) ^ n *
        (A * (S.ref j ^ 2 * (1 + Real.log (S.ref j ^ (-2 : ℤ))) ^ q)) < ε := by
  have hlim := (Real.tendsto_pow_mul_one_add_log_rpow two_ne_zero
    (p := q + (C.r : ℝ) * n) (by positivity)).const_mul ((L : ℝ) ^ n * |A|)
  rw [mul_zero] at hlim
  refine ((ParameterConstants.TubeSetting.eventually_forall_ref
    (hlim.eventually (gt_mem_nhds hε))).atConstants C).mono fun γ hγ S h j ↦ (h j).trans_le' ?_
  have hl := Real.log_zpow_neg_two_nonneg (S.ref_pos j) (S.ref_lt_one j).le
  have hR := S.R_pow_le_mul_log_rpow j n
  set l := Real.log (S.ref j ^ (-2 : ℤ))
  calc _ ≤ ((L : ℝ) ^ n * (1 + l) ^ ((C.r : ℝ) * n)) *
        (|A| * (S.ref j ^ 2 * (1 + l) ^ q)) := by
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
          (mul_le_mul_of_nonneg_right hR (by positivity))
        gcongr
        exact le_abs_self A
    _ = _ := by
        rw [Real.rpow_add (by linarith)]
        ring

/-- **The amplitudes beat every fixed power of the cube size for small `γ`** ([WL]
`eq:amplitude-bound` and, before `eq:recover-step`, the smallness of `𝔞_j + (M R_j)² 𝔢̄(g_j)`): for
constants `C`, constants `P` of the class, `c_⋆ > 0`, `p_⋆ > 1` and `n` fixed before `γ`, and
`ε > 0`, `R_j^n 𝔞_j < ε` and `R_j^n 𝔢̄(g_j) < ε` at the steps `j ≤ k` of every history of every tube
setting.  At `j = 0` the amplitude reads `τ(g_0)²` for `τ(g_{j-1})²`. -/
theorem eventually_R_pow_mul_amplitudes_lt (hp : 1 / 2 < C.p₀)
    (P : ClassParameterConstants C.A₁ C.p₀) {c p ε : ℝ}
    (hc : 0 < c) (hp' : 1 < p) (hε : 0 < ε) (n : ℕ) :
    C.EventuallyForallTubeSettings fun _ S ↦
      ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x → ∀ j ≤ S.k,
        (S.cubeSystem.R j : ℝ) ^ n * P.amplitude (S.parameterSystem x).coupling j < ε ∧
        (S.cubeSystem.R j : ℝ) ^ n * rAmplitude c p ((S.parameterSystem x).coupling j) < ε := by
  obtain ⟨A, -, hA⟩ := exists_amplitudes_le_sq_mul_log C.A₁_pos hp P.cτ_pos 2
  obtain ⟨E, hE0, hE⟩ := exists_rAmplitude_le hc hp' 1
  refine ((C.eventually_R_pow_mul_sq_mul_log_lt ((P.Cτ ^ 2 + P.Cρ) * A) (q := 6 * C.p₀)
    (by linarith) hε n).and
    (C.eventually_R_pow_mul_sq_mul_log_lt (E * 2 ^ 2) le_rfl hε n)).mono ?_
  refine fun γ hγ S h x hx j hj ↦ ⟨(h.1 j).trans_le' ?_, (h.2 j).trans_le' ?_⟩
  · rw [mul_assoc (P.Cτ ^ 2 + P.Cρ)]
    gcongr
    refine (hA _ j (S.ref_pos j) (S.ref_lt_one j).le (fun i hi ↦ ?_) P rfl).2.2
    obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx (hi.trans hj)
    exact ⟨h0, h1, h2.trans (by gcongr; exact S.ref_le_ref hi)⟩
  · obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx hj
    gcongr
    calc _ ≤ E * (2 * S.ref j) ^ 2 := by
          refine (hE _ h0 h1).trans ?_
          rw [pow_one]
          gcongr
      _ = _ := by
          rw [Real.rpow_zero]
          ring

end CoreLean.WilsonLoop.PreCouplingConstants
