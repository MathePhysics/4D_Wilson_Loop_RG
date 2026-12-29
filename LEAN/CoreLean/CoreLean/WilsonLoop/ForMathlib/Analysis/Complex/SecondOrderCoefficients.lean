module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# The remainder of a second order expansion with any coefficients

The coefficients of an expansion of the second order of a function of one variable are determined by
the function, if the remainder is of the third order, whatever its constant.  So for a holomorphic
function which is bounded on a disc, the remainder of every such expansion has the bound of the
Taylor remainder by Cauchy's estimate.

## Main statements

* `eq_zero_of_smul_add_sq_smul_isBigO`: `s • a + s² • b = O(s³)` only for `a = b = 0`.
* `AnalyticOnNhd.norm_sub_le_of_isBigO_pow_three`: if `f` is holomorphic and bounded by `M` on the
  disc of the radius `r`, and `f(s) = f(0) + s c₁ + ½ s² c₂ + O(s³)`, then
  `‖f(s) - f(0) - s c₁ - ½ s² c₂‖ ≤ 2 M (|s|/r)³` for `|s| ≤ r/2`.
-/

@[expose] public section

open Asymptotics Filter Metric Topology

/-- **An expansion of the second order is unique**: if `s • a + s² • b = O(s³)` for `s → 0`, then
`a = 0` and `b = 0`. -/
theorem eq_zero_of_smul_add_sq_smul_isBigO {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : F}
    (h : (fun s : 𝕜 ↦ s • a + s ^ 2 • b) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3) : a = 0 ∧ b = 0 := by
  obtain rfl : a = 0 := by
    have h₁ : HasDerivAt (fun s : 𝕜 ↦ s • a + s ^ 2 • b) a 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const a).fun_add
        ((hasDerivAt_pow 2 (0 : 𝕜)).smul_const b)
    have h₂ := (IsBigO.hasFDerivAt (𝕜 := 𝕜) (x₀ := 0) (n := 3) (by simpa using h)
      (by norm_num)).hasDerivAt
    simpa using h₁.unique h₂
  refine ⟨rfl, ?_⟩
  -- `‖b‖ ≤ C ‖s‖` for small `s ≠ 0`
  obtain ⟨C, hC⟩ := h.bound
  have hlim : Tendsto (fun s : 𝕜 ↦ C * ‖s‖) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with s hs hs₀
  have hs₀' : 0 < ‖s‖ := norm_pos_iff.2 hs₀
  rw [smul_zero, zero_add, norm_smul, norm_pow, norm_pow, norm_norm] at hs
  exact le_of_mul_le_mul_left (hs.trans_eq (by ring)) (pow_pos hs₀' 2)

/-- **The remainder of a second order expansion by Cauchy's estimate**: if `f` is holomorphic and
bounded by `M` on the disc of the radius `r`, and `c₁`, `c₂` are the coefficients of an expansion of
`f` at `0` with any remainder of the third order, then
`‖f(s) - f(0) - s c₁ - ½ s² c₂‖ ≤ 2 M (|s|/r)³` for `|s| ≤ r/2`. -/
theorem AnalyticOnNhd.norm_sub_le_of_isBigO_pow_three {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → F} {r M : ℝ} {c₁ c₂ : F}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hr : 0 < r) (hM : ∀ s ∈ ball (0 : ℂ) r, ‖f s‖ ≤ M)
    (h : (fun s ↦ f s - f 0 - s • c₁ - (s ^ 2 / 2) • c₂) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3)
    {s : ℂ} (hs : ‖s‖ ≤ r / 2) :
    ‖f s - f 0 - s • c₁ - (s ^ 2 / 2) • c₂‖ ≤ 2 * M * (‖s‖ / r) ^ 3 := by
  have hT (s : ℂ) (hs : ‖s‖ ≤ r / 2) : ‖f s - f 0 - s • fderiv ℂ f 0 1 -
      (s ^ 2 / 2) • fderiv ℂ (fderiv ℂ f) 0 1 1‖ ≤ 2 * M * (‖s‖ / r) ^ 3 := by
    have hv := hf.norm_taylor_remainder_two_le_of_ball hr hM hs
    have h₁ : fderiv ℂ f 0 s = s • fderiv ℂ f 0 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h₂ : fderiv ℂ (fderiv ℂ f) 0 s s = s ^ 2 • fderiv ℂ (fderiv ℂ f) 0 1 1 := by
      conv_lhs => rw [← mul_one s, ← smul_eq_mul, map_smul, map_smul]
      rw [smul_apply, smul_smul, sq]
    rwa [zero_add, h₁, h₂, smul_smul, inv_mul_eq_div] at hv
  have hT' : (fun s ↦ f s - f 0 - s • fderiv ℂ f 0 1 -
      (s ^ 2 / 2) • fderiv ℂ (fderiv ℂ f) 0 1 1) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
    refine IsBigO.of_bound (2 * M * r⁻¹ ^ 3) ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (half_pos hr)] with s hs
    refine (hT s (mem_closedBall_zero_iff.1 hs)).trans_eq ?_
    rw [norm_pow, norm_norm, div_eq_mul_inv]
    ring
  obtain ⟨e₁, e₂⟩ := eq_zero_of_smul_add_sq_smul_isBigO (𝕜 := ℂ) (a := fderiv ℂ f 0 1 - c₁)
    (b := (2 : ℂ)⁻¹ • (fderiv ℂ (fderiv ℂ f) 0 1 1 - c₂)) ((h.sub hT').congr_left fun s ↦ by
      module)
  rw [← sub_eq_zero.1 e₁, ← sub_eq_zero.1 ((smul_eq_zero_iff_right (by norm_num)).1 e₂)]
  exact hT s hs
