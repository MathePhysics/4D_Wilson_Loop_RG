module

public import CoreLean.Psi
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The derivatives of `Ψ` — `eq:product-lipschitz`

The function `Ψ(X, Y) = i⁻¹ Log(e^{iX} e^{iY})` of `lem:product` (`CoreLean.psi`) is holomorphic on
`‖X‖ + ‖Y‖ < log 2` (`CoreLean.analyticOnNhd_psi`), and upstream proves the Lipschitz bound
`eq:product-lipschitz` with `C_Ψ = 256` (`CoreLean.psi_lipschitz`).  The bound, read along lines
(`HasFDerivAt.norm_apply_le_of_eventually_norm_sub_le`), bounds the derivatives of `Ψ` in its two
arguments: `‖D₁Ψ(x, y) - 1‖ ≤ 256 ‖y‖` and `‖D₂Ψ(x, y) - 1‖ ≤ 256 ‖x‖` for `‖x‖, ‖y‖ < 1/32`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proofs of `lem:change-terms`(i) and of
`prop:boundary-change`(ii)).  All norms are the operator norms of the matrices
(`Matrix.Norms.L2Operator`).  The statements are about `Function.uncurry psi`, which is
definitionally `fun w ↦ psi w.1 w.2`, the form of upstream's `CoreLean.analyticOnNhd_psi`.

## Main statements

* `CoreLean.contDiffAt_uncurry_psi`, `CoreLean.differentiableAt_uncurry_psi`: `Ψ` is real-`C^n`
  and real-differentiable on `‖X‖ + ‖Y‖ < log 2`.
* `CoreLean.norm_fderiv_psi_apply_inl_sub_le`, `CoreLean.norm_fderiv_psi_apply_inr_sub_le`,
  `CoreLean.norm_fderiv_psi_apply_sub_le`: `‖DΨ(x, y)(u, v) - u - v‖ ≤ 256 (‖y‖ ‖u‖ + ‖x‖ ‖v‖)`.

## References

* Core, `lem:product`, `eq:product-lipschitz`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Ψ` is real-`C^n` on `‖X‖ + ‖Y‖ < log 2`, where it is holomorphic. -/
theorem contDiffAt_uncurry_psi {n : WithTop ℕ∞} {q : Mat × Mat}
    (hq : ‖q.1‖ + ‖q.2‖ < Real.log 2) : ContDiffAt ℝ n (Function.uncurry psi) q :=
  ((analyticOnNhd_psi q hq).contDiffAt).restrict_scalars ℝ

/-- `Ψ` is real-differentiable on `‖X‖ + ‖Y‖ < log 2`, where it is holomorphic. -/
theorem differentiableAt_uncurry_psi {q : Mat × Mat} (hq : ‖q.1‖ + ‖q.2‖ < Real.log 2) :
    DifferentiableAt ℝ (Function.uncurry psi) q :=
  ((analyticOnNhd_psi q hq).differentiableAt).restrictScalars ℝ

/-- A Lipschitz bound of `Ψ(X, Y) - X - Y` along the line through `(x, y)` in the direction
`(u, v)` bounds `DΨ(x, y)(u, v) - u - v`. -/
theorem norm_fderiv_psi_apply_sub_le_of_eventually {x y : Mat} (hxy : ‖x‖ + ‖y‖ < Real.log 2)
    (u v : Mat) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ‖psi (x + t • u) (y + t • v) - psi x y - t • u - t • v‖ ≤ K * ‖t‖) :
    ‖fderiv ℝ (Function.uncurry psi) (x, y) (u, v) - u - v‖ ≤ K := by
  have hd := ((differentiableAt_uncurry_psi (q := (x, y)) hxy).hasFDerivAt.sub hasFDerivAt_fst).sub
    hasFDerivAt_snd
  have h' := hd.norm_apply_le_of_eventually_norm_sub_le (𝕜 := ℝ) (u, v) hK (h.mono fun t ht ↦ ?_)
  · simpa using h'
  refine le_of_eq_of_le ?_ ht
  simp only [Pi.sub_apply, Function.uncurry_apply_pair, Prod.mk_add_mk, Prod.smul_mk]
  congr 1
  abel

/-- **The derivative of `Ψ` in its first argument** (`eq:product-lipschitz`, with upstream's
`C_Ψ = 256`): `‖D₁Ψ(x, y) u - u‖ ≤ 256 ‖y‖ ‖u‖` for `‖x‖, ‖y‖ < 1/32` (operator norms). -/
theorem norm_fderiv_psi_apply_inl_sub_le {x y : Mat} (hx : ‖x‖ < 1 / 32) (hy : ‖y‖ < 1 / 32)
    (u : Mat) :
    ‖fderiv ℝ (Function.uncurry psi) (x, y) (u, 0) - u‖ ≤ 256 * ‖y‖ * ‖u‖ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x + t • u‖ < 1 / 32 := by
    have : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simpa using hx)
  have h := norm_fderiv_psi_apply_sub_le_of_eventually (x := x) (y := y)
    (by linarith [Real.log_two_gt_d9]) u 0
    (K := 256 * ‖y‖ * ‖u‖) (by positivity) (hc.mono fun t ht ↦ ?_)
  · rwa [sub_zero] at h
  have h := psi_lipschitz (X' := x + t • u) (Y' := y) hx.le hy.le ht.le hy.le
  simp only [smul_zero, add_zero, sub_zero]
  simp only [add_sub_cancel_left, sub_self, sub_zero, norm_zero, mul_zero, add_zero,
    norm_smul] at h
  exact h.trans_eq (by ring)

/-- **The derivative of `Ψ` in its second argument** (`eq:product-lipschitz`, with upstream's
`C_Ψ = 256`): `‖D₂Ψ(x, y) v - v‖ ≤ 256 ‖x‖ ‖v‖` for `‖x‖, ‖y‖ < 1/32` (operator norms). -/
theorem norm_fderiv_psi_apply_inr_sub_le {x y : Mat} (hx : ‖x‖ < 1 / 32) (hy : ‖y‖ < 1 / 32)
    (v : Mat) :
    ‖fderiv ℝ (Function.uncurry psi) (x, y) (0, v) - v‖ ≤ 256 * ‖x‖ * ‖v‖ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y + t • v‖ < 1 / 32 := by
    have : ContinuousAt (fun t : ℝ ↦ ‖y + t • v‖) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simpa using hy)
  have h := norm_fderiv_psi_apply_sub_le_of_eventually (x := x) (y := y)
    (by linarith [Real.log_two_gt_d9]) 0 v
    (K := 256 * ‖x‖ * ‖v‖) (by positivity) (hc.mono fun t ht ↦ ?_)
  · rwa [sub_zero] at h
  have h := psi_lipschitz (X' := x) (Y' := y + t • v) hx.le hy.le hx.le ht.le
  simp only [smul_zero, add_zero, sub_zero]
  simp only [add_sub_cancel_left, sub_self, sub_zero, norm_zero, mul_zero, zero_add,
    norm_smul] at h
  exact h.trans_eq (by ring)

/-- **The derivative of `Ψ`** (`eq:product-lipschitz`, with upstream's `C_Ψ = 256`):
`‖DΨ(x, y)(u, v) - u - v‖ ≤ 256 (‖y‖ ‖u‖ + ‖x‖ ‖v‖)` for `‖x‖, ‖y‖ < 1/32` (operator norms). -/
theorem norm_fderiv_psi_apply_sub_le {x y : Mat} (hx : ‖x‖ < 1 / 32) (hy : ‖y‖ < 1 / 32)
    (u v : Mat) :
    ‖fderiv ℝ (Function.uncurry psi) (x, y) (u, v) - u - v‖ ≤
      256 * (‖y‖ * ‖u‖ + ‖x‖ * ‖v‖) := by
  have e : fderiv ℝ (Function.uncurry psi) (x, y) (u, v) - u - v =
      (fderiv ℝ (Function.uncurry psi) (x, y) (u, 0) - u) +
        (fderiv ℝ (Function.uncurry psi) (x, y) (0, v) - v) := by
    conv_lhs => rw [show ((u, v) : Mat × Mat) = (u, 0) + (0, v) by simp, map_add]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_fderiv_psi_apply_inl_sub_le hx hy u, norm_fderiv_psi_apply_inr_sub_le hx hy v]

end CoreLean
