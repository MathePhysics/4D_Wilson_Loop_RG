import CoreLean.RelativeAverageGaugeDir
import CoreLean.RetainedUnitPairSum

/-!
# The linear part of the transports on the gauge directions

For a configuration `V` at which the transports from `y` are holomorphic and covariant
(`RelativeAverage.GoodAt V y h`), the linear part `B̃(y, x)` of
`B ↦ (1/i) log((e^{iB}V)(y, x) V(y, x)⁻¹)` (Core `def:unit-form`(i), upstream's
`RetainedUnit.Btil`) reads a gauge direction `D_V λ` through its values at the two ends:

`B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`

(`RetainedUnit.Btil_Dfine`), with `D_V λ = Dfine V λ` the covariant difference.  The proof is that
of Core `prop:relative-average`(iv) (upstream's `RelativeAverage.Lam_D`): along `u_t = e^{itλ}`,
`V^{u_t} = e^{iB_t} V` with `B_t = -t D_V λ + O(t²)` (`eventually_moveC_Bt`, `hasDerivAt_Bt`), the
transports are covariant (`trans_gauge`), `V^{u_t}(y, x) = u_t(y) V(y, x) u_t(x)⁻¹`, and the
derivative at `t = 0` of `(1/i) log(u_t(y) V(y, x) u_t(x)⁻¹ V(y, x)⁻¹)` is
`λ(y) - Ad_{V(y, x)} λ(x)` (`hasDerivAt_logConj`).

At the trivial field `V(y, x) = 1` and this is `λ(x) - λ(y)`, the gauge fixing of the proof of Core
`lem:unit-form-trivial`(ii).

## Main statements

* `CoreLean.RetainedUnit.Btil_Dfine`: `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`.

## References

* Core `def:unit-form`(i), `prop:relative-average`(iv) and its proof, `lem:unit-form-trivial`.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedUnit

open RelativeAverage LatticePaths BlockPaths AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- **`B̃(y, x)` on a gauge direction** (Core `def:unit-form`(i); the proof of
`prop:relative-average`(iv)): where the transports from `y` are holomorphic and covariant
(`GoodAt V y h`), `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`, `x` read as the point
`y + offP h x`, for the covariant difference `D_V λ = Dfine V λ` and every `0`-form `λ`. -/
theorem Btil_Dfine {V : Config N n} {y : Site n} {h : ℕ} (hg : GoodAt V y h) (x : Pts h)
    (lam : Site n → Mat) :
    Btil V y h x (Dfine V lam) = Ad (trans V y h x) (lam (ofs y (offP h x))) - lam y := by
  set T := trans V y h x
  set F : Form1 N n → Mat := bFun V y h x with hF
  have hFd : DifferentiableAt ℂ F 0 := by
    have hL := (analyticOnNhd_LogM (N := N) ((trans (moveC V 0) y h x * T⁻¹ : GLN) : Mat)
      (by simp [moveC_zero, T])).differentiableAt
    have hg' : DifferentiableAt ℂ (fun B ↦ ((trans (moveC V B) y h x * T⁻¹ : GLN) : Mat)) 0 := by
      simp only [Units.val_mul]
      exact (trans_moveC_differentiableAt (B₀ := 0) (by rw [moveC_zero]; exact hg) x).mul_const _
    exact (DifferentiableAt.comp (0 : Form1 N n) hL hg').const_smul (1 / Complex.I : ℂ)
  have hC : HasDerivAt (fun t ↦ F (Bt V lam t)) (fderiv ℂ F 0 (-Dfine V lam)) 0 := by
    have h1 : HasFDerivAt F (fderiv ℂ F 0) (Bt V lam 0) := by rw [Bt_zero]; exact hFd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) (hasDerivAt_Bt V lam)
  have hS := hasDerivAt_logConj lam y (ofs y (offP h x)) T
  have hev : (fun t ↦ F (Bt V lam t)) =ᶠ[𝓝 0] fun t ↦ (1 / Complex.I : ℂ) •
      LogM ((ut lam t y * T * (ut lam t (ofs y (offP h x)))⁻¹ * T⁻¹ : GLN) : Mat) := by
    filter_upwards [eventually_moveC_Bt V lam, eventually_Ad_le lam y] with t ht hAdt
    simp only [hF, bFun, ht, trans_gauge V (ut lam t) y h x hAdt (hg.expsG_le x), T]
  have hval := (hC.congr_of_eventuallyEq hev.symm).unique hS
  rw [map_neg] at hval
  rw [Btil_eq_fderiv_bFun, ← neg_neg (fderiv ℂ (bFun V y h x) 0 (Dfine V lam)), ← hF, hval,
    neg_sub]

end CoreLean.RetainedUnit
