module

public import CoreLean.RelativeAverageGaugeDir
public import CoreLean.RetainedUnitPairSum
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-!
# The linear parts of the transports on the gauge directions

The linear parts of the maps of the Core which are covariant under the gauge transformations are
computed on the gauge directions `D_V λ` by one argument, that of the proof of Core
`prop:relative-average`(iv): along `u_t = e^{itλ}`, `V^{u_t} = e^{iB_t} V` with
`B_t = -t D_V λ + O(t²)` (`eventually_moveC_Bt`, `hasDerivAt_Bt`), so that the derivative at `B = 0`
of a map `F` in the direction `D_V λ` is minus the derivative at `t = 0` of `F(B_t)`, which the
covariance computes from `u_t` directly (`RelativeAverage.fderiv_apply_Dfine_eq_neg`).

For a configuration `V` at which the transports from `y` are holomorphic and covariant
(`RelativeAverage.GoodAt V y h`), the linear part `B̃(y, x)` of
`B ↦ (1/i) log((e^{iB}V)(y, x) V(y, x)⁻¹)` (Core `def:unit-form`(i), upstream's
`RetainedUnit.Btil`) reads a gauge direction through its values at the two ends:

`B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`

(`RetainedUnit.Btil_Dfine`): the transports are covariant (`trans_gauge`),
`V^{u_t}(y, x) = u_t(y) V(y, x) u_t(x)⁻¹`, and the derivative at `t = 0` of
`(1/i) log(u_t(y) V(y, x) u_t(x)⁻¹ V(y, x)⁻¹)` is `λ(y) - Ad_{V(y, x)} λ(x)` (`hasDerivAt_logConj`).
At the trivial field `V(y, x) = 1` and this is `λ(x) - λ(y)`, the gauge fixing of the proof of Core
`lem:unit-form-trivial`(ii).

## Main statements

* `CoreLean.RelativeAverage.fderiv_apply_Dfine_eq_neg`: the derivative of a map in the direction
  `D_V λ` is minus the derivative at `0` of any function which agrees with it along `B_t`.
* `CoreLean.RelativeAverage.blockAvg_eq_zero_iff`: the block average `Q'(V)λ` vanishes at `y` iff
  the transported sum `Σ_x Ad_{V(y, x)} λ(x)` does.
* `CoreLean.RetainedUnit.Btil_Dfine`: `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`.

## Implementation notes

Upstream's `RelativeAverage.Qpl_D` and `RelativeAverage.Lam_D` run the same argument inline;
`fderiv_apply_Dfine_eq_neg` is its general form.

## References

* Core `def:unit-form`(i), `prop:relative-average`(iv) and its proof, `eq:block-average`,
  `lem:unit-form-trivial`.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open LatticePaths BlockPaths

variable {n : ℕ} [NeZero n]

/-- **The derivative of a map in a gauge direction** (the argument of the proof of Core
`prop:relative-average`(iv)): if `F` is differentiable at `B = 0` and agrees near `t = 0` along
`B_t`, `e^{iB_t} V = V^{u_t}` (`eventually_moveC_Bt`), with a function `g` of derivative `g'` at
`t = 0`, then `F'(0)(D_V λ) = -g'`, as `B_t = -t D_V λ + O(t²)` (`hasDerivAt_Bt`). -/
theorem fderiv_apply_Dfine_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Config N n} {lam : Site n → Mat} {F : Form1 N n → E} {g : ℂ → E} {g' : E}
    (hF : DifferentiableAt ℂ F 0) (hFg : (fun t ↦ F (Bt V lam t)) =ᶠ[𝓝 0] g)
    (hg : HasDerivAt g g' 0) :
    fderiv ℂ F 0 (Dfine V lam) = -g' := by
  have hC : HasDerivAt (fun t ↦ F (Bt V lam t)) (fderiv ℂ F 0 (-Dfine V lam)) 0 := by
    have h1 : HasFDerivAt F (fderiv ℂ F 0) (Bt V lam 0) := by rw [Bt_zero]; exact hF.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) (hasDerivAt_Bt V lam)
  rw [(hg.congr_of_eventuallyEq hFg).unique hC, map_neg, neg_neg]

omit [NeZero n] in
/-- **The block average vanishes iff the transported sum does** (Core `eq:block-average`):
`(Q'(V)λ)(y) = (2h + 1)⁻⁴ Σ_x Ad_{V(y, x)} λ(x)`. -/
theorem blockAvg_eq_zero_iff {V : Config N n} {lam : Site n → Mat} {y : Site n} {h : ℕ} :
    blockAvg V lam y h = 0 ↔ ∑ x : Pts h, Ad (trans V y h x) (lam (ofs y (offP h x))) = 0 := by
  rw [blockAvg, smul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2
    (Nat.succ_ne_zero _))))]

end RelativeAverage

namespace RetainedUnit

open RelativeAverage LatticePaths BlockPaths AverageHolo

variable {n : ℕ} [NeZero n]

/-- **`B̃(y, x)` on a gauge direction** (Core `def:unit-form`(i); the proof of
`prop:relative-average`(iv)): where the transports from `y` are holomorphic and covariant
(`GoodAt V y h`), `B̃(y, x)(D_V λ) = Ad_{V(y, x)} λ(x) - λ(y)`, `x` read as the point
`y + offP h x`, for the covariant difference `D_V λ = Dfine V λ` and every `0`-form `λ`. -/
theorem Btil_Dfine {V : Config N n} {y : Site n} {h : ℕ} (hg : GoodAt V y h) (x : Pts h)
    (lam : Site n → Mat) :
    Btil V y h x (Dfine V lam) = Ad (trans V y h x) (lam (ofs y (offP h x))) - lam y := by
  set T := trans V y h x
  have hFd : DifferentiableAt ℂ (bFun V y h x) 0 := by
    have hL := (analyticOnNhd_LogM (N := N) ((trans (moveC V 0) y h x * T⁻¹ : GLN) : Mat)
      (by simp [moveC_zero, T])).differentiableAt
    have hg' : DifferentiableAt ℂ (fun B ↦ ((trans (moveC V B) y h x * T⁻¹ : GLN) : Mat)) 0 := by
      simp only [Units.val_mul]
      exact (trans_moveC_differentiableAt (B₀ := 0) (by rw [moveC_zero]; exact hg) x).mul_const _
    exact (DifferentiableAt.comp (0 : Form1 N n) hL hg').const_smul (1 / Complex.I : ℂ)
  have hev : (fun t ↦ bFun V y h x (Bt V lam t)) =ᶠ[𝓝 0] fun t ↦ (1 / Complex.I : ℂ) •
      LogM ((ut lam t y * T * (ut lam t (ofs y (offP h x)))⁻¹ * T⁻¹ : GLN) : Mat) := by
    filter_upwards [eventually_moveC_Bt V lam, eventually_Ad_le lam y] with t ht hAdt
    simp only [bFun, ht, trans_gauge V (ut lam t) y h x hAdt (hg.expsG_le x), T]
  rw [Btil_eq_fderiv_bFun, fderiv_apply_Dfine_eq_neg hFd hev
    (hasDerivAt_logConj lam y (ofs y (offP h x)) T), neg_sub]

end RetainedUnit

end CoreLean
