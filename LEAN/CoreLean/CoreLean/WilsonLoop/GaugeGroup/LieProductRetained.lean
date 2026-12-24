module

public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct

@[expose] public section

/-!
# The function `Ψ` on `𝔤` and upstream's `RetainedUnit.psiL` — derivative and inverse

The function `Ψ(X, Y) = (1/i) log(e^{iX} e^{iY})` of `lem:product` on the Euclidean space
`𝔤 = LieSpace hG` (`GaugeGroup.LieSpace.psi`, `GaugeGroup/LieProduct.lean`) is, on the ball
`‖X‖ + ‖Y‖ < log 2` of a compact group (operator norms), upstream's `CoreLean.psi` and upstream's
reading `CoreLean.RetainedUnit.psiL` of it on its copy `RetainedUnit.lieSub hG` of `𝔤`, through
the identification `LieSpace.equivLieSub`.  Upstream's derivative of `Ψ(X, ·)` and its inverse
`Ψ(-X, ·)` are thereby those of `LieSpace.psi`, as the Core's proof of `prop:boundary-change`(ii)
uses them.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.val_psi_of_lt_log_two`: `Ψ(X, Y)` is
  `CoreLean.psi (val X) (val Y)` on the ball (`CoreLean.RetainedUnit.psi_mem_lie_ball`).
* `CoreLean.GaugeGroup.LieSpace.equivLieSub_psi`: `LieSpace.psi` is `RetainedUnit.psiL` there.
* `CoreLean.GaugeGroup.LieSpace.hasFDerivAt_psi_right`: the derivative of `Ψ(X, ·)` at `Y`,
  upstream's `RetainedUnit.dPsi2` read on `LieSpace hG`.
* `CoreLean.GaugeGroup.LieSpace.psi_neg_psi`: `Ψ(-X, Ψ(X, Y)) = Y`.

## References

* Core, `lem:product`, the proof of `prop:boundary-change`(ii).
-/

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **`Ψ(X, Y)` is upstream's `CoreLean.psi` on the ball `‖X‖ + ‖Y‖ < log 2`** of a compact group
(operator norms; `CoreLean.RetainedUnit.psi_mem_lie_ball`), as on the smaller ball of `val_psi`
for any group. -/
theorem val_psi_of_lt_log_two [CompactSpace G.carrier] {X Y : LieSpace hG}
    (h : ‖val X‖ + ‖val Y‖ < Real.log 2) : val (psi hG X Y) = CoreLean.psi (val X) (val Y) := by
  rw [psi, proj_eq_mk (RetainedUnit.psi_mem_lie_ball G.isClosed_mats (val_mem X) (val_mem Y) h),
    val_mk]

/-- **`LieSpace.psi` is upstream's `RetainedUnit.psiL`** on the ball `‖X‖ + ‖Y‖ < log 2` of a
compact group, through `equivLieSub`: the two projections onto `𝔤` agree on `𝔤`.  Upstream's
derivative of `Ψ(X, ·)` (`RetainedUnit.hasFDerivAt_psiL2`) and its inverse `Ψ(-X, ·)`
(`RetainedUnit.psi_neg_psi`) apply to `LieSpace.psi` through this identity
(`hasFDerivAt_psi_right`, `psi_neg_psi`). -/
theorem equivLieSub_psi [CompactSpace G.carrier] {X Y : LieSpace hG}
    (h : ‖val X‖ + ‖val Y‖ < Real.log 2) :
    equivLieSub hG (psi hG X Y) = RetainedUnit.psiL hG (equivLieSub hG X) (equivLieSub hG Y) := by
  refine Subtype.ext ?_
  rw [coe_equivLieSub_apply, val_psi_of_lt_log_two h,
    RetainedUnit.psiL_val hG G.isClosed_mats (X := equivLieSub hG X) (Z := equivLieSub hG Y) h]
  rfl

/-- **The derivative of `Ψ(X, ·)`** at `Y`, on the ball `‖X‖ + ‖Y‖ < log 2` of a compact group
(operator norms): upstream's derivative `RetainedUnit.dPsi2` of `RetainedUnit.psiL` (Core,
`lem:product`) read on `LieSpace hG` through `equivLieSub`. -/
theorem hasFDerivAt_psi_right [CompactSpace G.carrier] {X Y : LieSpace hG}
    (h : ‖val X‖ + ‖val Y‖ < Real.log 2) :
    HasFDerivAt (psi hG X)
      (((equivLieSub hG).symm : RetainedUnit.lieSub hG →L[ℝ] LieSpace hG).comp
        ((RetainedUnit.dPsi2 hG (equivLieSub hG X) (equivLieSub hG Y)).comp
          (equivLieSub hG : LieSpace hG →L[ℝ] RetainedUnit.lieSub hG))) Y := by
  have hd := RetainedUnit.hasFDerivAt_psiL2 hG (X := equivLieSub hG X) (Z := equivLieSub hG Y) h
  have hf := (equivLieSub hG).symm.hasFDerivAt.comp Y
    (hd.comp Y (equivLieSub hG).hasFDerivAt)
  refine hf.congr_of_eventuallyEq ?_
  have ho : IsOpen {Z : LieSpace hG | ‖val X‖ + ‖val Z‖ < Real.log 2} :=
    isOpen_lt (continuous_const.add (continuous_norm.comp continuous_val)) continuous_const
  filter_upwards [ho.mem_nhds h] with Z hZ
  simp only [Function.comp_apply]
  rw [← equivLieSub_psi hZ, ContinuousLinearEquiv.symm_apply_apply]

/-- **`Ψ(-X, Ψ(X, Y)) = Y`** on the ball `‖X‖ + ‖Y‖ < log 2` of a compact group (operator norms;
upstream's `RetainedUnit.psi_neg_psi`): `Ψ(-X, ·)` is the inverse of `Ψ(X, ·)` there. -/
theorem psi_neg_psi [CompactSpace G.carrier] {X Y : LieSpace hG}
    (h : ‖val X‖ + ‖val Y‖ < Real.log 2) : psi hG (-X) (psi hG X Y) = Y := by
  rw [psi, val_psi_of_lt_log_two h, map_neg, RetainedUnit.psi_neg_psi h, proj_val]

end GaugeGroup.LieSpace

end CoreLean
