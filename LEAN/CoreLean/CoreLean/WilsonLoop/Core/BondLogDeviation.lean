module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# The deviation at a bond is at most the norm of its logarithm

Where the logarithm `(1/i) log(V(b) W(b)⁻¹)` of two gauge fields at a bond is defined, that is on
the domain `‖V(b) W(b)⁻¹ - 1‖ < 1` of the series (Core, `lem:logarithm`(i),
`Continuum Limit Drafts/BALABAN_CORE.tex`), the deviation `‖V(b) W(b)⁻¹ - 1‖` (`bondDeviation`) is
at most the norm of the logarithm (`lem:logarithm`(iii)).  A bound `‖B‖ ≤ t` on a field
`B = (1/i) log(V W⁻¹)` therefore bounds the deviation by `t`; the Core uses this to read its
logarithms on the ball of radius `r_G` once `t ≤ r_G` (`lem:logarithm`(ii)).

## Main statements

* `CoreLean.WilsonLoop.bondDeviation_le_ofReal_norm_bondLog`: on the domain of the series, the
  deviation at a bond is at most `‖bondLog V W b‖`.
* `CoreLean.WilsonLoop.bondDeviation_le_of_norm_bondLog_le`: a bound on `bondLog` there bounds the
  deviation.

## References

* Core, `lem:logarithm`(i), (iii), `eq:deviation-test`.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}

/-- **The deviation at a bond is at most the norm of the logarithm** (Core, `lem:logarithm`(iii)):
if `‖V(b) W(b)⁻¹ - 1‖ < 1`, the domain of the series of `lem:logarithm`(i), then
`‖V(b) W(b)⁻¹ - 1‖ ≤ ‖(1/i) log(V(b) W(b)⁻¹)‖`. -/
theorem bondDeviation_le_ofReal_norm_bondLog (h : bondDeviation V W b < 1) :
    bondDeviation V W b ≤ ENNReal.ofReal ‖bondLog V W b‖ := by
  rw [bondDeviation_eq_ofReal] at h ⊢
  rw [norm_bondLog_eq_norm_logM]
  exact ENNReal.ofReal_le_ofReal <| norm_sub_one_le_norm_logM (G.unitary _ (Subtype.prop _))
    (ENNReal.ofReal_lt_one.1 h)

/-- **A bound on the logarithm bounds the deviation** (Core, `lem:logarithm`(iii)): on the domain
`‖V(b) W(b)⁻¹ - 1‖ < 1` of the series, `‖(1/i) log(V(b) W(b)⁻¹)‖ ≤ t` gives
`‖V(b) W(b)⁻¹ - 1‖ ≤ t`. -/
theorem bondDeviation_le_of_norm_bondLog_le {t : ℝ} (h : bondDeviation V W b < 1)
    (ht : ‖bondLog V W b‖ ≤ t) : bondDeviation V W b ≤ ENNReal.ofReal t :=
  (bondDeviation_le_ofReal_norm_bondLog h).trans (ENNReal.ofReal_le_ofReal ht)

end CoreLean.WilsonLoop
