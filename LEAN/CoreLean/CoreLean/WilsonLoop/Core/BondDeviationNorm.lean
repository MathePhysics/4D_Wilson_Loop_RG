module

public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The deviation at a bond as the norm of a difference

The deviation `‖V(b) W(b)⁻¹ - 1‖` of two gauge fields at a bond (`bondDeviation`, Core
`eq:deviation-test`, `Continuum Limit Drafts/BALABAN_CORE.tex`) is the norm `‖V(b) - W(b)‖` of the
difference, the operator norm being invariant under unitary factors (Core, `lem:norms`(ii)).  The
Core passes between the two freely: `lem:axial-smallness` and `lem:localised-background` bound
`‖V(b) V₀(b)⁻¹ - 1‖`, `cor:axial-straight` bounds `‖M^i(U)(c) - s(c)‖`.

## Main statements

* `CoreLean.WilsonLoop.bondDeviation_eq_ofReal_norm_sub`,
  `CoreLean.WilsonLoop.bondDeviation_le_ofReal_iff_norm_sub_le`: the deviation at a bond is
  `‖V(b) - W(b)‖`.
* `CoreLean.WilsonLoop.bondDeviation_comm`: the deviation at a bond is symmetric in the two fields.
* `CoreLean.WilsonLoop.norm_bondLog_eq_norm_logM`: the norm of the logarithm at a bond is that of
  the logarithm series.
* `CoreLean.WilsonLoop.exp_I_smul_bondLog`: below the deviation `1` the logarithm at a bond is a
  logarithm, `e^{i B(b)} = V(b) W(b)⁻¹`.
* `CoreLean.WilsonLoop.norm_bondLog_le_div_of_bondDeviation_le`: at a deviation at most `s < 1` the
  logarithm at a bond has the norm at most `s / (1 - s)`.
* `CoreLean.WilsonLoop.norm_bondLog_le_of_bondDeviation_le`: at a deviation at most `t / 2 ≤ 1/2`
  the logarithm at a bond has the norm at most `t`.
* `CoreLean.WilsonLoop.exists_eq_expChart_mul_of_bondDeviation_le`: at a small deviation
  `V(b) = e^{iB}W(b)` with `B` in `𝔤`.

## Implementation notes

The home of these lemmas is next to `bondDeviation` (`Core/DeviationTest.lean`) and
`bondDeviation_eq_ofReal` (`Core/LocalDeviationTest.lean`); they are here to spare the dependents
of those files a rebuild.

## References

* Core `eq:deviation-test`, `lem:norms`(ii), `lem:average`(i), `lem:logarithm`, `lem:chart`(iv).
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The deviation at a bond is the norm of the difference**: `‖V(b) W(b)⁻¹ - 1‖ = ‖V(b) - W(b)‖`,
the matrix `W(b)` being unitary (Core, `lem:norms`(ii)). -/
theorem bondDeviation_eq_ofReal_norm_sub (V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V W b = ENNReal.ofReal
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - (((W b.1 b.2 : G.carrier) : GLN) : Mat)‖ := by
  rw [bondDeviation_eq_ofReal, Subgroup.coe_mul, Subgroup.coe_inv,
    LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]

/-- **The deviation at a bond is at most `t ≥ 0`** iff `‖V(b) - W(b)‖` is
(`bondDeviation_eq_ofReal_norm_sub`). -/
theorem bondDeviation_le_ofReal_iff_norm_sub_le {V W : GField G m} {b : Fin 4 × Site m} {t : ℝ}
    (ht : 0 ≤ t) :
    bondDeviation V W b ≤ ENNReal.ofReal t ↔
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - (((W b.1 b.2 : G.carrier) : GLN) : Mat)‖ ≤ t := by
  rw [bondDeviation_eq_ofReal_norm_sub, ENNReal.ofReal_le_ofReal_iff ht]

/-- **The deviation at a bond is symmetric**: `‖V(b) W(b)⁻¹ - 1‖ = ‖W(b) V(b)⁻¹ - 1‖`, the
matrices being unitary (Core, `lem:average`(i): "`‖W⁻¹ - 1‖ = ‖W - 1‖`"). -/
theorem bondDeviation_comm (V W : GField G m) (b : Fin 4 × Site m) :
    bondDeviation V W b = bondDeviation W V b := by
  rw [bondDeviation_eq_ofReal_norm_sub, bondDeviation_eq_ofReal_norm_sub, norm_sub_rev]

/-- **The norm of the logarithm at a bond** `(1/i) log(V(b) W(b)⁻¹)` (`bondLog`) is that of the
series `log(V(b) W(b)⁻¹)` (Core, `def:logarithm`, `eq:box-weight`). -/
theorem norm_bondLog_eq_norm_logM (V W : GField G m) (b : Fin 4 × Site m) :
    ‖bondLog V W b‖ = ‖LogM (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat)‖ := by
  rw [bondLog, Average.logU, ← Complex.inv_I, ← one_div, norm_smul_logM]

/-- **The logarithm at a bond is a logarithm below the deviation `1`**: if
`‖V(b) W(b)⁻¹ - 1‖ < 1`, then `e^{i B(b)} = V(b) W(b)⁻¹` for `B(b) = (1/i) log(V(b) W(b)⁻¹)`
(`bondLog`; Core, `lem:chart`(iv)).  Above the radius `1` the series `bondLog` is `0`. -/
theorem exp_I_smul_bondLog {V W : GField G m} {b : Fin 4 × Site m} (h : bondDeviation V W b < 1) :
    NormedSpace.exp (Complex.I • bondLog V W b) =
      (((V b.1 b.2 * (W b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) := by
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one] at h
  rw [bondLog, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Average.logU]
  exact exp_LogM h

/-- **The logarithm at a bond of deviation at most `s < 1`** has the norm at most `s / (1 - s)`
(Core, `lem:logarithm`(i), (iii)): `‖log(1 + X)‖ ≤ ‖X‖ / (1 - ‖X‖)` for `‖X‖ < 1`.  At such a bond
the series `bondLog` is a genuine logarithm (`exp_I_smul_bondLog`). -/
theorem norm_bondLog_le_div_of_bondDeviation_le {V W : GField G m} {b : Fin 4 × Site m} {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s < 1) (h : bondDeviation V W b ≤ ENNReal.ofReal s) :
    ‖bondLog V W b‖ ≤ s / (1 - s) := by
  rw [bondDeviation_le_ofReal_iff hs₀] at h
  rw [norm_bondLog_eq_norm_logM]
  refine (norm_logM_le_div (h.trans_lt hs₁)).trans ?_
  gcongr

/-- **The logarithm at a bond of deviation at most `t / 2`** has the norm at most `t`, for
`0 ≤ t ≤ 1` (Core, `lem:logarithm`). -/
theorem norm_bondLog_le_of_bondDeviation_le {V W : GField G m} {b : Fin 4 × Site m} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : bondDeviation V W b ≤ ENNReal.ofReal (t / 2)) :
    ‖bondLog V W b‖ ≤ t := by
  refine (norm_bondLog_le_div_of_bondDeviation_le (by positivity) (by linarith) h).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

open GaugeGroup in
/-- **A bond value from the deviation** (Core, `lem:logarithm`): if `‖V'(b)V(b)⁻¹ - 1‖ ≤ t` with `t`
at most the radius of the logarithm, then `V'(b) = exp(iB)V(b)` with `B ∈ 𝔤`, `‖B‖ ≤ 2t`. -/
theorem exists_eq_expChart_mul_of_bondDeviation_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {V V' : GField G m} {b : Fin 4 × Site m} {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (h : bondDeviation V' V b ≤ ENNReal.ofReal t) :
    ∃ B : LieSpace hG, ‖LieSpace.val B‖ ≤ 2 * t ∧ V' b.1 b.2 = LieSpace.expChart B * V b.1 b.2 := by
  replace h := (bondDeviation_le_ofReal_iff ht).1 h
  refine ⟨LieSpace.logChart hG (V' b.1 b.2 * (V b.1 b.2)⁻¹), ?_, ?_⟩
  · refine (LieSpace.norm_val_logChart_le hG hr (h.trans htr)).trans ?_
    exact mul_le_mul (by linarith [Real.pi_lt_four]) h (norm_nonneg _) (by norm_num)
  · rw [LieSpace.expChart_logChart hG hr (h.trans htr), inv_mul_cancel_right]

end WilsonLoop

end CoreLean
