module

public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.FieldAverageLinear

/-!
# The deviation and the plaquettes of a field moved by exponentials

## Main statements

* `CoreLean.WilsonLoop.fluctuatedField_eq_expField`: the field `e^{i g A} V` of the step is the
  field `e^{iB} V` of the form `B = g A`.
* `CoreLean.WilsonLoop.bondDeviation_expField_le`: the deviation of `e^{iA} V` from `V` at a bond
  is at most `‖A(b)‖`.
* `CoreLean.WilsonLoop.hs_plaq_expField_sub_le`: the move `V ↦ e^{iA} V` changes a plaquette by at
  most four times a bound on the norms of `A` at its four bonds.

## Implementation notes

The two backwards traversals cost the same as the forward ones by unitarity.  Upstream's
`SupportCont.hs_plaq_sub_le` does the telescoping in the normalised Hilbert–Schmidt norm.  No
smallness of the exponents is needed.

## References

* Core, `def:group`, `lem:support-continuation`, `prop:box-denominator` ("The variable").
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N m : ℕ} [NeZero N] [NeZero m] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] [NeZero m] in
/-- The field `e^{i g A} V` of Core `eq:step-field` is the field `e^{iB} V` for `B = g A`. -/
theorem fluctuatedField_eq_expField (g : ℝ) (A : Fin 4 × Site m → LieSpace hG) (V : GField G m) :
    fluctuatedField g A V = expField hG V (g • A) :=
  rfl

omit [NeZero N] [NeZero m] in
/-- **The deviation of `e^{iA} V` from `V`** at a bond is `‖e^{iA(b)} - 1‖ ≤ ‖A(b)‖`
(Core, `eq:deviation-test`). -/
theorem bondDeviation_expField_le (V : GField G m) (A : Fin 4 × Site m → LieSpace hG)
    (b : Fin 4 × Site m) :
    bondDeviation (expField hG V A) V b ≤ ENNReal.ofReal ‖LieSpace.val (A b)‖ := by
  simpa [fluctuatedField_eq_expField] using bondDeviation_fluctuatedField_le 1 A V b

/-- **A real move `V ↦ e^{iA} V` with `‖A(b)‖ ≤ t` on the four bonds of a plaquette changes its
holonomy by at most `4t`** (Core, `prop:box-denominator`, "The variable").  The values of `A` at the
other bonds are unrestricted. -/
theorem hs_plaq_expField_sub_le {V : GField G m} {A : Fin 4 × Site m → LieSpace hG} {t : ℝ}
    (μ ν : Fin 4) (x : Site m)
    (hA : ∀ b ∈ ({(μ, x), (ν, x + unit m μ), (μ, x + unit m ν), (ν, x)} :
      Finset (Fin 4 × Site m)), ‖LieSpace.val (A b)‖ ≤ t) :
    hs (((plaq (expField hG V A).toConfig μ ν x : GLN) : Mat) -
      ((plaq V.toConfig μ ν x : GLN) : Mat)) ≤ 4 * t := by
  have hu (U : GField G m) : ∀ W ∈ [U.toConfig μ x, U.toConfig ν (x + unit m μ),
      U.toConfig μ (x + unit m ν), U.toConfig ν x], ((W : GLN) : Mat) ∈
        Matrix.unitaryGroup (Fin N) ℂ := by
    intro W hW
    apply G.unitary
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact Subtype.property _
  have hb (σ : Fin 4) (y : Site m) (h : ‖LieSpace.val (A (σ, y))‖ ≤ t) :
      hs ((((expField hG V A).toConfig σ y : GLN) : Mat) - ((V.toConfig σ y : GLN) : Mat)) ≤ t := by
    have hd : ‖(((expField hG V A σ y : G.carrier) : GLN) : Mat) -
        (((V σ y : G.carrier) : GLN) : Mat)‖ ≤ t :=
      (bondDeviation_le_ofReal_iff_norm_sub_le (b := (σ, y)) ((norm_nonneg _).trans h)).1 <|
        (bondDeviation_expField_le V A (σ, y)).trans (ENNReal.ofReal_le_ofReal h)
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans hd
  refine (SupportCont.hs_plaq_sub_le _ _ μ ν x (hu _) (hu V)).trans ?_
  rw [show 4 * t = t + t + t + t by ring]
  exact add_le_add (add_le_add (add_le_add (hb _ _ (hA _ (by simp))) (hb _ _ (hA _ (by simp))))
    (hb _ _ (hA _ (by simp)))) (hb _ _ (hA _ (by simp)))

end CoreLean.WilsonLoop
