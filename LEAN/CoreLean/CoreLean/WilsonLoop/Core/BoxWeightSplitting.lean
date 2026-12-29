module

public import CoreLean.WilsonLoop.Core.BoxNormaliserChart
public import CoreLean.WilsonLoop.Core.DataActionPlaquettes

/-!
# Splitting the action of the box

## Main statements

* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_eq_plaquetteActionOn`: the action in the
  exponential of `eq:box-weight` is the complex action on `X` with the weight `ζ_X`.
* `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_sub_of_eqOnBondsIn_gauge`: the splitting
  `F = Φ - Φ_{1-ζ}` of the difference of two values, in any representatives of the two minimisers up
  to gauge on `X`; `CoreLean.WilsonLoop.Label.ofReal_boxWeightAction_sub`: at the minimisers.

## Implementation notes

The two increments on the right are continued to complex fields by `CubeTestParams.IsFreeDataAction`
and `CubeTestParams.IsFreeWeightedAction`.

## References

* Core `def:box-weight`, `eq:box-weight`, `prop:box-denominator` (“The exponent”),
  `lem:action` and `eq:data-action`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "U" => 𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le W

omit [CompactSpace G.carrier] in
variable {ℓ X} in
/-- `ζ_X` vanishes at the plaquettes not in `X` (Core, `sec:normalised-weight`). -/
theorem boxActionWeight_eq_zero_of_not_subset {p : Site C.size × Fin 4 × Fin 4}
    (hp : ¬plaqCorners p.1 p.2.1 p.2.2 ⊆ W) : ℓ.boxActionWeight X p = 0 := by
  obtain ⟨c, hc, hcX⟩ := not_subset.mp hp
  exact boxActionWeight_eq_zero_of_dinf_le hc hcX
    (by simp only [Blocks.dinf_self, Nat.cast_zero]; positivity)

/-- The exponent of `eq:box-weight` is the weighted action of the minimiser, which is real (Core
`lem:action`(i)). -/
theorem ofReal_boxWeightAction (V : GField G (C.cellNum n)) :
    (ℓ.boxWeightAction X 𝔫 V : ℂ) =
      plaquetteAction (ℓ.boxActionWeight X) ((U V).extend 1).toConfig :=
  Complex.ext rfl (im_plaquetteAction_eq_zero _ (GField.isGaugeField_toConfig _)).symm

/-- The exponent of `eq:box-weight` is the real part of the weighted action.  The action of a gauge
field is real and the weight `ζ_X` is supported on `X` (Core `lem:action`(i),
`sec:normalised-weight`), so it is the complex action on `X`. -/
theorem ofReal_boxWeightAction_eq_plaquetteActionOn (V : GField G (C.cellNum n)) :
    (ℓ.boxWeightAction X 𝔫 V : ℂ) =
      plaquetteActionOn W (ℓ.boxActionWeight X) ((U V).extend 1).toConfig := by
  rw [plaquetteActionOn_eq_plaquetteAction fun _ ↦ boxActionWeight_eq_zero_of_not_subset,
    ofReal_boxWeightAction]

/-- **`F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, “The exponent”), for the fields `V₀` and
`V`, in the Core the background and the field of the chart, in any representatives of the two
minimisers.  The hypotheses identify the two configurations of `eq:data-action` with the minimisers
up to gauge on `X`; their values outside `X` play no role. -/
theorem ofReal_boxWeightAction_sub_of_eqOnBondsIn_gauge {V₀ V : GField G (C.cellNum n)}
    {U₀ U' : Config N C.size} {u₀ u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h₀ : EqOnBondsIn W U₀ (((U V₀).extend 1).toConfig.gauge u₀))
    (h : EqOnBondsIn W U' (((U V).extend 1).toConfig.gauge u)) :
    ((ℓ.boxWeightAction X 𝔫 V - ℓ.boxWeightAction X 𝔫 V₀ : ℝ) : ℂ) =
      (plaquetteActionOn W 1 U' - plaquetteActionOn W 1 U₀) -
        (plaquetteActionOn W (1 - ℓ.boxActionWeight X) U' -
          plaquetteActionOn W (1 - ℓ.boxActionWeight X) U₀) := by
  rw [Complex.ofReal_sub, ofReal_boxWeightAction_eq_plaquetteActionOn,
    ofReal_boxWeightAction_eq_plaquetteActionOn, ← plaquetteActionOn_eq_of_eqOnBondsIn_gauge h,
    ← plaquetteActionOn_eq_of_eqOnBondsIn_gauge h₀, plaquetteActionOn_eq_sub W _ U',
    plaquetteActionOn_eq_sub W _ U₀, sub_sub_sub_comm]

/-- **`F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, “The exponent”) at the minimisers
themselves: the increment of the action with the weight `ζ_X` is that of the least action less that
of the action with the weight `1 - ζ_X`. -/
theorem ofReal_boxWeightAction_sub (V₀ V : GField G (C.cellNum n)) :
    ((ℓ.boxWeightAction X 𝔫 V - ℓ.boxWeightAction X 𝔫 V₀ : ℝ) : ℂ) =
      ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le W V -
        𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le W V₀ : ℝ) : ℂ) -
        (plaquetteActionOn W (1 - ℓ.boxActionWeight X) ((U V).extend 1).toConfig -
          plaquetteActionOn W (1 - ℓ.boxActionWeight X) ((U V₀).extend 1).toConfig) := by
  rw [ℓ.ofReal_boxWeightAction_sub_of_eqOnBondsIn_gauge X 𝔫 (u₀ := 1) (u := 1)
      (fun _ _ ↦ by rw [Config.gauge_one]) (fun _ _ ↦ by rw [Config.gauge_one]),
    Complex.ofReal_sub, CubeTestParams.freeAction, CubeTestParams.freeAction,
    ofReal_action_eq_plaquetteActionOn, ofReal_action_eq_plaquetteActionOn]

end CoreLean.WilsonLoop.Label
