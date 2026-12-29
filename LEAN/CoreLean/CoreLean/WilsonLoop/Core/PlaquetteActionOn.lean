module

public import CoreLean.LAActionFamily
public import CoreLean.WilsonLoop.Core.PlaquetteBound
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The weighted action on a support

## Main definitions

* `CoreLean.WilsonLoop.plaquetteActionOn W ζ U`: the action on the positive plaquettes of `W`
  with real weights `ζ`, for a complex configuration `U`.

## Main statements

* `plaquetteActionOn_eq_plaquetteAction`: for weights which vanish off `W` it is the weighted
  action of the lattice.  `re_plaquetteActionOn_one`: for the weight `1` its real part at a real
  field is the action `A_W` of the support, and it is real there
  (`ofReal_action_eq_plaquetteActionOn`).
* `plaquetteActionOn_eq_sub`: the action with the weight `ζ` is that with the weight `1` less that
  with the weight `1 - ζ`, all on the same support.
* `plaquetteActionOn_eq_of_eqOnBondsIn_gauge`: it is gauge invariant and reads the bonds of `W`
  only.
* `analyticOnNhd_plaquetteActionOn`: it is holomorphic along a family of configurations which is
  holomorphic on the bonds of the support.

## Implementation notes

The complementary weight `1 - ζ` need not vanish outside `W`, even when the original weight does.
The restriction to `W` in the definition makes the choice of the extension off the support
irrelevant.

## References

* Core `def:support`(iii), `lem:action`, `eq:data-action`, `prop:box-denominator`
  (“The exponent”).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m : ℕ} [NeZero m]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The weighted action on a support** (Core, `def:support`(iii), `def:box-weight`):
`∑_{p ⊆ W} ζ(p) (1 - tr Re U(∂p))` over the positive plaquettes with corners in `W`, for a complex
configuration `U`. -/
def plaquetteActionOn (W : Finset (Site m)) (ζ : Site m × Fin 4 × Fin 4 → ℝ) (U : Config N m) :
    ℂ :=
  ∑ p ∈ plaquettesIn W, (ζ p : ℂ) * actionTerm U p.2.1 p.2.2 p.1

variable {W : Finset (Site m)} {ζ : Site m × Fin 4 × Fin 4 → ℝ}

/-- The action on a support is the action of the lattice with the weight cut off at the support
(Core, `def:support`(iii)). -/
theorem plaquetteActionOn_eq_plaquetteAction_ite (W : Finset (Site m))
    (ζ : Site m × Fin 4 × Fin 4 → ℝ) (U : Config N m) :
    plaquetteActionOn W ζ U =
      plaquetteAction (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ W then ζ p else 0) U := by
  rw [plaquetteActionOn, plaquettesIn, sum_filter, Fintype.sum_prod_type]
  simp only [plaquetteAction, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hp : plaqCorners x μ ν ⊆ W <;> simp [hp]

/-- For weights which vanish off `W`, the action on `W` is the weighted action of the lattice
(Core `def:support`(iii), `def:box-weight`). -/
theorem plaquetteActionOn_eq_plaquetteAction
    (hζ : ∀ p, ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ W → ζ p = 0) (U : Config N m) :
    plaquetteActionOn W ζ U = plaquetteAction ζ U := by
  rw [plaquetteActionOn_eq_plaquetteAction_ite]
  congr 1
  exact funext fun p ↦ ite_eq_left_iff.2 fun hp ↦ (hζ p hp).symm

/-- The real part of the action with the weight `1` is the action `A_W` of a real field on the
support (Core `def:support`(iii), `lem:data-action`(i)). -/
theorem re_plaquetteActionOn_one {G : GaugeGroup N} (U : SupportField G W) :
    (plaquetteActionOn W 1 (U.extend 1).toConfig).re = U.action := by
  simp only [plaquetteActionOn, Pi.one_apply, Complex.ofReal_one, one_mul, Complex.re_sum,
    SupportField.action]

/-- The action of a real field on the support is the action with the weight `1`, which is real
there (Core `lem:action`(i)). -/
theorem ofReal_action_eq_plaquetteActionOn {G : GaugeGroup N} (U : SupportField G W) :
    (U.action : ℂ) = plaquetteActionOn W 1 (U.extend 1).toConfig := by
  refine Complex.ext (re_plaquetteActionOn_one U).symm ?_
  rw [plaquetteActionOn_eq_plaquetteAction_ite, Complex.ofReal_im,
    im_plaquetteAction_eq_zero _ (GField.isGaugeField_toConfig _)]

/-- **The splitting by a weight**: `A_{W,ζ} = A_W - A_{W,1-ζ}` for complex configurations
(Core, `prop:box-denominator`, “The exponent”). -/
theorem plaquetteActionOn_eq_sub (W : Finset (Site m)) (ζ : Site m × Fin 4 × Fin 4 → ℝ)
    (U : Config N m) :
    plaquetteActionOn W ζ U = plaquetteActionOn W 1 U - plaquetteActionOn W (1 - ζ) U := by
  simp only [plaquetteActionOn, ← sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub, Pi.sub_apply,
    sub_sub_cancel]

/-- **Gauge invariance on the support** (Core `lem:action`(ii)), for complex gauge transformations.
The configurations may differ on the bonds outside `W`. -/
theorem plaquetteActionOn_eq_of_eqOnBondsIn_gauge {U V : Config N m} {u : Site m → GLN}
    (h : EqOnBondsIn W U (V.gauge u)) : plaquetteActionOn W ζ U = plaquetteActionOn W ζ V :=
  sum_congr rfl fun p hp ↦ by
    rw [← actionTerm_gauge V u, actionTerm, actionTerm,
      plaq_congr_of_bondsIn h (mem_plaquettesIn.mp hp).2]

/-- **Holomorphy of the action on a support** (Core `lem:action`, `prop:box-denominator`) for any
family of configurations which is holomorphic on the bonds in `W`. -/
theorem analyticOnNhd_plaquetteActionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} {U : E → Config N m} (W : Finset (Site m)) (ζ : Site m × Fin 4 × Fin 4 → ℝ)
    (hU : ∀ μ x, (μ, x) ∈ bondsIn W → AnalyticOnNhd ℂ (fun z ↦ (U z μ x : Mat)) s) :
    AnalyticOnNhd ℂ (fun z ↦ plaquetteActionOn W ζ (U z)) s := by
  -- Extend by the identity off `W`.
  let V : E → Config N m := fun z μ x ↦ if (μ, x) ∈ bondsIn W then U z μ x else 1
  have he (z : E) : plaquetteActionOn W ζ (U z) = plaquetteActionOn W ζ (V z) :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) <| by
      rw [Config.gauge_one]
      exact fun b hb ↦ (ite_eq_left hb).symm
  simp_rw [he]
  intro z hz
  have hV (μ : Fin 4) (x : Site m) : AnalyticAt ℂ (fun t ↦ (V t μ x : Mat)) z := by
    by_cases hb : (μ, x) ∈ bondsIn W
    · simpa only [V, ite_eq_left hb] using hU μ x hb z hz
    · simp only [V, ite_eq_right hb]
      exact analyticAt_const
  unfold plaquetteActionOn
  exact Finset.analyticAt_fun_sum _ fun p _ ↦ analyticAt_const.mul
    (actionTerm_family_analyticAt V hV (fun μ x ↦ (hV μ x).val_units_inv) p.2.1 p.2.2 p.1)

end CoreLean.WilsonLoop
