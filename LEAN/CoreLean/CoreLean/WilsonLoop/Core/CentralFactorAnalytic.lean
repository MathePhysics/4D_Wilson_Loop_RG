module

public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceAnalytic

/-!
# The factor of the central bonds is real analytic

The factor `z = ∏_{c ∈ s} |det(L q_c)|⁻¹` of the central bonds (Core, `eq:step-constant`;
`centralFactor`) is real analytic along every family of configurations along which the maps
`L q_c` of `𝔤` (`unitQcLie`) are real analytic and invertible at the base point, `t ↦ |t|⁻¹`
being analytic away from `0`.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_centralFactor`: `z` is real analytic along families along which
  the maps `L q_c` are real analytic, with non-zero determinants at the base point.

## References

* Core `eq:step-constant`, `lem:unit-average-bond`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The factor of the central bonds is real analytic** (Core, `eq:step-constant`): along a family
`V` of configurations along which the real linear maps `L q_c` of `𝔤` (`unitQcLie`) of the bonds
`c ∈ s` are real analytic at `p₀`, with non-zero determinants at `p₀`,
`p ↦ z(V(p)) = ∏_{c ∈ s} |det(L q_c)|⁻¹` (`centralFactor`) is real analytic at `p₀`. -/
theorem analyticAt_centralFactor {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ}
    {L : ℕ} [NeZero (L * m)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Config N (L * m)} {p₀ : E} {s : Finset (Fin 4 × Site m)}
    (hq : ∀ c ∈ s, ∀ X, AnalyticAt ℝ (fun p ↦ unitQcLie hG r L (V p) c X) p₀)
    (hdet : ∀ c ∈ s, LinearMap.det (unitQcLie hG r L (V p₀) c) ≠ 0) :
    AnalyticAt ℝ (fun p ↦ centralFactor hG r L (V p) s) p₀ :=
  Finset.analyticAt_fun_prod _ fun c hc ↦
    ((AnalyticAt.linearMap_det (hq c hc)).abs (hdet c hc)).inv (abs_ne_zero.2 (hdet c hc))

end CoreLean.WilsonLoop
