module

public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

@[expose] public section

/-!
# The averages `M^j` along analytic families through `1`

The lifts of Supplement `S-lem:level-lift`, `B_j = (1/i) log M^j(·)`, are analytic because the
averages `M^j` are holomorphic in the configuration near the trivial one (Core
`prop:relative-average-order`(i), `lem:average-domain`(ii)) and the logarithm is holomorphic near
`1` (Core `lem:logarithm`, `GaugeGroup.LieSpace.analyticAt_logChart_comp`).  This file states the
first along real analytic families of gauge fields through `1`, the form in which the analyticity
of the moved minimisers is stated (`ZeroCouplingSetting.analyticAt_levelMinimiser`).

## Main statements

* `analyticAt_fieldAverage_apply`: along a family `V(p)` of gauge fields of the fine lattice whose
  values are real analytic at `p₀`, with `V(p₀) = 1`, the values of the averages `M^j(V(p))`
  (`fieldAverage`) are real analytic at `p₀`.

## Implementation notes

The averages are upstream's holomorphic `Mpow` with the domain and the logarithm of the Core
(`toConfig_fieldAverage_cast`), holomorphic along complex families through the trivial
configuration (`MultiscaleAverages.analyticAt_Mpow_inBall_apply`); the real statement follows by
`Config.analyticAt_comp_of_forall_analyticAt`.

## References

* Core `def:average`, `lem:average-domain`(ii), `prop:relative-average-order`(i).
* Supplement `S-lem:level-lift`(i).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open MultiscaleAverages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p₀ : E}

/-- **The averages are analytic along analytic families through `1`** (Core
`lem:average-domain`(ii), `prop:relative-average-order`(i), at the trivial field): if the values
of the gauge fields `V(p)` of the fine lattice are real analytic at `p₀` and `V(p₀) = 1`, then the
values of `M^j(V(p))` (`fieldAverage`), `j ≤ k`, are real analytic at `p₀`. -/
theorem analyticAt_fieldAverage_apply (S : Scales) (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (h1 : V p₀ = 1) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (y : Site (S.cellNum j)) :
    AnalyticAt ℝ (fun p ↦ ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat)) p₀ := by
  have e (p : E) : ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat) =
      ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
        ((V p).cast S.size_eq_nn).toConfig j μ (y.cast (Scales.cellNum_eq_nn hj)) : GLN) :
          Mat) := by
    rw [← toConfig_fieldAverage_cast hr S hj]
    simp only [GField.toConfig, GField.cast_apply_cast]
  simp only [e]
  refine Config.analyticAt_comp_of_forall_analyticAt
    (U := fun p ↦ ((V p).cast S.size_eq_nn).toConfig)
    (F := fun U ↦ ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU U j μ
      (y.cast (Scales.cellNum_eq_nn hj)) : GLN) : Mat)) (fun U X₀ hU hU₀ ↦ ?_) fun σ w ↦ ?_
  · refine analyticAt_Mpow_inBall_apply hr.lt_one.le hU j hj (fun i hi κ z ↦ ?_) μ _
    rw [hU₀, h1, GField.cast_one, GField.toConfig_one, Mpow_inBall_one (by omega),
      Config.cast_one]
    exact Config.avgLoopsLtAt_one hr.pos
  · simp only [GField.toConfig, GField.cast_apply_eq]
    exact hV σ _

end WilsonLoop

end CoreLean
