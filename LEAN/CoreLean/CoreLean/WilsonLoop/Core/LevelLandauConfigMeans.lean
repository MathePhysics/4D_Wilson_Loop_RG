module

public import CoreLean.WilsonLoop.Core.LevelBlochFunctional
public import CoreLean.WilsonLoop.Core.LevelLandauConfig
public import CoreLean.WilsonLoop.Core.LevelOperatorCovariance
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic

/-!
# The steps of the levels read means at the configuration in the Landau gauge near `0`

The steps of the levels below `J` read means at a configuration `U`
(`MultiscaleAverages.StepTransportsGood`: at every level `i < J` the quotients of the transports of
the averaged configuration `M^i(U)` lie in the domain of `Log`, their exponents in the ball of
`lem:group-mean`, and the loops of the bonds in the domain of `Log`) as soon as `U` is near `1`
along a holomorphic family (Core `lem:average-domain`(ii), `lem:group-mean`): the conditions are
strict inequalities on finitely many holomorphic functions of the averaged configurations, which
are holomorphic along the family and are `1` at `1`, where the conditions hold.

The configuration `U_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}` in the Landau gauge of a level
(`ZeroCouplingSetting.levelLandauConfig`) is such a family: the Landau-gauge field of the rows is
holomorphic at `0` with the value `0` (`RetainedVariational.exists_trivialLandauField_spec`), so the
steps read means at `U_{j+1}(B)` for `B` near `0`.

## Main statements

* `CoreLean.RelativeAverage.eventually_goodAt_of_differentiableAt`,
  `eventually_loopsGood_of_differentiableAt`: the conditions on the transports and on the loops
  persist along the families with holomorphic links (upstream's `eventually_goodAt`,
  `eventually_loopsGood`, along the families `e^{iB}U`).
* `CoreLean.MultiscaleAverages.eventually_stepTransportsGood_of_analyticAt`: the steps read means
  along a holomorphic family of configurations through `1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_towerConfig_trivialLandauConfig`,
  `towerConfig_trivialLandauConfig_zero`: the configurations in the Landau gauge of the rows, read
  on the tower, are holomorphic in the rows at `0`, where they are `1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_stepTransportsGood_levelLandauConfig`: **the
  steps of the levels read means at `U_{j+1}(B)` for `B` near `0`**.

## References

* Core, `lem:average-domain`(ii), `lem:group-mean`, `prop:relative-average`(ii),
  `thm:background-field`(ii).
* Supplement, `S-prop:current-total` ("The lift"), the paragraph before `S-lem:top-taylor`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The conditions on the transports along holomorphic families -/

namespace RelativeAverage

open AverageHolo

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : E → Config N n} {p₀ : E}

/-- **The conditions on the transports persist along a family with holomorphic links**: if the
quotients of the transports of `V(p₀)` at `y` lie in the domain of `Log` and their exponents in the
ball of `lem:group-mean` (`GoodAt`), so do those of `V(p)` for `p` near `p₀`; the quotients and
the exponents are holomorphic along the family (`hol_differentiableAt`, `expsG_differentiableAt`).
Upstream's `eventually_goodAt` is the family `e^{iB}V`. -/
theorem eventually_goodAt_of_differentiableAt
    (hV : ∀ μ z, DifferentiableAt ℂ (fun p ↦ ((V p μ z : GLN) : Mat)) p₀) {y : Site n} {h : ℕ}
    (hg : GoodAt (V p₀) y h) : ∀ᶠ p in 𝓝 p₀, GoodAt (V p) y h := by
  have h1 : ∀ x i, ∀ᶠ p in 𝓝 p₀, ‖((quotG (V p) y h x i : GLN) : Mat) - 1‖ < 1 := fun x i ↦ by
    have hq : ContinuousAt (fun p ↦ ((quotG (V p) y h x i : GLN) : Mat)) p₀ := by
      simp only [quotG, Units.val_mul]
      exact ((hol_differentiableAt V hV _).mul
        (inv_differentiableAt (hol_differentiableAt V hV _))).continuousAt
    exact (hq.sub continuousAt_const).norm.eventually_lt continuousAt_const (hg.1 x i)
  have h2 : ∀ x, ∀ᶠ p in 𝓝 p₀, ‖expsG (V p) y h x‖ < 1 / 1024 := fun x ↦
    (expsG_differentiableAt V hV y h x fun i ↦ hg.1 x i).continuousAt.norm.eventually_lt
      continuousAt_const (hg.2 x)
  exact (eventually_all.2 fun x ↦ eventually_all.2 fun i ↦ h1 x i).and (eventually_all.2 h2)

/-- **The condition on the loops persists along a family with holomorphic links**: if the loops of
the bond `(y, μ)` of `V(p₀)` lie in the domain of `Log` (`LoopsGood`), so do those of `V(p)` for
`p` near `p₀` (`hol_differentiableAt`).  Upstream's `eventually_loopsGood` is the family
`e^{iB}V`. -/
theorem eventually_loopsGood_of_differentiableAt
    (hV : ∀ μ z, DifferentiableAt ℂ (fun p ↦ ((V p μ z : GLN) : Mat)) p₀) {y : Site n} {μ : Fin 4}
    {h : ℕ} (hl : LoopsGood (V p₀) y μ h) : ∀ᶠ p in 𝓝 p₀, LoopsGood (V p) y μ h :=
  eventually_all.2 fun x ↦ eventually_all.2 fun Γ ↦ eventually_all.2 fun Γ' ↦
    (((hol_differentiableAt V hV _).continuousAt.sub continuousAt_const).norm.eventually_lt
      continuousAt_const (hl x Γ Γ'))

end RelativeAverage

/-! ### The steps read means along holomorphic families through `1` -/

namespace MultiscaleAverages

open RelativeAverage WilsonLoop

variable {h m k : ℕ} {r : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {V : X → Config N (nn h m k 0)} {X₀ : X}

/-- **The steps read means along a holomorphic family of configurations through `1`** (Core
`lem:average-domain`(ii), `lem:group-mean`): for `0 < r ≤ 1` and `J ≤ k`, if the links of `V` are
holomorphic at `X₀` and `V(X₀) = 1`, the steps of the levels below `J` read means at `V(X)` for
`X` near `X₀` (`StepTransportsGood`).  The averaged configurations `M^i(V(X))` are holomorphic at
`X₀` (`analyticAt_Mpow_inBall_apply_of_eq_one`), where they are `1`, at which the conditions hold
(`goodAt_oneC`, `loopsGood_oneC`); there are finitely many levels, sites and directions. -/
theorem eventually_stepTransportsGood_of_analyticAt (hr : 0 < r) (hr₁ : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun X ↦ ((V X σ w : GLN) : Mat)) X₀) (h1 : V X₀ = 1) {J : ℕ}
    (hJ : J ≤ k) :
    ∀ᶠ X in 𝓝 X₀, StepTransportsGood (Average.InBall r) Average.logU (V X) J := by
  refine (Set.finite_Iio J).eventually_all.2 fun i hi ↦ eventually_all.2 fun y ↦ ?_
  have hi : i ≤ k := (Set.mem_Iio.1 hi).le.trans hJ
  have hM : ∀ κ z, DifferentiableAt ℂ
      (fun X ↦ ((Mpow h m k (Average.InBall r) Average.logU (V X) i κ z : GLN) : Mat)) X₀ :=
    fun κ z ↦ (analyticAt_Mpow_inBall_apply_of_eq_one hr hr₁ hV h1 hi κ z).differentiableAt
  have hM₀ : Mpow h m k (Average.InBall r) Average.logU (V X₀) i = oneC := by
    rw [h1, Mpow_inBall_one hi, oneC_eq_one]
  refine (eventually_goodAt_of_differentiableAt hM (by rw [hM₀]; exact goodAt_oneC y h)).and
    (eventually_all.2 fun κ ↦ eventually_loopsGood_of_differentiableAt hM ?_)
  rw [hM₀]
  exact loopsGood_oneC y κ h

end MultiscaleAverages

/-! ### The configuration in the Landau gauge of a level -/

namespace WilsonLoop

open RetainedVariational MultiscaleAverages _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- The configuration of the rows on the tower is holomorphic at zero
(Core `eq:moved-minimiser`). -/
theorem analyticAt_towerConfig_trivialLandauConfig (σ : Fin 4) (w : Site (P.levelSize n m 0)) :
    AnalyticAt ℂ (fun Y ↦ ((P.towerConfig n m
      ((trivialLandauConfig (P.levelTorus n m j hj).toSeqDom G.lieInput_of_compactSpace Y).cast
        (P.levelTorus n m j hj).size_eq_N0.symm) σ w : GLN) : Mat)) 0 := by
  simp only [towerConfig, Config.cast_apply]
  exact analyticAt_trivialLandauConfig_apply (P.levelTorus n m j hj).toSeqDom
    G.lieInput_of_compactSpace σ _

/-- The configuration on the tower is trivial at zero rows (Core `eq:moved-minimiser`). -/
theorem towerConfig_trivialLandauConfig_zero :
    P.towerConfig n m ((trivialLandauConfig (P.levelTorus n m j hj).toSeqDom
      G.lieInput_of_compactSpace 0).cast (P.levelTorus n m j hj).size_eq_N0.symm) = 1 := by
  simp only [towerConfig, trivialLandauConfig_zero, Config.cast_one]

/-- **The steps of the levels at the configuration in the Landau gauge read means, near `0`**
(Core `lem:average-domain`(ii), `lem:group-mean`): on every torus of the chain, at
every level `j + 1 ≤ n + 1`, the transports which the steps of the levels `i ≤ j` read at
`U_{j+1}(B)` are means for `B` near `0` (`MultiscaleAverages.StepTransportsGood`).

The Landau-gauge field of the rows is holomorphic at `0` with the value `0`
(`analyticAt_backgroundField`, `backgroundField_zero`), so the tower reads a holomorphic
family of the rows through `1` (`analyticAt_towerConfig_trivialLandauConfig`,
`towerConfig_trivialLandauConfig_zero`), along which the steps read means near `0`
(`MultiscaleAverages.eventually_stepTransportsGood_of_analyticAt`); the rows of `B` tend to `0`
with `B`. -/
theorem eventually_stepTransportsGood_levelLandauConfig :
    ∀ᶠ B in 𝓝 0, StepTransportsGood (Average.InBall P.r) Average.logU
      (P.towerConfig n m (P.levelLandauConfig n m j hj B)) (j + 1) := by
  set D := P.levelTorus n m j hj
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  exact ht.eventually (eventually_stepTransportsGood_of_analyticAt P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_trivialLandauConfig n m j hj)
    (P.towerConfig_trivialLandauConfig_zero n m j hj) (Nat.succ_le_succ hj))

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
