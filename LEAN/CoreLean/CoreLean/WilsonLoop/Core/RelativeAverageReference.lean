module

public import CoreLean.RelativeAverageUniform
public import CoreLean.RetainedCriticalRegularAverages
public import CoreLean.SFAnalytic
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial

/-!
# The linear part of the relative average is a function of the box data

Core `prop:relative-average`(viii) ("one function for all positions and all tori"), (i): the
relative average `𝓜_V(B)(c)` at the bond `c` from `y` depends only on the data of `V` and `B` on
the box of `c`, which agree with the data `refConfig h V y`, `refForm h B y` of the reference
torus of size `4h + 2` at its base point (`RelativeAverage.agree_ref`).  On a torus which holds
the box, `4h + 2 ≤ n`, the linear parts then agree for every configuration
(`RetainedVariational.critical_regular_Qlin_transfer`), so `Q(V)` at `y` is `Q` of the reference
torus at the box data of `V`, composed with the box data of the forms (`Qlin_eq_reference`): a
function of the box data alone, the same on every torus which holds the box.

Along complex families of configurations through `1` the linear part is holomorphic
(`analyticAt_Qlin_apply_of_eq_one`, from `SFAnalytic.Qlin_family_analyticAt`).

## Main statements

* `RelativeAverage.Qlin_eq_reference`: `Q` is that of the reference torus at the box data.
* `RelativeAverage.analyticAt_Qlin_apply_of_eq_one`: `Q(V)B` is holomorphic along complex families
  through `1`.

## References

* Core `prop:relative-average`(i), (viii), `eq:linear-part`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RelativeAverage

open AxialReference LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- **The linear part of the relative average is that of the reference torus at the box data**
(Core `prop:relative-average`(viii), `eq:linear-part`): on a torus which holds the box,
`4h + 2 ≤ n`, `Q(V)` at `y` is `Q(V_ref)` at `0` composed with the box data, for every
configuration `V`: the data agree on the box (`agree_ref`), and the linear parts of the relative
averages at agreeing data are equal (`RetainedVariational.critical_regular_Qlin_transfer`). -/
theorem Qlin_eq_reference (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4) :
    Qlin V y μ h = (Qlin (refConfig h V y) 0 μ h).comp (refFormL h y) :=
  ContinuousLinearMap.ext fun B ↦
    RetainedVariational.critical_regular_Qlin_transfer hn le_rfl V _ B _ y 0 μ (agree_ref h V B y)

/-- **The linear part of the relative average is holomorphic along complex families through `1`**
(Core `prop:relative-average`(i)): along every family `W` of configurations with holomorphic
values at `X₀` and `W(X₀) = 1`, `X ↦ Q(W(X))B` is holomorphic at `X₀`
(`SFAnalytic.Qlin_family_analyticAt`; the transports at `1` are holomorphic and covariant and its
loops lie in the domain of `Log`). -/
theorem analyticAt_Qlin_apply_of_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {W : X → Config N n} {X₀ : X} (hW : ∀ σ w, AnalyticAt ℂ (fun X ↦ ((W X σ w : GLN) : Mat)) X₀)
    (h1 : W X₀ = 1) (y : Site n) (μ : Fin 4) (B : Fin 4 → Site n → Mat) :
    AnalyticAt ℂ (fun X ↦ Qlin (W X) y μ h B) X₀ := by
  have h1' : W X₀ = oneC := by rw [h1, oneC_eq_one]
  refine (SFAnalytic.Qlin_family_analyticAt _ hW ?_ ?_ ?_).clm_apply analyticAt_const <;>
    rw [h1']
  exacts [goodAt_oneC _ _, goodAt_oneC _ _, loopsGood_oneC _ _ _]

end CoreLean.RelativeAverage
