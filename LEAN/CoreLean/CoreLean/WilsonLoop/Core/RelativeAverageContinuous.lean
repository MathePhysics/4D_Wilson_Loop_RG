module

public import CoreLean.SFAnalytic
public import CoreLean.WilsonLoop.Lattice.ConfigMove
public import CoreLean.WilsonLoop.Core.RegularStepNearOne

/-!
# The linear part of the relative average is continuous in the configuration

Core `prop:relative-average`: where the transports are holomorphic and covariant (`GoodAt`) and
the loops lie in the domain of the logarithm (`LoopsGood`), the relative average `𝓜_V(A)` is
holomorphic in `(V, A)`, so its linear part `Q(V)` is holomorphic in `V`
(upstream's `SFAnalytic.Qlin_family_analyticAt`, along analytic families of configurations).
Near a configuration `V₀` every configuration is `e^{iB}V₀` with the exponents
`B = (1/i) Log(V V₀⁻¹)` of the chart (`RelativeAverage.eventually_moveC_logChart_eq`,
`Lattice/ConfigMove.lean`), which are continuous in `V` and vanish at `V₀`; so `Q(V)` is
continuous in `V` at `V₀` (`RelativeAverage.continuousAt_Qlin`), and so is the step `Q(V)` of
the levels at a configuration regular at its step (`MultiscaleAverages.continuousAt_Qstep_apply`).

## Main statements

* `CoreLean.RelativeAverage.continuousAt_Qlin`: **`Q(V)` is continuous in `V`** at a
  configuration where the conditions `GoodAt`, `LoopsGood` hold.
* `CoreLean.MultiscaleAverages.continuousAt_Qstep_apply`: the step `Q(V)B` of the levels is
  continuous in `V` at a configuration regular at its step.

## References

* Core `prop:relative-average`, `lem:chart`(iv).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open AverageHolo

/-- **The linear part of the relative average is continuous in the configuration** (Core
`prop:relative-average`): at a configuration `V₀` where the transports from `y` and from
`y + L e_μ` are holomorphic and covariant and the loops of the bond lie in the domain of `Log`,
`V ↦ Q(V)` is continuous at `V₀`.  Along the chart `V = e^{iB(V)} V₀`
(`eventually_moveC_logChart_eq`), `Q(e^{iB}V₀)` is holomorphic in `B`
(`SFAnalytic.Qlin_family_analyticAt`) and `B(V)` is continuous with `B(V₀) = 0`. -/
theorem continuousAt_Qlin [NeZero n] {V₀ : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hg : GoodAt V₀ y h) (hg' : GoodAt V₀ (cPlus y μ h) h) (hl : LoopsGood V₀ y μ h) :
    ContinuousAt (fun V : Config N n ↦ Qlin V y μ h) V₀ := by
  have h0 : moveC V₀ 0 = V₀ := RelativeAverage.moveC_zero V₀
  have hF : ContinuousAt (fun B ↦ Qlin (moveC V₀ B) y μ h) (V₀.logChart V₀) := by
    rw [Config.logChart_self]
    refine (SFAnalytic.Qlin_family_analyticAt (moveC V₀) (fun μ z ↦ moveC_analyticAt V₀ 0 μ z)
      ?_ ?_ ?_).continuousAt <;> rw [h0]
    exacts [hg, hg', hl]
  exact (hF.comp V₀.continuousAt_logChart).congr <|
    (eventually_moveC_logChart_eq V₀).mono fun V hV ↦ by simp only [Function.comp_apply, hV]

end RelativeAverage

namespace MultiscaleAverages

open RelativeAverage

/-- **The step `Q(V)` of the levels is continuous in the configuration** at a configuration
regular at its step (Core `prop:relative-average`; `RelativeAverage.continuousAt_Qlin` at every
coarse bond `(L y, κ)`, whose upper end is `L (y + e_κ)`). -/
theorem continuousAt_Qstep_apply {h m k j : ℕ} (hj : j < k) {G : GaugeGroup N}
    {inN : GLN → Prop} {V₀ : Config N (nn h m k j)} (hV₀ : IsRegularStep G inN h j V₀)
    (B : Form1 N (nn h m k j)) :
    ContinuousAt (fun V ↦ Qstep h m k j V B) V₀ := by
  refine continuousAt_pi.2 fun κ ↦ continuousAt_pi.2 fun y ↦ ?_
  have hplus : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
    SFCov.ofs_up_single h m k j hj y κ
  have hg' : GoodAt V₀ (cPlus (up h m k j y) κ h) h := by
    rw [hplus]
    exact hV₀.goodAt _
  exact (continuousAt_Qlin (hV₀.goodAt y) hg' (hV₀.loopsGood y κ)).clm_apply continuousAt_const

end MultiscaleAverages

end CoreLean
