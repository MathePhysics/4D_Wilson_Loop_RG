module

public import CoreLean.LAConsts
public import CoreLean.LATransBound

@[expose] public section

/-! # The constant of `chart_Ad_bound`, chosen once

See `LAConsts`: the constant of `chart_Ad_bound` (the transports of the chart of a datum of `SpaceChoice` satisfy
`‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖`), chosen with `Classical.choose`.
* `LAc.ctA`. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit
namespace LAc

variable {N : ℕ} [NeZero N]

/-- The constant of `chart_Ad_bound`. -/
def ctA (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : Lattices.SeqDom)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  LAc.ch1_1 (chart_Ad_bound G hG hGc hconn R₀ P₀ hP₀)

end LAc
end RetainedUnit
end CoreLean
