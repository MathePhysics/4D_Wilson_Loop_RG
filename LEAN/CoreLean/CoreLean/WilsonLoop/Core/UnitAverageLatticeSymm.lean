import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
import CoreLean.WilsonLoop.Core.FormPullback
import CoreLean.WilsonLoop.Core.UnitAverage

/-!
# The left side of `eq:unit-average` and the symmetries of the lattice

The form `F(V; B)(c) = (1/i) log (M(e^{iB} V)(c) M(V)(c)⁻¹)` of Core `def:unit-average`(i)
(`unitAvgLog`) is covariant under the symmetries of the block lattice: for a symmetry `h` of the
block lattice, acting on the unit lattice as `k = h.scale L`, and a gauge field `V` with values in
`G` whose loops lie strictly inside the ball, `F(kV; k^*_V B) = h^*_{M V} F(V; B)` for `B` near
`0`, the pull-backs of the forms being taken at `V` and at its average `M(V)`
(`LatticeSymm.formPullback`).  This is the germ from which the covariance of the linearised
average `Q̃` (`unitQ_pullback`, `Core/GaussianNormalisationLatticeSymm.lean`) follows by
differentiation at `0`.

## Main statements

* `CoreLean.WilsonLoop.unitAvgLog_pullback` (owed): `F(kV; k^*_V B) = h^*_{M V} F(V; B)` near
  `B = 0`.

## Implementation notes

The argument: `e^{i k^*_V B} kV = k(e^{iB} V)` (upstream's `AverageHolo.act_moveC`, with
`AverageHolo.actF` the pull-back `k^*_V` of the forms); near `B = 0` the configuration
`W = e^{iB} V` satisfies `Config.AvgLoopsRevIn` (`Config.eventually_avgLoopsRevIn`), so that
`M(kW) = h M(W)` (`Config.blockAverage_act_scale`, `lem:average`(iv)); at a bond `c` which `h`
reverses, `M(kW)(c) M(kV)(c)⁻¹ = M(V)(h_* c)⁻¹ X⁻¹ M(V)(h_* c)` with
`X = M(W)(h_* c) M(V)(h_* c)⁻¹` near `1`, where `log X⁻¹ = -log X`
(`CoreLean.eventually_LogM_inv_eq_neg`).

## References

* Core `def:unit-average`(i), `lem:average`(i), (iv), `def:grid-maps`(iii),
  `lem:permuted-grid-maps`.
-/

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

/-- **The left side of `eq:unit-average` is covariant under the symmetries of the block lattice**
(Core `def:unit-average`(i), `lem:average`(iv), `lem:permuted-grid-maps` for the averages): for a
symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`, and a gauge field
`V` of the unit lattice with values in `G` whose loops lie strictly inside the ball
(`Config.AvgLoopsLtIn`), `F(kV; k^*_V B) = h^*_{M V} F(V; B)` for `B` near `0`: at a bond `c` of
the block lattice, `F(V; B)(h_* c)` where `h` keeps the orientation of `c`, and
`-Ad_{M(V)(h_* c)}⁻¹ F(V; B)(h_* c)` where it reverses it.

Owed.  The argument is in the module docstring: `Config.blockAverage_act_scale` at the
configurations `e^{iB} V` (`Config.eventually_avgLoopsRevIn`), and `log X⁻¹ = -log X` near `1`
at the reversed bonds (`CoreLean.eventually_LogM_inv_eq_neg`).

The source states the covariance of the operators of `def:unit-average` at the real pairs
(`lem:permuted-grid-maps`), whose loops lie within `r_G/2` of `1` (`lem:average-domain`(i)); the
statement takes the regime `Config.AvgLoopsLtIn`, as `unitQ_pullback` does. -/
theorem unitAvgLog_pullback {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {V : Config N (L * m)} (hV : LatticeKappa.IsGField G V)
    (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm m) :
    ∀ᶠ B in 𝓝 (0 : Form1 N (L * m)),
      unitAvgLog r L (AverageHolo.act (h.scale L).bond V) ((h.scale L).formPullback V B) =
        h.formPullback (V.blockAverage r L) (unitAvgLog r L V B) := by
  -- the symmetry of the average at the configurations `e^{iB} V` near `V`
  have _ := @Config.blockAverage_act_scale
  have _ := @Config.eventually_avgLoopsRevIn.{0}
  -- `log X⁻¹ = -log X` near `1`, at the bonds which `h` reverses
  have _ := @eventually_LogM_inv_eq_neg
  sorry

end WilsonLoop

end CoreLean
