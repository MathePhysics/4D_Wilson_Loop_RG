module

public import CoreLean.WilsonLoop.Core.AxialTransport
public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# Tests of a history with the mean transports

The tests of a history (`HistoryTests`) take the minimisers of their deviation tests in the axial
gauge of an abstract transport rule `𝔱`.  The Core fixes the rule `m` of the mean transports
(`def:transports`) from the proof of `thm:minimiser` on ("the transport rule is `m`"), in
`thm:background-field`(iii) (the minimiser for the moved data is in the axial gauge for `m`) and
in the section of the step ("Throughout this subsection the mean transports are used, 𝔱 = m").
This file names that condition.  `lem:old-tests` and what comes before it allow both rules,
`𝔱 ∈ {ax, m}`; this condition has a name too.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.UsesMeanTransports`: the transport rule of the tests is the
  rule `m` of the mean transports, at the radius and the Lie input of the plaquette tests.
* `CoreLean.WilsonLoop.HistoryTests.UsesAxialOrMeanTransports`: it is one of the Core's two rules,
  `ax` or `m`.

## Implementation notes

* The results which hold for every rule (the measurability of the minimisers, the settings of the
  coordinates, the averages) do not take this condition; it is asked only where the Core's
  argument uses the rule `m`, as the continuity of the minimiser in the data
  (`thm:background-field`(iii)).  `MinimiserSetting` does not carry it, for the same reason.

## References

* Core, `def:transports`, `thm:minimiser` (proof), `thm:background-field`(iii),
  `thm:step-identity`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

namespace HistoryTests

/-- **The tests use the mean transports** (Core, `def:transports`, the rule `m`; the proof of
`thm:minimiser`, `thm:background-field`(iii), and the section of the step: "the mean transports
are used, 𝔱 = m"): the transport rule `𝔱` of the axial gauge of the minimisers of the tests is the
rule of the mean transports at the radius `r_G` and the Lie input of the plaquette tests
(`TransportRule.mean`). -/
def UsesMeanTransports (H : HistoryTests C G) : Prop :=
  H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG

/-- The transport rule of tests which use the mean transports is `TransportRule.mean`. -/
theorem UsesMeanTransports.transport_eq {H : HistoryTests C G} (h : H.UsesMeanTransports) :
    H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG :=
  h

/-- **The tests use one of the Core's two transport rules** (Core, `def:transports`:
`𝔱 ∈ {ax, m}`): the transport rule of the axial gauge of the minimisers of the tests is the axial
rule `TransportRule.ax`, or the tests use the mean transports.  The type `TransportRule` has other
rules, whose transports need not be continuous in the field; `lem:old-tests` is for these two. -/
def UsesAxialOrMeanTransports (H : HistoryTests C G) : Prop :=
  H.𝔱 = TransportRule.ax G C.toScales ∨ H.UsesMeanTransports

/-- Tests which use the mean transports use one of the Core's two rules. -/
theorem UsesMeanTransports.usesAxialOrMeanTransports {H : HistoryTests C G}
    (h : H.UsesMeanTransports) : H.UsesAxialOrMeanTransports :=
  .inr h

end HistoryTests

end WilsonLoop

end CoreLean
