module

public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# Configurations with values in the gauge group

`CoreLean.LatticeKappa.IsGField` is the property of a configuration to have its values in `G`.  A
gauge transform by values in `G` keeps it: `CoreLean.Config.gauge_mem` for the subgroup `G`.

## Main statements

* `CoreLean.LatticeKappa.IsGField.one`: the trivial configuration.
-/

@[expose] public section

namespace CoreLean.LatticeKappa.IsGField

open LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

/-- The trivial configuration has its values in `G`. -/
protected theorem one : IsGField G (1 : Config N n) := fun _ _ ↦ G.carrier.one_mem

end CoreLean.LatticeKappa.IsGField
