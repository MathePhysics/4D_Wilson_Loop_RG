module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.DensityConstants

/-!
# Densities whose terms have histories (Core, `def:history`)
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace CoreTerm

variable (t : CoreTerm C G n) (c : OperationConstants C G)

/-- **The data of a term have histories** (Core, `def:density`(iv), `def:history`): at every field
of the history set of the term its data have a history for the formation of its label, with the
tests of `c` (`Label.Formation.HasHistory`).  A term of a density has this
(`IsDensityTerm.hasHistories`), and so has every term obtained from one by multiplying its
integrand (`HasHistories.mulIntegrand`), since the condition does not read the integrand. -/
def HasHistories : Prop :=
  ∀ x ∈ t.history, t.formation.HasHistory c.historyTests (t.data x)

end CoreTerm

end WilsonLoop

end CoreLean
