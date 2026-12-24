module

public import CoreLean.PairConcrete
public import CoreLean.SeqDomFine

@[expose] public section

/-!
# The pair of the supported operators

`retainedFunctionalData Ω_D V J`: the pair `(V, J)` at which upstream's supported (Dirichlet)
operators on a domain `Ω_D` of the torus are formed (BALABAN_CORE.tex, `def:dirichlet-domain`,
`def:landau-operators`): the averages with the logarithm `LogM` on all units, the constant
`𝖺 = 1` of the constraint forms, and the Dirichlet domain of the fine sites whose points lie in
`Ω_D`.  It is the record written `data[V, J, Ω_D]` in the `PairDirichlet*` files.

This file holds only the definition, so that it can be imported without the analytic files which
use it.
-/

namespace CoreLean.WalkLocal

open Lattices SequenceAverages PairConcrete

noncomputable section

variable {N : ℕ} {S : SeqDom}

/-- The physical data record for the supported pair operators. -/
abbrev retainedFunctionalData (ΩD : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) : Data S N :=
  ⟨fun _ => True, fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ), V, J,
    1, S.ef ⁻¹' ΩD⟩

end

end CoreLean.WalkLocal
