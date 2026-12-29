module

public import CoreLean.LatticePaths

/-!
# The plaquettes with corners in a set

Upstream's predicate `CoreLean.LatticePaths.PlaqIn R μ ν x` (`CoreLean/LatticePaths.lean`) says
that the four corners of the plaquette `p_{μν}(x)` lie in `R`.  It is monotone in `R` and
symmetric in `μ, ν`.

## Main statements

* `CoreLean.LatticePaths.PlaqIn.mono`: a plaquette with corners in `R` has its corners in every
  superset of `R`.
* `CoreLean.LatticePaths.PlaqIn.swap`, `CoreLean.LatticePaths.plaqIn_comm`: `p_{μν}(x)` and
  `p_{νμ}(x)` have the same corners.
-/

@[expose] public section

namespace CoreLean

namespace LatticePaths

variable {n : ℕ} {R R' : Set (Site n)} {μ ν : Fin 4} {x : Site n}

/-- A plaquette whose corners lie in `R` has its corners in every superset of `R`. -/
theorem PlaqIn.mono (hx : PlaqIn R μ ν x) (h : R ⊆ R') : PlaqIn R' μ ν x :=
  ⟨h hx.1, h hx.2.1, h hx.2.2.1, h hx.2.2.2⟩

/-- The plaquettes `p_{μν}(x)` and `p_{νμ}(x)` have the same corners. -/
theorem PlaqIn.swap (hx : PlaqIn R μ ν x) : PlaqIn R ν μ x :=
  ⟨hx.1, hx.2.2.1, hx.2.1, by simpa only [add_right_comm] using hx.2.2.2⟩

/-- `PlaqIn R μ ν x` is symmetric in the two directions. -/
theorem plaqIn_comm : PlaqIn R μ ν x ↔ PlaqIn R ν μ x :=
  ⟨PlaqIn.swap, PlaqIn.swap⟩

end LatticePaths

end CoreLean
