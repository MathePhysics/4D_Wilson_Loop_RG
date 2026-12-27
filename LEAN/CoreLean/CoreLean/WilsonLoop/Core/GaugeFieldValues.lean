module

public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# Configurations with values in the gauge group

Two facts on `CoreLean.LatticeKappa.IsGField`, the configurations with values in `G`.

## Main statements

* `CoreLean.LatticeKappa.IsGField.one`: the trivial configuration.
* `CoreLean.LatticeKappa.IsGField.gauge_of_mem`: a gauge transform by values in `G`.
-/

@[expose] public section

namespace CoreLean.LatticeKappa.IsGField

open LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

/-- The trivial configuration has its values in `G`. -/
protected theorem one : IsGField G (1 : Config N n) := fun _ _ ↦ G.carrier.one_mem

/-- **A gauge transform of a gauge field with values in `G`, by a gauge transformation with values
in `G`, has its values in `G`**: `U^u(b) = u(b₋) U(b) u(b₊)⁻¹`. -/
theorem gauge_of_mem {U : Config N n} (hU : IsGField G U)
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) :
    IsGField G (U.gauge u) :=
  Config.gauge_mem hU hu

end CoreLean.LatticeKappa.IsGField
