module

public import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# Gauge transforms with values in a subgroup

A gauge transform `U^u(b) = u(b₋) U(b) u(b₊)⁻¹` (Core `eq:gauge-transformation`) of a
configuration with values in a subgroup `H` of `GL(N, ℂ)`, by a gauge transformation with values
in `H`, has its values in `H`: for `H = G` the gauge fields stay gauge fields, for `H = G^c` the
complex configurations stay complex.

## Main statements

* `CoreLean.Config.gauge_apply_mem`: `U^u(b) ∈ H` at a bond `b`.
* `CoreLean.Config.gauge_mem`: `U^u` has its values in `H`.

## Implementation notes

The lemma sits in its own file rather than next to `Config.gauge_gauge` in
`Lattice/GaugeTransform.lean`, which has some 3,000 dependent modules.
-/

@[expose] public section

namespace CoreLean

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Config

/-- **A gauge transform stays in a subgroup at a bond**: `U^u(b) ∈ H` if `U(b)` and the values of
`u` at the ends of `b` are in `H`. -/
theorem gauge_apply_mem {H : Subgroup GLN} {U : Config N n} {u : Site n → GLN} {μ : Fin 4}
    {x : Site n} (h₁ : u x ∈ H) (hU : U μ x ∈ H) (h₂ : u (x + unit n μ) ∈ H) :
    U.gauge u μ x ∈ H :=
  H.mul_mem (H.mul_mem h₁ hU) (H.inv_mem h₂)

/-- **A gauge transform stays in a subgroup**: the transform of a configuration with values in a
subgroup `H` of `GL(N, ℂ)` by a gauge transformation with values in `H` has its values in `H`. -/
theorem gauge_mem {H : Subgroup GLN} {U : Config N n} (hU : ∀ μ x, U μ x ∈ H)
    {u : Site n → GLN} (hu : ∀ x, u x ∈ H) (μ : Fin 4) (x : Site n) : U.gauge u μ x ∈ H :=
  gauge_apply_mem (hu x) (hU μ x) (hu _)

end Config

end CoreLean
