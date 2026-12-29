module

public import CoreLean.BlockHolonomiesII
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# Hilbert–Schmidt plaquette bounds on a finite set of sites

## Main statements

* `plaqIn_coe_iff` identifies upstream's `PlaqIn` with containment of the four corners.
* `plaqBoundHS_toConfig_iff_forall_plaqCorners_subset` expresses `PlaqBoundHS` using `plaqDev`.
* `plaqBoundHS_toConfig_iff` restricts the test to positive plaquettes for a nonnegative bound.

## Implementation notes

The bound for all pairs of directions includes the trivial plaquettes with equal directions.
Only the passage from positive plaquettes to all pairs uses nonnegativity.

## References

* Core, `def:bonds`, `def:regular-fields`(i), `def:support`(i), `prop:regular-averages`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open LatticePaths BlockHolonomies

variable {N n : ℕ} [NeZero n] {D : Finset (Site n)}

omit [NeZero n] in
/-- The corners of the plaquette `p_{μν}(x)` lie in the set of the sites of `D` (upstream's
`PlaqIn`) if and only if they lie in `D`. -/
theorem plaqIn_coe_iff {μ ν : Fin 4} {x : Site n} :
    PlaqIn (D : Set (Site n)) μ ν x ↔ plaqCorners x μ ν ⊆ D := by
  rw [plaqCorners_subset_iff]
  rfl

variable {G : GaugeGroup N}

/-- The plaquettes of a gauge field with corners in `D` satisfy upstream's bound
`PlaqBoundHS V D c` if and only if the positive plaquettes of `D` do, for `c ≥ 0`. -/
theorem plaqBoundHS_toConfig_iff {V : GField G n} {c : ℝ} (hc : 0 ≤ c) :
    PlaqBoundHS V.toConfig (D : Set (Site n)) c ↔ ∀ p ∈ plaquettesIn D, (plaqDev V p : ℝ) ≤ c :=
  ⟨fun hV _ hp ↦ hV _ _ _ (plaqIn_coe_iff.2 (mem_plaquettesIn.1 hp).2),
    fun hV _ _ _ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn hc hV (plaqIn_coe_iff.1 hx)⟩

omit [NeZero n] in
/-- The plaquettes of a gauge field with corners in `D` satisfy upstream's bound
`PlaqBoundHS V D c` if and only if `|V(∂p_{μν}(x)) - 1| ≤ c` for every plaquette of either
orientation whose corners lie in `D`. -/
theorem plaqBoundHS_toConfig_iff_forall_plaqCorners_subset {V : GField G n} {c : ℝ} :
    PlaqBoundHS V.toConfig (D : Set (Site n)) c ↔
      ∀ x μ ν, plaqCorners x μ ν ⊆ D → (plaqDev V (x, μ, ν) : ℝ) ≤ c :=
  ⟨fun hV x μ ν hx ↦ hV μ ν x (plaqIn_coe_iff.2 hx), fun hV μ ν x hx ↦
    hV x μ ν (plaqIn_coe_iff.1 hx)⟩

end CoreLean.WilsonLoop
