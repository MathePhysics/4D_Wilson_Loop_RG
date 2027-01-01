module

public import CoreLean.RetainedSupportedMinimalOrbitUniform
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.RetainedSupportCutoffs
import CoreLean.RetainedSupportedMinimalOrbit
import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# The constants of the comparison gauge — [WL] `lem:background-gauge`, `eq:cauchy-constants`

The proof of [WL] `prop:new-deviation` puts the background near a new group in a gauge bounded by
the local curvature ([WL] `lem:background-gauge`).  In Lean this is
`InsertionGroup.exists_gauge_data_of_comparisonRegion`, which takes the theorem on minimal
configurations on a support (Core `thm:minimiser`, `thm:support`) at cutoffs `a₀`, `a₁` below the
constant `c₂` of Core `prop:regular-averages`, and a block size `M = L ^ e` which is large for the
grid `M₁ = L ^ m` and the separation `R₂` of that theorem.  This file selects these constants, for
the gauge group and `L` alone: before a torus, a coupling or a run is fixed.

## Main statements

* `two_mul_add_eight_mul_le`: the collar `2 (s + 8 M) ≤ M s` of the cube about a new group.
* `exists_comparisonGaugeConstants`: the grid, the separation, the cutoffs, the constant `B₃` and
  one lower bound for the exponent of the block size, valid at every positive order.

## Implementation notes

* The cutoffs are lowered inside the selection of the minimal orbit
  (`RetainedSupportedOrbitSelection.with_background_caps`), which keeps the orbit at the same grid
  and separation.
* The minimal orbit selected here need not be the one which the construction of the densities
  uses.  The background then has to be critical at the cutoff `a₀` selected here, which is a
  hypothesis of the gauge and is not proved in this file.  A run has to take its block exponent
  at least `e₀`, together with its other lower bounds.

## References

* [WL] `lem:background-gauge`, `eq:background-gauge-conditions`, `eq:cauchy-constants`,
  `prop:new-deviation`, `sec:assembly`.
* Core `prop:regular-averages`, `thm:minimiser`, `thm:support`, `def:block-size`.
-/

public section

open CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

/-- **The collar of the cube about a new group** ([WL] `prop:new-deviation`, the region): the
diameter `s` of a traversal and the radius `8 M` of the dependence set are together at most half
the side `M s` of a cube, for `s ≥ 32` and `M ≥ 4`. -/
theorem two_mul_add_eight_mul_le {s M : ℕ} (hs : 32 ≤ s) (hM : 4 ≤ M) :
    2 * (s + 8 * M) ≤ M * s := by
  have h₁ : 4 * s ≤ M * s := Nat.mul_le_mul_right s hM
  have h₂ : M * 32 ≤ M * s := Nat.mul_le_mul_left M hs
  omega

/-- **The constants of the comparison gauge** ([WL] `lem:background-gauge`,
`eq:background-gauge-conditions`; Core `thm:minimiser` on a support, `thm:support`).  For a compact
connected gauge group, an odd `L ≥ 49` and a bound `ε > 0` there are a grid `L ^ m`, a separation
`R₂`, cutoffs `a₁ ≤ a₀` with `a₁ ≤ ε` and `a₀` at most the constant `c₂` of Core
`prop:regular-averages`, and `B₃ ≥ 1`, at which the minimal configurations on a support form one
regular orbit, and a block exponent `e₀` such that every block size `M = L ^ e`, `e ≥ e₀`,
satisfies `L R₂ L ^ m ≤ M` and, at every order `n ≥ 1`, the collar condition
`2 (L ^ n + 8 M) ≤ M L ^ n`.

These are the hypotheses on constants of
`InsertionGroup.exists_gauge_data_of_comparisonRegion`, with `s = L ^ n` and `ρ = 8 M`. -/
theorem exists_comparisonGaugeConstants {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) {r ε : ℝ}
    (hr : G.IsLogRadius r) (hε : 0 < ε) (L : ℕ) (hodd : Odd L) (hL : 49 ≤ L) :
    ∃ (m R₂ e₀ : ℕ) (a₀ a₁ B₃ : ℝ), 2 ≤ m ∧ 21 * L ≤ R₂ ∧
      0 < a₁ ∧ a₁ ≤ ε ∧ 1 ≤ B₃ ∧ 2 * B₃ * a₁ ≤ a₀ ∧
      a₁ ≤ a₀ ∧ a₀ ≤ regAvgSmallConst G r L ∧
      RetainedSupportOrbitAtCutoffs hG L m R₂ a₀ a₁ B₃ ∧
      ∀ e ≥ e₀, L * R₂ * L ^ m ≤ L ^ e ∧
        ∀ n : ℕ, 1 ≤ n → 2 * (L ^ n + 8 * L ^ e) ≤ L ^ e * L ^ n := by
  have hL₀ : 0 < L := by omega
  -- the selection reads only the `L` of the sequence of domains
  obtain ⟨m, R₁, _, _, _, _, _, _, _, _, _, _, _, -, hm, hR₁, -, -, -, -, -, -, hSel⟩ :=
    retained_supported_minimal_orbit_with_selection (Lattices.SeqDom.torus L hodd (by omega)) hG
      G.isClosed_mats G.isConnected_carrier
  rw [Lattices.SeqDom.torus_L] at hR₁ hSel
  obtain ⟨R₂, a₀, a₁, B₃, hR₁₂, -, -, ha₁, hB₃, ha₀c, ha₁ε, hB₃a, hOrbit⟩ :=
    hSel.with_background_caps
      (AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier)
      (regAvgSmallConst G r L) ε (regAvgSmallConst_pos G hr.pos hL₀) hε
  have hR₂ : 21 * L ≤ R₂ := hR₁.trans hR₁₂
  refine ⟨m, R₂, L * R₂ * L ^ m, a₀, a₁, B₃, hm, hR₂, ha₁, ha₁ε, hB₃, hB₃a, by nlinarith, ha₀c,
    hOrbit, fun e he ↦ ?_⟩
  have hM : L * R₂ * L ^ m ≤ L ^ e := he.trans (Nat.lt_pow_self (by omega)).le
  have hLM : L ≤ L ^ e := by
    refine le_trans ?_ hM
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right L (Nat.mul_pos (by omega) (Nat.pow_pos hL₀))
  exact ⟨hM, fun n hn ↦ two_mul_add_eight_mul_le
    ((by omega : 32 ≤ L).trans (Nat.le_self_pow (by omega) L)) (by omega)⟩

end CoreLean.WilsonLoop
