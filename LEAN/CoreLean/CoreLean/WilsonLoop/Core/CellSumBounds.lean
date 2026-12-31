module

public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# Estimates shared by the near and far domains of a cell

## Main statements

* `CubeSystem.card_pointsIn_pi` counts the base points in one cell.
* `weightedAction_trivial` evaluates the counterterm at the trivial configuration.
* `CubeGrid.norm_sum_domains_le` applies the domain sum to a subset above a size threshold.

## References

Core `eq:domain-sum`, `lem:cell-smooth`, `sec:regular-values`, “The cells”.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- A cube of `π_j` contains exactly `M⁴` base points of scale `j` (Core `def:grids`). -/
theorem CubeSystem.card_pointsIn_pi {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k)
    (b : (C.pi j hj).Idx) : #((C.cells j hj).pointsIn ((C.pi j hj).sites b)) = C.M ^ 4 := by
  rw [← CubeGrid.unionSites_singleton, CubeGrid.card_pointsIn_unionSites
    (CubeSystem.cells_side_dvd_pi hj), card_singleton, one_mul]
  rw [CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]

/-- The counterterm vanishes at the trivial configuration (Core `eq:cell-smooth`). -/
theorem weightedAction_trivial {N m : ℕ} [NeZero N] [NeZero m] (w : Site m → ℝ) :
    weightedAction w (1 : Config N m) = 0 := by
  simp [weightedAction, plaquetteAction]

/-- Core `eq:domain-sum` for any set of domains through a cube, with the gain from
a lower bound `D` on their linear sizes. Take `D = 0` for the full sum. -/
theorem CubeGrid.norm_sum_domains_le {m : ℕ} [NeZero m] {π : CubeGrid m}
    {κ A D : ℝ} (hκ : kappaC ≤ κ) (hA : 0 ≤ A) (b : π.Idx)
    {s : Finset (Finset π.Idx)} (hs : ∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X)
    (hd : ∀ X ∈ s, D ≤ π.linSize X) (R : Finset π.Idx → ℂ)
    (hR : ∀ X ∈ s, ‖R X‖ ≤ A * Real.exp (-κ * π.linSize X)) :
    ‖∑ X ∈ s, R X‖ ≤ A * Real.exp (-((κ - kappaC) * D)) * PolymerGrid.D7 := by
  have hsum : ∑ X ∈ s, Real.exp (-(kappaC * π.linSize X)) ≤ PolymerGrid.D7 := by
    refine le_trans ?_ (π.sum_exp_neg_linSize_le_D7 le_rfl b)
    exact sum_le_sum_of_subset_of_nonneg (fun X hx ↦ mem_filter.2
      ⟨Cubes.mem_domains.2 (hs X hx).1, (hs X hx).2⟩) fun _ _ _ ↦ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ A * Real.exp (-((κ - kappaC) * D))))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun X hx ↦ (hR X hx).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_left (hd X hx) (sub_nonneg.2 hκ)])) hA

end CoreLean.WilsonLoop
