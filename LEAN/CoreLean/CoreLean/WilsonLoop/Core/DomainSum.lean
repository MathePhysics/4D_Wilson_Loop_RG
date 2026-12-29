module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.Core.LinearSize

/-!
# The sum over the domains through a cube — `eq:domain-sum`

`lem:cube-count` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, for
`κ ≥ κ_c = 2⁹(6 log 2 + 1)` and every cube `□` of a grid, the sum of `e^{-κ d(X)}` over the
connected unions `X ∋ □` of cubes by `c_dom = 2^{6·2¹⁰} + 1` (`eq:domain-sum`).  Upstream proves
it on the torus for its linear size `CoreLean.size` (`CoreLean.domain_sum_torus`,
`CoreLean/CubeCountTorus.lean`) and names the constant `CoreLean.PolymerGrid.D7`
(`CoreLean/ClusterGrid.lean`).  This file states it for the domains `Cubes.domains` and the linear
size `CubeGrid.linSize` of the grids of the library.

## Main definitions

* `CoreLean.WilsonLoop.kappaC`: `κ_c = 2⁹(6 log 2 + 1)`, the rate from which `lem:cube-count`
  states `eq:domain-sum`.

## Main statements

* `CoreLean.WilsonLoop.tsum_exp_neg_size_le_D7`: `eq:domain-sum` on the torus, upstream's
  `CoreLean.domain_sum_torus` with the connectedness `Cubes.IsConn` and the constant
  `PolymerGrid.D7`.
* `CoreLean.WilsonLoop.CubeGrid.sum_exp_neg_linSize_le_D7`: `eq:domain-sum` for a grid: the sum of
  `e^{-κ d(X)}` over the domains `X ∈ 𝐃` of the grid which contain a cube is at most `c_dom`.

## Implementation notes

The constant `c_dom` of the Core is upstream's `CoreLean.PolymerGrid.D7`, an irreducible
definition (`D7_eq`, `D7_pos`, `one_le_D7`); the library has no second name for it.  `κ_c` is
upstream's `PolymerGrid.kappa2 - 2⁹` (`kappaC_eq`).

## References

* Core, `def:localisation`, `lem:cube-count`, `eq:domain-sum`, the proof of `lem:activity-term`
  (step D: the sum over the domains through a cube is at most `c_dom`).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- **`κ_c = 2⁹(6 log 2 + 1)`** (Core, `lem:cube-count`; the remark after `def:density`): the
hypothesis `κ ≥ κ_c` of `eq:domain-sum`, the rate from which `lem:cube-count` states the bound
(not the least rate at which the bound holds). -/
noncomputable def kappaC : ℝ := 2 ^ 9 * (6 * Real.log 2 + 1)

/-- `κ_c > 0`. -/
theorem kappaC_pos : 0 < kappaC := by
  unfold kappaC
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

/-- `κ_c = κ₂ - 2⁹`, upstream's `PolymerGrid.kappa2_sub`. -/
theorem kappaC_eq : kappaC = PolymerGrid.kappa2 - 2 ^ 9 := by
  rw [PolymerGrid.kappa2_sub, kappaC]

/-- `κ_c ≤ κ₂`: the rate `κ₂ = 2¹⁰(3 log 2 + 1)` of `thm:polymer-logarithm` and `lem:activity-term`
is admissible in `eq:domain-sum` (Core, step D of the proof of `lem:activity-term`). -/
theorem kappaC_le_kappa2 : kappaC ≤ PolymerGrid.kappa2 := by
  rw [kappaC_eq]
  linarith

/-- **`eq:domain-sum` on the torus** (upstream's `CoreLean.domain_sum_torus`): for `κ ≥ κ_c` and
every cube `x` of the grid of side `s` with `M` cubes per direction, the sum of `e^{-κ d(X)}` over
the connected unions `X ∋ x` of cubes converges and is at most `c_dom = PolymerGrid.D7`; here `d`
is upstream's linear size `CoreLean.size`. -/
theorem tsum_exp_neg_size_le_D7 {s : ℝ} (hs : 0 < s) {M : ℕ} [NeZero M] {κ : ℝ}
    (hκ : kappaC ≤ κ) (x : Fin 4 → ZMod M) :
    Summable (fun X : {X : Finset (Fin 4 → ZMod M) // x ∈ X ∧ Cubes.IsConn X} ↦
      Real.exp (-κ * size s M X.1)) ∧
    ∑' X : {X : Finset (Fin 4 → ZMod M) // x ∈ X ∧ Cubes.IsConn X},
      Real.exp (-κ * size s M X.1) ≤ PolymerGrid.D7 := by
  rw [PolymerGrid.D7_eq]
  exact domain_sum_torus hs hκ x

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **`eq:domain-sum` for a grid** (Core, `lem:cube-count`): for `κ ≥ κ_c` and every cube `q` of
the grid, the sum of `e^{-κ d(X)}` over the domains `X ∈ 𝐃` of the grid (the connected unions of
its cubes, `Cubes.domains`) which contain `q` is at most `c_dom = PolymerGrid.D7`. -/
theorem sum_exp_neg_linSize_le_D7 {κ : ℝ} (hκ : kappaC ≤ κ) (q : g.Idx) :
    ∑ X ∈ Cubes.domains g.num with q ∈ X, Real.exp (-(κ * g.linSize X)) ≤ PolymerGrid.D7 := by
  classical
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have hmem : ∀ X, X ∈ (Cubes.domains g.num).filter (q ∈ ·) ↔ q ∈ X ∧ Cubes.IsConn X :=
    fun X ↦ by rw [mem_filter, Cubes.mem_domains, and_comm]
  rw [sum_subtype _ hmem, ← tsum_fintype (L := SummationFilter.unconditional _)]
  refine le_of_eq_of_le (tsum_congr fun X ↦ ?_) (tsum_exp_neg_size_le_D7 hs hκ q).2
  rw [g.linSize_eq_size X.2.2, neg_mul]

end CubeGrid

end CoreLean.WilsonLoop
