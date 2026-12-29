module

public import CoreLean.WilsonLoop.Proof.Corners
public import CoreLean.WilsonLoop.Statement

/-!
# The signs of the lengths of loops and ensembles

The lengths of [WL] `def:torus-lengths` and `eq:torus-lengths` are nonnegative, and the
quantities of an ensemble on which [WL] `prop:nonvanishing` depends (`c_𝒞` after
`eq:representation-constant`, and the left side of `eq:nonvanishing-length`) have the signs which
its proof uses.

## Main statements

* `CoreLean.WilsonLoop.Loop.isolationRatio_nonneg`: `P(C)/r(C) ≥ 0`.
* `CoreLean.WilsonLoop.Ensemble.repConst_le`: `c_π ≤ c_𝒞` for every loop of the ensemble.
* `CoreLean.WilsonLoop.Ensemble.lengthSum_pos`: `∑ᵢ (P_q(Cᵢ)² + P(Cᵢ)/r(Cᵢ)) > 0`.

## References

* [WL] `def:torus-lengths`, `eq:torus-lengths`, `eq:representation-constant`,
  `eq:nonvanishing-length`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

namespace Loop

variable (C : Loop n)

/-- The separation `δ(C)` is nonnegative, an infimum of distances. -/
theorem separation_nonneg : 0 ≤ C.separation :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg

/-- The corner isolation `r(C)` is nonnegative. -/
theorem cornerIsolation_nonneg : 0 ≤ C.cornerIsolation :=
  le_min (by positivity) (le_min C.separation_nonneg (by positivity))

/-- `P(C)/r(C) ≥ 0`. -/
theorem isolationRatio_nonneg : 0 ≤ C.isolationRatio :=
  div_nonneg (Nat.cast_nonneg _) C.cornerIsolation_nonneg

end Loop

namespace Ensemble

variable (E : Ensemble n G)

/-- `c_𝒞 ≥ 0`. -/
theorem repConst_nonneg : 0 ≤ E.repConst := by
  unfold repConst
  induction E.loops.map fun p ↦ p.2.repConst with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)

/-- `c_π ≤ c_𝒞` for the representation of every loop of the ensemble. -/
theorem repConst_le {p : Loop n × Irrep G} (hp : p ∈ E.loops) : p.2.repConst ≤ E.repConst := by
  unfold repConst
  have hx : p.2.repConst ∈ E.loops.map fun p ↦ p.2.repConst := List.mem_map_of_mem hp
  generalize E.loops.map (fun p ↦ p.2.repConst) = l at hx ⊢
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- The left side of `eq:nonvanishing-length` is positive, an ensemble having a loop. -/
theorem lengthSum_pos : 0 < E.lengthSum := by
  refine List.sum_pos _ (fun x hx ↦ ?_) (by simpa using E.ne_nil)
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  have : 0 < p.1.perimeter := p.1.perimeter_pos
  exact add_pos_of_pos_of_nonneg (by positivity) p.1.isolationRatio_nonneg

end Ensemble

end WilsonLoop

end CoreLean
