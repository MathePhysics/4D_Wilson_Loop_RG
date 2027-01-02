module

public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.GridLift

/-!
# Collection at shared scales of two runs

In Core `def:collection`, the terms born at order `j` are collected at `m_j = j + D_j`.
The collection sum in Supplement `prop:two-run-density-step` groups the domains by their
contraction to that order. The comparison of the constants in `prop:two-run-stopping`
(`eq:stopped-density`) also uses this contraction for the uncollected domains.

## Main results

* `CubeSystem.IsShift.isDepth_succ_iff` transports the four tests in Core
  `eq:collection-depth`. Hence `CubeSystem.IsShift.collectionDepth_succ` identifies the
  least positive depths and `CubeSystem.IsShift.collectScale_succ` shifts the collection
  order by one.
* `CubeSystem.IsShift.contractTo_map` transports the iterated contraction from any order
  `j` to any later order `m` in the run, including `m = j`.

## Implementation notes

The equalities of the fixed radii and the three right sides of the radius tests are
assumed here (expected from [WL] `lem:shared-parameters`(i)). Only their values at the
two corresponding orders are needed. The contraction uses just the lifts of successive
grids, independently of the radii.
-/

public section

namespace CoreLean.WilsonLoop.CubeSystem.IsShift

variable {C C' : CubeSystem} (hC : C.IsShift C')

include hC

/-- The block size `M` is the same in both runs ([WL] `lem:shared-parameters`(i)). -/
theorem M_eq : C'.M = C.M := by
  rw [M, M, hC.L_eq, hC.eM_eq]

section CollectionOrder

variable {R R' : CollectionRadii} {j : ℕ}
  (hb : (R'.ρbar₀, R'.ρbar₁, R'.ρbar₂) = (R.ρbar₀, R.ρbar₁, R.ρbar₂))
  (h₀ : R'.θ * R'.ρ₀ (j + 1) = R.θ * R.ρ₀ j)
  (h₁ : R'.θ * R'.ρ₁ (j + 1) = R.θ * R.ρ₁ j)
  (h₂ : R'.ρ₂ (j + 1) = R.ρ₂ j)

include hb h₀ h₁ h₂

/-- For each candidate depth, the four inequalities of Core `eq:collection-depth` agree
at shared orders, assuming the radius equalities of [WL] `lem:shared-parameters`(i). -/
theorem isDepth_succ_iff (D : ℕ) :
    R'.IsDepth C' (j + 1) D ↔ R.IsDepth C j D := by
  obtain ⟨hb₀, hb₁₂⟩ := Prod.mk.inj hb
  obtain ⟨hb₁, hb₂⟩ := Prod.mk.inj hb₁₂
  constructor <;> intro h <;> exact
    { M_mul_R_le := by simpa only [hC.M_eq, hC.R_succ, hC.L_eq] using h.M_mul_R_le
      ρbar₀_le := by simpa only [hC.L_eq, hb₀, h₀] using h.ρbar₀_le
      ρbar₁_le := by simpa only [hC.L_eq, hb₁, h₁] using h.ρbar₁_le
      ρbar₂_le := by simpa only [hC.L_eq, hb₂, h₂] using h.ρbar₂_le }

/-- The least positive depth of Core `def:collection` is the same at shared orders,
assuming the radius equalities of [WL] `lem:shared-parameters`(i). -/
theorem collectionDepth_succ :
    R'.depth C' (j + 1) = R.depth C j := by
  have hD := hC.isDepth_succ_iff hb h₀ h₁ h₂
  apply le_antisymm
  · exact CollectionRadii.depth_le_of_isDepth (CollectionRadii.one_le_depth j)
      ((hD _).mpr (CollectionRadii.isDepth_depth j))
  · exact CollectionRadii.depth_le_of_isDepth (CollectionRadii.one_le_depth (j + 1))
      ((hD _).mp (CollectionRadii.isDepth_depth (j + 1)))

/-- The collection order of Core `def:collection` in run B is one greater than in run A,
assuming the radius equalities of [WL] `lem:shared-parameters`(i). This also compares
collection orders beyond the stopping order in Supplement `prop:two-run-stopping`. -/
theorem collectScale_succ :
    R'.collectScale C' (j + 1) = R.collectScale C j + 1 := by
  unfold CollectionRadii.collectScale
  rw [hC.collectionDepth_succ hb h₀ h₁ h₂, Nat.add_right_comm]

end CollectionOrder

/-- Lifting a set of cubes from run A to run B commutes with contraction from `j` to `m`
(Core `def:collection`). At the collection order this identifies the contracted domains
in the sums of Supplement `prop:two-run-density-step` and `eq:stopped-density`. -/
theorem contractTo_map {j m : ℕ} (hjm : j ≤ m) (hm : m ≤ C.k) (hm' : m + 1 ≤ C'.k)
    (X : Finset (C.pi j (hjm.trans hm)).Idx) :
    C'.contractTo ((Nat.succ_le_succ hjm).trans hm') (Nat.succ_le_succ hjm) hm'
      (X.map (hC.isLift_pi (hjm.trans hm)
        ((Nat.succ_le_succ hjm).trans hm')).cubeEquiv.toEmbedding) =
      (C.contractTo (hjm.trans hm) hjm hm X).map (hC.isLift_pi hm hm').cubeEquiv.toEmbedding := by
  induction m, hjm using Nat.le_induction with
  | base => rw [contractTo_self, contractTo_self]
  | succ i hji ih =>
    have hi : i ≤ C.k := Nat.le_of_succ_le hm
    have hi' : i + 1 ≤ C'.k := Nat.le_of_succ_le hm'
    rw [contractTo_succ (Nat.succ_le_succ hji), contractTo_succ hji, ih hi hi' X]
    exact (hC.isLift_pi hi hi').meet_map (hC.isLift_pi hm hm') _

end CoreLean.WilsonLoop.CubeSystem.IsShift
