module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.BasePointPartition
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.TorusMoment
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance

/-!
# The total of a family less its counterterm

Core (`BALABAN_CORE.tex`), `lem:cell-energy`: the total of a family less its counterterm is the total of the family less `β` times the action, since the functions `h_z` have the sum one. The action at the minimal configurations is invariant under the isometries of the lattice of the data, so that the total of the family less its counterterm is covariant if that of the family is (`def:regular-terms`(iv)).

* `RegularFamily.torusTotal_subAction`: the total.
* `action_torusMovedMinimiser_fieldEquiv`: the action at the moved data.
* `RegularFamily.torusTotal_subAction_covariant`: the covariance.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The total of a family less its counterterm** is that of the family less `β` times the action. -/
theorem RegularFamily.torusTotal_subAction {N n p : ℕ} [NeZero N] [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} {V : Type*} (E : RegularFamily N π c) (β : ℂ) (hπ : c.side ≤ π.side) (hc : 2 ≤ c.num) (a : ℂ) (hG : G.LieInput) (U : (Fin 4 × Site p → V) → Config N n) (B : Fin 4 × Site p → V) :
    (E.subAction β).torusTotal a hG U B = E.torusTotal a hG U B - β * action (U B) := by
  have h1 : ∑ z, weightedAction (c.hat z) (U B) = action (U B) := by
    rw [← weightedAction_sum, ← weightedAction_one]
    exact congrArg (weightedAction · (U B)) (funext fun x ↦ (Finset.sum_apply x _ _).trans (CubeGrid.sum_hat hc x))
  rw [torusTotal, torusTotal, ← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ E.sumIn_subAction β hπ a hG (Finset.subset_univ _) (U B)

section Minimiser

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {n : ℕ} {hn : n + 1 ≤ S.k} {a₀v a₁v B₃ : ℝ}

/-- **The action at the minimal configuration of the moved data** is that at the minimal configuration of the data (Core `def:regular-terms`(iv), for the counterterm). -/
theorem action_torusMovedMinimiser_fieldEquiv (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (h : LatticeSymm (S.cellNum (n + 1))) (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    action (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn (h.fieldEquiv (LieSpace hG) B)) = action (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B) := by
  obtain ⟨u, -, hu⟩ := torusMovedMinimiser_latticeSymm hRM H ha₁ h B
  rw [hu, action_gauge, torusMovedMinimiser_eq]
  exact LatticeSymm.action_pullback ((S.cells (n + 1) hn).liftSymm h)⁻¹ _

/-- **The total of a family less its counterterm is covariant if that of the family is** (Core `def:regular-terms`(iv)). -/
theorem RegularFamily.torusTotal_subAction_covariant {π c : CubeGrid S.size} (E : RegularFamily N π c) (β : ℂ) (hπ : c.side ≤ π.side) (hc : 2 ≤ c.num) (a : ℂ) (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (h : LatticeSymm (S.cellNum (n + 1)))
    (hcov : E.torusTotal a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn) ∘ h.fieldEquiv (LieSpace hG) =ᶠ[𝓝 0] E.torusTotal a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn)) :
    (E.subAction β).torusTotal a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn) ∘ h.fieldEquiv (LieSpace hG) =ᶠ[𝓝 0] (E.subAction β).torusTotal a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn) := by
  filter_upwards [hcov] with B hB
  rw [Function.comp_apply] at hB ⊢
  rw [E.torusTotal_subAction β hπ hc, E.torusTotal_subAction β hπ hc, hB, action_torusMovedMinimiser_fieldEquiv hRM H ha₁ h B]

end Minimiser

end CoreLean.WilsonLoop

end
