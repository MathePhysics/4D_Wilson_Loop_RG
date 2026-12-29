module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Covering.Basic

/-!
# The kernel of a covering homomorphism

A discrete normal subgroup of a connected topological group is central: for `γ` in the subgroup,
`g ↦ g γ g⁻¹` is a continuous map of a connected space into a discrete one, hence constant.  The
kernel of a continuous homomorphism `f : E →* X` of topological groups which is a covering map is
the fibre `f⁻¹{1}`, which is discrete; so it is central when `E` is connected, and finite when `E`
is compact and `X` is `T₁`.  For the universal cover `G̃ → G` of a compact connected Lie group with
semisimple Lie algebra this is the finite central group `Γ = ker π ≅ π₁(G)`.

## Main statements

* `Subgroup.le_center_of_discreteTopology`: a discrete normal subgroup of a connected group is
  central.
* `IsCoveringMap.discreteTopology_ker`, `IsCoveringMap.isDiscrete_ker`: the kernel of a covering
  homomorphism is discrete.  Conversely, a continuous surjective homomorphism of topological groups
  with discrete kernel is a covering map under mild hypotheses
  (`isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`, in
  `Mathlib/Topology/Covering/Quotient.lean`).
* `IsCoveringMap.ker_le_center`: it is central if the domain is connected.
* `IsCoveringMap.finite_ker`: it is finite if the domain is compact.

Mathlib candidates, for `Mathlib/Topology/Algebra/Group/Basic.lean` and
`Mathlib/Topology/Covering/Basic.lean`.
-/

@[expose] public section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A discrete normal subgroup of a connected topological group is central.** -/
@[to_additive /-- **A discrete normal additive subgroup of a connected topological additive group
is central.** -/]
theorem le_center_of_discreteTopology [PreconnectedSpace G] (H : Subgroup G) [hH : H.Normal]
    [DiscreteTopology H] : H ≤ center G := by
  intro γ hγ
  rw [mem_center_iff]
  intro g
  have hc : Continuous fun g : G ↦ (⟨g * γ * g⁻¹, hH.conj_mem γ hγ g⟩ : H) :=
    Continuous.subtype_mk (by fun_prop) _
  have h := congrArg Subtype.val (hc.isConst_of_preconnectedSpace g 1)
  simp only [one_mul, inv_one, mul_one] at h
  rw [← inv_mul_cancel_right (g * γ) g, h]

end Subgroup

namespace IsCoveringMap

variable {E X : Type*} [Group E] [TopologicalSpace E] [Group X] [TopologicalSpace X]
  {f : E →* X}

/-- **The kernel of a covering homomorphism is discrete**: it is the fibre `f⁻¹{1}`. -/
theorem discreteTopology_ker (hf : IsCoveringMap f) : DiscreteTopology f.ker := by
  have := (hf 1).discreteTopology_fiber
  change DiscreteTopology (f.ker : Set E)
  exact (Homeomorph.setCongr (s := f ⁻¹' {1}) (by ext; simp)).discreteTopology

/-- **The kernel of a covering homomorphism is discrete**, in the form `IsDiscrete` of Mathlib's
covering-group API (`isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`). -/
theorem isDiscrete_ker (hf : IsCoveringMap f) : IsDiscrete (f.ker : Set E) :=
  isDiscrete_iff_discreteTopology.2 hf.discreteTopology_ker

/-- **The kernel of a covering homomorphism of a connected group is central.** -/
theorem ker_le_center [IsTopologicalGroup E] [PreconnectedSpace E] (hf : IsCoveringMap f) :
    f.ker ≤ Subgroup.center E :=
  have := hf.discreteTopology_ker
  f.ker.le_center_of_discreteTopology

/-- **The kernel of a covering homomorphism of a compact group is finite.** -/
theorem finite_ker [CompactSpace E] [T1Space X] (hf : IsCoveringMap f) :
    (f.ker : Set E).Finite := by
  have hcl : IsClosed (f.ker : Set E) := by
    rw [show (f.ker : Set E) = f ⁻¹' {1} by ext; simp]
    exact isClosed_singleton.preimage hf.continuous
  exact hcl.isCompact.finite hf.isDiscrete_ker

end IsCoveringMap
