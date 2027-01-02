module

public import CoreLean.WilsonLoop.Cluster.Ursell

/-!
# Disjoint unions of hard-core gases

The disjoint union of a family of hard-core gases `G t` has the polymers `(t, 𝒢)` with `𝒢` a polymer
of `G t`. Polymers of different components are compatible. A cluster is connected under
incompatibility, so it lies in one component, and there it has the weight which it has in the gas of
this component.

In [WL] `sec:coefficients` the weight of a cluster on a torus is computed in the reference gas of a
square which depends on the cluster. The disjoint union of the gases of the squares is one gas which
contains all these weights (`TorusGasSequence.ofSquares`).

## Main definitions

* `HardCoreGas.sigma G`: the disjoint union of the gases `G t`.

## Main statements

* `HardCoreGas.clusterWeight_sigma_map`: the weight of a multiset of polymers of one component.
* `HardCoreGas.isCluster_sigma_map_iff`, `HardCoreGas.IsCluster.exists_eq_map_sigmaMk`: the clusters
  of the disjoint union are the clusters of the components.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `sec:coefficients`.
-/

@[expose] public section

universe u v

namespace CoreLean.WilsonLoop.HardCoreGas

variable {T : Type v} {Q : T → Type u} (G : ∀ t, HardCoreGas (Q t))

/-- **The disjoint union of hard-core gases**: the polymers `(t, 𝒢)` with `𝒢` a polymer of `G t`,
with the activities of the components. Two polymers are incompatible if they lie in the same
component and are incompatible there. -/
def sigma : HardCoreGas (Σ t, Q t) where
  Incompatible x y := ∃ h : x.1 = y.1, (G y.1).Incompatible (h ▸ x.2) y.2
  incompatible_refl x := ⟨rfl, (G x.1).incompatible_refl x.2⟩
  incompatible_symm := by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨h, hxy⟩
    obtain rfl : s = t := h
    exact ⟨rfl, (G s).incompatible_symm _ _ hxy⟩
  activity x := (G x.1).activity x.2

@[simp] lemma sigma_activity (x : Σ t, Q t) : (sigma G).activity x = (G x.1).activity x.2 := rfl

/-- Incompatibility within a component is that of the component. -/
@[simp] lemma sigma_incompatible_mk {t : T} {q r : Q t} :
    (sigma G).Incompatible ⟨t, q⟩ ⟨t, r⟩ ↔ (G t).Incompatible q r :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

variable {G} in
/-- Incompatible polymers of the disjoint union lie in the same component. -/
lemma fst_eq_of_sigma_incompatible {x y : Σ t, Q t} (h : (sigma G).Incompatible x y) :
    x.1 = y.1 :=
  h.1

/-- **The weight of a multiset in one component** of a disjoint union of gases is its weight in the
gas of this component. -/
theorem clusterWeight_sigma_map (t : T) (Γ : Multiset (Q t)) :
    (sigma G).clusterWeight (Γ.map (Sigma.mk t)) = (G t).clusterWeight Γ :=
  IsPartnerOn.clusterWeight_map
    ⟨sigma_mk_injective.injOn, fun _ _ _ _ ↦ sigma_incompatible_mk G⟩ fun _ _ ↦ rfl

/-- A multiset in one component is a cluster of the disjoint union iff it is a cluster of this
component. -/
theorem isCluster_sigma_map_iff {t : T} {Γ : Multiset (Q t)} :
    (sigma G).IsCluster (Γ.map (Sigma.mk t)) ↔ (G t).IsCluster Γ :=
  (G t).isCluster_map_iff (sigma G) (Sigma.mk t) fun _ _ _ _ ↦ sigma_incompatible_mk G

variable {G} in
/-- **A cluster of a disjoint union lies in one component**, and it is a cluster there. -/
theorem IsCluster.exists_eq_map_sigmaMk {Γ : Multiset (Σ t, Q t)} (h : (sigma G).IsCluster Γ) :
    ∃ (t : T) (Γ' : Multiset (Q t)), (G t).IsCluster Γ' ∧ Γ = Γ'.map (Sigma.mk t) := by
  classical
  obtain ⟨⟨t, q⟩, hq⟩ := Multiset.exists_mem_of_ne_zero h.ne_zero
  -- the polymers outside the component of `q` are compatible with those in it
  have hmem : ∀ x ∈ Γ, x.1 = t := by
    by_contra! ⟨x, hx, hxt⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := h.2 _ _ (Multiset.filter_add_not (·.1 = t) Γ)
      (Multiset.ne_zero_iff_exists_mem.2 ⟨_, Multiset.mem_filter.2 ⟨hq, rfl⟩⟩)
      (Multiset.ne_zero_iff_exists_mem.2 ⟨_, Multiset.mem_filter.2 ⟨hx, hxt⟩⟩)
    exact (Multiset.mem_filter.1 hz).2
      ((fst_eq_of_sigma_incompatible hyz).symm.trans (Multiset.mem_filter.1 hy).2)
  have : CanLift (Σ t, Q t) (Q t) (Sigma.mk t) (·.1 = t) :=
    ⟨fun ⟨_, x⟩ h ↦ by subst h; exact ⟨x, rfl⟩⟩
  lift Γ to Multiset (Q t) using hmem
  exact ⟨t, Γ, (isCluster_sigma_map_iff G).1 h, rfl⟩

end CoreLean.WilsonLoop.HardCoreGas
