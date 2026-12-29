module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The configurations of a component under the groups of the stages

The transformations `ũ` of the group `𝒢_j` of a stage carry the configurations `𝒦_X` of a small and old component `X` (Core, `def:component-factor`) to those at the transformed data, and keep the
action of every region (Core, the proof of `lem:untreated-factor`, step (4)).

* `Label.IsSmallOld.gauge_mem_componentConfigs`: `U^ũ ∈ 𝒦_X(V^ũ)` for `U ∈ 𝒦_X(V)`.
* `regionAction_gauge`: the action of a region is gauge invariant.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- The action of a region is gauge invariant. -/
theorem regionAction_gauge {n : ℕ} [NeZero n] {G : GaugeGroup N} (w : Site n → ℝ) (Q : Finset (Site n × Fin 4 × Fin 4)) (U : GField G n) (u : Site n → G.carrier) :
    regionAction w Q (U.gauge u).toConfig = regionAction w Q U.toConfig := by
  rw [regionAction, regionAction, GField.toConfig_gauge, plaquetteAction_gauge]

namespace Label.IsSmallOld

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier] {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The transformations of the groups of the stages carry `𝒦_X` to the set at the transformed data.** The transformation `ũ` is constant on the blocks of `T^{(j)}`, and it is `1` on `Ω_{j+1}` and off `X`; so it is
constant on the blocks of every sequence which agrees with the label near `X`, and keeps the axial gauge. -/
theorem gauge_mem_componentConfigs (hX : ℓ.IsSmallOld P X) {c : DensityConstants C G} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {V : Data G C.toScales} {U : GField G C.size}
    (hU : U ∈ ℓ.componentConfigs X c heM₁ a V) {j : ℕ} (hj : j < n) (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    U.gauge (ℓ.stageBlockGauge P X j hj u) ∈ ℓ.componentConfigs X c heM₁ a (ℓ.stageGaugeTransform P X j hj u V) := by
  obtain ⟨e, he, D, W, V', U', hMc, hW, hD, hreg, hdat, hmin, hax, rfl⟩ := hU
  set v := ℓ.stageBlockGauge P X j hj u with hv
  refine ⟨e, he, D, W, V'.gauge v, U'.gauge v, hMc, hW, hD, (isRegularData_gauge_iff _ _ _ _ _ _).2 hreg, fun k hk b hb ↦ ?_, (isMinimal_gauge_iff _ _ _ _ _ _ _ _).2 hmin, ?_, ?_⟩
  · have h1 := hdat k hk b hb
    rw [stageGaugeTransform, Data.gauge_apply_of_le _ _ (hk.trans ℓ.ord_le), Data.gauge_apply_of_le _ _ (hk.trans ℓ.ord_le)]
    simp only [GField.gauge, h1]
    rfl
  · rw [DomainSeq.IsAxialGaugeOn, Data.background_gauge, SupportField.extend_gauge]
    -- `ũ` is constant on the blocks of the sequence
    have key : ∀ (x : Site C.size) (m : ℕ) (hm : m ≤ C.k), x ∈ D.Ω m → v ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) = v x := fun x m hm hx ↦ by
      rcases le_or_gt m j with h | h
      · exact stageBlockGauge_centre_cubeOf _ h u x
      · refine (stageBlockGauge_centre_of_lt u h _ _).trans (Eq.symm ?_)
        by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
        · have h1 : x ∈ ℓ.Ω m ∩ ℓ.componentNbhd X 1 := by
            have h2 := mem_inter.2 ⟨hx, ℓ.unionSites_subset_componentNbhd X (k := 1) hxX⟩
            rwa [hD m] at h2
          exact stageBlockGauge_eq_one_of_mem_Ω u (ℓ.toDomainSeq.Ω_anti h (mem_inter.1 h1).1)
        · exact hX.stageBlockGauge_eq_one_of_notMem_unionSites u hxX
    refine hax.gauge fun x m hm ↦ ?_
    have hx : x ∈ D.Ω (m + 1) := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (m + 1)).2 hm)
    exact (key x (m + 1) _ hx).trans (key x m _ (D.Ω_anti m.le_succ hx)).symm
  · rw [Data.background_gauge, SupportField.extend_gauge]

end Label.IsSmallOld

end CoreLean.WilsonLoop

end

end
