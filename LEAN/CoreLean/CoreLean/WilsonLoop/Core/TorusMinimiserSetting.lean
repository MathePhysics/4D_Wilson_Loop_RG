module

public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The minimal configurations of a torus do not depend on the numbers of the minimiser

The minimal configuration `U_{n+1}(e^{iB})` of the torus sequence (Core `def:polarisation`,
`torusMovedMinimiser`) is formed with the numbers `a^v_0`, `a^v_1`, `B₃`, `M₁`, `R₂` of
`thm:minimiser`, the block size and the separation of the sequence, and the log radius `r_G`, which
enters through the averages and through the mean transports of the axial gauge.  For unit fields `B`
near `0` none of them matters: the two minimal configurations are equal, not only gauge equivalent.

## Main statements

* `DomainSeq.MeanChains.isAxialGauge_mean_congr`: on the common domain of the averages and of the
  mean transports of two log radii, the axial gauges of the two mean rules are the same.
* `eventuallyEq_torusMovedMinimiser`: the minimal configurations of a torus for two settings have
  the same germ at `B = 0`.

## Implementation notes

The two minimisers lie in one orbit of `𝒢_𝐁` (`eventually_torus_stepBackgroundField_gauge`).  Both
are in the axial gauge of the mean rule of their own log radius, and both are regular with an
arbitrarily small constant, so that the two rules agree on them; in one orbit there is one field in
the axial gauge (`gauge_eq_self_of_isAxialGauge`, `lem:axial-representative`).

## References

* Core `thm:minimiser`(i), (ii), `def:axial-gauge`, `lem:axial-representative`,
  `def:polarisation`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {r r' : ℝ} {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'} {S : Scales}

omit [NeZero N] in
/-- **The axial gauges of the mean rules of two log radii agree** where the averages and the
transports along the chains are defined for both (Core `def:axial-gauge`): both are the axial
equations of the holomorphic averages, which do not contain the radius. -/
theorem DomainSeq.MeanChains.isAxialGauge_mean_congr {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {F : GField G S.size} (h : D.MeanChains hr F)
    (h' : D.MeanChains hr' F) :
    D.IsAxialGauge (TransportRule.mean S hr hG) hr F ↔
      D.IsAxialGauge (TransportRule.mean S hr' hG) hr' F :=
  h.isAxialGauge_iff_axialOnBlock.trans h'.isAxialGauge_iff_axialOnBlock.symm

open MinimiserConstants

variable {L : ℕ} {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
  {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']

/-- **Near the trivial layer data the backgrounds of two settings are equal** (Core
`thm:minimiser`(i), (ii), `lem:axial-representative`), for the mean rules of the two log radii. -/
theorem eventuallyEq_torus_stepBackgroundField {p : ℕ} {hp : p ≤ S.k}
    (H : K.IsMinimalOrbit hr hG) (H' : K'.IsMinimalOrbit hr' hG)
    (hK : K.Fits (DomainSeq.torus S e he R p hp))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' p hp)) :
    (fun W : GField G (S.cellNum p) ↦
      stepBackgroundField hr (DomainSeq.torus S e he R p hp) univ hG (TransportRule.mean S hr hG)
        K.a₀v K.a₁v (Data.ofLayer p W)) =ᶠ[𝓝 1]
    fun W ↦
      stepBackgroundField hr' (DomainSeq.torus S e' he' R' p hp) univ hG
        (TransportRule.mean S hr' hG) K'.a₀v K'.a₁v (Data.ofLayer p W) := by
  have hα : 0 < min K.a₀v K'.a₀v := lt_min K.a₀v_pos K'.a₀v_pos
  filter_upwards [eventually_torus_stepBackgroundField_gauge H H' hK hK'
      (TransportRule.mean S hr hG) (TransportRule.mean S hr' hG),
    H.eventually_torus_axialMinimiser hK (TransportRule.mean S hr hG) hα,
    H'.eventually_torus_axialMinimiser hK' (TransportRule.mean S hr' hG) hα] with W horb h h'
  obtain ⟨u, hu, hgauge⟩ := horb
  obtain ⟨hV, -, -⟩ := h
  obtain ⟨hV', -, hreg'⟩ := h'
  let D := DomainSeq.torus S e he R p hp
  -- the second field is regular on the first sequence, whose domains are the same
  have hreg : SupportField.restrict univ (stepBackgroundField hr'
      (DomainSeq.torus S e' he' R' p hp) univ hG (TransportRule.mean S hr' hG) K'.a₀v K'.a₁v
      (Data.ofLayer p W)) ∈ regularFields D univ hG (min K.a₀v K'.a₀v) := by
    rw [stepBackgroundField, SupportField.restrict_extend]
    exact hreg'
  have hax := isAxialGaugeOn_axialMinimiser (𝔱 := TransportRule.mean S hr hG) hK.two_mul_L_le
    DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ (H.minimalOrbit_univ hK)
    K.a₁v_pos.le hV
  have hax' := (isAxialGaugeOn_axialMinimiser (𝔱 := TransportRule.mean S hr' hG)
    hK'.two_mul_L_le DomainSeq.containsLayerBlocks_univ DomainSeq.containsΩOneBonds_univ
    (H'.minimalOrbit_univ hK') K'.a₁v_pos.le hV').of_Ω_subset (D' := D) fun _ ↦ subset_rfl
  have hc := D.meanChains_of_restrict_mem_regularFields (hr := hr) (subset_univ _) hα.le
    ((min_le_left _ _).trans hK.a₀v_le_regAvgSmallConst) hreg
  have hc' := D.meanChains_of_restrict_mem_regularFields (hr := hr') (subset_univ _) hα.le
    ((min_le_right _ _).trans hK'.a₀v_le_regAvgSmallConst) hreg
  have hax'' := (hc.isAxialGauge_mean_congr hc').2 hax'
  rw [hgauge] at hax'' ⊢
  exact (DomainSeq.gauge_eq_self_of_isAxialGauge hu hax hax'').symm

/-- **The minimal configurations `U_{n+1}(e^{iB})` of a torus have the same germ at `B = 0` in all
settings** (Core `def:polarisation`, `thm:minimiser`(i), (ii), `lem:axial-representative`): they
depend neither on the numbers of `thm:minimiser`, nor on the block size and the separation of the
torus sequence, nor on the log radius. -/
theorem eventuallyEq_torusMovedMinimiser {n : ℕ} {hn : n + 1 ≤ S.k}
    (H : K.IsMinimalOrbit hr hG) (H' : K'.IsMinimalOrbit hr' hG)
    (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn))
    (hK' : K'.Fits (DomainSeq.torus S e' he' R' (n + 1) hn)) :
    torusMovedMinimiser hr hG S e he R K.a₀v K.a₁v n hn =ᶠ[𝓝 0]
      torusMovedMinimiser hr' hG S e' he' R' K'.a₀v K'.a₁v n hn := by
  have hc : Continuous fun (B : Fin 4 × Site (S.cellNum (n + 1)) → GaugeGroup.LieSpace hG) μ x ↦
      GaugeGroup.LieSpace.expChart (B (μ, x)) := continuous_pi fun μ ↦ continuous_pi fun x ↦
    GaugeGroup.LieSpace.continuous_expChart.comp (continuous_apply (μ, x))
  have hW : Tendsto (fun (B : Fin 4 × Site (S.cellNum (n + 1)) → GaugeGroup.LieSpace hG) μ x ↦
      GaugeGroup.LieSpace.expChart (B (μ, x))) (𝓝 0) (𝓝 1) :=
    hc.tendsto' _ _ (by funext μ x; simp)
  filter_upwards [hW.eventually (eventuallyEq_torus_stepBackgroundField H H' hK hK')] with B hB
  rw [torusMovedMinimiser_eq, torusMovedMinimiser_eq, Data.expLayer_eq_ofLayer]
  exact congrArg GField.toConfig hB

end CoreLean.WilsonLoop
