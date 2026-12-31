module

public import CoreLean.WilsonLoop.Core.TorusBackgroundRegion
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The minimal configurations of a torus do not depend on the numbers of the minimiser

The minimal configuration `U_{n+1}(e^{iB})` of the torus sequence (Core `def:polarisation`,
`torusMovedMinimiser`) is formed with the numbers `a^v_0`, `a^v_1`, `B₃`, `M₁`, `R₂` of
`thm:minimiser`, the block size and the separation of the sequence, and the log radius `r_G`, which
enters through the averages and through the mean transports of the axial gauge.  For unit fields `B`
near `0` none of them matters: the two minimal configurations are equal, not only gauge equivalent.

## Main statements

* `eventuallyEq_torus_stepBackgroundField`: the backgrounds of a torus for two settings have the
  same germ at the trivial data.
* `eventuallyEq_torusMovedMinimiser`: the minimal configurations of a torus for two settings have
  the same germ at `B = 0`.

## Implementation notes

Near the trivial data the layer data are regular with a common bound of the two sets of numbers
(`MinimiserConstants.exists_isCommonBound`), and there the two backgrounds are equal
(`torus_stepBackgroundField_eq_of_isRegularData`, `Core/TorusBackgroundRegion.lean`): they lie in
one orbit of `𝒢_𝐁`, both are in the axial gauge of the mean rule of their own log radius and
regular enough for the two rules to agree on them, and an orbit has one field in the axial gauge
(`lem:axial-representative`).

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
  obtain ⟨ε, hε, hKK⟩ := exists_isCommonBound K K'
  exact (DomainSeq.eventually_isRegularData_torus_ofLayer_one hr hε).mono fun W hW ↦
    torus_stepBackgroundField_eq_of_isRegularData H H' hK hK' hKK hW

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
