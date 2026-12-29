module

public import CoreLean.WilsonLoop.Core.AxialTransport
public import CoreLean.WilsonLoop.Core.FreeMinimiserContinuity

/-!
# The plaquette test of a cube is continuous where the data are regular

The plaquette test `f_□(V_j)` of a cube (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:cube-minimiser`(ii), `eq:plaquette-test`; `CoreLean.WilsonLoop.cubeTest`) is, where the data
`V_□ = M^i(Q^{s*}_j V_j)` of the cube are regular, the plaquette value `φ(U)` of a minimal
configuration `U` (`cubeTest_eq_of_isMinimal`).  Under the hypotheses of `thm:minimiser` the
minimiser is unique up to the gauge transformations of `𝒢_𝐁`, under which `φ` does not change, so
that `φ(U)` is a continuous function of the data where they are regular
(`continuousOn_comp_axialMinimiser`); the data are continuous in `V_j`
(`continuous_cubeData_of_le`).  So the test is continuous on the fields with regular data of the
cube, and at every field whose data are regular with a smaller constant, near which the data stay
regular (`IsRegularData.eventually_nhds_cubeData`).  This is the continuity which the Core uses
when it says that the minimisers are "continuous functions of the data where they are defined"
(the proof of `lem:step-term`).

## Main statements

* `CoreLean.WilsonLoop.continuousOn_cubeTest`: the plaquette test is continuous on the fields with
  regular data of the cube.
* `CoreLean.WilsonLoop.continuousAt_cubeTest`: it is continuous at every field whose data are
  regular with a constant smaller than `a^v_1`.

## References

* Core, `def:cube-minimiser`(ii), `eq:plaquette-test`, `thm:minimiser`, `def:regular-data`,
  `lem:step-term`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ}
  {hj : j ≤ C.k} {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- **The plaquette test of a cube is continuous on the fields with regular data** (Core,
`def:cube-minimiser`(ii), `eq:plaquette-test`, `thm:minimiser`; the proof of `lem:step-term`), under
the hypotheses `DomainSeq.MinimiserHyp` of `thm:minimiser` for the problem of the cube: there
`f_□(V_j) = φ(U)` at the minimiser `U` of the data of the cube in the axial gauge
(`cubeTest_eq_of_isMinimal`), and `φ` is a continuous function of the field invariant under `𝒢_𝐁`
(`continuous_cubeTestValue`, `cubeTestValue_gauge`), so that `φ(U)` is continuous in the data where
they are regular (`continuousOn_comp_axialMinimiser`), which are continuous in `V_j`. -/
theorem continuousOn_cubeTest
    (H : (cubeSeq C eMc M₁ heMc j hj c).MinimiserHyp hr (cubeSupport C j hj c 4) hG a₀v a₁v B₃) :
    ContinuousOn (cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v)
      {V | IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V} := by
  -- The test does not depend on the transport rule; the axial one is taken for definiteness.
  let 𝔱 := TransportRule.ax G C.toScales
  refine (continuousOn_comp_axialMinimiser (𝔱 := 𝔱) H (cubeSeq_Ω_succ C eMc M₁ heMc j hj c)
    (fun _ hi ↦ continuous_cubeData_of_le C hr hj hi) (continuous_cubeTestValue C j hj c)
    fun u _ U ↦ cubeTestValue_gauge C j hj c U u).congr fun V hV ↦ ?_
  exact cubeTest_eq_of_isMinimal H.minimalOrbit H.a₁v_nonneg hV
    (constraintSet_subset_avgDomainOn H.two_mul_L_le H.containsLayerBlocks H.a₀v_nonneg H.a₀v_le _)
    (H.isMinimal_axialMinimiser 𝔱 hV)

/-- **The plaquette test of a cube is continuous at a field whose data are regular with a constant
`ε₀ < a^v_1`** (Core, `def:cube-minimiser`(ii), `thm:minimiser`), under the hypotheses of
`thm:minimiser` for the problem of the cube: the fields near it have regular data
(`IsRegularData.eventually_nhds_cubeData`), on which the test is continuous
(`continuousOn_cubeTest`). -/
theorem continuousAt_cubeTest
    (H : (cubeSeq C eMc M₁ heMc j hj c).MinimiserHyp hr (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    {V : GField G (C.cellNum j)} {ε₀ : ℝ}
    (hV : IsRegularData hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4)
      (cubeData C hr j hj V) ε₀) (hε : ε₀ < a₁v) :
    ContinuousAt (cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v) V :=
  (continuousOn_cubeTest H).continuousAt
    (hV.eventually_nhds_cubeData (cubeSeq_Ω_succ C eMc M₁ heMc j hj c) hε)

end WilsonLoop

end CoreLean
