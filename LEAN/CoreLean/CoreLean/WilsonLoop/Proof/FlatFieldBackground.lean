module

public import CoreLean.WilsonLoop.Proof.BackgroundAverages
public import CoreLean.WilsonLoop.Proof.FlatSum
import CoreLean.WilsonLoop.Core.StageCascadeContinuity
import CoreLean.WilsonLoop.Core.StepBlockData
import CoreLean.WilsonLoop.Core.TorusBackgroundRegion
import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The background of a flat term near the trivial block field — [WL] `lem:flat-values`

A flat term of `ϱ^h_n`, one with the label of `ℓ₀`, has a field over every block field `V_n`
(`Density.flatField`). Its background `U_n(V_n)` is the minimal configuration of the torus in the
axial gauge for `V_n`. The reference data of [WL] `lem:flat-values` are those at `V_n = 1`. There
the background is trivial, and it is continuous in the block field.

## Main statements

* `HistoryTests.MinimiserSetting.backgroundField_one`: the background of a label at the trivial
  data is trivial.
* `HistoryTests.MinimiserSetting.continuousAt_backgroundField_ofLayer`: the background of a label
  without large-field regions is continuous at the trivial field in the datum of its order.
* `ParameterConstants.ChainRunSetting.backgroundField_flatField_one`: the background of a flat term
  of a chain run over the trivial block field is trivial.
* `ParameterConstants.ChainRunSetting.continuousAt_backgroundField_flatField`: the background of a
  flat term of a chain run is continuous in the block field at the trivial one.

## Implementation notes

* The statements about a chain run hold at every order `n ≤ k`. At the order `0` the background is
  the block field itself. At the orders `n ≥ 1` the two statements about labels apply.
* No test function or integrand enters: the fields need not lie in the support of the term.
* A flat label reads the datum of its order only, so the data of the term can be replaced by
  `Data.ofLayer n V`. Hence no continuity of `V ↦ flatField i V` is needed.

## References

* [WL] `lem:background-averages`, `sec:reference-gas`, `lem:flat-values`.
* Core `thm:minimiser`, `thm:background-field`(iii), `lem:axial-representative`, `def:density`.
-/

public section

open Filter Finset

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The background of a label at and near the trivial data -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- The data with one datum `V` at the layer `j` depend continuously on `V`. -/
theorem Data.continuous_ofLayer {S : Scales} (j : ℕ) :
    Continuous (Data.ofLayer (G := G) (S := S) j) :=
  continuous_mulSingle (A := fun j ↦ GField G (S.cellNum j)) j

namespace HistoryTests.MinimiserSetting

variable {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n}

/-- **The background of a label at an order `n ≥ 1` is the minimal configuration in the axial
gauge** (Core `lem:axial-representative`, `thm:minimiser`), continued by the datum `V₀`, in the
setting of `thm:minimiser`. -/
theorem backgroundField_eq_stepBackgroundField (hS : H.MinimiserSetting K hr hG eMc) (hn : n ≠ 0)
    (V : Data G C.toScales) :
    ℓ.backgroundField H.cubeTest H.𝔱 V =
      stepBackgroundField H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus H.cubeTest.hG H.𝔱
        H.cubeTest.a₀v H.cubeTest.a₁v V := by
  have h := (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
  rw [Label.backgroundField_eq, Label.background_of_ord_ne_zero _ _ hn,
    h.measurableAxialMinimiser_eq, stepBackgroundField]

/-- **The background of a label at the trivial data is trivial** ([WL] `sec:reference-gas`; Core
`thm:minimiser`(ii)), for the mean transports. -/
theorem backgroundField_one (hS : H.MinimiserSetting K hr hG eMc) (hm : H.UsesMeanTransports)
    (hn : n ≠ 0) : ℓ.backgroundField H.cubeTest H.𝔱 1 = 1 := by
  have h := (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
  rw [hS.backgroundField_eq_stepBackgroundField hn]
  exact stepBackgroundField_one h.two_mul_L_le h.containsLayerBlocks h.containsΩOneBonds
    h.minimalOrbit h.a₀v_nonneg h.a₁v_nonneg
    (hm.transport_eq ▸ TransportRule.mean_transportsOne _ _)

/-- **The background of a label without large-field regions is continuous at the trivial field in
the datum of its order** (Core `thm:background-field`(iii)), for the mean transports: data near the
trivial ones are regular, and the minimiser is continuous on regular data. -/
theorem continuousAt_backgroundField_ofLayer [ConnectedSpace G.carrier]
    (hS : H.MinimiserSetting K hr hG eMc) (hm : H.UsesMeanTransports) (hn : n ≠ 0)
    (hℓ : ℓ.NoLargeFields) :
    ContinuousAt (fun V : GField G (C.cellNum n) ↦
      ℓ.backgroundField H.cubeTest H.𝔱 (Data.ofLayer n V)) 1 := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  have hU := continuousOn_axialMinimiser_of_minimiserSetting hS hm hS.eMc_le_eM ℓ.toDomainSeq W
    (p := n) (ℓ.Ω_of_lt _ n.lt_succ_self) (d := id) fun i _ ↦ continuous_apply i
  have hreg : ∀ᶠ V : GField G (C.cellNum n) in 𝓝 1, IsRegularData H.cubeTest.hr ℓ.toDomainSeq
      W.sites (Data.ofLayer n V) K.a₁v := by
    rw [hW, hℓ.supportPlus_eq_univ, hℓ.toDomainSeq_eq_torus]
    exact DomainSeq.eventually_isRegularData_torus_ofLayer_one H.cubeTest.hr K.a₁v_pos
  simp only [hS.backgroundField_eq_stepBackgroundField hn, ← hW]
  exact ((continuousOn_stepBackgroundField hU).comp (Data.continuous_ofLayer n).continuousOn
    fun _ h ↦ h).continuousAt hreg

end HistoryTests.MinimiserSetting

/-! ### The flat terms of a chain run -/

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [ConnectedSpace G.carrier] {PC : ParameterConstants L}
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} {n : ℕ} {hn : n ≤ Z.k}

omit [ConnectedSpace G.carrier] in
/-- **The background of a flat term over a block field `V` is that of its label at the data with
the datum `V` at the order of the term** (Core `def:density`(i)), at the orders `n ≥ 1`: the
background is axial, and a flat label reads the datum of its order only. -/
theorem backgroundField_flatField_eq (h1 : 1 ≤ n) (i : (Z.density n hn).FlatIndex hn)
    (V : GField G (Z.setting.cubeSystem.cellNum n)) :
    ((Z.density n hn).term i).backgroundField ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
      ((Z.density n hn).term i).label.backgroundField Z.runData.c.cubeTest Z.runData.c.𝔱
        (Data.ofLayer n V) := by
  have hℓ : ((Z.density n hn).term i).label.NoLargeFields := Label.noLargeFields_iff_eq_top.2 i.2
  have hax : ((Z.density n hn).term i).HasAxialBackground Z.runData.c Z.runData.c.𝔱 :=
    Z.runData.hasAxialBackground_term_run _ _ n hn i.1
  have hdata (x) : ((Z.density n hn).term i).data x n = ((Z.density n hn).term i).toBlock x :=
    (Z.runData.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) n hn i.1).data_self x
  rw [CoreTerm.backgroundField_eq, hax h1, ← Label.backgroundField_eq]
  refine Label.backgroundField_congr_of_univ _ _ (hℓ.eqOnLayers ?_)
  rw [Data.ofLayer_same, hdata]
  exact (Z.density n hn).toBlock_flatField hn _ i V

omit [ConnectedSpace G.carrier] in
/-- **The background of a flat term of `ϱ₀` is the block field**, read on the fine lattice (Core
`def:density`(i)). -/
theorem backgroundField_flatField_zero {h0 : 0 ≤ Z.k} (i : (Z.density 0 h0).FlatIndex h0)
    (V : GField G (Z.setting.cubeSystem.cellNum 0)) :
    ((Z.density 0 h0).term i).backgroundField ((Z.density 0 h0).flatField h0
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x 0 h0) i V) =
      V.cast Z.setting.cubeSystem.cellNum_zero := by
  have hV := (Z.density 0 h0).toBlock_flatField h0
    (Z.setting.historyForm Z.runData Z.run.β Z.run.x 0 h0) i V
  conv_rhs => rw [← hV]
  exact Density.backgroundField_initialTerm _ _

omit [ConnectedSpace G.carrier] in
/-- **The background of a flat term over the trivial block field is trivial** ([WL]
`lem:flat-values`, the reference data at `V_n = 1`; `sec:reference-gas`), at every order `n ≤ k` of
a chain run. -/
theorem backgroundField_flatField_one (i : (Z.density n hn).FlatIndex hn) :
    ((Z.density n hn).term i).backgroundField ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · rw [backgroundField_flatField_zero, GField.cast_one]
  · have h := Z.isStepNumbers 0 (h1.trans_le hn)
    rw [backgroundField_flatField_eq h1, Data.ofLayer_one]
    exact h.minimiserSetting.backgroundField_one h.usesMeanTransports h1.ne'

/-- **The background of a flat term is continuous in the block field at the trivial one** (Core
`thm:background-field`(iii), at the reference data of [WL] `lem:flat-values`), at every order
`n ≤ k` of a chain run. -/
theorem continuousAt_backgroundField_flatField (i : (Z.density n hn).FlatIndex hn) :
    ContinuousAt (fun V ↦ ((Z.density n hn).term i).backgroundField
      ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp only [backgroundField_flatField_zero]
    exact (GField.continuous_cast _).continuousAt
  · have h := Z.isStepNumbers 0 (h1.trans_le hn)
    simp only [backgroundField_flatField_eq h1]
    exact h.minimiserSetting.continuousAt_backgroundField_ofLayer h.usesMeanTransports h1.ne'
      (Label.noLargeFields_iff_eq_top.2 i.2)

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
