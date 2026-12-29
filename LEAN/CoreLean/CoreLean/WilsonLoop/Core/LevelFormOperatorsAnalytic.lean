module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LevelStarGammaAnalytic

/-!
# Real analyticity of the bare operators of the unit lattice

Core `thm:unit-lattice`(iii), `def:unit-form`(ii), `eq:unit-form`, Supplement `S-sec:symbols`.
At every level of every torus we vary the fine configuration through `1` and take the current
of that configuration. The operators `G₁` and `H₁` of this pair are analytic on the whole space
of forms. No restriction to a Bloch coset or regularisation of the gauge parameter is needed.

## Main statements

* `expField_cast_zero`, `analyticFamilyAt_expField_cast` and `isGField_expField_cast` give the
  value at zero, analyticity and membership in `G` of the chart on the fine lattice of the torus.
* `analyticAt_levelUnitDataAt_expField` transfers analyticity to the chart. For operators this gives
  `analyticAt_bareMapFamily_of_analyticAt_levelUnitData`.
* `analyticAt_bareMapFamily_unitFormBlock` and `analyticAt_bareMapFamily_unitFormCurrent`
  give real analyticity at `0` of the operators of the first two terms along `z ↦ e^{iz}`.
* `analyticAt_bareMapFamily_lieFormProj` gives the same result for `C` on any bond set.

## Implementation notes

The form operators are determined by their matrix elements
(`analyticAt_bareMapFamily_levelReFormOperatorAt`). The map `C` is read on functions supported
on any bond set by extending by zero and compressing to Lie algebra values.

## References

* Core `def:landau-operators`(iv), `def:unit-average`(iii), `lem:unit-average-bond`(i),
  `eq:unit-form`, `thm:unit-lattice`(iii).
* Supplement `S-sec:symbols`, `S-prop:current-terms`(c).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- The exponential chart on the torus sends zero to the trivial configuration
(Core `thm:unit-lattice`(iii)). -/
theorem expField_cast_zero :
    (expField G.lieInput_of_compactSpace 1 0).toConfig.cast (P.chainScales n m).size_eq_nn.symm =
      1 := by
  rw [expField_zero, GField.toConfig_one, Config.cast_one]

/-- The exponential chart on the torus is analytic at zero (Core `thm:unit-lattice`(iii)). -/
theorem analyticFamilyAt_expField_cast :
    Config.AnalyticFamilyAt (fun z ↦ (expField G.lieInput_of_compactSpace 1 z).toConfig.cast
      (P.chainScales n m).size_eq_nn.symm) 0 :=
  (analyticFamilyAt_expField G.lieInput_of_compactSpace 1 0).cast _

/-- The exponential chart takes values in `G` on the whole field space
(Core `thm:unit-lattice`(iii)). -/
theorem isGField_expField_cast
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LatticeKappa.IsGField G ((expField G.lieInput_of_compactSpace 1 z).toConfig.cast
      (P.chainScales n m).size_eq_nn.symm) :=
  (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)

/-- **Pass from analytic families of configurations to the exponential chart** (Core
`thm:unit-lattice`(iii)). On the torus the chart is still analytic after the change of size
index in `levelUnitDataAt_eq`, and takes the value `1` at `0`. -/
theorem analyticAt_levelUnitDataAt_expField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : UnitFormData N (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) → F)
    (hf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
      {U : E → Config N (P.chainScales n m).size}, Config.AnalyticFamilyAt U p₀ → U p₀ = 1 →
      AnalyticAt ℝ (fun p ↦ f (P.levelUnitData n m j hj (U p))) p₀) :
    AnalyticAt ℝ (fun z ↦ f (P.levelUnitDataAt n m j hj
      (expField G.lieInput_of_compactSpace 1 z).toConfig)) 0 := by
  simp only [levelUnitDataAt_eq]
  exact hf (P.analyticFamilyAt_expField_cast n m) (P.expField_cast_zero n m)

/-- **An analytic family of forms at the trivial configuration gives an analytic bare
operator** (Core `thm:unit-lattice`(iii)). Read the fine configurations of the exponential chart
on the torus, then pass from values of the form to its operator. -/
theorem analyticAt_bareMapFamily_of_analyticAt_levelUnitData {β : UnitFormData.FormFamily N}
    (hβ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
      {U : E → Config N (P.chainScales n m).size}, Config.AnalyticFamilyAt U p₀ → U p₀ = 1 →
      ∀ B B', AnalyticAt ℝ (fun p ↦ β (P.levelUnitData n m j hj (U p)) B B') p₀) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt β n m j hj)) 0 := by
  refine P.analyticAt_bareMapFamily_levelReFormOperatorAt n m j hj fun B B' ↦ ?_
  exact P.analyticAt_levelUnitDataAt_expField n m j hj (fun d ↦ β d B B') fun hU h1 ↦
    hβ hU h1 B B'

/-- **The bare operator of the block term is analytic at zero** (Core `eq:unit-form`,
`thm:unit-lattice`(iii)). -/
theorem analyticAt_bareMapFamily_unitFormBlock :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj)) 0 :=
  P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j hj fun hU h1 ↦
    analyticAt_unitFormBlock_levelUnitData hj hU h1

/-- **The bare operator of the current term is analytic at zero** (Core `eq:unit-form`,
`thm:unit-lattice`(iii)). -/
theorem analyticAt_bareMapFamily_unitFormCurrent :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace
      (P.levelReFormOperatorAt (unitFormCurrent G.lieInput_of_compactSpace) n m j hj)) 0 :=
  P.analyticAt_bareMapFamily_of_analyticAt_levelUnitData n m j hj fun hU h1 ↦
    analyticAt_unitFormCurrent_levelUnitData hj hU h1

/-- **The bare map `C` on any bond set is analytic at zero** (Core `def:unit-average`(iii),
`lem:unit-average-bond`(i), `thm:unit-lattice`(iii)). -/
theorem analyticAt_bareMapFamily_lieFormProj (T : Finset (Fin 4 × Site (P.levelFineSize n m j))) :
    AnalyticAt ℝ (bareMapFamily G.lieInput_of_compactSpace fun V : Config N (P.levelSize n m 0) ↦
      lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj V).proj T) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  refine P.analyticAt_levelUnitDataAt_expField n m j hj
    (fun d ↦ lieFormProj G.lieInput_of_compactSpace d.proj T f) fun hU h1 ↦ ?_
  exact analyticAt_lieFormProj_levelUnitData hj hU h1 T f

end CoreLean.WilsonLoop.ZeroCouplingSetting
