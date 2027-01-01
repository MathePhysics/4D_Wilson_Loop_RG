module

public import CoreLean.WilsonLoop.Proof.StageAverageExcess
public import CoreLean.WilsonLoop.Proof.StageGaugeCoupling
import CoreLean.WilsonLoop.Proof.StageGaugeDensityComparison

/-!
# Excess of a gauge average under the coupling of two stages

The proof of Supplement `eq:excess-tests` separates the change of the normalised gauge density
from the displacement of the tests. At one stage, write
`D = m ε² |1 / g_B² - 1 / g_A²|`, where `m` counts the gauge sites of run A. For `D ≤ 1` the
density change costs at most `2 D (1 - θ̄_A)` in the one-sided comparison of the averages.

## The failure probability and the shell

Write `g_A, g_B` for the densities in the common variables and `ψ_A, ψ_B` for the test factors.
Since both densities integrate to one,
`θ̄_B - θ̄_A = ∫ g_B (ψ_B - ψ_A) + ∫ (g_A - g_B) (1 - ψ_A)`.
In the second integral the pointwise density estimate leaves `∫ g_A (1 - ψ_A) = 1 - θ̄_A`.

In the first integral the soft displacement is integrated against a probability density.
Where the assumed field comparison holds, B passes the sharp test and A fails it with
positive soft factor, the A peak is at least `δ'` and at most the B peak plus `12 d`.
The shell is integrated against `g_A` using `g_B ≤ (1 + 2 D) g_A`. The bound keeps both
endpoints of the shell, even when `d = 0`.

## Main statements

* `Label.abs_stageGaugeFixing_sub_le_of_coupling` bounds the density change at every gauge
  transformation of A, using the coupled transformation of B.
* `Label.IsSmallOld.posPart_stageGaugeAverage_sub_le_of_coupling` bounds the excess of B over A.
  Besides the density cost, the bound contains the soft displacement and an integral on the
  closed shell of the largest logarithm of A.

## Implementation notes

We pull both averages back to the product Haar measure of A. The first map is the identity
and the second is `Label.stageGaugeCoupling`. The two gauge fixings then read equal transports.
The density estimate therefore needs no comparison of the original fields.

In the product estimate `Label.IsSmallOld.posPart_operationAverageProduct_sub_le`, the coefficient
of the failure probability is `2 D`. The soft term and the shell term, including the multiplier
`1 + 2 D`, together give the additive error at this stage.

The estimate concerns a single stage at fixed data. It leaves the volume estimate of the
shell and the integration over the other variables in Supplement `eq:excess-tests` to the
comparison of the full product. For large `D` the source uses Core `lem:untreated-factor`
separately.

## References

* Supplement, `lem:matched-terms`, `eq:stage-shift`, `eq:excess-tests`,
  `prop:two-run-density-operation`, `prop:two-run-stopping`.
* [WL], `lem:shared-parameters`, `thm:lf-comparison`.
* Core, `eq:preparatory-gauge`, `lem:gauge-fixing`, `lem:stage-invariance`.
-/

public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {CA CB : CubeSystem} {nA nB : ℕ} {ℓA : Label CA nA} {ℓB : Label CB nB}

section GaugeFixing

variable {PA PB : OperationParams}
  {XA : Finset (CA.pi nA ℓA.ord_le).Idx} {XB : Finset (CB.pi nB ℓB.ord_le).Idx}
  {i j : ℕ} {hi : i < nA} {hj : j < nB}
  (𝔫A : StageNumbers CA G) (𝔫B : StageNumbers CB G)
  (V : Data G CA.toScales) (W : Data G CB.toScales)
  (e : ℓA.stageGaugeSites PA XA i hi ≃ ℓB.stageGaugeSites PB XB j hj)

/-- The normalised gauge densities at coupled transformations (Supplement, proof of
`eq:excess-tests`, Core `eq:preparatory-gauge`). With a matching of the gauge sites and equal
positive widths, the absolute change is at most `2 D` times the density of A when `D ≤ 1`.
The site matching and width agreement are assumed here (expected from Supplement
`lem:matched-terms` and [WL] `lem:shared-parameters`, respectively). -/
theorem abs_stageGaugeFixing_sub_le_of_coupling
    (u : ℓA.stageGaugeSites PA XA i hi → G.carrier)
    (hεA : 0 < (𝔫A.ε i).toReal) (hε : (𝔫B.ε j).toReal = (𝔫A.ε i).toReal)
    {D : ℝ} (hD : D = (#(ℓA.stageGaugeSites PA XA i hi) : ℝ) * (𝔫A.ε i).toReal ^ 2 *
      |1 / 𝔫B.g j ^ 2 - 1 / 𝔫A.g i ^ 2|) (hD₁ : D ≤ 1) :
    |ℓB.stageGaugeFixing PB XB 𝔫B j hj
        (ℓB.stageGaugeTransform PB XB j hj (stageGaugeCoupling 𝔫A.𝔱 𝔫B.𝔱 V W e u) W) -
      ℓA.stageGaugeFixing PA XA 𝔫A i hi (ℓA.stageGaugeTransform PA XA i hi u V)| ≤
      2 * D * ℓA.stageGaugeFixing PA XA 𝔫A i hi (ℓA.stageGaugeTransform PA XA i hi u V) :=
  abs_stageGaugeFixing_sub_le e (transport_stageGaugeCoupling 𝔫A.𝔱 𝔫B.𝔱 V W e u)
    hε hεA hD hD₁

end GaugeFixing

namespace IsSmallOld

variable {PA PB : ROperationParams}
  {XA : Finset (CA.pi nA ℓA.ord_le).Idx} {XB : Finset (CB.pi nB ℓB.ord_le).Idx}
  (hXA : ℓA.IsSmallOld PA.toOperationParams XA) (hXB : ℓB.IsSmallOld PB.toOperationParams XB)
  (hLA : 28 ≤ CA.L) (hLB : 28 ≤ CB.L)
  (𝔫A : StageNumbers CA G) (𝔫B : StageNumbers CB G)
  (i j : ℕ) (hi : PA.oldOrder nA + i < nA) (hj : PB.oldOrder nB + j < nB)
  (V : Data G CA.toScales) (W : Data G CB.toScales)
  (A : Form1 N (CA.cellNum (PA.oldOrder nA + i))) (B : Form1 N (CB.cellNum (PB.oldOrder nB + j)))
  (e : ℓA.stageGaugeSites PA.toOperationParams XA (PA.oldOrder nA + i) hi ≃
    ℓB.stageGaugeSites PB.toOperationParams XB (PB.oldOrder nB + j) hj)
  (d D : ℝ)

local notation "ia" => (PA.oldOrder nA + i)
local notation "ib" => (PB.oldOrder nB + j)

/-- The data of A transformed by its own gauge variable. -/
local notation "orbA[" u "]" => ℓA.stageGaugeTransform PA.toOperationParams XA ia hi u V

/-- The data of B transformed by the gauge variable coupled to that of A. -/
local notation "orbB[" u "]" => ℓB.stageGaugeTransform PB.toOperationParams XB ib hj
  (stageGaugeCoupling 𝔫A.𝔱 𝔫B.𝔱 V W e u) W

local notation "θA" => hXA.stageGaugeAverage hLA 𝔫A i hi V A
local notation "θB" => hXB.stageGaugeAverage hLB 𝔫B j hj W B

/-- The one-stage excess estimate for Supplement `eq:excess-tests`, for `D ≤ 1`,
`0 < δ' ≤ 1/5` and `0 < κ_s ≤ 1/4`. The density change costs at most `2 D (1 - θ̄_A)`.
A field discrepancy `d` costs `d / (2 δ' κ_s)` for the soft test and `1 + 2 D` times the A mass
of the shell `[δ', δ' + 12 d]` where the soft factor of A is positive.

The site matching and outer test order are assumed here (expected from Supplement
`lem:matched-terms`), as are the common parameters (expected from [WL] `lem:shared-parameters`).

Regularity in A is assumed here (the regularity margin is expected from Core
`prop:operation-failures`, as cited in the paragraph on the displacement of the tests in the
Supplement). The comparison of the fields and their references is also assumed here (expected
from the displacement argument for `eq:excess-tests` and `eq:stage-shift`). Both assumptions are
required almost everywhere on the set where the density of B is positive, its deviation test is
nonzero and its sharp test passes. The reverse excess uses the same bound with the two runs
exchanged, given the corresponding hypotheses. -/
theorem posPart_stageGaugeAverage_sub_le_of_coupling
    (hεA : 0 < (𝔫A.ε ia).toReal) (hε : (𝔫B.ε ib).toReal = (𝔫A.ε ia).toReal)
    (hδ : PB.δ' ib = PA.δ' ia) (hδ' : PA.δ' ia ≤ 1 / 5)
    (hκ : 0 < 𝔫A.κs) (hκ' : 𝔫A.κs ≤ 1 / 4) (hκs : 𝔫B.κs = 𝔫A.κs) (hd : 0 ≤ d)
    (hD : D = (#(ℓA.stageGaugeSites PA.toOperationParams XA ia hi) : ℝ) *
      (𝔫A.ε ia).toReal ^ 2 * |1 / 𝔫B.g ib ^ 2 - 1 / 𝔫A.g ia ^ 2|)
    (hD₁ : D ≤ 1)
    (hout : ℓB.stageOuterTest XB 𝔫B ib hj B ≤ ℓA.stageOuterTest XA 𝔫A ia hi A)
    (hfields : ∀ᵐ u ∂(Measure.pi fun _ ↦ haar G),
      0 < ℓB.stageGaugeFixing PB.toOperationParams XB 𝔫B ib hj orbB[u] →
      hXB.stageDeviationTest hLB 𝔫B j hj orbB[u] ≠ 0 →
      hXB.stageLogPeak hLB 𝔫B j hj orbB[u] < PB.δ' ib →
      hXA.IsStageRegular hLA 𝔫A (i + 1)
          (ℓA.stageNext PA.toOperationParams XA 𝔫A.cubeTest.hr ia hi orbA[u]) ∧
        StageFieldsWithin hXA hLA 𝔫A i hi orbA[u] hXB hLB 𝔫B j hj orbB[u] d) :
    (θB - θA)⁺ ≤
      2 * D * (1 - θA) + d / (2 * PA.δ' ia * 𝔫A.κs) +
        (1 + 2 * D) * ∫ u in {u | 0 < hXA.stageSoftFactor hLA 𝔫A i hi orbA[u] A ∧
            hXA.stageLogPeak hLA 𝔫A i hi orbA[u] ∈ Set.Icc (PA.δ' ia) (PA.δ' ia + 12 * d)},
          ℓA.stageGaugeFixing PA.toOperationParams XA 𝔫A ia hi orbA[u]
            ∂(Measure.pi fun _ ↦ haar G) := by
  have hεB : 0 < (𝔫B.ε ib).toReal := hεA.trans_eq hε.symm
  simp only [Set.mem_Icc]
  refine posPart_stageGaugeAverage_sub_le_of_fieldsWithin hXA hLA 𝔫A i hi V A hXB hLB 𝔫B j hj W B
    (D := 2 * D) (MeasurePreserving.id _) (measurePreserving_stageGaugeCoupling 𝔫A.𝔱 𝔫B.𝔱 V W e)
    hεA hεB hδ hδ' hκ hκ' hκs hd hout (ae_of_all _ fun u ↦ ?_) hfields
  exact abs_stageGaugeFixing_sub_le_of_coupling 𝔫A 𝔫B V W e u hεA hε hD hD₁

end IsSmallOld

end CoreLean.WilsonLoop.Label
