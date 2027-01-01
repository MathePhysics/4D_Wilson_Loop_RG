module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.TestDifferenceCoupling
public import CoreLean.WilsonLoop.Proof.StagePeakDisplacement

/-!
# The excess of a stage average between two runs — Supplement `eq:excess-tests`

The stage average `θ̄_j = ∫_{𝒢_j} 𝗀_j ψ_j` of Core `def:r-operation`(i) is an average over the gauge
group `𝒢_j` of the stage, on the lattice of the run. In the proof of Supplement `eq:excess-tests`
(`sec:two-run-density-operation`, "Integration on the excess") the excess of one run over the other
is

`θ̄_j^B - θ̄_j^A = ∫ g_B (ψ_B - ψ_A) + ∫ (g_A - g_B)(1 - ψ_A)`:

the change of the normalised gauge densities costs `D` times the failure probability `1 - θ̄_j^A`,
the soft tests cost their displacement `ε`, and the sharp test costs the shell
`δ'_j ≤ ‖P_j^A‖_∞ ≤ δ'_j + η` inside the stage average of run A. This file proves the bound for the
stage averages of the formalised operation in two runs.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.posPart_stageGaugeAverage_sub_le`: the bound, with the
  displacements `ε` of the soft part and `η` of the largest logarithm as hypotheses.
* `CoreLean.WilsonLoop.Label.IsSmallOld.posPart_stageGaugeAverage_sub_le_of_fieldsWithin`: the
  same from the distance `d` of the fields of the two stages and of their reference fields, with
  `ε = d/(2 δ'_j κ_s)` and `η = 12 d`.

## Implementation notes

* **The common space.** The groups `𝒢_j` of the two runs are products over sites of two lattices.
  They are compared on a space `(Ω, μ)` with measure preserving maps `a`, `b` to both; for matched
  terms these come from the identification of the physical variables (`def:matched-terms`). The two
  stages have their own orders, equal thresholds `δ'_j`, and need no relation of their labels.
* **Where the runs are compared.** Everything is assumed only where run B is positive: `𝗀^B_j > 0`,
  its soft part is positive and its sharp test passes. The largest logarithm of run A is read only
  where its soft part is positive, since only there are its coordinates defined.
* **Not proved here:** the change `D` of the gauge densities
  (`TransportRule.abs_gaugeFixingWeight_sub_le_two_mul`), the distance `d` of the fields
  (`eq:stage-shift`) and the volume of the shell.

## References

* Supplement, `sec:two-run-density-operation`, `eq:excess-tests`, `def:matched-terms`.
* Core, `def:r-operation`(i), `eq:stage-factors`, `def:preparatory-tests`, `lem:gauge-fixing`.
-/

public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {CA : CubeSystem} {nA : ℕ} {ℓA : Label CA nA} {PA : ROperationParams}
  {XA : Finset (CA.pi nA ℓA.ord_le).Idx} (hXA : ℓA.IsSmallOld PA.toOperationParams XA)
  (hLA : 28 ≤ CA.L) (𝔫A : StageNumbers CA G) (mA : ℕ) (hmA : PA.oldOrder nA + mA < nA)
  (WA : Data G CA.toScales) (AA : Form1 N (CA.cellNum (PA.oldOrder nA + mA)))
  {CB : CubeSystem} {nB : ℕ} {ℓB : Label CB nB} {PB : ROperationParams}
  {XB : Finset (CB.pi nB ℓB.ord_le).Idx} (hXB : ℓB.IsSmallOld PB.toOperationParams XB)
  (hLB : 28 ≤ CB.L) (𝔫B : StageNumbers CB G) (mB : ℕ) (hmB : PB.oldOrder nB + mB < nB)
  (WB : Data G CB.toScales) (AB : Form1 N (CB.cellNum (PB.oldOrder nB + mB)))

/-- The gauge group `𝒢_j` of the stage of run A. -/
local notation "𝒢A" => (ℓA.stageGaugeSites PA.toOperationParams XA (PA.oldOrder nA + mA) hmA →
  G.carrier)

/-- The gauge group `𝒢_j` of the stage of run B. -/
local notation "𝒢B" => (ℓB.stageGaugeSites PB.toOperationParams XB (PB.oldOrder nB + mB) hmB →
  G.carrier)

/-- The transform `W^u` of the data of run A. -/
local notation "orbA[" u "]" =>
  ℓA.stageGaugeTransform PA.toOperationParams XA (PA.oldOrder nA + mA) hmA u WA

/-- The transform `W^u` of the data of run B. -/
local notation "orbB[" u "]" =>
  ℓB.stageGaugeTransform PB.toOperationParams XB (PB.oldOrder nB + mB) hmB u WB

/-- The gauge density `𝗀_j(W^u)` of run A. -/
local notation "gA[" u "]" =>
  ℓA.stageGaugeFixing PA.toOperationParams XA 𝔫A (PA.oldOrder nA + mA) hmA orbA[u]

/-- The gauge density `𝗀_j(W^u)` of run B. -/
local notation "gB[" u "]" =>
  ℓB.stageGaugeFixing PB.toOperationParams XB 𝔫B (PB.oldOrder nB + mB) hmB orbB[u]

/-- **The excess of a stage average** (Supplement, the proof of `eq:excess-tests`). Let `a`, `b` be
measure preserving maps from a common space to the gauge groups of a stage of run A and of a stage
of run B with the same threshold `δ'_j`, and suppose almost everywhere that

* the gauge densities satisfy `|𝗀^B_j - 𝗀^A_j| ≤ D 𝗀^A_j`;
* where `𝗀^B_j` and the soft part of run B are positive and its sharp test passes, the soft part of
  run A is smaller by at most `ε`, and where it is positive `‖P^A_j‖_∞ ≤ ‖P^B_j‖_∞ + η`.

Then `(θ̄^B_j - θ̄^A_j)⁺` is at most `D (1 - θ̄^A_j) + ε`, plus `1 + D` times the integral of
`𝗀^A_j` over the shell `δ'_j ≤ ‖P^A_j‖_∞ ≤ δ'_j + η` where the soft part of run A is positive. -/
theorem posPart_stageGaugeAverage_sub_le {a : Ω → 𝒢A} {b : Ω → 𝒢B} {η ε D : ℝ}
    (ha : MeasurePreserving a μ (Measure.pi fun _ ↦ haar G))
    (hb : MeasurePreserving b μ (Measure.pi fun _ ↦ haar G))
    (hεA : 0 < (𝔫A.ε (PA.oldOrder nA + mA)).toReal)
    (hεB : 0 < (𝔫B.ε (PB.oldOrder nB + mB)).toReal)
    (hδ : PB.δ' (PB.oldOrder nB + mB) = PA.δ' (PA.oldOrder nA + mA)) (hε : 0 ≤ ε)
    (hD : ∀ᵐ z ∂μ, |gB[b z] - gA[a z]| ≤ D * gA[a z])
    (hdisp : ∀ᵐ z ∂μ, 0 < gB[b z] → 0 < hXB.stageSoftFactor hLB 𝔫B mB hmB orbB[b z] AB →
      hXB.stageLogPeak hLB 𝔫B mB hmB orbB[b z] < PB.δ' (PB.oldOrder nB + mB) →
      hXB.stageSoftFactor hLB 𝔫B mB hmB orbB[b z] AB ≤
          hXA.stageSoftFactor hLA 𝔫A mA hmA orbA[a z] AA + ε ∧
        (0 < hXA.stageSoftFactor hLA 𝔫A mA hmA orbA[a z] AA →
          hXA.stageLogPeak hLA 𝔫A mA hmA orbA[a z] ≤
            hXB.stageLogPeak hLB 𝔫B mB hmB orbB[b z] + η)) :
    (hXB.stageGaugeAverage hLB 𝔫B mB hmB WB AB - hXA.stageGaugeAverage hLA 𝔫A mA hmA WA AA)⁺ ≤
      D * (1 - hXA.stageGaugeAverage hLA 𝔫A mA hmA WA AA) + ε +
        (1 + D) * ∫ u in {u | 0 < hXA.stageSoftFactor hLA 𝔫A mA hmA orbA[u] AA ∧
            PA.δ' (PA.oldOrder nA + mA) ≤ hXA.stageLogPeak hLA 𝔫A mA hmA orbA[u] ∧
            hXA.stageLogPeak hLA 𝔫A mA hmA orbA[u] ≤ PA.δ' (PA.oldOrder nA + mA) + η},
          gA[u] ∂(Measure.pi fun _ ↦ haar G) := by
  rw [stageGaugeAverage_eq_setIntegral, stageGaugeAverage_eq_setIntegral, hδ]
  rw [hδ] at hdisp
  exact ha.posPart_setIntegral_sub_le_shell hb hε
    (integral_stageGaugeFixing WA hεA) (integral_stageGaugeFixing WB hεB)
    (hXA.measurable_stageLogPeak_stageGaugeTransform hLA 𝔫A mA hmA WA)
    (hXB.measurable_stageLogPeak_stageGaugeTransform hLB 𝔫B mB hmB WB)
    (hXA.measurable_stageSoftFactor_stageGaugeTransform hLA 𝔫A mA hmA WA AA)
    (hXB.measurable_stageSoftFactor_stageGaugeTransform hLB 𝔫B mB hmB WB AB).aestronglyMeasurable
    (.of_forall fun _ ↦ stageGaugeFixing_nonneg ..)
    (.of_forall fun _ ↦ hXA.stageSoftFactor_mem_Icc hLA 𝔫A mA hmA _ _)
    (.of_forall fun _ ↦ hXB.stageSoftFactor_mem_Icc hLB 𝔫B mB hmB _ _) hD hdisp

/-- **The excess of a stage average, from the distance of the fields** (Supplement, the proof of
`eq:excess-tests` with its displacement estimate). In `posPart_stageGaugeAverage_sub_le` let the
softness `κ_s ≤ 1/4` and the threshold `δ'_j ≤ 1/5` be common to the two runs, and the test of the
outer variable of run B at most that of run A. Suppose that where `𝗀^B_j > 0`, `χ'^B_j ≠ 0` and the
sharp test of run B passes, the minimiser of the stage of run A is defined and the fields of the
stage and their references are within `d` of those of run B on `D*_j`. Then the bound holds with
`ε = d/(2 δ'_j κ_s)` and `η = 12 d`. -/
theorem posPart_stageGaugeAverage_sub_le_of_fieldsWithin {a : Ω → 𝒢A} {b : Ω → 𝒢B} {d D : ℝ}
    (ha : MeasurePreserving a μ (Measure.pi fun _ ↦ haar G))
    (hb : MeasurePreserving b μ (Measure.pi fun _ ↦ haar G))
    (hεA : 0 < (𝔫A.ε (PA.oldOrder nA + mA)).toReal)
    (hεB : 0 < (𝔫B.ε (PB.oldOrder nB + mB)).toReal)
    (hδ : PB.δ' (PB.oldOrder nB + mB) = PA.δ' (PA.oldOrder nA + mA))
    (hδ' : PA.δ' (PA.oldOrder nA + mA) ≤ 1 / 5)
    (hκ : 0 < 𝔫A.κs) (hκ' : 𝔫A.κs ≤ 1 / 4) (hκs : 𝔫B.κs = 𝔫A.κs) (hd : 0 ≤ d)
    (hout : ℓB.stageOuterTest XB 𝔫B (PB.oldOrder nB + mB) hmB AB ≤
      ℓA.stageOuterTest XA 𝔫A (PA.oldOrder nA + mA) hmA AA)
    (hD : ∀ᵐ z ∂μ, |gB[b z] - gA[a z]| ≤ D * gA[a z])
    (hfields : ∀ᵐ z ∂μ, 0 < gB[b z] → hXB.stageDeviationTest hLB 𝔫B mB hmB orbB[b z] ≠ 0 →
      hXB.stageLogPeak hLB 𝔫B mB hmB orbB[b z] < PB.δ' (PB.oldOrder nB + mB) →
      hXA.IsStageRegular hLA 𝔫A (mA + 1) (ℓA.stageNext PA.toOperationParams XA 𝔫A.cubeTest.hr
          (PA.oldOrder nA + mA) hmA orbA[a z]) ∧
        StageFieldsWithin hXA hLA 𝔫A mA hmA orbA[a z] hXB hLB 𝔫B mB hmB orbB[b z] d) :
    (hXB.stageGaugeAverage hLB 𝔫B mB hmB WB AB - hXA.stageGaugeAverage hLA 𝔫A mA hmA WA AA)⁺ ≤
      D * (1 - hXA.stageGaugeAverage hLA 𝔫A mA hmA WA AA) +
          d / (2 * PA.δ' (PA.oldOrder nA + mA) * 𝔫A.κs) +
        (1 + D) * ∫ u in {u | 0 < hXA.stageSoftFactor hLA 𝔫A mA hmA orbA[u] AA ∧
            PA.δ' (PA.oldOrder nA + mA) ≤ hXA.stageLogPeak hLA 𝔫A mA hmA orbA[u] ∧
            hXA.stageLogPeak hLA 𝔫A mA hmA orbA[u] ≤ PA.δ' (PA.oldOrder nA + mA) + 12 * d},
          gA[u] ∂(Measure.pi fun _ ↦ haar G) := by
  have hδ₀ := PA.δ'_pos (PA.oldOrder nA + mA)
  refine posPart_stageGaugeAverage_sub_le hXA hLA 𝔫A mA hmA WA AA hXB hLB 𝔫B mB hmB WB AB ha hb
    hεA hεB hδ (by positivity) hD (hfields.mono fun z hz hg hsoft hpeak ↦ ?_)
  have hB := left_ne_zero_of_mul hsoft.ne'
  obtain ⟨hreg, hdist⟩ := hz hg hB hpeak
  refine ⟨stageSoftFactor_le_add hout hdist hd hκ hκs hδ fun _ ↦ hreg, fun hA ↦ ?_⟩
  exact stageLogPeak_le_add hdist hd hκ hκ' (hκs ▸ hκ) (hκs ▸ hκ') hδ' (hδ.trans_le hδ')
    (left_ne_zero_of_mul hA.ne') hB

end CoreLean.WilsonLoop.Label.IsSmallOld
