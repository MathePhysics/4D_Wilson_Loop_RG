module

public import CoreLean.WilsonLoop.Proof.MarkedStageSum
public import CoreLean.WilsonLoop.Core.StageChainImage

/-!
# Marked stage shells on the overwritten old field

## Main statements

* `MinimiserConstants.IsStageNumbers.δ'_add_le_fluctCoordRadius` places the outer edge of each
  shell inside the fluctuation chart when its width is at most the stage threshold.
* `MinimiserConstants.IsStageNumbers.lintegral_sum_stageLogPeak_overwrite_le` bounds the sum
  of the marked weights on the old Haar variables. The datum for the tests is obtained by
  overwriting the old fields of a fixed datum.

## Implementation notes

The overwrite supplies the fields of the chain. Every stage reads the fixed datum outside
the old Haar bonds, so the same overwrite works at every mark. This gives the support
condition of `MinimiserConstants.IsStageNumbers.lintegral_sum_stageLogPeak_old_le`.

## References

* Supplement `eq:stage-jac`, `eq:stage-iteration`, the volume estimate in the proof of
  `eq:excess-tests` and its use in `prop:two-run-density-operation`.
* Core `def:successive-sequences`, `lem:stage-coordinates`, `eq:stage-jacobian`.
-/

public section

open Finset MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- Overwriting the fields at any level of the chain realises the field constraints there
(Core `lem:stage-coordinates`, Supplement `eq:excess-tests`). The coordinate variables impose
no field constraints. -/
theorem mem_stageChainFieldSet_overwrite {P : OperationParams} {hG : G.LieInput} {s : ℕ}
    (V₀ : Data G C.toScales) (z : ℓ.stageChainSpace P X hG s) :
    z ∈ ℓ.stageChainFieldSet P X hG s (V₀.overwrite (ℓ.stageChainIndex P X s) (hG := hG) z) := by
  exact mem_stageChainFieldSet.mpr fun _ hb ↦ (V₀.toBond_overwrite_of_mem z hb).symm

/-- The successive data from the overwritten old field agree with the fixed datum on the
bonds where a stage reads the chain datum (Core `def:successive-sequences`,
`lem:stage-coordinates`, Supplement `eq:excess-tests`). These bonds exclude both the old
Haar variables and the earlier averages read as kept variables. -/
theorem IsSmallOld.eqOn_stageData_overwrite_stageDataReadBonds [CompactSpace G.carrier]
    {P : ROperationParams} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {r : ℝ} (hr : G.IsLogRadius r) {hG : G.LieInput} (V₀ : Data G C.toScales)
    (z : ℓ.stageChainSpace P.toOperationParams X hG (P.oldOrder n))
    {m : ℕ} (hm : P.oldOrder n + m < n) :
    Set.EqOn V₀.toBond (ℓ.stageData P.toOperationParams X hr
      (V₀.overwrite (ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n)) (hG := hG) z)
      m).toBond (hX.stageDataReadBonds hL m hm) := by
  refine ((hX.eqOn_stageData_stageDataReadBonds hL hr _ hm).trans ?_).symm
  intro b hb
  apply V₀.toBond_overwrite_of_notMem z
  intro hi
  obtain ⟨k, hk⟩ := hX.stageHaarIndexEquiv.surjective ⟨.inl b, hi⟩
  exact (hX.stageDataReadBonds_subset hL hm hb).2
    ⟨k, Sum.inl_injective (congrArg Subtype.val hk)⟩

end Label

namespace MinimiserConstants

open GaugeGroup Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "j₀" => (P.oldOrder n)

/-- The shell at a stage fits the fluctuation chart up to width `δ' j` (Supplement
`eq:excess-tests`, `eq:stage-jac`). The radius bound in Core `lem:stage-coordinates`
applies at every stage of the operation. -/
theorem IsStageNumbers.δ'_add_le_fluctCoordRadius (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    {j : ℕ} (hj : j ∈ Ico j₀ n) {η : ℝ} (hη : η ≤ P.δ' j) :
    P.δ' j + η ≤ fluctCoordRadius 𝔫.cubeTest.r C.L := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hπ : 2 ≤ 5 * Real.pi := by linarith only [Real.pi_gt_three]
  calc
    P.δ' (j₀ + m) + η ≤ P.δ' (j₀ + m) * 2 := by
      rw [mul_two]
      exact add_le_add le_rfl hη
    _ ≤ P.δ' (j₀ + m) * (5 * Real.pi) :=
      mul_le_mul_of_nonneg_left hπ (P.δ'_pos _).le
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp (hN.δ'_le_radius hhi)

variable (V₀ : Data G C.toScales)

local notation "Vk[" V "," k "]" => (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k)
local notation "oldV[" z "]" =>
  (V₀.overwrite (ℓ.stageChainIndex P.toOperationParams X j₀) (hG := 𝔫.cubeTest.hG) z)
local notation "B[" k "]" => (8 * (100 ^ 4 * (C.L * (C.M * C.R (k + 1))) ^ 4) : ℕ)

/-- **Sum of the marked stage shells on the overwritten old field** (Supplement
`eq:excess-tests`). At a mark `j₀ + m` the tests use the successive data obtained after
overwriting the old Haar bonds of `V₀` by `z`. The weight must vanish unless the soft tests
through the mark are nonzero and the peak at the mark lies in the closed shell of width `η`.

The measurable weights, their bound by one and their support are assumed here (expected from
the prefix and displacement argument of `eq:excess-tests`, `eq:stage-iteration`). The common
lower bound `δ₀` concerns only the stages below `n`. The estimate counts the possible
maximisers once and uses a single volume factor over all stages. It excludes the box shell
and the old measure at `Z`. -/
theorem IsStageNumbers.lintegral_sum_stageLogPeak_overwrite_le
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (δ₀ η : ℝ) (hδ₀ : 0 < δ₀) (hη : 0 ≤ η) (hηδ : η ≤ δ₀)
    (hδ : ∀ j ∈ Ico j₀ n, δ₀ ≤ P.δ' j)
    (f : ℕ → ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG j₀ → ℝ≥0∞)
    (hf : ∀ m, j₀ + m < n → Measurable (f m))
    (hle : ∀ m, j₀ + m < n → ∀ z, f m z ≤ 1)
    (hs : ∀ m, ∀ hm : j₀ + m < n, ∀ z, f m z ≠ 0 →
      (∀ k ≤ m, ∀ hk : j₀ + k < n,
        hX.stageFactor hL 𝔫 k hk Vk[oldV[z],k] ≠ 0 ∧
        hX.stageDeviationTest hL 𝔫 k hk Vk[oldV[z],k] ≠ 0) ∧
      hX.stageLogPeak hL 𝔫 m hm Vk[oldV[z],m] ∈
        Set.Icc (P.δ' (j₀ + m)) (P.δ' (j₀ + m) + η)) :
    (∫⁻ z, (∑ m ∈ range (n - j₀), f m z)
      ∂(ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG j₀)) ≤
      ENNReal.ofReal (((∑ k ∈ Ico j₀ n, B[k] : ℕ) : ℝ) *
        (finrank ℝ (LieSpace 𝔫.cubeTest.hG) : ℝ) * (η / δ₀)) *
      ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
        (∑ k ∈ Ico j₀ n, B[k]) := by
  refine hN.lintegral_sum_stageLogPeak_old_le hc hX hL V₀ P.δ' δ₀ η hδ₀ hη ?_ f ?_
  · intro j hj
    have hmin := hδ j hj
    exact ⟨hmin, hN.δ'_add_le_fluctCoordRadius hj (hηδ.trans hmin)⟩
  · intro m hm
    refine ⟨hf m hm, hle m hm, ?_⟩
    intro z hz
    obtain ⟨htests, hpeak⟩ := hs m hm z hz
    refine ⟨oldV[z], mem_stageChainFieldSet_overwrite V₀ z, ?_, hpeak⟩
    intro k hkm hk
    exact ⟨hX.eqOn_stageData_overwrite_stageDataReadBonds hL 𝔫.cubeTest.hr V₀ z hk,
      htests k hkm hk⟩

end MinimiserConstants

end CoreLean.WilsonLoop
