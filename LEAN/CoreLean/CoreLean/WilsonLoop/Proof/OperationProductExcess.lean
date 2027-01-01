module

public import CoreLean.WilsonLoop.Core.OperationFactors
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.OrderedFailure

/-!
# The excess of the tests of the operation — Supplement `eq:excess-tests`

The product `P_X = χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ` of Core `eq:operation-factors` begins with
the function of the cascade and ends with the factor of the box. In the proof of Supplement
`eq:excess-tests` the excess `(P_B - P_A)₊` of one run over the other is bounded by a telescoping
sum over all these factors, in the order in which they are made, with the prefixes of the run A.
This file proves that bound for the product `P_A` of the formalised operation.

## Main results

* `Label.IsSmallOld.operationAverageProduct_eq_mul_prod_mul`: `P_X` as the cascade, the ordered
  product of the pairs `φ_m θ̄_{h+m}`, and the factor of the box.
* `Label.IsSmallOld.posPart_operationAverageProduct_sub_le`: after subtraction of the allowance
  `(∑ d) (1 - P_A)` for the gauge densities, the excess is at most the sum of the errors of the
  factors, each with the prefix of the run A before it.

## Implementation notes

The factors of the run B are arbitrary numbers `b₀, f i, t i, b₁`, in the order cascade, `φ_i`,
`θ̄_{h+i}`, box. No bound on `b₀` is needed. The two runs live on different lattices, and the
statement does not choose a common one. The factors are compared only where the excess is positive
and the preceding factors of the run A are positive, as in the source.

## References

* Supplement `sec:two-run-density-operation`, `eq:excess-tests` and its proof.
* Core `def:r-operation`(i), `eq:operation-factors`, `eq:stage-factors`.
-/

public section

open CoreLean.MultiscaleAverages CoreLean.Blocks CoreLean.GaugeGroup
open Finset

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
  (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j))

/-- The data `V^{(m)}` of the stage `m`. -/
local notation "stageV" => ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V

/-- The function `χ^{(0)}_X` of the cascade. -/
local notation "χA" => hX.cascadeFunction hL 𝔫 0 V

/-- The factor `φ_i` of the stage `i`. -/
local notation "φA[" i "]" =>
  hX.stageFactor hL 𝔫 (Fin.val i) (hX.isActive.oldOrder_add_lt (Fin.isLt i)) (stageV (Fin.val i))

/-- The gauge average `θ̄_{h+i}` of the stage `i`. -/
local notation "θA[" i "]" =>
  hX.stageGaugeAverage hL 𝔫 (Fin.val i) (hX.isActive.oldOrder_add_lt (Fin.isLt i))
    (stageV (Fin.val i)) (A (P.oldOrder n + Fin.val i))

/-- The factor `φ_Λ` of the box. -/
local notation "φΛA" => hX.boxFactor hL 𝔫 R s (stageV P.depth)

/-- **`P_X = χ^{(0)}_X ∏_{m<N} φ_m θ̄_{h+m} · φ_Λ`** (Core, `eq:operation-factors`). -/
theorem operationAverageProduct_eq_mul_prod_mul :
    hX.operationAverageProduct hL 𝔫 R s V A =
      χA * (∏ i : Fin P.depth, φA[i] * θA[i]) * φΛA :=
  rfl

/-- **The excess of the tests of the operation, with the prefixes of the run A** (Supplement, the
proof of `eq:excess-tests`). Let `P_A` be the product `P_X` of Core `eq:operation-factors`, and let
`b₀ ∏ (f i t i) b₁` be the product of the other run, with `f i`, `t i` and `b₁` in `[0, 1]`.
Where the second product is larger, suppose that

* the cascade changes by at most `e₀`;
* `φ_i` changes by at most `e i`, if the prefix of `P_A` before the stage `i` is positive;
* `θ̄_{h+i}` changes by at most `d i (1 - θ̄_{h+i}) + w i`, if moreover `φ_i` is positive: `d i` is
  the change of the gauge density and `w i` the displacement of the tests;
* the factor of the box changes by at most `e₁`, if the prefix before it is positive.

Then the excess, after the allowance `(∑ d) (1 - P_A)`, is at most the sum of `e₀`, of the errors
`e i + φ_i w i` of the stages and of `e₁`, each with its prefix. -/
theorem posPart_operationAverageProduct_sub_le (b₀ b₁ e₀ e₁ : ℝ)
    (f t d e w : Fin P.depth → ℝ) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) (hw : ∀ i, 0 ≤ w i)
    (h : hX.operationAverageProduct hL 𝔫 R s V A < b₀ * (∏ i, f i * t i) * b₁ →
      b₀ ≤ χA + e₀ ∧
      (0 < χA * ∏ i : Fin P.depth, φA[i] * θA[i] → b₁ ≤ φΛA + e₁) ∧
      ∀ i, 0 < χA * ∏ j : Fin P.depth with j < i, φA[j] * θA[j] →
        f i ≤ φA[i] + e i ∧ (0 < φA[i] → t i ≤ θA[i] + d i * (1 - θA[i]) + w i)) :
    (b₀ * (∏ i, f i * t i) * b₁ - hX.operationAverageProduct hL 𝔫 R s V A -
        (∑ i, d i) * (1 - hX.operationAverageProduct hL 𝔫 R s V A))⁺ ≤
      e₀ + (∑ i, (χA * ∏ j : Fin P.depth with j < i, φA[j] * θA[j]) * (e i + φA[i] * w i)) +
        (χA * ∏ i : Fin P.depth, φA[i] * θA[i]) * e₁ := by
  have hφ (i : Fin P.depth) : φA[i] ∈ Set.Icc (0 : ℝ) 1 := hX.stageFactor_mem_Icc hL 𝔫 _ _ _
  have hθ (i : Fin P.depth) : θA[i] ∈ Set.Icc (0 : ℝ) 1 := hX.stageGaugeAverage_mem_Icc hL 𝔫 _ _ _ _
  rw [operationAverageProduct_eq_mul_prod_mul] at h ⊢
  refine posPart_mul_prod_mul_sub_failure_le (hX.cascadeFunction_mem_Icc hL 𝔫 0 V)
    (hX.boxFactor_mem_Icc hL 𝔫 R s _) hb₁ he₀ he₁ (fun i _ ↦ unitInterval.mul_mem (hφ i) (hθ i))
    (fun i _ ↦ unitInterval.mul_mem (hf i) (ht i)) (fun i _ ↦ hd i)
    (fun i _ ↦ add_nonneg (he i) (mul_nonneg (hφ i).1 (hw i)))
    (fun hlt ↦ (h hlt).1) (fun hlt ↦ (h hlt).2.1) fun hlt i _ hprefix _ ↦ ?_
  obtain ⟨hfi, hti⟩ := (h hlt).2.2 i hprefix
  exact mul_sub_mul_le_mul_one_sub_add (hφ i) (ht i) (hd i) (he i) hfi hti

end CoreLean.WilsonLoop.Label.IsSmallOld
