module

public import CoreLean.US10b

@[expose] public section

/-! # `lem:unit-second-entry`, US11a: the inverses of the block forms at `𝐉` and at `0`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The inverse of the block form": "since
`QG₁Q^* = Y + Q(G₁ - G)Q^*`, that lemma gives a family of `(QG₁Q^*)^{-1}` ... an expansion of
`(QG₁Q^*)^{-1} - Y^{-1}`". With `F = G₁` (the compressed inverse of `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`) and `B₀ = Y + Σ𝒵`,
`Z = Q(G₁ - G)Q^*`, the operator `B₀ + Z` is `QG₁Q^* + Σ𝒵` (`qfq_split`); if `B₀` and `B₀ + Z` are units, then
`Ring.inverse(B₀ + Z)` and `Ring.inverse B₀` are two-sided inverses of `QG₁Q^* + Σ𝒵` and of `Y + Σ𝒵`, and every
two-sided inverse of `QG₁Q^* + Σ𝒵` is `Ring.inverse(B₀ + Z)`.
* `block_inv_data`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "E" => LBond S → Mat

/-- **The inverses of `QG₁Q^* + Σ𝒵` and of `Y + Σ𝒵`.** -/
theorem block_inv_data (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hu₀ : IsUnit (yop S hG DD U + zsum hG m hD))
    (hu₁ : IsUnit (yop S hG DD U + zsum hG m hD +
      (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U)).comp
        ((LinearMap.toContinuousLinearMap (F - GsD S hG (fun _ => True) logM U 1 DD (aC_ne S))).comp
          (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM U))))) :
    let A₁ := LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD
    let A₀ := yop S hG DD U + zsum hG m hD
    (Ring.inverse A₁).comp A₁ = ContinuousLinearMap.id ℂ E ∧
      A₁.comp (Ring.inverse A₁) = ContinuousLinearMap.id ℂ E ∧
      (Ring.inverse A₀).comp A₀ = ContinuousLinearMap.id ℂ E ∧
      A₀.comp (Ring.inverse A₀) = ContinuousLinearMap.id ℂ E ∧
      Ring.inverse A₁ = Ring.inverse (yop S hG DD U + zsum hG m hD +
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U)).comp
          ((LinearMap.toContinuousLinearMap (F - GsD S hG (fun _ => True) logM U 1 DD (aC_ne S))).comp
            (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM U)))) ∧
      ∀ Inv : E →L[ℂ] E, A₁.comp Inv = ContinuousLinearMap.id ℂ E →
        Inv.comp A₁ = ContinuousLinearMap.id ℂ E → Inv = Ring.inverse A₁ := by
  intro A₁ A₀
  have hsplit := qfq_split hG m hD U F
  have hu₁' : IsUnit A₁ := by
    show IsUnit (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD)
    rw [← hsplit]
    exact hu₁
  refine ⟨Ring.inverse_mul_cancel _ hu₁', Ring.mul_inverse_cancel _ hu₁', Ring.inverse_mul_cancel _ hu₀,
    Ring.mul_inverse_cancel _ hu₀, ?_, fun Inv h1 h2 => ((inv_of_two_sided h1 h2).2).symm⟩
  show Ring.inverse (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ
      QseqStar S (fun _ => True) logM U) + zsum hG m hD) = _
  rw [← hsplit]

end WalkFamilies
end CoreLean

end
