module

public import CoreLean.RetainedDivergenceFixedResponse
public import CoreLean.RetainedDivergenceFixedSourceBounds

@[expose] public section

/-! The actual projected Green estimates on the two gradient sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- A compressed divergence representation is sufficient for either
actual Green response, since each response reads only the retained input. -/
theorem retainedDivergence_projected_response_of_sources (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ} (hθ : 0 ≤ θ)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F₀ := retainedSecondProjectedGreen hG ΩD V J
    let F₁ := retainedFluctuationCovariance hG ΩD V J
    ∀ F ∈ [F₀,F₁], ∀ N : Forms, ∀ (K' : Tensors) (ψ' : Scalars) (p' : Forms),
      P N = P (landauDivergenceCurrent V K' ψ' p') →
      retainedDivergenceFixedResponse V β (F N) ≤
        Bd * retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K' ψ' p' := by
  intro V J P F₀ F₁ F hF N K' ψ' p' hN
  let W := landauDivergenceCurrent V K' ψ' p'
  have hPre (A : Forms) : F (P A) = F A := by
    have h := retainedDivergence_projected_green_support hG ΩD V J A
    have hCases : F = F₀ ∨ F = F₁ := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hF
    rcases hCases with rfl | rfl
    · exact h.2.1
    · exact h.2.2.2
  have hEq : F N = F W := by rw [← hPre N,hN,hPre W]
  rw [hEq]
  exact hOps.2.2.2.1.1 F hF _ 0 le_rfl (by positivity) (retainedLinearisingWeight_one 0 le_rfl) K' ψ' p'

/-- The actual second-entry source norm bounds the constant forcing
through both projected covariances. -/
theorem retainedDivergence_projected_current_response (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    ∀ F ∈ [retainedSecondProjectedGreen hG ΩD V J,retainedFluctuationCovariance hG ΩD V J],
      retainedDivergenceFixedResponse V β (F J) ≤ 3 * Bd * γ := by
  intro V J hWit F hF
  obtain ⟨hK,hψ,hp⟩ := retained_divergence_operator_current_components V J β γ K ψ p hWit
  have hS : retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K ψ p ≤ 3 * γ := by
    unfold retainedDivergenceOperatorSourceNorm
    exact (add_le_add (add_le_add hK hψ) hp).trans_eq (by ring)
  have h := retainedDivergence_projected_response_of_sources hG ΩD U X K ψ p hθ hOps F hF J K ψ p rfl
  exact (h.trans (mul_le_mul_of_nonneg_left hS hBd)).trans_eq (by ring)

end

end CoreLean.WalkLocal
