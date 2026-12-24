module

public import CoreLean.RetainedLinearisingPairData
public import CoreLean.RetainedLinearisingPairExtension

@[expose] public section

/-! The fixed point in the physical coordinates of the retained pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The analytic fixed point of the spacing-scaled problem, in physical units. -/
def retainedLinearisingFixedPoint (ΩD : Set Torus) (P : Linearising.Data Forms Rows[ΩD]) (A : Forms) : Rows[ΩD] :=
  (retainedLinearisingLayerScale ΩD).symm (P.extendedFix (retainedLinearisingFineScale S A))

theorem retainedLinearisingFixedPoint_spec (ΩD : Set Torus) {U : Cfg} (H : Rows[ΩD] →ₗ[ℂ] Forms)
    {B θ δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ} (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8)
    (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K) :
    let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ hθδ hc₄ hC₂ hC₃ hH hR
    let X := retainedLinearisingFineScale (N := N) S
    let Y := retainedLinearisingLayerScale (N := N) ΩD
    let D := retainedLinearisingFixedPoint ΩD P
    ∀ A, V[A] ≤ P.a₃ →
      (∃! ν : Rows[ΩD], retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ P.a₃ ∧
        ν = retainedConstraintRemainder ΩD U (A - H ν)) ∧
      (retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ P.a₃ ∧
        D A = retainedConstraintRemainder ΩD U (A - H (D A)) ∧
        retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ 2 * P.κ * V[A] ^ 2) ∧
      AnalyticAt ℂ D A ∧
      (∀ Z, fderiv ℂ D A Z = Y.symm (P.dfix (X A) (X Z))) := by
  intro P X Y D A hA
  have ha : ‖X A‖ ≤ P.a₃ := by rw [retainedLinearisingFineScale_norm]; exact hA
  have hPhys (ν : Rows[ΩD]) : X (A - H ν) = X A - P.H (Y ν) := by
    change X (A - H ν) = X A - X (H (Y.symm (Y ν)))
    rw [map_sub, Y.symm_apply_apply]
  have hC (Z : Forms) : P.C (X Z) = Y (retainedConstraintRemainder ΩD U Z) := by
    change Y (retainedConstraintRemainder ΩD U (X.symm (X Z))) = _
    rw [X.symm_apply_apply]
  have hFix : Y (D A) = P.fix (X A) := by
    change Y (Y.symm (P.extendedFix (X A))) = _
    rw [Y.apply_symm_apply, P.extendedFix_eq ha]
  obtain ⟨hD, hDEq, hD₂⟩ := P.fix_spec ha
  rw [← hFix, ← hPhys, hC] at hDEq
  have hD' : retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ P.a₃ := by
    rw [← retainedLinearisingLayerScale_norm, hFix]; exact hD
  have hDEq' : D A = retainedConstraintRemainder ΩD U (A - H (D A)) := Y.injective hDEq
  refine ⟨⟨D A, ⟨hD', hDEq'⟩, ?_⟩, ⟨hD', hDEq', ?_⟩, ?_⟩
  · intro ν hν
    apply Y.injective
    rw [hFix]
    refine P.linearising_unique ha ?_ hD ?_ (P.fix_spec ha).2.1
    · rw [retainedLinearisingLayerScale_norm]; exact hν.1
    · rw [← hPhys, hC, ← hν.2]
  · rw [← retainedLinearisingLayerScale_norm, hFix, ← retainedLinearisingFineScale_norm A]
    exact hD₂
  have hWide (Z : Forms) (hZ : ‖Z‖ ≤ 3 * P.r₀ / 2) : (S.L : ℝ) * ‖Z‖ < c₄ := by
    change ‖Z‖ ≤ 3 * (c₄ / (2 * (S.L : ℝ))) / 2 at hZ
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have h := mul_le_mul_of_nonneg_right hZ (show 0 ≤ 2 * (S.L : ℝ) by positivity)
    have heq : (3 * (c₄ / (2 * (S.L : ℝ))) / 2) * (2 * S.L) = 3 * c₄ / 2 := by
      field_simp [hL.ne'] <;> ring
    rw [heq] at h
    nlinarith only [h, hc₄]
  have hAn (Z : Forms) (hZ : ‖Z‖ ≤ 3 * P.r₀ / 2) : AnalyticAt ℂ P.C Z :=
    retainedLinearisingScaledRemainder_analytic ΩD hR (hWide Z hZ)
  obtain ⟨hAnalytic, hEq⟩ := P.extendedFix_analytic_equation hB hAn (fun Z hZ =>
    ⟨(hAn Z hZ).differentiableAt.hasFDerivAt,
      retainedLinearisingScaledRemainder_fderiv_le ΩD hθ hθδ hC₃ hR (hWide Z hZ)⟩) ha
  have hDer := P.extendedFix_fderiv ha hAnalytic hEq
  refine ⟨(Y.symm.toContinuousLinearMap.analyticAt _).comp
    (hAnalytic.comp (f := (X : Forms → Forms)) (X.toContinuousLinearMap.analyticAt A)), fun Z => ?_⟩
  have h := Y.symm.toContinuousLinearMap.hasFDerivAt.comp A
    (hAnalytic.differentiableAt.hasFDerivAt.comp A X.toContinuousLinearMap.hasFDerivAt)
  have h' := congrArg (fun M : Forms →L[ℂ] Rows[ΩD] => M Z) h.fderiv
  rw [hDer] at h'
  exact h'

end

end CoreLean.WalkLocal
