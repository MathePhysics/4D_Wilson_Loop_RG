module

public import CoreLean.RetainedBackgroundHolomorphicIdentity
public import CoreLean.RetainedComplexCurrentProof
public import CoreLean.RetainedCriticalKernel

@[expose] public section

/-! The transposed current of the actual background configuration. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds ConcretePairing RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "Lie[" hG "]" => lieCForms S hG

/-- Apply the whole-torus Lie projection and retain its image type. -/
def retainedBackgroundLieCompress (hG : G.LieInput) : Forms →L[ℂ] Lie[hG] :=
  ((piF1 hG Set.univ).codRestrict (lieCForms S hG) (QLieC.piF1_mem hG Set.univ)).toContinuousLinearMap

@[simp] theorem retainedBackgroundLieCompress_eq (hG : G.LieInput) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) : (retainedBackgroundLieCompress hG A).val = A := by
  funext i x
  change piF1 hG Set.univ A i x = A i x
  rw [piF1_univ_apply S, piProj_self hG (hA i x)]

/-- On the complex data ball the holomorphic current from the test
inverse equals the current of the actual moved field. Real equality
comes from the physical critical equation and reality of the rows. -/
theorem retained_background_current_identity (hG : G.LieInput) (hGc : IsClosed G.mats)
    (U : Cfg) (φ : Rows → Forms) (Jhat : Lie[hG] → Forms) {r R : ℝ} (hr : 0 < r)
    (hφ : ∀ B : Rows, ‖B‖ < r → AnalyticAt ℂ φ B)
    (hSmall : ∀ B : Rows, ‖B‖ < r → landauFieldNorm U (fun _ => 1)
      (retainedBackgroundLieCompress hG (φ B)).val ≤ R)
    (hJ : ∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ R →
      AnalyticAt ℂ Jhat A ∧
      let V := AverageHolo.moveC U (aC S • A.val)
      ((∀ F : Forms, (∀ i x, F i x ∈ G.lieC) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V F = 0 →
        pairForm1 (aC S) F (current (aC S) hG V) = 0) → Jhat A = current (aC S) hG V))
    (hCrit : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      (∀ i x, φ B i x ∈ G.lie) ∧ CriticalField S hG (AverageHolo.moveC U (aC S • φ B)))
    (hQ : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      ∀ F : Forms, (∀ i x, F i x ∈ G.lie) → ∀ c,
      Qseq S (fun _ => True) (fun W => LogM (W : Mat))
        (AverageHolo.moveC U (aC S • φ B)) F c ∈ G.lie) :
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      Jhat (retainedBackgroundLieCompress hG (φ B)) =
        current (aC S) hG (AverageHolo.moveC U (aC S • φ B)) := by
  let P := retainedBackgroundLieCompress (S := S) hG
  let V (B : Rows) := AverageHolo.moveC U (aC S • φ B)
  let F (B : Rows) := Jhat (P (φ B))
  let H (B : Rows) := current (aC S) hG (V B)
  have hFan (B : Rows) (hB : ‖B‖ < r) : AnalyticAt ℂ F B :=
    by
    have hp : AnalyticAt ℂ (fun X : Rows => P (φ X)) B := (P.analyticAt _).comp_of_eq (hφ B hB) rfl
    exact (hJ (P (φ B)) (hSmall B hB)).1.comp_of_eq hp rfl
  have hHan (B : Rows) (hB : ‖B‖ < r) : AnalyticAt ℂ H B := by
    apply complexCurrent_analyticAt_of_links S hG V B
    intro i x
    exact (RelativeAverage.moveC_analyticAt U (aC S • φ B) i x).comp_of_eq
      ((hφ B hB).fun_const_smul (c := aC S)) rfl
  have hReal (B : Rows) (hB : ‖B‖ < r) (hBreal : ∀ c, B c ∈ G.lie) : F B = H B := by
    obtain ⟨hA, hC⟩ := hCrit B hB hBreal
    have hEq : (P (φ B)).val = φ B := retainedBackgroundLieCompress_eq hG _ (fun i x => G.lie_subset_lieC (hA i x))
    have hId := (hJ (P (φ B)) (hSmall B hB)).2
    dsimp only at hId
    rw [hEq] at hId
    exact hId (retained_critical_complex_kernel (V B) (H B) (hQ B hB hBreal) hC)
  exact retained_background_extend_real_identity hGc hr F H hFan hHan hReal

end

end CoreLean.RetainedVariational
