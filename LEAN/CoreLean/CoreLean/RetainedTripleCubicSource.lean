module

public import CoreLean.RetainedTripleGradientDerivative

@[expose] public section

/-! The cubic action source after the physical linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  PairConcrete SFBounds BlockFormDirichlet RetainedVariational SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The local cubic derivative applies on the supported tangent of the
actual transformation, with the Lie projection included in the source. -/
theorem retainedTriple_cubic_source_derivative (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD]) (A B : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A.val) (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hRM : 1 ≤ S.R * S.L ^ S.mM) {ε σ : ℝ} (hε : 0 ≤ ε)
    (hLε : (S.L : ℝ)^2 * ε ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (w : Bp S → ℝ) (hσ : 0 ≤ σ) (hw : landauWeightOfRate σ w) :
    let H := retainedTripleLift hG ΩD op
    let T (X : Space[hG,ΩD]) := X.val - H (D X.val)
    let Y (X : Space[hG,ΩD]) := N0 (aC S) hG V (T X)
    let E := Real.exp (σ * (4 + 3 * (S.L : ℝ)))
    let C := 4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (512 * N) * (S.L : ℝ)^4)
    let δ := B.val - H (fderiv ℂ D A.val B.val)
    4 * landauFieldNorm V (fun _ => 1) (T A) ≤ 1 / (48 * Real.sqrt N) / (2 * S.L) →
    AnalyticAt ℂ Y A ∧
      landauValueNorm w (-3) (piF1 hG (S.ef ⁻¹' ΩD) (fderiv ℂ Y A B)) ≤
        (4 * Real.sqrt N * C * E) * landauFieldNorm V (fun _ => 1) (T A) * landauFieldNorm V w δ := by
  intro H T Y E C δ hA
  let L : Space[hG,ΩD] →L[ℂ] Lie[hG] :=
    LinearMap.toContinuousLinearMap ((Space[hG,ΩD]).inclusion
      (fun X hX => retainedTripleFineSpace_mem_lie hG ΩD ⟨X,hX⟩))
  let L₀ := (Space[hG,ΩD]).subtypeL
  let Hₗ : Rows[ΩD] →L[ℂ] Lie[hG] :=
    LinearMap.toContinuousLinearMap (H.codRestrict _ (retainedTripleLift_mem hG ΩD op))
  let W (X : Space[hG,ΩD]) := L X - Hₗ (D (L₀ X))
  let Y₀ (X : Lie[hG]) := N0 (aC S) hG V X.val
  let d := fderiv ℂ D A.val
  have hY₀ : AnalyticAt ℂ Y₀ (W A) := analyticAt_N0 (aC S) hG (aC_ne S) hV (W A)
  have hD₀ : AnalyticAt ℂ (fun X : Space[hG,ΩD] => D (L₀ X)) A :=
    hD.comp (L₀.analyticAt A)
  have hW : AnalyticAt ℂ W A :=
    (L.analyticAt A).sub ((Hₗ.analyticAt _).comp hD₀)
  have hY : AnalyticAt ℂ Y A := hY₀.comp hW
  have hD' : HasFDerivAt (fun X : Space[hG,ΩD] => D (L₀ X)) (d.comp L₀) A :=
    hD.differentiableAt.hasFDerivAt.comp A L₀.hasFDerivAt
  have hW' : HasFDerivAt W (L - Hₗ.comp (d.comp L₀)) A :=
    L.hasFDerivAt.sub (Hₗ.comp_hasFDerivAt hD')
  let δₗ := (L - Hₗ.comp (d.comp L₀)) B
  have hY' : fderiv ℂ Y A B = fderiv ℂ Y₀ (W A) δₗ :=
    congrArg (fun Z : Space[hG,ΩD] →L[ℂ] Forms => Z B)
      (hY₀.differentiableAt.hasFDerivAt.comp A hW').fderiv
  refine ⟨hY,?_⟩
  rw [hY']
  exact retained_triple_weighted_cubic_derivative hG (S.ef ⁻¹' ΩD) V hV hRM
    hε hLε hP hTr (W A) δₗ hA w hσ hw

end

end CoreLean.WalkLocal
