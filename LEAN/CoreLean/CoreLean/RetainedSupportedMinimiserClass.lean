module

public import CoreLean.RetainedSupportedMinimalOrbit
public import CoreLean.RetainedBackgroundUniformBudgets

@[expose] public section

/-! Regularity of the supported minimiser on the cubes of the original sequence. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- At the actual supported minimum on the reblocked sequence, each
class cube of the original sequence with its full support collar has
the three physical regularity bounds. -/
theorem retained_supported_minimiser_class_of_reblock (hG : G.LieInput)
    (S : SeqDom) (m₁ R₂ : ℕ) (hm : m₁ ≤ S.mM) (W : Set (Torus[S]))
    (aV0 aV1 B₃ ε₁ : ℝ) (hM : S.L * R₂ * S.L^m₁ ≤ S.L^S.mM)
    (hR : 27 ≤ S.R) (hR₂ : 1 ≤ R₂) (hε : 0 ≤ ε₁) (hεV : ε₁ ≤ aV1) (hB₃ : 1 ≤ B₃)
    (hBudget : 40 * (S.L : ℝ)^S.mM * ε₁ ≤ aV1 * R₂ * (S.L : ℝ)^m₁) :
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ (V : LBond T → Matˣ) (CInterior : ℝ → ℝ),
    RetainedSupportedMinimalOrbitWithCoverAt hG T W S.L m₁ R₂ aV0 aV1 B₃ ε₁ V CInterior →
    ∃ U : SupportedConfig T (T.ef ⁻¹' W) N,
      SupportedRegularField T hG (T.ef ⁻¹' W) U (B₃ * ε₁) ∧
      SupportedMinimalField T hG (T.ef ⁻¹' W) aV0 V U ∧
      RetainedSupportedMinimalOrbitCoverAt (G := G) T W U S.L m₁ R₂ aV1 B₃ ε₁ CInterior ∧
      ∀ j ≤ S.k, ∀ (c : CoverSite) (s : ℕ),
        S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s →
        (∀ x : Fin 4 → ℝ,
          (∀ i, a0 S * ((c i : ℝ) - 1/2) - 26 * (S.L : ℝ)^S.mM * sp S.L S.k j ≤ x i ∧
            x i ≤ a0 S * ((c i : ℝ) + s - 1/2) + 26 * (S.L : ℝ)^S.mM * sp S.L S.k j) →
          minimalOrbitCoverProjection S x ∈ W) →
        RetainedMinimiserRegularOnCube G S (supportedConfigValue S (S.ef ⁻¹' W) U) j c s (B₃ * ε₁) := by
  intro T V CInterior hOrbit
  obtain ⟨U, hReg, hMin, _, _, hCover⟩ := hOrbit
  have hCoverT : RetainedSupportedMinimalOrbitCoverAt (G := G) T W U T.L m₁ R₂ aV1 B₃ ε₁ CInterior := hCover
  have hDataT := RetainedSupportedMinimalOrbitCoverAt.minimiserCoverData T W U m₁ R₂ aV1 B₃ ε₁ CInterior hCoverT
  have hDataS : RetainedSupportedMinimiserCoverData G S W U m₁ R₂ aV1 B₃ ε₁ := hDataT
  exact ⟨U, hReg, hMin, hCover,
    retained_supported_minimiser_regular G S W U m₁ R₂ aV1 B₃ ε₁ hM hR hR₂ hε hεV hB₃ hBudget hDataS⟩

end

end CoreLean.RetainedVariational