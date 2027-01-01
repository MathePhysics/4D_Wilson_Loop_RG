module

public import CoreLean.WilsonLoop.Core.MinimiserDerivativeRow
public import CoreLean.WilsonLoop.Core.SupportBackgroundReblock

/-!
# The properties of a real row do not depend on the block size

The gauged move, the critical fields, the regular data, and the Landau families are defined with the
layers and the blocks of the layers of a sequence of domains, and not with its block size `M`
(Core, `def:sequence`).  So the properties of a real row pass to the same sequence with a smaller
block size.

## Main statements

* `CoreLean.RetainedVariational.IsRealRow.reblock`: the properties for a smaller block size.

## References

* Core `def:sequence`, `thm:background-field`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  LatticePaths RetainedSmallField RetainedGauge Filter BlockFormDirichlet RetainedUnit
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
  (hC : RetainedBaseCells S m)

/-- The gauge transformation of a move is that of the sequence with a smaller block size. -/
theorem gaugedTransform_reblock (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    gaugedTransform (retainedBaseReblock S m hm hC) U A = gaugedTransform S U A :=
  admissibleTransformationWith_retainedBaseReblock hm hC .mean _ U (AverageHolo.moveC U A)

/-- The gauged configuration is that of the sequence with a smaller block size. -/
theorem gaugedConfig_reblock (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    gaugedConfig (retainedBaseReblock S m hm hC) U A = gaugedConfig S U A :=
  congrArg (AverageHolo.moveC U A).gauge (gaugedTransform_reblock hm hC U A)

/-- **The properties of a real row for a smaller block size** (Core, `def:sequence`). -/
theorem IsRealRow.reblock [NeZero N] {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)} {ε : ℝ}
    {B : LBond S → Matrix (Fin N) (Fin N) ℂ} (h : IsRealRow (S := S) hG Ω U V₀ φ ε B) :
    IsRealRow (S := retainedBaseReblock S m hm hC) hG Ω U V₀ φ ε B := by
  -- the statements for a configuration `c` and a transformation `w` in the place of those of `S`
  have hw : ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      w = gaugedTransform S U (aC S • φ B) → ∀ x, w x ∈ G.carrier := by
    rintro _ rfl; exact h.transform_mem
  have hcrit : ∀ c : Config N (SequenceAverages.N0 S), c = gaugedConfig S U (aC S • φ B) →
      SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) c) := by
    rintro _ rfl; exact h.critical
  have hdata : ∀ c : Config N (SequenceAverages.N0 S), c = gaugedConfig S U (aC S • φ B) →
      ∀ b ∈ retainedLayerBonds S Ω, retainedBackgroundMovedData V₀ B b = layerData S c b := by
    rintro _ rfl; exact h.data_eq
  have hreg : ∀ c : Config N (SequenceAverages.N0 S), c = gaugedConfig S U (aC S • φ B) →
      RegularDataOn S Ω (layerData S c) ε := by
    rintro _ rfl; exact h.regular_layerData
  have hcentre : ∀ c : Config N (SequenceAverages.N0 S), c = gaugedConfig S U (aC S • φ B) →
      ∃ (ρ B₆ : ℝ) (ψ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →
          Form1 N (SequenceAverages.N0 S)), 0 < ρ ∧
        IsLandauFamilyOn (retainedBaseReblock S m hm hC) hG Ω (retainedBackgroundMovedData V₀ B) c
          ρ B₆ ψ ∧
        ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ, ∀ δ : LBond S → Matrix (Fin N) (Fin N) ℂ,
          (∀ b, δ b ∈ G.lie) → ∀ᶠ t : ℝ in 𝓝 0,
            (constraintChartMove (retainedBaseReblock S m hm hC) U (φ (B + t • δ)) μ x :
                Matrix (Fin N) (Fin N) ℂ) =
              constraintChartMove (retainedBaseReblock S m hm hC) c
                (ψ (WilsonLoop.layerRows (retainedBackgroundMovedData V₀ (B + t • δ))
                  (retainedBackgroundMovedData V₀ B))) μ x := by
    rintro _ rfl
    obtain ⟨ρ, B₆, ψ, hρ, hψ, heq⟩ := h.centre
    refine ⟨ρ, B₆, ψ, hρ, (isLandauFamilyOn_retainedBaseReblock_iff hm hC).2 hψ, ?_⟩
    intro μ x hx δ hδ
    filter_upwards [heq μ x hx δ hδ] with t ht
    rw [constraintChartMove_retainedBaseReblock, constraintChartMove_retainedBaseReblock]
    exact ht
  exact
    { transform_mem := hw _ (gaugedTransform_reblock hm hC U (aC S • φ B))
      critical := hcrit _ (gaugedConfig_reblock hm hC U (aC S • φ B))
      data_eq := hdata _ (gaugedConfig_reblock hm hC U (aC S • φ B))
      regular := h.regular
      regular_layerData := hreg _ (gaugedConfig_reblock hm hC U (aC S • φ B))
      centre := hcentre _ (gaugedConfig_reblock hm hC U (aC S • φ B)) }

end CoreLean.RetainedVariational
