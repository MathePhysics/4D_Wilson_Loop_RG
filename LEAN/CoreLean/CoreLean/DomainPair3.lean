module

public import CoreLean.LayerPairMainStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:domain-pair`: charts of equal sequences

The minimal sequence of `Y` of the order `n + 1` appears in two forms: as `derivedSeq` (the sequence of the derived
minimisers of `def:derived-minimiser`, and so of the condition (iv) of `def:pair-space`) and as the sequence of
`lem:layer-pair` localised to `Y` for `univSeq S n` (`localisedSeq_univ`). The two are equal, but not definitionally,
and the types of the charts depend on the sequence. A chart of one is a chart of the other, with the same configurations:
for two equal sequences `T₁ = T₂` and arguments related by `HEq`, every chart of `T₁` is `HEq` to a chart of `T₂`
(`supportChart_transport`), and `HEq` charts have `HEq` configurations `𝐔^Y` and transformations `w_B`
(`chart_heq_critical`), and the restrictions of a configuration to the supports are `HEq` (`restrict_heq`); at concrete sequences with definitionally equal lattices the `HEq` of
configurations is an equality.
* `supportChart_transport`, `chart_heq_critical`, `restrict_heq`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A chart of a sequence is a chart of an equal sequence.** -/
theorem supportChart_transport {hG : G.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {Y₁ : Set (Tor (ellT T₁.L T₁.mT))} {Y₂ : Set (Tor (ellT T₂.L T₂.mT))} (hY : HEq Y₁ Y₂)
    {U₁ V₁ : SupportedConfig (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Y₁) N}
    {U₂ V₂ : SupportedConfig (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
      (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' Y₂) N}
    (hU : HEq U₁ U₂) (hV : HEq V₁ V₂) (c : SupportChart hG T₁ P₁ hm₁ Y₁ U₁ V₁) :
    ∃ c' : SupportChart hG T₂ P₂ hm₂ Y₂ U₂ V₂, HEq c' c := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hY
  cases eq_of_heq hU
  cases eq_of_heq hV
  exact ⟨c, HEq.rfl⟩

/-- **`HEq` charts have `HEq` configurations `𝐔^Y` and transformations `w_B`.** -/
theorem chart_heq_critical {hG : G.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {Y₁ : Set (Tor (ellT T₁.L T₁.mT))} {Y₂ : Set (Tor (ellT T₂.L T₂.mT))} (hY : HEq Y₁ Y₂)
    {U₁ V₁ : SupportedConfig (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Y₁) N}
    {U₂ V₂ : SupportedConfig (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
      (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' Y₂) N}
    (hU : HEq U₁ U₂) (hV : HEq V₁ V₂) (c₁ : SupportChart hG T₁ P₁ hm₁ Y₁ U₁ V₁)
    (c₂ : SupportChart hG T₂ P₂ hm₂ Y₂ U₂ V₂) (hc : HEq c₂ c₁) :
    HEq c₂.critical c₁.critical ∧ HEq c₂.wB c₁.wB ∧ HEq (supportedConfigValue _ _ c₂.U₀) (supportedConfigValue _ _ c₁.U₀) := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hY
  cases eq_of_heq hU
  cases eq_of_heq hV
  cases eq_of_heq hc
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- **The restrictions of a configuration to the supports of equal sequences are `HEq`.** -/
theorem restrict_heq {hG : G.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {Y₁ : Set (Tor (ellT T₁.L T₁.mT))} {Y₂ : Set (Tor (ellT T₂.L T₂.mT))} (hY : HEq Y₁ Y₂)
    {C₁ : Config N (SequenceAverages.N0 (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)))}
    {C₂ : Config N (SequenceAverages.N0 (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)))}
    (hC : HEq C₁ C₂) :
    HEq (restrictSupport (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
        (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Y₁) C₁)
      (restrictSupport (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
        (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' Y₂) C₂) := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hY
  cases eq_of_heq hC
  exact HEq.rfl

end RetainedSmallField
end CoreLean

end
