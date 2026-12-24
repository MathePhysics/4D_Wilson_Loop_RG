module

public import CoreLean.LP4e

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4f: derived charts are support charts

A chart of `def:derived-minimiser` (`DerivedChart`) for the minimal sequence `𝖲 = derivedSeq` of `X` has the fields of a
chart of `lem:layer-pair` (`SupportChart`) for the sequence `𝖲` and the support `X`, with the same types, so that the
lemmata on support charts (`chart_moved_analyticAt`, `derived_real_point`, `same_base_moved`, `exp_deviation`) apply to
it; and conversely.
* `DerivedChart.toSupport`, `SupportChart.toDerived`, `DerivedChart.config_eq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc n : ℕ} {hn : n ≤ S.k} {hmc : mc ≤ S.mT}
  {hm : P.m₁ ≤ mc} {X : Set (Tor (ellT S.L S.mT))}

/-- A derived chart as a support chart. -/
def DerivedChart.toSupport {U V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N}
    (d : DerivedChart S hG P mc n hn hmc hm X U V) :
    SupportChart hG (derivedSeq S hG P mc n hn hmc X) P hm X U V :=
  ⟨d.ε₁, d.U₀, d.hΩ, d.D, d.F₀, d.nonneg, d.admissible, d.data_mem, d.data, d.defined, d.small, d.minimal, d.axial,
    d.move, d.continuation⟩

/-- A support chart for the minimal sequence as a derived chart. -/
def SupportChart.toDerived {U V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N}
    (d : SupportChart hG (derivedSeq S hG P mc n hn hmc X) P hm X U V) :
    DerivedChart S hG P mc n hn hmc hm X U V :=
  ⟨d.ε₁, d.U₀, d.hΩ, d.D, d.F₀, d.nonneg, d.admissible, d.data_mem, d.data, d.defined, d.small, d.minimal, d.axial,
    d.move, d.continuation⟩

/-- The configuration of a derived chart is `U(B)` of the support chart at the deviation. -/
theorem DerivedChart.config_eq {U V : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
    (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N}
    (d : DerivedChart S hG P mc n hn hmc hm X U V) :
    d.config = d.toSupport.moved (supportDeviation hG (derivedSeq S hG P mc n hn hmc X) P hm X U V) := rfl

end RetainedSmallField
end CoreLean

end
