module

public import CoreLean.LP3a

@[expose] public section

/-! # The chart of a pair whose configuration equals its real part

BALABAN_CORE.tex, proof of `lem:layer-pair`(iii): "Here `A' = 0`, `B = 0`, and `𝐔^Y = U₀`". `chart_field_self` and
`chart_critical_self` state this for a chart of `(U, U)`; a chart of the restriction of a representative with `A' = 0`
is a chart of `(U, V)` with `V = e^{ia₀·0}U = U` only up to the equality of the two configurations. For such a chart the
deviation vanishes as well (the deviation of `V = U` is that of `U`), so that `𝓗(𝔟_B) = 0` and `𝐔^Y = U₀`
(`chart_self_of_eq`).
* `chart_self_of_eq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **`𝓗(𝔟_B) = 0` and `𝐔^Y = U₀` for a chart of `(U, V)` with `V = U`** (see the module documentation). -/
theorem chart_self_of_eq {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V) (hVU : V = U) :
    d.field = 0 ∧ d.critical = supportedConfigValue T Yf d.U₀ := by
  have hdev : supportDeviation hG Q P hm Y U V = 0 := by rw [hVU]; exact supportDeviation_self U
  have hf : d.field = 0 := by
    have h := d.move.1
    show d.fieldAt V = 0
    unfold SupportChart.fieldAt
    rw [hdev]
    exact h
  refine ⟨hf, ?_⟩
  show AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.fieldAt V) = _
  have hf' : d.fieldAt V = 0 := hf
  rw [hf', smul_zero, AverageHolo.moveC_zero]

end RetainedSmallField
end CoreLean
