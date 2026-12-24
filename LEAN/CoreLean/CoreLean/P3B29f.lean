module

public import CoreLean.P3B29e

@[expose] public section

/-! # `lem:layer-pair`(i), P3B29f: `𝐔^Y` and `T` are `G`-valued for real `B` and `W`

For `B` with values in `𝔤`, the chart's `move` gives `𝓗(B)` with values in `𝔤` and `w_B ∈ G`; so
`𝐔^Y = e^{ia₀𝓗(B)}U₀ ∈ G` on the bonds of the support (`U₀` regular, `exp_mem_of_lie`), and `T = w_B⁻¹W ∈ G` when
`W ∈ G` (P3B29d).
* `chart_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝐔^Y` and `T` are `G`-valued for real `B` and `W`** (see the module documentation). -/
theorem chart_real {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V)
    (hBreal : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lie)
    (hW : ∀ x, blockChainTransport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (supportedConfigValue _ _ V) x ∈ G.carrier) :
    (∀ b : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y),
      d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier := by
  obtain ⟨-, -, hAll⟩ := d.move
  have hR := (hAll (supportDeviation hG Q P hm Y U V) d.small
    (fun c => G.lie_subset_lieC (hBreal c))).2.2.2.2.2.2.2.2.1 hBreal
  have hField : ∀ μ x, d.field μ x ∈ G.lie := hR.1
  have hwB : ∀ x, d.wB x ∈ G.carrier := hR.2.1
  refine ⟨fun b => ?_, fun x => ?_⟩
  · have hU0 : supportedConfigValue _ _ d.U₀ b.val.1 b.val.2 ∈ G.carrier := by
      unfold supportedConfigValue
      split_ifs
      · exact d.minimal.2.1.1 _
      · exact G.carrier.one_mem
    unfold SupportChart.critical
    simp only [AverageHolo.moveC, Pi.smul_apply]
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hField _ _) _)) hU0
  · unfold SupportChart.transport SupportChart.transportAt
    exact G.carrier.mul_mem (G.carrier.inv_mem (hwB x)) (hW x)

end CoreLean.RetainedSmallField

end
