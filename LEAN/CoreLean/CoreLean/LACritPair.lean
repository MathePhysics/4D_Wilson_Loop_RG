module

public import CoreLean.RetainedRegularTerms
public import CoreLean.LACritQuad

@[expose] public section

/-! # The restrictions of the critical pairs of two real parts to a cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "For a cube `□` with
`□₀ ⊂ Y^{∼−2}` the two restrictions to `□₀` are representatives of the same set". By `lem:layer-pair`(v) the critical
pair formed with the second real part is the transform by `v` of the first on the bonds of `Y` and at its interior
bonds; on the bonds of `□₀ ⊂ Y^{∼−2}` the restriction of the second is therefore `gaugePair v` of the restriction of the
first (`restrictPair_gauge_eq`).
* `restrictPair_gauge_eq`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The restriction of a transformed configuration and form is the transformed restriction**, when they agree on the
bonds of `X`. -/
theorem restrictPair_gauge_eq {X : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
    {J J' : Form1 N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → Mat ˣ}
    (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = (U.gauge v) μ x)
    (hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → J' μ x = Ad (v x) (J μ x)) :
    restrictPair S X U' J' = gaugePair S v (restrictPair S X U J) := by
  unfold gaugePair restrictPair
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · have hb : b.val ∈ supportBondSet S (fineSet S X) := b.prop
    simp only [restrictSupport]
    rw [hU _ _ hb]
    simp only [Config.gauge, pairConfig, supportedConfigValue, dif_pos hb, restrictSupport]
  · have hb : b.val ∈ supportBondSet S (fineSet S X) := b.prop
    simp only [restrictForm, AdF1, formValue, dif_pos hb]
    exact hJ _ _ hb

end RetainedSmallField
end CoreLean
