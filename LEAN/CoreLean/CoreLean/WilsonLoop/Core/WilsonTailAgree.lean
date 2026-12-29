module

public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.WilsonTailInnerBonds

/-!
# The agreements of the data of the Wilson tail

`lem:wilson-tail` compares five minimisers near a small and old component `X`: the third link
`c₁` of the chain on the body, the minimiser `c₃^full`, the configuration `c^{(0)}_X` of the label
in `X`, that of the box and the one with free data.  In each of the five brackets the data of two
of them agree on the bonds which are not near the place where the plaquettes of the bracket are.
This follows from the definition of the data alone.  So it is stated here for data with values in
the matrices, as at a complex pair (`lem:wilson-tail-complex`); the statements for data with values
in the group are those for their embedding (`Label.WilsonTailDataAgree`).

## Main statements

* `CoreLean.WilsonLoop.Label.WilsonTailPairAgree`: what the definitions of the data give.
* `CoreLean.WilsonLoop.Label.WilsonTailPairAgree.innerBonds`, `….boxBonds`, `….body_top`,
  `….collarBonds`: the agreements of the brackets (1), (3), (4) and (5).

## References

* Core, `lem:wilson-tail`, `lem:wilson-tail-complex`, `def:wilson-part`, `def:chain-pair`(i),
  `def:label-data`(i), (iii), `def:box-pair`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ P X) in
/-- **The agreements of the data of the Wilson tail, with values in the matrices** (Core,
`lem:wilson-tail`, `lem:component-hypotheses`(ii), `def:chain-pair`(i), `def:label-data`(i), (iii),
`def:box-pair`), for the averages `A` of a configuration, the data `V₁` of the body, the data `V₀`
of the component and the field `V` of the box. -/
structure WilsonTailPairAgree (𝔟 : BoundaryParams C G) (A V₁ V₀ : ComplexData N C.toScales)
    (V : Config N (C.cellNum n)) : Prop where
  /-- Chain data on the original layers in the body, including the shared field on `W_h^{∼1}`
  (`def:chain-pair`(i), `def:label-data`(i), (iii)): `V₁` is `V₀` in `X^{∼-1}`, and `A`
  elsewhere. -/
  chain : ∀ i (hi : i ≤ C.k), ∀ c ∈ ℓ.toDomainSeq.layerBonds i hi,
    c ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
    V₁ i c.1 c.2 = if c ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i c.1 c.2
      else A i c.1 c.2
  /-- On the bonds of the layers of the label localised to `X` with no end in the second shrink
  `X^{∼-2}`, `V₀` is the straight extension of `A` from the order `n`. -/
  label : ∀ i (hi : i ≤ C.k),
    ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
    c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
    c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
      V₀ i c.1 c.2 = C.complexStraightData n ℓ.ord_le (A n) i c.1 c.2
  /-- The top datum of the box agrees with `A` off the box: on the bonds of `T^{(n)}` in `X` with no
  end in `Λ_X`. -/
  outer : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
    V c.1 c.2 = A n c.1 c.2

namespace WilsonTailPairAgree

variable {𝔟 : BoundaryParams C G} {A V₁ V₀ : ComplexData N C.toScales}
  {V : Config N (C.cellNum n)} (h : ℓ.WilsonTailPairAgree P X 𝔟 A V₁ V₀ V)
include h

/-- **The top data of the body off the second shrink** (Core, `lem:wilson-tail`(4),
`def:label-data`(i), (iii)) are the averages, in the first shrink since the label data are. -/
theorem body_top (hL : 28 ≤ C.L) (c) (hc : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le)
    (hY : c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0))
    (ho : c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.componentInterior X 2)) :
    V₁ n c.1 c.2 = A n c.1 c.2 := by
  rw [h.chain n _ c hc hY]
  split_ifs with hI
  · rw [h.label n _ c (mem_labelSeqOn_layerBonds_of_componentInterior 𝔟 hL hc hI)
      (Scales.bondsWithin_mono (componentInterior_subset X) hI) ho, Scales.complexStraightData_self]
  · rfl

/-- **The data of the body and of the component** (Core, `lem:wilson-tail`(1)) agree on the bonds of
the label in `X`, and at the new bonds those of the component are the straight extension of those of
the body. -/
theorem innerBonds (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) :
    (∀ i (hi : i ≤ C.k),
      ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
      c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
      c ∈ ℓ.toDomainSeq.layerBonds i hi → V₁ i c.1 c.2 = V₀ i c.1 c.2) ∧
    ∀ i (hi : i ≤ C.k),
      ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
      c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
      c ∉ ℓ.toDomainSeq.layerBonds i hi →
      V₀ i c.1 c.2 = C.complexStraightData n ℓ.ord_le (V₁ n) i c.1 c.2 :=
  hX.wilsonInner_data 𝔟 hL (fun i hi c hc hw ↦
    h.chain i hi c hc (Scales.bondsWithin_mono unionSites_subset_bodyDomain hw)) h.label

/-- **The data of the component and of the box** (Core, `lem:wilson-tail`(5)) agree on the bonds of
the label localised to `X` off the second shrink: both are the straight extension of `A` from the
order `n`. -/
theorem collarBonds (hX : ℓ.IsSmallOld P X) (i) (hi : i ≤ C.k)
    (c) (hc : c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi)
    (hw : c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (ho : c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) :
    C.complexStraightData n ℓ.ord_le V i c.1 c.2 = V₀ i c.1 c.2 := by
  rw [h.label i hi c hc hw ho]
  exact hX.complexStraightData_eq_of_outerBonds h.outer (DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc) hw fun h ↦
      ho (Scales.bondsMeeting_mono hX.treatedBox_subset_componentInterior_two h)

/-- **The data of the box and the free data** (Core, `lem:wilson-tail`(3), `def:box-pair`) agree at
the bonds in `X` with no end in `Λ_X`, for a sequence with `Ω_{n+1} = ∅`. -/
theorem boxBonds (hX : ℓ.IsSmallOld P X) {e R : ℕ} {he : e ≤ C.mT}
    {S : DomainSeq C.toScales e he R} (hS : S.Ω (n + 1) = ∅) (i) (hi : i ≤ C.k)
    (c) (hc : c ∈ S.layerBonds i hi) (hw : c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (ho : c ∉ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    C.complexStraightData n ℓ.ord_le (A n) i c.1 c.2 =
      C.complexStraightData n ℓ.ord_le V i c.1 c.2 :=
  (hX.complexStraightData_eq_of_outerBonds h.outer (DomainSeq.le_of_mem_layerBonds hS hc) hw
    ho).symm

end WilsonTailPairAgree

end CoreLean.WilsonLoop.Label
