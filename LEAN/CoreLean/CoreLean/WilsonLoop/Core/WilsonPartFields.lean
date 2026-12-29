module

public import CoreLean.WilsonLoop.Core.ChainLabelField

/-!
# The Wilson part of a component with the fields of the chain

The Wilson part `𝖶_X(P; f; s)` of a component `X` (Core `def:wilson-part`) is formed with the chain
on the domains `𝖻_X`, `𝖻_X^∼`, `𝖻_X^{∼2}` and `𝖻_X^{∼3}`, at a pair `P = (𝐔, 𝐉)` on `𝖻_X^{∼3}`, the
fields `f` of the term in `X`, and the parameters `s = (s₁, s₂, s₃)`.  `Core/WilsonPart.lean` has it
for three given forms.  This file inserts the fields `𝐇₃`, `𝐇₂`, `𝐇₁` of the chain with parameters
(`def:chain-fields`), which are formed one after the other: `𝐇₃` at the pair, `𝐇₂` at the
configuration `c₃` made with `𝐇₃`, and `𝐇₁` at the configuration `c₂` made with `𝐇₃` and `𝐇₂`.

## Main definitions

* `Label.bodyCubes`: the domains of the body as sets of cubes of `π_n`.
* `Label.ChainFamilies`, `Label.ChainParameters`, `Label.ChainFrames`: the families of walk terms of
  the three sequences, the parameters `s`, and the frames with the configuration `U₂`.
* `Label.AreSmallOld.bodyFirstField`, `.bodyFirstConfig`, `.bodySecondField`, `.bodySecondConfig`,
  `.bodyThirdField`: `𝐇₃`, `c₃`, `𝐇₂`, `c₂` and `𝐇₁` of the body.
* `Label.AreSmallOld.wilsonPartOf`: the Wilson part `𝖶_X(P; f; s)`.
* `Label.AreSmallOld.AreBodyFrames`: the frames are those of the pairs of the chain.
* `Label.AreSmallOld.IsBodyDefined`: the fields are defined, and their data are small.

## Implementation notes

* **The pair** enters through a frame of it, as in `def:chain-fields`; with `k = 1` this is a pair
  in divergence form.  Its configuration is `PairFrame.pairConfig`.
* **The frames** of `(c₃, 𝕁₃)` and of the pair of the third field are arguments
  (`Label.ChainFrames`), and `Label.AreSmallOld.AreBodyFrames` says that they are frames of these
  pairs.  Their existence is `lem:chain-link` with `lem:collar-flow`, and
  `lem:boundary-field-third`.
* **The configuration `U₂`** of the fields of the term (`def:chain-members`) is an argument too.  It
  is read on the bonds with an end in `𝒲₂` only.
* **The parameters** live on the cubes of `𝖻_X^{∼2}`, `𝖻_X^∼` and `𝖻_X` (`Label.IsChainParameters`).
  The parameters `(1, …, 1)`, at which `lem:wilson-part` gives the value of the Wilson part, are not
  of this kind on a large torus.

## References

* Core `def:wilson-part`, `lem:wilson-part`, `def:chain-fields`, `eq:chain-fields`,
  `def:chain-pair`, `def:chain-entries`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The domains of the body as sets of cubes -/

section Cubes

variable {X X' : Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ}

/-- **The cubes of `π_n` in the domain `𝖻_X^{∼k}`** (Core `def:wilson-part`). -/
def bodyCubes (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (k : ℕ) :
    Finset (C.pi n ℓ.ord_le).Idx :=
  Cubes.enlargeIter k ((C.pi n ℓ.ord_le).meeting (ℓ.componentNbhd X 2))

theorem unionSites_bodyCubes : (C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X k) = ℓ.bodyDomain X k :=
  rfl

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- `X` is the only component of `𝒳` which shares a cube with a domain of its body (Core
`def:wilson-part`). -/
theorem AreSmallOld.eq_of_inter_bodyCubes_nonempty (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hk : k ≤ 3) (hX' : X' ∈ 𝒳) (h : (X' ∩ ℓ.bodyCubes X k).Nonempty) : X' = X := by
  by_contra hne
  obtain ⟨i, hi⟩ := h
  obtain ⟨hiX, hik⟩ := mem_inter.1 hi
  have hmem {A : Finset (C.pi n ℓ.ord_le).Idx} (hA : i ∈ A) :
      (C.pi n ℓ.ord_le).centre i ∈ (C.pi n ℓ.ord_le).unionSites A :=
    CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
  exact disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain (h𝒳 X' hX').mem_largeComponents hne hk)
    (hmem hik) (hmem hiX)

/-- `X` is the only component of `𝒳` in a domain of its body. -/
theorem AreSmallOld.eq_of_subset_bodyCubes (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hk : k ≤ 3)
    (hX' : X' ∈ 𝒳) (h : X' ⊆ ℓ.bodyCubes X k) : X' = X :=
  h𝒳.eq_of_inter_bodyCubes_nonempty hX hk hX' ((inter_eq_left.2 h).symm ▸
    nonempty_of_mem_largeComponents (h𝒳 X' hX').mem_largeComponents)

/-- **The domains of the body contain every component of `𝒳` with which they share a cube** (Core
`def:chain-pair`, `def:wilson-part`). -/
theorem AreSmallOld.subset_bodyCubes (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hk : k ≤ 3) :
    ∀ X' ∈ 𝒳, (X' ∩ ℓ.bodyCubes X k).Nonempty → X' ⊆ ℓ.bodyCubes X k := fun X' hX' h ↦ by
  rw [h𝒳.eq_of_inter_bodyCubes_nonempty hX hk hX' h, ← CubeGrid.unionSites_subset_unionSites,
    unionSites_bodyCubes]
  exact unionSites_subset_bodyDomain

end Cubes

/-! ### The families, the parameters and the frames -/

/-- **The families of walk terms of the three sequences of the chain** (Core `def:chain-fields`,
`def:parameter-operators`): of the new sequence, of the outer part of the cut sequence, and of the
sequence of the label, each read with the block size `M_w` of the walks. -/
structure ChainFamilies [NeZero N] {G : GaugeGroup N} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) (κ : ℝ) where
  /-- The exponent of the block size `M_w = L^{eW}` of the walks. -/
  eW : ℕ
  /-- `M_w` divides `M_c` (Core `eq:layer-condition`). -/
  eW_le : eW ≤ 𝔟.eMc
  /-- The families of the new sequence, for `𝐇₃`. -/
  new : ParameterFamilies newWalkSeq[h𝒳, hL, eW_le.trans 𝔟.eMc_le_eM].toSeqDom 𝔟.hG C.eM n κ
  /-- The families of the outer part of the cut sequence, for `𝐇₂`. -/
  outer : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, eW_le].toSeqDom 𝔟.hG C.eM n κ
  /-- The families of the sequence of the label, for `𝐇₁`. -/
  label : ParameterFamilies (ℓ.toDomainSeq.reblock eW (eW_le.trans 𝔟.eMc_le_eM)).toSeqDom 𝔟.hG
    C.eM n κ

/-- `M_w` divides the block size `M` of the labels. -/
theorem ChainFamilies.eW_le_eM [NeZero N] {G : GaugeGroup N} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
    {𝔟 : BoundaryParams C G} {κ : ℝ} (E : ChainFamilies h𝒳 hL 𝔟 κ) : E.eW ≤ C.eM :=
  E.eW_le.trans 𝔟.eMc_le_eM

/-- **The parameters `s = (s₁, s₂, s₃)` of the chain**, functions on the cubes of `π_n` (Core
`def:chain-fields`). -/
structure ChainParameters (ℓ : Label C n) where
  /-- The parameters of `𝐇₃`. -/
  s₃ : (C.pi n ℓ.ord_le).Idx → ℂ
  /-- The parameters of `𝐇₂`. -/
  s₂ : (C.pi n ℓ.ord_le).Idx → ℂ
  /-- The parameters of `𝐇₁`. -/
  s₁ : (C.pi n ℓ.ord_le).Idx → ℂ

/-- **The frames of the second and the third field, and the configuration `U₂`** (Core
`def:chain-fields`), on a lattice. -/
structure ChainFrames (N m : ℕ) where
  /-- The frame of the pair `(c₃, 𝕁₃)`, with the transformation `k₃`. -/
  first : PairFrame N m
  /-- The frame of the pair of the third field, with the transformation `𝗄₂`. -/
  second : PairFrame N m
  /-- The configuration `U₂` of the fields of the term. -/
  inner : Config N m

/-! ### The fields and the configurations of the body -/

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N]

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (φ : ℕ → Site C.size → ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ) (F : PairFrame N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size)

/-- **The field `𝐇₃` of the chain of the body** (Core `eq:chain-fields`, `def:wilson-part`), at the
pair of the frame `F` on `𝖻_X^{∼3}`. -/
def bodyFirstField : Form1 N C.size :=
  h𝒳.firstField hL 𝔫 R s 𝒵.box (ℓ.bodyCubes X 3) t.s₃ E.new F

/-- **The configuration `c₃` of the chain of the body**, on `𝖻_X^{∼2}` (Core `def:chain-pair`(iii),
`def:wilson-part`), formed with `𝐇₃`. -/
def bodyFirstConfig : Config N C.size :=
  h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 2) 𝒵.chain
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t))

/-- **The field `𝐇₂` of the chain of the body** (Core `eq:chain-fields`, `def:wilson-part`), at the
pair `(c₃, 𝕁₃)` on `𝖻_X^{∼2}` in its frame. -/
def bodySecondField : Form1 N C.size :=
  h𝒳.secondField hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2) t.s₂ E.outer
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig 𝔣.first

/-- **The configuration `c₂` of the chain of the body**, on `𝖻_X^∼` (Core `def:chain-pair`(iv),
`def:wilson-part`), formed with `𝐇₃` and `𝐇₂`. -/
def bodySecondConfig : Config N C.size :=
  h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2)
    𝒵.chain (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0
      (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F f t 𝔣) (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t))

/-- **The data `𝖵^{(0)}[𝐔]` of the label of the body**, on `𝖻_X` (Core `def:chain-pair`(i),
`def:wilson-part`). -/
def bodyLabelData : ComplexData N C.toScales :=
  (𝒵.chainAt (f X)).pairLabelData P.toOperationParams 𝒳
    (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0) (ℓ.bodyDomain X 0)

/-- **The field `𝐇₁` of the chain of the body** (Core `eq:chain-fields`, `def:wilson-part`), at the
pair of the third field on `𝖻_X^∼` in its frame. -/
def bodyThirdField : Form1 N C.size :=
  h𝒳.thirdField hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 1) t.s₁ E.label
    (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 F f) 𝔣.second

/-- **The Wilson part `𝖶_X(P; f; s)` of a component** (Core `def:wilson-part`), at the pair `P` of
the frame `F`, the fields `f` of the term, and the parameters `s`, here `t`: `wilsonPart` at the
three fields of the chain of the body.

As `wilsonPart`, it depends on the centre `𝒵`, which the Core fixes (`def:chain-pair`, the last
paragraph) and which is any centre here.  That the value is the same for two centres whose
polydiscs contain the data is not proved. -/
def wilsonPartOf : ℂ :=
  h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 F.pairConfig f (h𝒳.bodyThirdField hL 𝔫 R s X 𝒵 E F f t 𝔣)
    (h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E F f t 𝔣) (h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E F t)

/-- **The frames are those of the pairs of the chain of the body** (Core `def:chain-fields`,
`def:chain-entries`(i), (iii)): `𝔣.first` is a frame of `(c₃, 𝕁₃)` on `𝖻_X^{∼2}`, and `𝔣.second` is
a frame of the pair of the third field on `𝖻_X^∼`, the configuration which is `c₂` on the bonds of
`𝒴` and `U₂` on the others, with `𝐉 = θJ_𝖢 + (1 - θ)𝕁₂`.  The second entries are compared at the
interior bonds.  That there are such frames is `lem:chain-link` with `lem:collar-flow`, and
`lem:boundary-field-third`. -/
structure AreBodyFrames : Prop where
  /-- The configuration of the first frame is `c₃`. -/
  first_config : EqOnBondsIn (ℓ.bodyDomain X 2) 𝔣.first.pairConfig
    (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f t)
  /-- The second entry of the first frame is `𝕁₃ = J(c₃)`. -/
  first_entry : ∀ b ∈ innerBondsIn (ℓ.bodyDomain X 2),
    𝔣.first.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      (h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E F f t) b.1 b.2
  /-- The configuration of the second frame is `c₂` on `𝒴`, continued by `U₂`. -/
  second_config : EqOnBondsIn (ℓ.bodyDomain X 1) 𝔣.second.pairConfig
    (ℓ.cutPairConfig P.toOperationParams 𝒳 (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F f t 𝔣) 𝔣.inner)
  /-- The second entry of the second frame is `θJ_𝖢 + (1 - θ)𝕁₂`, with `𝕁₂ = J(c₂)`. -/
  second_entry : ∀ b ∈ innerBondsIn (ℓ.bodyDomain X 1),
    𝔣.second.pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
      ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG
        (ℓ.chainCutoff P.toOperationParams 𝒳 𝔫.cubeTest.eMc (11 / 2))
        (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F f t 𝔣) 𝔣.inner (current (C.spacing 0 : ℂ)
          𝔫.cubeTest.hG (h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E F f t 𝔣)) b.1 b.2

/-- **The fields of the chain of the body are defined, with small data** (Core
`prop:parameter-field`(iii), (vii), at the three pairs): the parameters live on the cubes of
`𝖻_X^{∼2}`, `𝖻_X^∼` and `𝖻_X`, the quadruples of the three frames are admissible on the cubes of the
fields, and the constraint fields, with the source in the case of `𝐇₁`, are smaller than `c₁₂` when
multiplied by `a e^{112κ}`.  With `a = 1` this is the condition of the definition, and with `a = 16`
that of the covariance (`prop:parameter-field`(vi)).  In the Core these conditions are conclusions:

* for `𝐇₃`, of `lem:boundary-field-first`, with `lem:argument-admissible` for the quadruple;
* for `𝐇₂`, of `lem:boundary-field-second`, with `lem:frame-admissible`;
* for `𝐇₁`, of `lem:boundary-field-third`, with `lem:glued-admissible`. -/
structure IsBodyDefined (a : ℝ) : Prop where
  /-- The parameters and the frame of `𝐇₃`. -/
  first : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsCubeFieldDefined E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) t.s₃ F
      (Cubes.shrink 1 (ℓ.bodyCubes X 3))
  /-- The constraint field of `𝐇₃` is small. -/
  first_small : newWalkSeq[h𝒳, hL, E.eW_le_eM].IsSmallCubeData E.new
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 3)) t.s₃ F a
      (h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box E.eW_le_eM F.pairConfig)
  /-- The parameters and the frame of `𝐇₂`. -/
  second : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first
      (Cubes.shrink 1 (ℓ.bodyCubes X 2))
  /-- The constraint field of `𝐇₂` is small. -/
  second_small : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsSmallCubeData E.outer
    (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) t.s₂ 𝔣.first a
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams E.eW_le
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 F.pairConfig f 0 0 0).cutReference F.pairConfig
          𝔣.first.pairConfig)
  /-- The parameters and the frame of `𝐇₁`. -/
  third : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label
    (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁
    𝔣.second (Cubes.shrink 1 (ℓ.bodyCubes X 1))
  /-- The constraint field and the source of `𝐇₁` are small. -/
  third_small : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsSmallCubeSource E.label
    (ℓ.labelFieldCentre 𝒳 (ℓ.bodyCubes X 1)) t.s₁ 𝔣.second a
      (h𝒳.smoothPairSource 𝔫.toBoundaryParams hL 𝔣.second.pairConfig
        (𝔣.second.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows E.eW_le_eM 𝒳 (h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 F f) 𝔣.second.pairConfig)

end Defs

end AreSmallOld

end CoreLean.WilsonLoop.Label
