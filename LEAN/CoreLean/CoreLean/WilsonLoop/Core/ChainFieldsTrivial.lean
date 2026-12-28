module

public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.LabelDataTrivial

/-!
# The fields of the chain of a body at the trivial pair

The hypotheses of the locality of the Wilson part (`Label.AreSmallOld.wilsonPartOf_congr`) hold
together at one object: the pair `(1, 0)`, trivial fields of the term, a trivial centre, and the
frames `(1, 0, 0, 0)` with `k = 1`.  There the configurations `c₃` and `c₂` of the chain are `1`,
the constraint fields and the source vanish, and so the fields of the chain are defined with small
data (`Label.AreSmallOld.IsBodyDefined`), and the frames are those of the pairs of the chain
(`Label.AreSmallOld.AreBodyFrames`).

## Main definitions

* `Label.BodyCentre.IsTrivial`: a centre of a body whose data and fields are `1`.
* `Label.ComponentFields.trivial`, `Label.ChainFrames.trivial`: the trivial fields of the term in a
  component, and the trivial frames.

## Main statements

* `Label.AreSmallOld.areBodyFrames_one`, `Label.AreSmallOld.isBodyDefined_one`: the two conditions
  at the trivial pair, for every trivial centre, all parameters which live on the cubes of the
  body, and families with positive radii.
* `Label.AreSmallOld.exists_isTrivial`: trivial centres exist, in the setting of `thm:minimiser`
  and at the numbers of `prop:free-data`.
* `Label.AreSmallOld.exists_isBodyDefined_areBodyFrames`: hence the hypotheses of the locality of
  the Wilson part hold together at one object, for the families of `Label.exists_chainFamilies`.

## Implementation notes

* **The radii and the bounds** of a trivial centre are free, up to those of `prop:free-data`: the
  background fields vanish at the data of the centre whatever they are
  (`DomainSeq.complexAxialForm_self`).
* **Where the uniqueness is used.**  The data of the stages at the centre are given by the minimiser
  in the axial gauge, and the function `B(B')` of the box is a chosen one.  That they are trivial at
  trivial data is the uniqueness in `thm:minimiser` and in `prop:free-data`(i).

## References

* Core `def:chain-fields`, `def:wilson-part`, `lem:wilson-part`, `def:chain-pair`,
  `def:chain-entries`, `prop:parameter-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

/-! ### A link of the chain at trivial data -/

namespace DomainSeq

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')

omit [NeZero R'] in
/-- The constraint field `0` stays `0` when it is cut. -/
theorem cutRows_zero (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) :
    D.cutRows (N := N) B 0 = 0 :=
  funext fun _ ↦ ite_self _

omit [NeZero R] in
/-- The regular data of a link at trivial data are trivial. -/
theorem realLinkData_one [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) :
    D.realLinkData hr 1 1 = 1 := by
  rw [realLinkData, Data.averages_one, Data.piecewise_self]

/-- **The minimiser about a centre is trivial at the data `1`** (Core `def:chain-pair`(ii)), for a
centre with trivial data and a trivial field. -/
theorem centredMinimiser_one [NeZero N] (hG : G.LieInput) (Y : Finset (Site S.size))
    {Z : MinimiserCentre G S} (hd : Z.data = 1) (hf : Z.field = 1) :
    D.centredMinimiser hG Y Z 1 = 1 := by
  have h : (1 : Data G S).toComplex = 1 := rfl
  rw [centredMinimiser, hd, hf, h, ComplexData.piecewise_self, ← h, ComplexData.toLayer_toComplex,
    complexAxialMinimiser_self, GField.toConfig_one]

/-- **The configuration of a link is trivial** (Core `def:chain-pair`), for the data `1`, the
vanishing form, the configuration `1`, and a centre with trivial data and a trivial field. -/
theorem linkMinimiser_one [NeZero N] (hG : G.LieInput) (Y : Finset (Site S.size))
    {Z : MinimiserCentre G S} (hd : Z.data = 1) (hf : Z.field = 1) :
    D.linkMinimiser D' hG Y Z 1 0 1 = 1 := by
  rw [linkMinimiser_eq_centredMinimiser, linkData_zero, Scales.complexAverages_one,
    ComplexData.piecewise_self, centredMinimiser_one _ _ _ hd hf]

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- The radii of supplied families are positive. -/
private theorem radii_pos [NeZero N] {T : SeqDom} {hG : G.LieInput} {m k : ℕ} {κ : ℝ}
    {L : ℕ} {W : LocalisationWalkConstants L} {E : ParameterFamilies T hG m k κ} {γ : ℝ}
    (hγ : 0 < γ) (h : W.IsSupplied γ E) : 0 < E.ccube ∧ 0 < E.cE ∧ 0 < E.γ ∧ 0 ≤ E.c₁₂ := by
  rw [h.ccube_eq, h.cE_eq, h.γ_eq, h.c₁₂_eq]
  exact ⟨W.cE_pos.trans_le W.cE_le, W.cE_pos, hγ, W.c₁₂_pos.le⟩

/-! ### The source at the trivial pair -/

/-- **The source `𝔧` vanishes at the trivial pair** (Core `eq:cut-source`): the current of the
trivial configuration is `0`. -/
theorem AreSmallOld.pairSource_one [NeZero N] {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (θ θ₁ : Site C.size → ℝ) :
    h𝒳.pairSource 𝔟 hL θ θ₁ 1 0 = 0 := by
  have hz (m : ℕ) (e : C.size = m) : Form1.cast e (0 : Form1 N C.size) = 0 :=
    map_zero (Form1.castₗ e)
  have hμ : h𝒳.pairLiftData 𝔟 hL 1 = 0 := by
    have h : bondLiftAdjoint (S := outerSeq[h𝒳, hL, 𝔟].toSeqDom) 𝔟.hG 1 0 = 0 := by
      rw [bondLiftAdjoint, WalkLocal.retainedNestedLayerTranspose, map_zero, map_zero]
    rw [pairLiftData, current_one, hz, Config.cast_one, h]
    exact Set.indicator_zero _ _
  rw [pairSource, hμ, hz]
  refine (congrArg _ ?_).trans (map_zero (Form1.castₗ (DomainSeq.size_eq_N0 _).symm))
  funext i x
  rw [cutSource, QseqStar_apply_eq_zero (μ := fun c ↦ _ • (0 : LBond _ → Matrix _ _ ℂ) c)
    fun c hc ↦ (hc (smul_zero _)).elim]
  simp

/-! ### The trivial objects of a body -/

/-- The data of the label glued from trivial data are trivial (Core `def:chain-pair`(i)). -/
theorem gluedLabelData_one {α : Type*} [One α] {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (Y : Finset (Site C.size)) :
    ℓ.gluedLabelData (α := α) P 𝒳 Y 1 (fun _ ↦ 1) 1 = 1 := by
  funext i μ y
  rw [gluedLabelData]
  split_ifs
  exacts [rfl, Function.piecewiseFamily_eq (fun _ _ ↦ rfl) fun _ ↦ rfl]

/-- The trivial fields of the term in a component: `F = 1`, `B' = 0`, `B_j = 0`. -/
def ComponentFields.trivial (C : CubeSystem) (n : ℕ) (P : OperationParams) (G : GaugeGroup N) :
    ComponentFields C n P G := ⟨1, 0, fun _ _ ↦ 0⟩

/-- The trivial frames: those of the pair `(1, 0)`, and the configuration `U₂ = 1`. -/
def ChainFrames.trivial (N m : ℕ) : ChainFrames N m := ⟨.ofPair 1 0, .ofPair 1 0, 1⟩

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **A trivial centre of a body** (Core `def:chain-pair`, `def:wilson-part`), at the components
`𝒳`: the data and the fields of the chain, of the stages and of the boxes which `c₃`, `c₂` and the
data of the label read are `1`.  At the boxes the radius and the bound of the function `B(B')` are
those for which `prop:free-data` holds at the outer field `1`.  The other radii and bounds, and the
centres of the two minimisers which enter only the actions, are free. -/
structure BodyCentre.IsTrivial (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) :
    Prop where
  /-- The gauge field of the centre of the chain is `1`. -/
  base : 𝒵.chain.base = 1
  /-- The fields `V^r_Λ` of the boxes are `1`. -/
  boxField : 𝒵.chain.boxField = 1
  /-- The reference data `V₀` of the boxes are `1`. -/
  cutReference : 𝒵.chain.cutReference = 1
  /-- The continuation of `c₃` at the centre is `1`. -/
  field₃ : 𝒵.chain.field₃ = 1
  /-- The continuation of `c₂` at the centre is `1`. -/
  field₂ : 𝒵.chain.field₂ = 1
  /-- The data of every stage are `1`. -/
  label_data : ∀ X (hX : X ∈ 𝒳) (m : ℕ),
    (h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord m = 1
  /-- The field at the centre of every stage is `1`. -/
  label_field : ∀ X ∈ 𝒳, ∀ m, (𝒵.label X).field m = 1
  /-- The outer field of every box is `1`. -/
  box_outer : ∀ X ∈ 𝒳, (𝒵.box X).outer = 1
  /-- The background field at the centre of every box is `1`. -/
  box_field : ∀ X ∈ 𝒳, (𝒵.box X).field = 1
  /-- The radii of the outer fields are nonnegative. -/
  outerRadius_nonneg : ∀ X ∈ 𝒳, 0 ≤ (𝒵.box X).outerRadius
  /-- `prop:free-data` holds at the outer field `1`, with the numbers of the centre. -/
  freeData : ∀ X ∈ 𝒳, ∃ B₈ : ℝ,
    (𝒵.box X).outerBound = B₈ * (C.M : ℝ) ^ 6 * (𝒵.box X).outerRadius ∧
    𝔫.cubeTest.FreeDataProperty 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) 1 1 (𝒵.box X).outerRadius s B₈

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
  {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ} {t : ℓ.ChainParameters}

section Trivial

variable (H : 𝒵.IsTrivial h𝒳 hL 𝔫 s) (ha : 0 ≤ 𝔫.cubeTest.a₀v) (hs : 0 ≤ s)

include H ha hs

/-- **The box of a component at the averages `1`** (Core `def:box-pair`): the background `V^r_Λ[1]`,
the representative `F^d` and the reference data `V_0[1]` are `1`. -/
theorem box_one (hX : X ∈ 𝒳) :
    ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (𝒵.box X) 1 = 1 ∧
      ℓ.boxPairMatchedFieldAt P 𝔫 s X (R X) (𝒵.box X) 1 = 1 ∧
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) 1 = 1 := by
  have hR := (h𝒳 X hX).isFreeDataRegion
  have hz := H.box_outer X hX
  have hε := H.outerRadius_nonneg X hX
  obtain ⟨B₈, hβ, hF⟩ := H.freeData X hX
  have hf := hβ ▸ hF.holomorphic
  have h₁ := hF.one_mem_freeCriticalSet ha hs
  exact ⟨CubeTestParams.boxPairBackground_one hR hz hf hε hF.orbit h₁,
    CubeTestParams.boxPairMatchedField_one hR hz hf hε hF.orbit h₁,
    CubeTestParams.boxPairReference_one hR hz hf hε hF.orbit h₁ (H.box_field X hX)⟩

omit [CompactSpace G.carrier] [NeZero N] H ha hs in
private theorem glueBoxes_one {W : Finset (C.pi n ℓ.ord_le).Idx → Config N (C.cellNum n)}
    (h : ∀ X ∈ 𝒳, W X = 1) : ℓ.glueBoxes P 𝒳 W 1 = 1 := by
  funext μ y
  exact Function.piecewiseFamily_eq (fun X hX ↦ by rw [h X hX.1]) fun _ ↦ rfl

/-- **The data `𝖥^Λ[1]` are trivial** (Core `def:chain-fields`). -/
theorem matchedBoxData_one : ℓ.matchedBoxData P 𝒳 𝔫 R s 𝒵.box 1 = 1 := by
  have h : ComplexData.ofLayer n (1 : Config N (C.cellNum n)) = 1 := Pi.mulSingle_one _
  rw [matchedBoxData, pairBoxData, Scales.complexAverages_one, Pi.one_apply,
    glueBoxes_one fun X hX ↦ (box_one H ha hs hX).2.1, h, ComplexData.piecewise_self]

/-- **The arguments of the chain at the trivial configuration** (Core `def:chain-pair`(i)) and the
trivial fields of the term are trivial. -/
theorem pairArguments_one (H₁ H₂ H₃ : Form1 N C.size) :
    h𝒳.pairArguments hL 𝔫 R s 𝒵 1 (fun _ ↦ .trivial C n P.toOperationParams G) H₁ H₂ H₃ =
      ⟨1, 1, 1, fun _ ↦ 1, H₁, H₂, H₃⟩ := by
  have h : ComplexData.ofLayer n (1 : Config N (C.cellNum n)) = 1 := Pi.mulSingle_one _
  have hA (X) : (ComponentFields.trivial C n P.toOperationParams G).starForms ℓ X =
      fun _ _ ↦ 0 := by
    funext m hm μ y
    exact Set.indicator_apply_eq_zero.2 fun _ ↦ rfl
  rw [pairArguments, Scales.complexAverages_one, Pi.one_apply,
    glueBoxes_one fun X hX ↦ (box_one H ha hs hX).1]
  congr 1
  · rw [glueBoxes_one (W := fun X ↦ ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) 1 n)
      fun X hX ↦ congrFun (box_one H ha hs hX).2.2 n, h]
  · funext X
    split_ifs with hX
    · rw [(box_one H ha hs hX).2.2, hA]
      exact (congrArg (fun W ↦ (h𝒳 X hX).pairLabelData hL 𝔫 _ W _ 0)
        ((h𝒳 X hX).lastStageData_one hL 𝔫)).trans
          (IsSmallOld.pairLabelData_one (H.label_data X hX) (H.label_field X hX) 0)
    · rfl

/-- The constraint field of `𝐇₃` vanishes at the trivial pair. -/
theorem firstFieldRows_one {eW : ℕ} (hw : eW ≤ C.eM) :
    h𝒳.firstFieldRows hL 𝔫 R s 𝒵.box hw 1 = 0 := by
  rw [firstFieldRows, matchedBoxData_one H ha hs, Scales.complexAverages_one,
    RetainedGauge.principalConstraintField_self']

/-- **The field `𝐇₃` vanishes at the trivial pair** (Core `eq:chain-fields`). -/
theorem bodyFirstField_one : h𝒳.bodyFirstField hL 𝔫 R s X 𝒵 E (.ofPair 1 0) t = 0 := by
  rw [bodyFirstField, firstField, PairFrame.pairConfig_ofPair, firstFieldRows_one H ha hs,
    DomainSeq.paramCubeField_zero]

omit ha hs in
/-- The data of the centre of `c₃` are `1` (Core `def:chain-pair`(iii)). -/
theorem firstLink_data_one : (h𝒳.firstLink 𝔫.toBoundaryParams hL 𝒵.chain).data = 1 := by
  have h : Data.ofLayer (S := C.toScales) n (1 : GField G (C.cellNum n)) = 1 :=
    Pi.mulSingle_one _
  rw [firstLink, H.base, H.boxField, chainBoxData, h, Data.averages_one, Data.piecewise_self,
    DomainSeq.realLinkData_one]

omit ha hs in
/-- The data of the centre of `c₂` are `1` (Core `def:chain-pair`(iv)). -/
theorem secondLink_data_one : (h𝒳.secondLink 𝔫.toBoundaryParams hL 𝒵.chain).data = 1 := by
  rw [secondLink, H.base, H.cutReference, H.field₃, chainCutData, Data.averages_one,
    Data.piecewise_self, Data.piecewise_self, DomainSeq.realLinkData_one]

/-- **The configuration `c₃` is trivial at the trivial pair** (Core `def:chain-pair`(iii)). -/
theorem bodyFirstConfig_one : h𝒳.bodyFirstConfig hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
    (fun _ ↦ .trivial C n P.toOperationParams G) t = 1 := by
  have h : ComplexData.ofLayer n (1 : Config N (C.cellNum n)) = 1 := Pi.mulSingle_one _
  rw [bodyFirstConfig, PairFrame.pairConfig_ofPair, pairArguments_one H ha hs,
    bodyFirstField_one H ha hs, firstConfig, pairBoxData, Scales.complexAverages_one, h,
    ComplexData.piecewise_self]
  exact DomainSeq.linkMinimiser_one _ _ _ _ (firstLink_data_one H) H.field₃

omit H ha hs [NeZero N] in
/-- The data `𝖵^c` are trivial at trivial data (Core `def:chain-pair`(i)). -/
theorem pairCutData_one :
    ℓ.pairCutData P.toOperationParams 𝒳 (1 : ComplexData N _) 1 = 1 := by
  rw [pairCutData, Scales.complexAverages_one, ComplexData.piecewise_self,
    ComplexData.piecewise_self]

omit [CompactSpace G.carrier] [NeZero N] H ha hs in
/-- The constraint field of `𝐇₂` vanishes at the trivial pair. -/
theorem secondFieldRows_one {eW : ℕ} (hw : eW ≤ 𝔫.toBoundaryParams.eMc) :
    h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw (1 : ComplexData N _) 1 1 = 0 := by
  rw [secondFieldRows, pairCutData_one, Scales.complexAverages_one,
    RetainedGauge.principalConstraintField_self', DomainSeq.cutRows_zero]

/-- **The field `𝐇₂` vanishes at the trivial pair** (Core `eq:chain-fields`). -/
theorem bodySecondField_one : h𝒳.bodySecondField hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
    (fun _ ↦ .trivial C n P.toOperationParams G) t (.trivial N C.size) = 0 := by
  rw [bodySecondField, PairFrame.pairConfig_ofPair, pairArguments_one H ha hs, secondField]
  dsimp only [ChainFrames.trivial]
  rw [PairFrame.pairConfig_ofPair, secondFieldRows_one, DomainSeq.paramCubeField_zero]

/-- **The configuration `c₂` is trivial at the trivial pair** (Core `def:chain-pair`(iv)). -/
theorem bodySecondConfig_one : h𝒳.bodySecondConfig hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
    (fun _ ↦ .trivial C n P.toOperationParams G) t (.trivial N C.size) = 1 := by
  have h₃ := bodyFirstConfig_one (R := R) (X := X) (E := E) (t := t) H ha hs
  rw [bodyFirstConfig, PairFrame.pairConfig_ofPair, pairArguments_one H ha hs] at h₃
  rw [bodySecondConfig, PairFrame.pairConfig_ofPair, pairArguments_one H ha hs,
    bodySecondField_one H ha hs, secondConfig, pairCutData_one]
  exact (congrArg _ h₃).trans (DomainSeq.linkMinimiser_one _ _ _ _ (secondLink_data_one H)
    H.field₂)

/-- **The data of the label on the body are trivial at the trivial pair** (Core
`def:chain-pair`(i)). -/
theorem bodyLabelData_one : h𝒳.bodyLabelData hL 𝔫 R s X 𝒵 (.ofPair 1 0)
    (fun _ ↦ .trivial C n P.toOperationParams G) = 1 := by
  rw [bodyLabelData, PairFrame.pairConfig_ofPair, pairArguments_one H ha hs]
  rw [ChainCentre.pairLabelData, Scales.complexAverages_one]
  exact gluedLabelData_one _

/-- **The trivial frames are those of the pairs of the chain at the trivial pair** (Core
`def:chain-fields`). -/
theorem areBodyFrames_one : h𝒳.AreBodyFrames hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
    (fun _ ↦ .trivial C n P.toOperationParams G) t (.trivial N C.size) where
  first_config := by
    rw [bodyFirstConfig_one H ha hs]
    exact (PairFrame.pairConfig_ofPair _ _).symm ▸ EqOnBondsIn.refl _ _
  first_entry b _ := by
    rw [bodyFirstConfig_one H ha hs, current_one]
    exact congrFun₂ (PairFrame.pairEntry_ofPair _ _ _) _ _
  second_config := by
    rw [bodySecondConfig_one H ha hs]
    intro b _
    exact (congrFun₂ (PairFrame.pairConfig_ofPair _ _) _ _).trans (ite_self _).symm
  second_entry b _ := by
    have h : ℓ.cutPairConfig P.toOperationParams 𝒳 (1 : Config N C.size) 1 = 1 :=
      funext fun _ ↦ funext fun _ ↦ ite_self _
    rw [bodySecondConfig_one H ha hs]
    refine (congrFun₂ (PairFrame.pairEntry_ofPair _ _ _) _ _).trans ?_
    simp only [cutPairEntry, ChainFrames.trivial, h, current_one, Pi.zero_apply, smul_zero,
      add_zero]

/-- **The fields of the chain of the body are defined at the trivial pair, with small data** (Core
`prop:parameter-field`(iii), (vii), at the three pairs), for every factor `a ≥ 0`, all parameters
which live on the cubes of the body, and families with positive radii. -/
theorem isBodyDefined_one {a : ℝ} (ha' : 0 ≤ a)
    (ht : ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3) (ℓ.bodyCubes X 2)
      (ℓ.bodyCubes X 1) t.s₃ t.s₂ t.s₁)
    {L₀ : ℕ} {W : LocalisationWalkConstants L₀} {γ : ℝ} (hγ : 0 < γ) (hE : E.IsSupplied W γ) :
    h𝒳.IsBodyDefined hL 𝔫 R s X 𝒵 E (.ofPair 1 0)
      (fun _ ↦ .trivial C n P.toOperationParams G) t (.trivial N C.size) a where
  first := DomainSeq.isCubeFieldDefined_one _ _ ht.parameters₃ (radii_pos hγ hE.new).1
    (radii_pos hγ hE.new).2.1 (radii_pos hγ hE.new).2.2.1
  first_small := by
    rw [PairFrame.pairConfig_ofPair, firstFieldRows_one H ha hs]
    exact DomainSeq.isSmallCubeData_zero _ _ _ ha' (radii_pos hγ hE.new).2.2.2
  second := DomainSeq.isCubeFieldDefined_one _ _ ht.parameters₂ (radii_pos hγ hE.outer).1
    (radii_pos hγ hE.outer).2.1 (radii_pos hγ hE.outer).2.2.1
  second_small := by
    rw [PairFrame.pairConfig_ofPair, pairArguments_one H ha hs]
    dsimp only [ChainFrames.trivial]
    rw [PairFrame.pairConfig_ofPair, secondFieldRows_one]
    exact DomainSeq.isSmallCubeData_zero _ _ _ ha' (radii_pos hγ hE.outer).2.2.2
  third := DomainSeq.isCubeFieldDefined_one _ _ ht.parameters₁ (radii_pos hγ hE.label).1
    (radii_pos hγ hE.label).2.1 (radii_pos hγ hE.label).2.2.1
  third_small := by
    dsimp only [ChainFrames.trivial]
    rw [bodyLabelData_one H ha hs, PairFrame.pairConfig_ofPair, PairFrame.pairEntry_ofPair,
      smoothPairSource, pairSource_one, thirdFieldRows, Scales.complexAverages_one,
      RetainedGauge.principalConstraintField_self', DomainSeq.cutRows_zero]
    exact DomainSeq.isSmallCubeSource_zero _ _ _ ha' (radii_pos hγ hE.label).2.2.2

end Trivial

/-! ### Existence -/

omit [CompactSpace G.carrier] [NeZero N] in
/-- The parameters `0` live on the cubes of every body. -/
theorem isChainParameters_zero {Y Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} :
    ℓ.IsChainParameters P.toOperationParams 𝒳 κ Y Y₃ Y₂ 0 0 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Real.exp_pos]

variable {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {c₉ B₈ ε : ℝ}

variable (h𝒳 hL) in
/-- **Trivial centres of a body exist** (Core `def:chain-pair`(ii), `def:wilson-part`), in the
setting of `thm:minimiser`, for a transport rule which takes `1` to `1`, and at numbers of
`prop:free-data` (`MinimiserConstants.IsFreeDataConstants`), for every radius `ε ≥ 0` which
satisfies its smallness conditions. -/
theorem exists_isTrivial (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.𝔱.TransportsOne)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hε : 0 ≤ ε)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * ε ≤ c₉) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₉) :
    ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG,
      𝒵.IsTrivial h𝒳 hL 𝔫 (c₉ * (C.M : ℝ)⁻¹ ^ 10) ∧ ∀ X, (𝒵.box X).outerRadius = ε := by
  refine ⟨{
    chain := ⟨1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1, 1, 1⟩
    label := fun _ ↦ ⟨1, fun _ _ ↦ 0, fun _ ↦ 1, 1, 1⟩
    box := fun _ ↦ ⟨1, ε, B₈ * (C.M : ℝ) ^ 6 * ε, 1, 1, 1, 1⟩
    full := ⟨1, 1, 1, 1⟩
    free := ⟨1, 1, 1, 1⟩ }, ?_, fun _ ↦ rfl⟩
  exact {
    base := rfl
    boxField := rfl
    cutReference := rfl
    field₃ := rfl
    field₂ := rfl
    label_data := fun X hX m ↦
      (h𝒳 X hX).realLabelData_one hL 𝔫 (hS.stagesMinimal (h𝒳 X hX) hL) h𝔱 m
    label_field := fun _ _ _ ↦ rfl
    box_outer := fun _ _ ↦ rfl
    box_field := fun _ _ ↦ rfl
    outerRadius_nonneg := fun _ _ ↦ hε
    freeData := fun X hX ↦ ⟨B₈, rfl, by
      rw [hS.cubeTest_eq]
      exact hc.property _ hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ _ _ _ (h𝒳 X hX).one_le _ _
        (h𝒳 X hX).isFreeDataRegion _ _ _ (GField.self_mem_extensions _ 1)
        (fun p _ ↦ (congrArg _ (plaqDev_one (n := C.cellNum n) p)).trans_le (by simpa using hε))
        h16 h5⟩ }

variable (h𝒳 hL R X E) in
/-- **The hypotheses of the locality of the Wilson part hold together** (Core `def:chain-fields`,
`def:wilson-part`, `lem:wilson-part`): in the setting of `thm:minimiser`, at the numbers of
`prop:free-data` with any radius `ε ≥ 0` which they admit, and for supplied families, there are
centres, fields of the term, parameters and frames for which the fields of the chain of the body of
the pair `(1, 0)` are defined, with small data for the factor `16` of the covariance, and the frames
are those of the pairs of the chain. -/
theorem exists_isBodyDefined_areBodyFrames (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.𝔱.TransportsOne) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hε : 0 ≤ ε)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * ε ≤ c₉) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₉)
    {L₀ : ℕ} {W : LocalisationWalkConstants L₀} {γ : ℝ} (hγ : 0 < γ) (hE : E.IsSupplied W γ) :
    ∃ (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
      (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
      (t : ℓ.ChainParameters) (𝔣 : ChainFrames N C.size), (∀ X, (𝒵.box X).outerRadius = ε) ∧
      h𝒳.IsBodyDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 E (.ofPair 1 0) f t 𝔣 16 ∧
        h𝒳.AreBodyFrames hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 E (.ofPair 1 0) f t 𝔣 := by
  have ha : 0 ≤ 𝔫.cubeTest.a₀v := by
    rw [hS.cubeTest_eq]
    exact K.a₀v_pos.le
  have hs : 0 ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10 := by have := hc.pos; positivity
  obtain ⟨𝒵, H, hz⟩ := exists_isTrivial h𝒳 hL hS h𝔱 hc hε h16 h5
  exact ⟨𝒵, _, ⟨0, 0, 0⟩, _, hz, isBodyDefined_one H ha hs (by norm_num) isChainParameters_zero
    hγ hE, areBodyFrames_one H ha hs⟩

end AreSmallOld

end Label

end CoreLean.WilsonLoop
