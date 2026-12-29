module

public import CoreLean.WilsonLoop.Core.BoxPairMatched
public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.ComplexConstraintField
public import CoreLean.WilsonLoop.Core.GluedBoxes
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# The first two fields of the chain with parameters

Core `def:chain-fields` forms the fields `𝐇₃` and `𝐇₂` of the chain with parameters on the cubes of
`π_n`.  `𝐇₃` is the field of the new sequence at the pair `(𝐔, 𝐉)`, for the data `𝖥^Λ[𝐔]` against
the averages of `𝐔`; `𝐇₂` is the field of the outer part of the cut sequence at the pair
`(c₃, 𝕁₃)`, for the data `𝖵^c[𝐔]` against the averages of `c₃`, formed in a frame of this pair.

## Main definitions

* `PairFrame.pairConfig`: the configuration of the pair of a frame.
* `DomainSeq.cutRows`: a constraint field put equal to zero off a set of bonds.
* `Label.matchedBoxData`: the data `𝖥^Λ[𝐔]`.
* `Label.AreSmallOld.firstFieldRows`, `Label.AreSmallOld.secondFieldRows`: the constraint fields.
* `Label.AreSmallOld.firstField`, `Label.AreSmallOld.secondField`: the fields `𝐇₃` and `𝐇₂`.

## Main statements

* `Label.AreSmallOld.firstFieldRows_apply`, `Label.AreSmallOld.secondFieldRows_apply`: the
  constraint fields are `(i a_j)⁻¹ log(V(c) V₀(c)⁻¹)` where the factors `m_j` are `1`.
* `Label.AreSmallOld.firstFieldRows_eq_zero`: the constraint field of `𝐇₃` vanishes on the bonds
  with no end in `Λ_𝒳`, which "is a property of the data".
* `Label.AreSmallOld.firstField_congr`, `Label.AreSmallOld.secondField_congr`: the fields depend on
  the pairs in the domains `Y` and `Y₃` only, and not on the frames.
* `Label.AreSmallOld.exists_matchedBoxData_eq`: at the new background `𝖥^Λ` is the data `𝖵^Λ` of
  the chain for the critical fields of the boxes which agree with the averages on `𝗀_Λ`.

## Implementation notes

* **The block size of the walks.**  The sequences of the chain have the block sizes `M` and `M_c`
  and the separation `27`, and the walks need the separation `12 L`, with `L ≥ 28`.  So the
  operators with parameters are those of the sequence "with the block size `M_w` as well, with the
  separation `27M/M_w`" (Core `def:parameter-operators`(i)): `DomainSeq.reblock`, which keeps the
  domains (`newWalkSeq`, `outerWalkSeq`).  They exist for block sizes as in the Core
  (`Core/ReblockedFamilies.lean`).
* **The constraint fields** are those of Core `def:constraint-field`, with the factor `1/(i a_j)`
  and the block means `m_j`: upstream's `principalConstraintField`.  The functions with parameters
  take their data in these units (`‖𝔟‖ = sup a_j‖𝔟(c)‖`).
* **The parameters** live on the cubes of `Y⁻` for `𝐇₃` and of `Y₃⁻` for `𝐇₂`
  (`Label.IsChainParameters`), and the centres are the cubes of `Y` and of `Y₃` at the boxes
  (`Label.chainFieldCentre`).
* **The isometries.**  The lines of `𝗀_Λ` in the box of `X` are formed in the coordinates of the
  signed permutation `R X`, as the tree `G_r` (`Core/BoxPairMatched.lean`).
* **The frames are arguments.**  A frame of `(𝐔, 𝐉)` with `k = 1` is the pair itself.  That `c₃` and
  its current have a frame is `lem:collar-flow` with `lem:chain-link`, and that its quadruple is
  admissible is `lem:frame-admissible`; the statements ask for the latter
  (`DomainSeq.IsCubeFieldDefined`).
* **The constraint field of `𝐇₂` is cut**, to the bonds of `𝒴` with an end in `Λ_𝒳`: in the boundary
  layer of `Y₃` the averages of `c₃` are not those of `𝐔` (Core, after `def:chain-fields`).

## References

* Core `def:chain-fields`, `eq:chain-fields`, `prop:chain-identities`(iii), `prop:chain-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedGauge SequenceIndex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The configuration of a frame and cut constraint fields -/

namespace PairFrame

variable {m : ℕ} {G : GaugeGroup N} {X X' : Finset (Site m)} {F F' : PairFrame N m}

/-- **The configuration of the pair of a frame**, `W^k` (Core `def:chain-entries`(i)). -/
def pairConfig (F : PairFrame N m) : Config N m := F.config.gauge F.gauge

/-- Frames of one pair on a set of sites are frames of one pair on every smaller set. -/
theorem AgreeOn.mono (h : PairFrame.AgreeOn G X F F') (hX : X' ⊆ X) :
    PairFrame.AgreeOn G X' F F' where
  config μ x h₁ h₂ := h.config μ x (hX h₁) (hX h₂)
  p μ x h₁ h₂ := h.p μ x (hX h₁) (hX h₂)
  ψ x h₁ := h.ψ x (hX h₁)
  K μ ν x h₁ h₂ h₃ h₄ := h.K μ ν x (hX h₁) (hX h₂) (hX h₃) (hX h₄)
  mem_complexified x h₁ := h.mem_complexified x (hX h₁)
  norm_Ad_le x h₁ := h.norm_Ad_le x (hX h₁)

/-- Frames of one pair have one configuration. -/
theorem AgreeOn.eqOnBondsIn [NeZero m] (h : PairFrame.AgreeOn G X F F') :
    EqOnBondsIn X F.pairConfig F'.pairConfig := fun b hb ↦
  h.config b.1 b.2 (mem_bondsIn.1 hb).1 (mem_bondsIn.1 hb).2

end PairFrame

section CutRows

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)

/-- **A constraint field put equal to zero off a set of bonds** (Core `def:chain-fields`: "is taken
on the bonds […] only and is put equal to zero on the other bonds of the layers"). -/
def DomainSeq.cutRows (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i)))
    (𝔟 : LBond D.toSeqDom → Mat) : LBond D.toSeqDom → Mat := fun c ↦
  if (c.1.2.2, D.lbondSite c) ∈ B c.scale c.2.1 then 𝔟 c else 0

end CutRows

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The data `𝖥^Λ[𝐔]` -/

section MatchedData

variable (ℓ P 𝒳) (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
  (s : ℝ) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (U : Config N C.size)

/-- **The field `F^d` of the box of a component `X`** (Core `def:chain-fields`):
`CubeTestParams.boxPairMatchedField` for the regions `X ⊃ Λ_X`. -/
abbrev boxPairMatchedFieldAt (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4))
    (z : BoxPairCentre C n G) (W : Config N (C.cellNum n)) : Config N (C.cellNum n) :=
  𝔫.cubeTest.boxPairMatchedField 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W

/-- **The data `𝖥^Λ[𝐔]`** (Core `def:chain-fields`): the averages of `𝐔` on the bonds with no end in
`Λ_𝒳`, as `𝖵^Λ[𝐔]`, and the field `F^d` on the bonds with an end in a box. -/
def matchedBoxData : ComplexData N C.toScales :=
  ℓ.pairBoxData P.toOperationParams 𝒳 (ℓ.glueBoxes P 𝒳
    (fun X ↦ ℓ.boxPairMatchedFieldAt P 𝔫 s X (R X) (z X) (C.complexAverages U n))
      (C.complexAverages U n)) U

variable {ℓ P 𝒳 𝔫 R s z U} {U' : Config N C.size} {i : ℕ} {hi : i ≤ C.k}

/-- **`𝖥^Λ[𝐔]` consists of the averages of `𝐔` on the bonds with no end in a box** (Core
`def:chain-fields`). -/
theorem matchedBoxData_apply_of_notMem {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 = C.complexAverages U i b.1 b.2 :=
  ComplexData.piecewise_apply_of_notMem hi fun h ↦ hb (mem_chainBoxBonds.1 h).2

/-- **`𝖥^Λ[𝐔]` consists of the averages of `𝐔` on the layers other than the layer `n`** (Core
`def:chain-fields`): the boxes change the bonds of `T^{(n)}` only. -/
theorem matchedBoxData_apply_of_ne (hin : i ≠ n) (b : Fin 4 × Site (C.cellNum i)) (hi : i ≤ C.k) :
    ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 = C.complexAverages U i b.1 b.2 :=
  ComplexData.piecewise_apply_of_notMem hi fun h ↦ hin (mem_chainBoxBonds.1 h).1

/-- **`𝖥^Λ[𝐔]` is `F^d` on the bonds with an end in a box** (Core `def:chain-fields`). -/
theorem AreSmallOld.matchedBoxData_apply_of_mem (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ℓ.matchedBoxData P 𝒳 𝔫 R s z U n b.1 b.2 =
      ℓ.boxPairMatchedFieldAt P 𝔫 s X (R X) (z X) (C.complexAverages U n) b.1 b.2 := by
  have hb' : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
    ⟨rfl, Scales.bondsMeeting_mono (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hb⟩
  rw [matchedBoxData, pairBoxData, ComplexData.piecewise_apply_of_mem _ hb', ComplexData.ofLayer,
    Pi.mulSingle_eq_same, h𝒳.glueBoxes_of_mem hX hb]

/-- **A box which a domain meets lies in it** (Core `def:chain-pair`): a bond of a scale `i ≤ n`
with an end in `Λ_𝒳` which begins in a domain `Y` is a bond in a component `X ⊆ Y`, if `Y` contains
every component of `𝒳` with which it shares a cube. -/
theorem AreSmallOld.exists_mem_bondsWithin (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳))
    (hbY : (C.cells i hi).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    ∃ X ∈ 𝒳, X ⊆ Y ∧ b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) ∧
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
  obtain ⟨X, hX, hbX⟩ := hb
  have h := (h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi hin hbX
  exact ⟨X, hX, hY X hX ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 (Scales.mem_bondsWithin.1 h).1, CubeGrid.mem_unionSites.1 hbY⟩⟩,
      hbX, h⟩

/-- **The data `𝖥^Λ[𝐔]` read the configuration in the component** (Core `def:chain-fields`), at a
bond with an end in its box. -/
theorem AreSmallOld.matchedBoxData_congr (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 = ℓ.matchedBoxData P 𝒳 𝔫 R s z U' i b.1 b.2 := by
  have hav {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} {c : Fin 4 × Site (C.cellNum j)}
      (hc : c ∈ C.bondsWithin j hj ((C.pi n ℓ.ord_le).unionSites X)) :
      C.complexAverages U j c.1 c.2 = C.complexAverages U' j c.1 c.2 :=
    Scales.complexAverages_congr (isUnion_cells_unionSites ℓ X) hU hjn hc
  rcases eq_or_ne i n with rfl | hne
  · rw [h𝒳.matchedBoxData_apply_of_mem hX hb, h𝒳.matchedBoxData_apply_of_mem hX hb]
    have hw := (h𝒳 X hX).treatedBoxBonds_subset_bondsWithin
    exact CubeTestParams.boxPairMatchedField_apply_congr (h𝒳 X hX).isFreeDataRegion
      (fun c hc ↦ hav le_rfl (Scales.mem_outerBonds.1 hc).1)
      (fun c hc ↦ hav le_rfl (hw (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ hc))) (hw hb)
  · have hb' : b ∉ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi := fun h ↦
      hne (mem_chainBoxBonds.1 h).1
    exact (ComplexData.piecewise_apply_of_notMem hi hb').trans
      ((hav hin ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi hin hb)).trans
        (ComplexData.piecewise_apply_of_notMem hi hb').symm)

end MatchedData

/-! ### The sequences with the block size of the walks -/

/-- **The new sequence with the block size `M_w = L^{eW}` of the walks** (Core
`def:parameter-operators`(i), `def:chain-fields`): the same domains, with the separation
`27M/M_w`. -/
scoped notation "newWalkSeq[" h𝒳 ", " hL ", " hw "]" =>
  DomainSeq.reblock (AreSmallOld.chainNewSeq h𝒳 hL) _ hw

/-- **The outer part of the cut sequence with the block size `M_w = L^{eW}` of the walks** (Core
`def:parameter-operators`(i), `def:chain-fields`): the same domains, with the separation
`27M_c/M_w`. -/
scoped notation "outerWalkSeq[" h𝒳 ", " hL ", " 𝔟 ", " hw "]" =>
  DomainSeq.reblock outerSeq[h𝒳, hL, 𝔟] _ hw

/-! ### The constraint fields and the fields -/

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (𝔟 : BoundaryParams C G)

/-- **The constraint field `𝖻(𝖥^Λ[𝐔], 𝖵_𝐔)` of `𝐇₃`** (Core `eq:chain-fields`), on the bonds of the
layers of the new sequence. -/
def firstFieldRows {eW : ℕ} (hw : eW ≤ C.eM) (U : Config N C.size) :
    LBond newWalkSeq[h𝒳, hL, hw].toSeqDom → Mat :=
  principalConstraintField newWalkSeq[h𝒳, hL, hw].toSeqDom
    ((ℓ.matchedBoxData P 𝒳 𝔫 R s z U).toLayer newWalkSeq[h𝒳, hL, hw])
    (ComplexData.toLayer newWalkSeq[h𝒳, hL, hw] (C.complexAverages U))

/-- **The constraint field `𝖻(𝖵^c[𝐔], 𝖵_{c₃})` of `𝐇₂`** (Core `eq:chain-fields`), on the bonds of
the layers of the outer part of the cut sequence, for the reference data `W₀ = V₀[𝐔]` of the boxes.
By definition it is zero on the bonds which have no end in `Λ_𝒳` or are not bonds of `𝒴`. -/
def secondFieldRows {eW : ℕ} (hw : eW ≤ 𝔟.eMc) (W₀ : ComplexData N C.toScales)
    (U c₃ : Config N C.size) : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom → Mat :=
  outerWalkSeq[h𝒳, hL, 𝔟, hw].cutRows
    (fun i hi ↦ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) ∩
      C.bondsWithin i hi (ℓ.chainOuterRegion P.toOperationParams 𝒳))
    (principalConstraintField outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom
      ((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw])
      (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃)))

variable [NeZero N] {hG : G.LieInput} {κ : ℝ} (Y Y₃ : Finset (C.pi n ℓ.ord_le).Idx)
  (s₃ s₂ : (C.pi n ℓ.ord_le).Idx → ℂ)

/-- **The field `𝐇₃ = 𝓗°_n(s₃; 𝖻(𝖥^Λ[𝐔], 𝖵_𝐔))`** (Core `eq:chain-fields`): the field of the new
sequence, less its value at `𝔟 = 0`, at the pair `(𝐔, 𝐉)` of the frame `F`, with the centre in `Y`.
Its parameters `s₃` live on the cubes of `Y⁻` (`Label.IsChainParameters`). -/
def firstField {eW : ℕ} {hw : eW ≤ C.eM}
    (E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ)
    (F : PairFrame N C.size) : Form1 N C.size :=
  newWalkSeq[h𝒳, hL, hw].paramCubeField E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F
    (h𝒳.firstFieldRows hL 𝔫 R s z hw F.pairConfig)

/-- **The field `𝐇₂ = 𝓗°_𝒴(s₂; 𝖻(𝖵^c[𝐔], 𝖵_{c₃}))`** (Core `eq:chain-fields`): the field of the
outer part of the cut sequence, less its value at `𝔟 = 0`, at the pair `(c₃, 𝕁₃)`, which is the
transform by `k₃` of the pair of `W₃`, for the frame `F₃ = (W₃, 𝕁_{W₃}, k₃)`.  It is formed in this
frame, as `Ad_{k₃} 𝓗°_𝒴(s₂; Ad_{k₃}⁻¹ 𝔟)` at the pair of `W₃` (`ParameterFamilies.framedField`).
Its centre is in `Y₃`, and its parameters `s₂` live on the cubes of `Y₃⁻`
(`Label.IsChainParameters`). -/
def secondField {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    (E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ)
    (W₀ : ComplexData N C.toScales) (U : Config N C.size) (F₃ : PairFrame N C.size) :
    Form1 N C.size :=
  outerWalkSeq[h𝒳, hL, 𝔟, hw].paramCubeField E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ F₃
    (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F₃.pairConfig)

end Defs

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {𝔟 : BoundaryParams C G}
  {U U' c₃ c₃' : Config N C.size} {W₀ W₀' : ComplexData N C.toScales}

/-- **Both factors of the constraint field of `𝐇₃` are `1`** (Core `eq:block-mean-factor`): the data
`𝖥^Λ[𝐔]` and the averages of `𝐔` agree on the bonds which the factors read, since these are bonds of
the layers below `n`. -/
theorem matchedBoxData_toLayer_eq_of_uses {eW : ℕ} {hw : eW ≤ C.eM}
    {c b : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (hb : RetainedVariational.criticalRegularConstraintUses newWalkSeq[h𝒳, hL, hw].toSeqDom c b)
    (hbc : b ≠ c) :
    (ℓ.matchedBoxData P 𝒳 𝔫 R s z U).toLayer newWalkSeq[h𝒳, hL, hw] b =
      ComplexData.toLayer newWalkSeq[h𝒳, hL, hw] (C.complexAverages U) b := by
  have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
    (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
    (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
  obtain h | ⟨m, hcm, hbm, -⟩ := hb
  · exact (hbc h).elim
  · exact matchedBoxData_apply_of_ne (by omega) (b.1.2.2, _) b.2.1

/-- **The constraint field of `𝐇₃` is `(i a_j)⁻¹ log(𝖥^Λ[𝐔](c) 𝖵_𝐔(c)⁻¹)`** on every bond of the
layers of the new sequence (Core `eq:constraint-field`, where both factors `m_j` are `1`). -/
theorem firstFieldRows_apply [NeZero N] {eW : ℕ} {hw : eW ≤ C.eM}
    (c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = (Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog
      (((ℓ.matchedBoxData P 𝒳 𝔫 R s z U).toLayer newWalkSeq[h𝒳, hL, hw] c *
        (ComplexData.toLayer newWalkSeq[h𝒳, hL, hw] (C.complexAverages U) c)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) :=
  principalConstraintField_eq_of_eq_below fun _ hb hbc ↦
    matchedBoxData_toLayer_eq_of_uses (𝔫 := 𝔫) hb hbc

/-- **The constraint field of `𝐇₃` vanishes on the bonds with no end in `Λ_𝒳`** (Core, after
`def:chain-fields`: "For the first this is a property of the data: on these bonds the data at the
pair consists of the averages of the configuration of the pair"). -/
theorem firstFieldRows_eq_zero {eW : ℕ} {hw : eW ≤ C.eM}
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∉
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = 0 := by
  refine (RetainedVariational.retained_principal_constraint_local _ _ _ _ _ (fun b hb ↦ ?_)
    fun _ _ ↦ rfl).trans
      (principalConstraintField_self _ (ComplexData.toLayer _ (C.complexAverages U)) c)
  by_cases hbc : b = c
  · subst hbc
    exact matchedBoxData_apply_of_notMem (b := (b.1.2.2, _)) h
  · exact matchedBoxData_toLayer_eq_of_uses hb hbc

/-- To cut the constraint field of `𝐇₃` to the bonds with an end in `Λ_𝒳`, as that of `𝐇₂`, changes
nothing (`firstFieldRows_eq_zero`). -/
theorem cutRows_firstFieldRows {eW : ℕ} {hw : eW ≤ C.eM} :
    newWalkSeq[h𝒳, hL, hw].cutRows
      (fun i hi ↦ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳))
      (h𝒳.firstFieldRows hL 𝔫 R s z hw U) = h𝒳.firstFieldRows hL 𝔫 R s z hw U :=
  funext fun _ ↦ ite_eq_left_iff.2 fun h ↦ (firstFieldRows_eq_zero h).symm

omit [CompactSpace G.carrier] in
/-- **The constraint field of `𝐇₂` is `(i a_j)⁻¹ log(𝖵^c[𝐔](c) 𝖵_{c₃}(c)⁻¹)`** on the bonds of `𝒴`
with an end in `Λ_𝒳` which have both ends in the domain `Ω_j` of their layer, where the factors
`m_j` are `1` (Core `eq:constraint-field`). -/
theorem secondFieldRows_apply [NeZero N] {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (h : (c.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳) ∩
        C.bondsWithin c.scale c.2.1 (ℓ.chainOuterRegion P.toOperationParams 𝒳))
    (h₀ : (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      outerWalkSeq[h𝒳, hL, 𝔟, hw].Ω c.scale)
    (h₁ : (C.cells c.scale c.2.1).centre
      (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c + unit _ c.1.2.2) ∈
        outerWalkSeq[h𝒳, hL, 𝔟, hw].Ω c.scale) :
    h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c = (Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog
      (((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] c *
        (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃) c)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) :=
  (ite_eq_left h).trans (ComplexData.principalConstraintField_toLayer_eq _ _ h₀ h₁)

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The constraint field of `𝐇₃` reads the configuration in `Y`**, at the bonds of the layers
which begin in `Y` (Core, after `def:chain-fields`). -/
theorem firstFieldRows_congr {eW : ℕ} {hw : eW ≤ C.eM}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = h𝒳.firstFieldRows hL 𝔫 R s z hw U' c := by
  by_cases h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
      (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
      (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
    obtain ⟨X, hX, hXY, hbX, hbw⟩ := h𝒳.exists_mem_bondsWithin hY hin h hc
    have hUX := hU.mono (CubeGrid.unionSites_mono hXY)
    have hav {i hi} (hi' : i ≤ c.scale) {b}
        (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :=
      Scales.complexAverages_congr (isUnion_cells_unionSites ℓ X) hUX (hi'.trans hin) hb
    refine ComplexData.principalConstraintField_toLayer_congr
      ((isUnion_cells_unionSites ℓ X).of_dvd (Scales.cells_side_dvd_cells c.2.1 ℓ.ord_le hin)) hbw
      (fun i hi hi' b _ hb ↦ ?_) fun i hi hi' b _ hb ↦ hav hi' hb
    by_cases hbm : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
    · obtain ⟨X', hX', hXX', hbX', -⟩ := h𝒳.exists_mem_bondsWithin hY (hi'.trans hin) hbm
        (CubeGrid.unionSites_mono hXY (Scales.mem_bondsWithin.1 hb).1)
      exact h𝒳.matchedBoxData_congr hX' (hU.mono (CubeGrid.unionSites_mono hXX')) (hi'.trans hin)
        hbX'
    · exact (matchedBoxData_apply_of_notMem hbm).trans
        ((hav hi' hb).trans (matchedBoxData_apply_of_notMem hbm).symm)
  · rw [firstFieldRows_eq_zero h, firstFieldRows_eq_zero h]

omit [CompactSpace G.carrier] in
/-- **The constraint field of `𝐇₂` reads the configurations in `Y₃`**, and the reference data of the
boxes at the bonds with an end in a box in `Y₃`, at the bonds of the layers which begin in `Y₃`
(Core, after `def:chain-fields`). -/
theorem secondFieldRows_congr {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    (hc₃ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) c₃ c₃')
    {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites Y) :
    h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c = h𝒳.secondFieldRows hL 𝔟 hw W₀' U' c₃' c := by
  unfold secondFieldRows DomainSeq.cutRows
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  have hin := DomainSeq.le_of_mem_layerBonds (D := outerWalkSeq[h𝒳, hL, 𝔟, hw])
    (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le)
    (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite c)
  obtain ⟨X, hX, hXY, hbX, hbw⟩ := h𝒳.exists_mem_bondsWithin hY hin (mem_inter.1 h).1 hc
  have hav {V V' : Config N C.size} (hV : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) V V') {i hi}
      (hi' : i ≤ c.scale) {b} (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :=
    Scales.complexAverages_congr (isUnion_cells_unionSites ℓ X)
      (hV.mono (CubeGrid.unionSites_mono hXY)) (hi'.trans hin) hb
  refine ComplexData.principalConstraintField_toLayer_congr
    ((isUnion_cells_unionSites ℓ X).of_dvd (Scales.cells_side_dvd_cells c.2.1 ℓ.ord_le hin)) hbw
    (fun i hi hi' b _ hb ↦ pairCutData_apply_congr hi (fun h ↦ ?_) fun _ ↦ hav hU hi' hb)
    fun i hi hi' b _ hb ↦ hav hc₃ hi' hb
  obtain ⟨rfl, hbm⟩ := mem_chainBoxBonds.1 h
  obtain ⟨X', hX', hXX', hbX', -⟩ := h𝒳.exists_mem_bondsWithin hY le_rfl hbm
    (CubeGrid.unionSites_mono hXY (Scales.mem_bondsWithin.1 hb).1)
  exact hW X' hX' hXX' b hbX'

section FieldCongr

variable [NeZero N] {hG : G.LieInput} {κ : ℝ} {t t' : (C.pi n ℓ.ord_le).Idx → ℂ}
  {F F' : PairFrame N C.size}

/-- The cubes of a field with its centre at the boxes in `Y` and its parameters on `Y⁻` lie in
`Y`. -/
theorem unionSites_fieldCubes_subset (h : CubeSystem.IsCubeParameters κ
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) (Cubes.shrink 1 Y) t) :
    (C.pi n ℓ.ord_le).unionSites
        (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t) ⊆
      (C.pi n ℓ.ord_le).unionSites Y :=
  CubeGrid.unionSites_mono <| h.fieldCubes_subset.trans <|
    union_subset inter_subset_left (Cubes.shrink_subset 1 Y)

/-- **The field `𝐇₃` depends on the pair in `Y` only** (Core, after `def:chain-fields`, with
`prop:parameter-field`(iv), (vi)): it is the same for two frames of one pair on the sites of `Y`,
for the same parameters off the centre. -/
theorem firstField_congr {eW : ℕ} {hw : eW ≤ C.eM}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hF : PairFrame.AgreeOn G ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.firstFieldRows hL 𝔫 R s z hw F.pairConfig))
    (h𝔟' : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.firstFieldRows hL 𝔫 R s z hw F'.pairConfig)) :
    h𝒳.firstField hL 𝔫 R s z Y t E F = h𝒳.firstField hL 𝔫 R s z Y t' E F' :=
  DomainSeq.paramCubeField_eq h h' hs (hF.mono (unionSites_fieldCubes_subset h.parameters))
    (fun _ hc ↦ firstFieldRows_congr hY hF.eqOnBondsIn
      (unionSites_fieldCubes_subset h.parameters hc)) h𝔟 h𝔟'

omit [CompactSpace G.carrier] in
/-- **The field `𝐇₂` depends on the pairs in `Y₃` only** (Core, after `def:chain-fields`, with
`prop:parameter-field`(iv), (vi)), here `Y`: it is the same for two frames of one pair `(c₃, 𝕁₃)` on
the sites of `Y₃`, configurations `𝐔` which agree there, the same reference data in the boxes in
`Y₃`, and the same parameters off the centre. -/
theorem secondField_congr {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' (Cubes.shrink 1 Y))
    (hs : ∀ i ∉ ℓ.chainFieldCentre P.toOperationParams 𝒳 Y, t i = t' i)
    (hW : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, W₀ n b.1 b.2 = W₀' n b.1 b.2)
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) U U')
    (hF : PairFrame.AgreeOn G ((C.pi n ℓ.ord_le).unionSites Y) F F')
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t F 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ U F.pairConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) t' F' 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀' U' F'.pairConfig)) :
    h𝒳.secondField hL 𝔟 Y t E W₀ U F = h𝒳.secondField hL 𝔟 Y t' E W₀' U' F' :=
  DomainSeq.paramCubeField_eq h h' hs (hF.mono (unionSites_fieldCubes_subset h.parameters))
    (fun _ hc ↦ secondFieldRows_congr hY hW hU hF.eqOnBondsIn
      (unionSites_fieldCubes_subset h.parameters hc)) h𝔟 h𝔟'

end FieldCongr

/-! ### The new background -/

/-- **At the new background `𝖥^Λ` is the data `𝖵^Λ` of the chain for another representative of the
critical orbits of the boxes** (Core `def:chain-fields`: "`d = 1` at the new background.  Thus
`prop:chain-real` applies to this representative"): let the averages of a gauge field `U` be the
fields `V` of regular centres of the boxes, in every component `X` on the bonds with no end in
`Λ_X`, and let its holomorphic averages of the order `n` be the averages on the bonds in `X`.  Then
there is a field `V_Λ` which is, on the bonds of the box of `X`, the critical small extension which
agrees with the averages of `U` on `𝗀_Λ`, such that `𝖥^Λ[U]` is the data `𝖵^Λ` for this `V_Λ` and
the averages of `U` (`Label.chainBoxData`), at every bond at which the averages of `U` are the
holomorphic averages.  The form `𝐇₃` of `Label.RChoice.IsNewBackgroundArguments` is that of the data
`𝖵^Λ`.

That the holomorphic averages are the averages (`hav`) holds where the plaquettes of `U` are small,
by `exists_fieldAverage_eq_complexAverage`. -/
theorem exists_matchedBoxData_eq [NeZero N] (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {r : ℝ}
    {hr : G.IsLogRadius r} {U : GField G C.size}
    (H : ∀ X ∈ 𝒳, ∃ B₃, ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃)
    (hW : ∀ X ∈ 𝒳, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        fieldAverage C.toScales hr n ℓ.ord_le U b.1 b.2 = (z X).outer b.1 b.2)
    (hav : ∀ X ∈ 𝒳, ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      C.complexAverage n ℓ.ord_le U.toConfig b.1 b.2 =
        fieldAverage C.toScales hr n ℓ.ord_le U b.1 b.2) :
    ∃ VΛ : GField G (C.cellNum n),
      (∀ X ∈ 𝒳, ∃ V ∈ 𝔫.cubeTest.freeCriticalSet 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (z X).outer,
        (∀ b ∈ entryLines (LatticeSymm.ofSignedPerm (R X)) (ℓ.treatedBoxPoints P X),
          V b.1 b.2 = fieldAverage C.toScales hr n ℓ.ord_le U b.1 b.2) ∧
        ∀ b ∈ ℓ.treatedBoxBonds P X, VΛ b.1 b.2 = V b.1 b.2) ∧
      ∀ (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
        C.complexAverage i hi U.toConfig b.1 b.2 = fieldAverage C.toScales hr i hi U b.1 b.2 →
        ℓ.matchedBoxData P 𝒳 𝔫 R s z U.toConfig i b.1 b.2 =
          ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages hr U) VΛ i b.1 b.2 := by
  classical
  have key (X) (hX : X ∈ 𝒳) :=
    (H X hX).choose_spec.exists_boxPairMatchedField_eq (hW X hX)
  choose! V hV hVe hVw using key
  refine ⟨ℓ.glueBoxes P 𝒳 V 1, fun X hX ↦ ⟨V X, hV X hX, hVe X hX, fun b hb ↦
    h𝒳.glueBoxes_of_mem hX hb⟩, fun i hi b hb₀ ↦ ?_⟩
  rw [← pairBoxData_toConfig_apply _ hb₀, matchedBoxData, pairBoxData, pairBoxData]
  by_cases h : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi
  · obtain ⟨rfl, hb⟩ := mem_chainBoxBonds.1 h
    obtain ⟨X, hX, hbX⟩ := exists_mem_treatedBoxBonds hb
    have hw := (h𝒳 X hX).treatedBoxBonds_subset_bondsWithin
    rw [ComplexData.piecewise_apply_of_mem hi h, ComplexData.piecewise_apply_of_mem hi h,
      ComplexData.ofLayer, ComplexData.ofLayer, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
      h𝒳.glueBoxes_of_mem hX hbX, GField.toConfig, h𝒳.glueBoxes_of_mem hX hbX]
    have hW' {c} (hc : c ∈ C.bondsWithin i hi ((C.pi i hi).unionSites X)) :
        C.complexAverages U.toConfig i c.1 c.2 =
          (fieldAverage C.toScales hr i hi U).toConfig c.1 c.2 := by
      rw [Scales.complexAverages_of_le _ hi]
      exact hav X hX c hc
    exact (CubeTestParams.boxPairMatchedField_apply_congr (h𝒳 X hX).isFreeDataRegion
      (fun c hc ↦ hW' (Scales.mem_outerBonds.1 hc).1)
      (fun c hc ↦ hW' (hw (Scales.entryLines_pointsIn_subset_bondsMeeting _ _ hc)))
        (hw hbX)).trans (hVw X hX b (hw hbX))
  · rw [ComplexData.piecewise_apply_of_notMem hi h, ComplexData.piecewise_apply_of_notMem hi h]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
