module

public import CoreLean.WilsonLoop.Core.ChainBoxFields
public import CoreLean.WilsonLoop.Core.ChainHalfDataGauge
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.GaugeOfBoxes

/-!
# The boxes of the treated components, and the data of a term in their gauge

The proof of `prop:chain-regular` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The four sets
of data") reads the box of every treated component at the data `V''` of the term, in the gauge of
`def:box-fluctuation`(iv).  This file collects what it uses of `prop:box-background`(i) and
`prop:box-pair` in one component (`Label.IsSmallOld.IsBoxAt`), and of the data of the term in all of
them (`Label.RChoice.IsInGaugeOfBoxes`), and shows that a gauge transformation brings the data into
this position (`Label.RChoice.exists_isInGaugeOfBoxes`).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsBoxAt`: a centre of the box of `X` at a field of
  `T^{(n)}`, with the bounds of `prop:box-background`(i) and `prop:box-pair` at this field.
* `CoreLean.WilsonLoop.Label.RChoice.IsInGaugeOfBoxes`: the data `V''` are in the gauge of the boxes
  and are regular, and so are the data `D_h`.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.exists_isInGaugeOfBoxes`: data at which the factors `Π^Θ_X` do
  not vanish and `V''` is regular are brought into the gauge of the boxes by a transformation which
  does not change `Π^Θ_X`.
* `CoreLean.WilsonLoop.Label.RChoice.IsInGaugeOfBoxes.isRegularData_chainBoxData`: the data `𝖵^Λ`
  are regular, and `IsInGaugeOfBoxes.plaqSmallOn_chainBoxData` bounds their plaquettes in a
  component.
* `CoreLean.WilsonLoop.Label.RChoice.IsInGaugeOfBoxes.isNearBoxFields`: the fields `V₀` and `V^r_Λ`
  of the boxes are near each other and near `1`.

## Implementation notes

* **The field `Vt`.**  The boxes are read at one field `Vt` of `T^{(n)}`, which is `V''` on the
  bonds in each component with no end in its box, as all objects of a box depend on these bonds
  only.  At the fields of a term `Vt` is the block field `V_n`, at which the tests of the term are
  formed, and it does not change with the gauge.
* **One isometry for each component.**  The operation chooses the isometry `r` of
  `def:box-background`(iii) for every component, so `R` and the centre `z` are functions of `X`.

## References

* Core, `prop:chain-regular` (its proof), `prop:box-background`(i), `prop:box-pair`,
  `def:box-fluctuation`(iv), (v), `def:chain-members`, `lem:term-data`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The tests of the setting use the rule of the mean transports. -/
theorem MinimiserConstants.IsStageSetting.transport_eq_ofRetained_mean {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c : ℝ}
    {C : CubeSystem} {𝔫 : StageNumbers C G} {P : ROperationParams} {n : ℕ}
    (h : K.IsStageSetting hr hG eMc c 𝔫 P n) :
    𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
  rw [h.usesMeanTransports.transport_eq, h.minimiserSetting.cubeTest_eq,
    TransportRule.ofRetained_mean]
  rfl

@[deprecated (since := "2026-12-27")]
alias MinimiserConstants.IsStageSetting.eq_ofRetained_mean :=
  MinimiserConstants.IsStageSetting.transport_eq_ofRetained_mean

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **The box of a small and old component at a field `Vt` of `T^{(n)}`** (Core,
`prop:box-background`(i), `prop:box-pair`, as the proof of `prop:chain-regular` uses them): `z` is a
centre of the box of `X` whose outer field is `Vt` continued into the box, and at `Vt` the bounds
of `prop:box-pair` hold with `ϑ` and those of `prop:box-background`(i) with `εp`, `εb`, `α`.  They
exist by `HasSupportMovedMinimiser.exists_isBoxAt`. -/
structure IsSmallOld.IsBoxAt {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : SignedPerm (Fin 4)) (s B₃ ϑ εp εb α : ℝ) (z : BoxPairCentre C n G)
    (Vt : GField G (C.cellNum n)) : Prop where
  /-- `z` is a centre of the box at a pair. -/
  isBoxPairCentreAt : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃
  /-- The gauge transformation of the gauged move of `1` by the form of `z` has values in `G`. -/
  isMoveGaugeReal : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z
  /-- The outer field of `z` is `Vt` on the bonds with no end in the box. -/
  outer_mem : z.outer ∈ GField.extensions (ℓ.treatedBoxBonds P X) Vt
  /-- The bounds of `prop:box-pair` at the outer field of `z`. -/
  boxPairProperty_outer : hX.BoxPairProperty hL 𝔫 R s z z.outer.toConfig ϑ
  /-- The bounds of `prop:box-pair` at `Vt`. -/
  boxPairProperty : hX.BoxPairProperty hL 𝔫 R s z Vt.toConfig ϑ
  /-- The bounds of `prop:box-background`(i) at `Vt`. -/
  boxBackgroundProperty : 𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s Vt εp εb α

namespace IsSmallOld.IsBoxAt

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
  {z : BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
  (H : hX.IsBoxAt hL 𝔫 R s B₃ ϑ εp εb α z Vt)
include H

/-- The outer field of the centre is `Vt` on the bonds in `X` with no end in the box. -/
theorem outer_eq {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) : z.outer b.1 b.2 = Vt b.1 b.2 :=
  H.outer_mem b (Scales.mem_outerBonds.1 hb).2

/-- **At the gauge field `Vt` the background of the box at a pair is `V^r_Λ`** (Core, the remark
after `def:box-pair`), on the bonds in `X`. -/
theorem boxPairBackgroundAt_eq {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    ℓ.boxPairBackgroundAt P X 𝔫 R s z Vt.toConfig b.1 b.2 =
      𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) Vt b.1 b.2 := by
  have h := CubeTestParams.boxPairBackground_apply_congr (P := 𝔫.cubeTest) (𝔱 := 𝔫.𝔱) (s := s)
    (h := LatticeSymm.ofSignedPerm R) (z := z) (W := Vt.toConfig) (W' := z.outer.toConfig)
    (fun b hb ↦ congrArg ((↑) : G.carrier → GLN) (H.outer_eq hb).symm) hb
  refine h.trans ?_
  rw [H.isBoxPairCentreAt.boxPairBackground_eq, CubeTestParams.boxBackground_eq_of_mem_extensions
    (H.boxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _)
      H.outer_mem]
  rfl

end IsSmallOld.IsBoxAt

/-! ### The data `D_h` of the data `V''` -/

omit [NeZero N] in
/-- The data `D_h` of `V''` in a treated component are those of the last stage. -/
theorem AreSmallOld.boxHalfData_chainOldData {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {r : ℝ} {hr : G.IsLogRadius r} {V : Data G C.toScales} :
    ℓ.boxHalfData P X (ℓ.chainOldData P.toOperationParams 𝒳 hr V) =
      ℓ.boxHalfData P X (ℓ.stageData P.toOperationParams X hr V P.depth) := by
  funext i μ y
  by_cases h : ∃ hi : i ≤ C.k, (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · obtain ⟨hi, hb⟩ := h
    rw [boxHalfData_of_mem hi hb, boxHalfData_of_mem hi hb]
    exact h𝒳.chainOldData_of_mem_bondsMeeting (b := (μ, y)) hX hi (Scales.bondsMeeting_mono
      ((h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num)) hb)
  · by_cases hi : i ≤ C.k
    · rw [boxHalfData_of_notMem hi fun hb ↦ h ⟨hi, hb⟩,
        boxHalfData_of_notMem hi fun hb ↦ h ⟨hi, hb⟩]
    · simp [boxHalfData, Data.piecewise, hi]

namespace RChoice

variable {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
  (s B₃ ϑ εp εb α : ℝ) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
  (Vt : GField G (C.cellNum n)) (V : Data G C.toScales) (a : ℝ)

/-- **The data of a term in the gauge of the boxes** (Core, the proof of `prop:chain-regular`, "The
four sets of data", with `def:box-fluctuation`(iv), (v)): every treated component has a box at the
field `Vt`, which is `V''` on the bonds in the component with no end in the box; `V''` is the
reference data `V₀` on the trees `T^r_0`; and `V''` and the data `D_h` are regular with `a`. -/
structure IsInGaugeOfBoxes : Prop where
  /-- The boxes at the field `Vt`. -/
  isBoxAt : ∀ X (hX : X ∈ ρ.treated),
    (hρ X hX).IsBoxAt hL 𝔫 (R X) s B₃ ϑ εp εb α (z X) Vt
  /-- `Vt` is `V''` on the bonds in a treated component with no end in its box. -/
  field_eq : ∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), Vt b.1 b.2 =
      ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V n b.1 b.2
  /-- `V'' = V₀` on the trees `T^r_0`, the gauge of `def:box-fluctuation`(iv). -/
  reference_eq : ∀ X ∈ ρ.treated, ∀ i (hi : i ≤ C.k),
    ∀ b ∈ ℓ.boxTree P.toOperationParams X (R X) i hi,
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V i b.1 b.2 : GLN) =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig i b.1 b.2
  /-- `V''` is regular with `a` for the old sequence on `W⁺` (`lem:term-data`). -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainOldSeq hρ hL) ℓ.supportPlus
    (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) a
  /-- The data `D_h` of `V''` are regular with `a` on `W_h^{∼3}`, the hypothesis `hh` of
  `AreSmallOld.isRegularData_chainCutData`. -/
  isRegularData_boxHalfData : ∀ X ∈ ρ.treated, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
    (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V)) a

variable {hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a}

namespace IsInGaugeOfBoxes

variable (H : IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a) {VΛ : GField G (C.cellNum n)}
  (hVΛ : ∀ X ∈ ρ.treated, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
    VΛ b.1 b.2 = 𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) Vt b.1 b.2)
include H hVΛ

/-- **The plaquettes of `𝖵^Λ` in a treated component are at most `εp`** (Core, the proof of
`prop:chain-regular`, with `prop:box-background`(i)), for `V_Λ` equal to `V^r_Λ` at the boxes: the
hypothesis `hΛ` of `AreSmallOld.isRegularData_chainCutData`. -/
theorem plaqSmallOn_chainBoxData {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) εp
      (ℓ.chainBoxData P.toOperationParams ρ.treated
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) VΛ n) :=
  AreSmallOld.plaqSmallOn_chainBoxData hρ hX (H.isBoxAt X hX).boxBackgroundProperty
    (H.field_eq X hX) (hVΛ X hX)

/-- **The data `𝖵^Λ` are regular** for the new sequence on `W⁺ ∪ 𝒵` (Core, the proof of
`prop:chain-regular`). -/
theorem isRegularData_chainBoxData :
    IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated)
      (ℓ.chainBoxData P.toOperationParams ρ.treated
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) VΛ) (max a εp) :=
  AreSmallOld.isRegularData_chainBoxData_of_boxBackgroundProperty hρ hL H.isRegularData
    (Vo := fun _ ↦ Vt) (fun X hX ↦ (H.isBoxAt X hX).boxBackgroundProperty) H.field_eq hVΛ

/-- **The fields of the boxes are near each other** (Core, the proof of `prop:chain-regular`, with
`prop:box-pair`), for data `W₀` which are the reference data `V₀` at the boxes. -/
theorem isNearBoxFields {W₀ : Data G C.toScales}
    (hW₀ : ∀ X ∈ ρ.treated, ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      (W₀ n b.1 b.2 : GLN) =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2) :
    ℓ.IsNearBoxFields P.toOperationParams ρ.treated W₀ VΛ (2 * ϑ) :=
  AreSmallOld.isNearBoxFields_of_boxPairProperty hρ hL
    (fun X hX ↦ (H.isBoxAt X hX).boxPairProperty) (fun X hX b hb ↦ by
      rw [(H.isBoxAt X hX).boxPairBackgroundAt_eq
        ((hρ X hX).treatedBoxBonds_subset_bondsWithin hb), hVΛ X hX b hb]) hW₀

end IsInGaugeOfBoxes

/-! ### The transformation into the gauge of the boxes -/

/-- **The data of a term are brought into the gauge of the boxes** (Core, the proof of
`prop:chain-regular`, "The four sets of data" and "The gauge"): there are `c > 0` and `C' ≥ 1`,
which depend on `G` and `L` only, with the following property.  Let every treated component have a
box at the field `Vt` with `ϑ ≤ c`, and let `V` be a field of the label for which `V^{(N)}` is `Vt`
on the bonds in the component with no end in the box and `Π^Θ_X` does not vanish, and `V''` is
regular with a constant `a ≥ a_⋆ + C' ϑ`.  Then there is a transformation `v` into the gauge of the
boxes, which does not change `Π^Θ_X` (`IsGaugeOfBoxes`), and the data `V^v` are in this gauge, with
the same boxes, and regular with `a` (`IsInGaugeOfBoxes`). -/
theorem exists_isInGaugeOfBoxes {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {K : MinimiserConstants G r L} {c₀ : ℝ},
      K.IsStageFieldConstant hr hG c₀ → ∀ {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
      (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L),
      K.IsStageSetting hr hG eMc c₀ 𝔫 P n → 𝔫.ε (P.oldOrder n) ≠ ⊤ →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α a : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)},
      (∀ X (hX : X ∈ ρ.treated),
        (hρ X hX).IsBoxAt hL 𝔫 (R X) s B₃ ϑ εp εb α (z X) Vt) → ϑ ≤ c → P.aStar + C' * ϑ ≤ a →
      ∀ {V : Data G C.toScales}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      (∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), Vt b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
      (∀ X (hX : X ∈ ρ.treated),
        (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X) ≠ 0) →
      IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainOldSeq hρ hL) ℓ.supportPlus
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) a →
      ∃ v : Site C.size → G.carrier, IsGaugeOfBoxes hρ hL 𝔫 R s z V Θ v ∧
        IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt (V.gauge v) a := by
  obtain ⟨c, C', hc, hC', H⟩ := IsSmallOld.exists_isRegularData_boxHalfData_stageData hr hG L
  refine ⟨c, C', hc, hC', ?_⟩
  intro K c₀ hc₀ eMc C 𝔫 n ℓ P ρ hρ hL hS hε R s B₃ ϑ εp εb α a z Vt hbox hϑ ha V Θ hVt hΘ hV
  have hCL := hS.minimiserSetting.L_eq
  obtain ⟨v, hv⟩ := hc₀.exists_gauge_boxes hS.minimiserSetting hS.usesMeanTransports hS.κs_pos
    hS.κs_le hρ hL hS.two_mul_aStar_le (fun j h₁ h₂ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₁
      exact hS.δ'_le h₂) (fun X hX ↦ (hbox X hX).isBoxPairCentreAt)
    (fun X hX ↦ (hbox X hX).isMoveGaugeReal) V
    (fun X hX b hb ↦ ((hbox X hX).outer_eq hb).trans (hVt X hX b hb)) hΘ
  -- the gauge does not move the data on the bonds with no end in a box
  have hout {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
      {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) :
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth n b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := by
    rw [stageData_gauge]
    exact Data.gauge_apply_of_notMem_bondsMeeting hv.eq_one_of_notMem _
      (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)
  have htree {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
      {Vn : GField G (C.cellNum n)} (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X),
          Vn b.1 b.2 = Vt b.1 b.2) :=
    hv.stageData_eq X hX Vn.toConfig fun b hb ↦
      congrArg ((↑) : G.carrier → GLN) ((hVn b hb).trans (hVt X hX b hb))
  refine ⟨v, hv, {
    isBoxAt := hbox
    field_eq := fun X hX b hb ↦ ?_
    reference_eq := fun X hX i hi b hb ↦ ?_
    isRegularData := ?_
    isRegularData_boxHalfData := fun X hX ↦ ?_ }⟩
  · rw [AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1), hout hX hb]
    exact hVt X hX b hb
  · rw [AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX hi
      (Scales.bondsWithin_subset_bondsMeeting _
        ((hρ X hX).le_and_mem_bondsWithin_of_mem hL (.inl hb)).2)]
    exact htree hX (fun _ _ ↦ rfl) i hi b hb
  · rw [chainOldData_gauge]
    exact (isRegularData_gauge_iff ..).2 hV
  · rw [AreSmallOld.boxHalfData_chainOldData hρ hX]
    refine (H hCL hS.transport_eq_ofRetained_mean (hρ X hX) hL hε (hbox X hX).isBoxPairCentreAt
      (hbox X hX).isMoveGaugeReal (hbox X hX).boxPairProperty_outer hϑ (fun b hb ↦ ?_)
        (htree hX fun b hb ↦ (hbox X hX).outer_eq hb) (Θ := Θ X) ?_).mono ha
    · exact ((hbox X hX).outer_eq hb).trans ((hVt X hX b hb).trans (hout hX hb).symm)
    · rw [hv.operationGaugeProduct_eq X hX _ fun _ _ _ ↦ rfl]
      exact hΘ X hX

end RChoice

end Label

end CoreLean.WilsonLoop
