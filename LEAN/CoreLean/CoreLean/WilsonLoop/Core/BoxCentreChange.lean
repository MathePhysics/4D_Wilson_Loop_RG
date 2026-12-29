module

public import CoreLean.WilsonLoop.Core.BoxGeneralLandau
public import CoreLean.WilsonLoop.Core.ChainBoxAtTerm
public import CoreLean.WilsonLoop.Core.LabelDataComplexLast
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The objects of a box do not depend on its centre — `def:box-pair`, `def:label-data`

`def:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) forms the background
`V^r_Λ[𝐔]` and the reference field `V_0[𝐔]` of the box of a component `X` about a real centre: an
outer field `V`, the function `B(B')` on a polydisc about it, and the configuration `U^r_0`.  At a
gauge field the values are `V^r_Λ` and `V_0` (the remark after `def:box-pair`), so they are the same
for all centres with the same outer field on the bonds in `X` with no end in the box, whatever the
polydiscs are.  Here the centres of `prop:chain-regular`, formed with `5ε_n`, are compared with
those of `lem:wilson-configurations`, formed with `ĝ_n^{1/2}`.

## Main statements

* `Label.AreBoxCentres.boxPairReferenceAt_eq`, `Label.AreBoxCentres.boxPairBackgroundAt_eq`: the
  reference field and the background of the box at a gauge field are the same for two centres with
  the same outer field (`Label.AreBoxCentres`).
* `Label.IsSmallOld.isRegularData_boxHalfData_stageData_iff`: the data `D_h` of the stages are
  regular if and only if those of the label are.
* `HasSupportMovedMinimiser.exists_isBoxPairCentreAt_isBoxGaugeAt`: at small plaquettes
  `Label.boxPairCentreAt` is a centre at which the gauge of the box is the Core's `u₀`.

## References

* Core, `def:box-pair`, `prop:box-general`(iii), `def:label-data`(i), `def:box-fluctuation`(v).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}

/-! ### Two centres of a box -/

variable (ℓ P X 𝔫 R s) in
/-- **Two centres `z` and `z'` of the box of `X` with the same outer field** (Core, before
`def:box-pair`), on the bonds in `X` with no end in the box: at both `boxGauge` is the Core's `u₀`,
and the objects of the box are defined at the outer field.  The polydiscs may differ. -/
structure AreBoxCentres (z z' : BoxPairCentre C n G) : Prop where
  /-- `z` is a centre of the box. -/
  exists_left : ∃ B₃, ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃
  /-- `z'` is a centre of the box. -/
  exists_right : ∃ B₃, ℓ.IsBoxPairCentreAt P X 𝔫 R s z' B₃
  /-- The gauge of the box at `z`. -/
  isBoxGaugeAt_left : ℓ.IsBoxGaugeAt P X 𝔫 z
  /-- The gauge of the box at `z'`. -/
  isBoxGaugeAt_right : ℓ.IsBoxGaugeAt P X 𝔫 z'
  /-- `V^r_Λ` and `U^r_0` are defined. -/
  isBoxDefinedAt : ℓ.IsBoxDefinedAt P X 𝔫 R s z.outer
  /-- The outer fields agree. -/
  outer_eq : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), z'.outer b.1 b.2 = z.outer b.1 b.2

namespace AreBoxCentres

variable {z z' : BoxPairCentre C n G} {W W' : Config N (C.cellNum n)}
  (H : ℓ.AreBoxCentres P X 𝔫 R s z z') (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hW : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), W b.1 b.2 = z.outer.toConfig b.1 b.2)
  (hW' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), W' b.1 b.2 = z.outer.toConfig b.1 b.2)
include H hX hW hW'

/-- **The background `V^r_Λ[U]` of the box does not depend on its centre** (Core, the remark after
`def:box-pair`), at the bonds with an end in the box, for configurations `W`, `W'` which are the
outer field on the bonds in `X` with no end in the box. -/
theorem boxPairBackgroundAt_eq {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ℓ.boxPairBackgroundAt P X 𝔫 R s z' W' b.1 b.2 =
      ℓ.boxPairBackgroundAt P X 𝔫 R s z W b.1 b.2 := by
  obtain ⟨_, h⟩ := H.exists_left
  obtain ⟨_, h'⟩ := H.exists_right
  have hbX := hX.treatedBoxBonds_subset_bondsWithin hb
  refine (CubeTestParams.boxPairBackground_apply_congr (W' := z'.outer.toConfig) (fun c hc ↦
    (hW' c hc).trans (congrArg ((↑) : G.carrier → GLN) (H.outer_eq c hc)).symm) hbX).trans
      (.trans ?_ (CubeTestParams.boxPairBackground_apply_congr hW hbX).symm)
  rw [h.boxPairBackground_eq, h'.boxPairBackground_eq]
  exact congrArg ((↑) : G.carrier → GLN)
    (hX.boxBackgroundAt_congr_of_outerBonds H.isBoxDefinedAt.1 H.outer_eq hb)

/-- **The reference field `V_0[U]` of the box does not depend on its centre** (Core, the remark
after `def:box-pair`), at the bonds of `T^{(n)}` with an end in the box and at those of the lower
scales with both ends in it, for configurations `W`, `W'` which are the outer field on the bonds in
`X` with no end in the box. -/
theorem boxPairReferenceAt_eq {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
    (hb' : i < n → b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.boxPairReferenceAt P X 𝔫 R s z' W' i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R s z W i b.1 b.2 := by
  obtain ⟨_, h⟩ := H.exists_left
  obtain ⟨_, h'⟩ := H.exists_right
  have hbX := hX.bondsMeeting_treatedBox_subset_bondsWithin hi hin hb
  have hZ := (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  refine (CubeTestParams.boxPairReference_apply_congr (W' := z'.outer.toConfig) hZ (fun c hc ↦
    (hW' c hc).trans (congrArg ((↑) : G.carrier → GLN) (H.outer_eq c hc)).symm) hbX).trans
      (.trans ?_ (CubeTestParams.boxPairReference_apply_congr hZ hW hbX).symm)
  -- both are the averages of one continuation of `U^r_0`, in the gauge `boxGauge`
  rw [h.boxPairReference_eq_averages_boxGauge H.isBoxGaugeAt_left
      (SupportField.restrict_extend 1 _) hi hin hb hb',
    h'.boxPairReference_eq_averages_boxGauge H.isBoxGaugeAt_right
      ((SupportField.restrict_extend 1 _).trans
        (hX.boxMinimiserAt_congr_of_outerBonds H.isBoxDefinedAt H.outer_eq).symm) hi hin hb hb']

/-- `boxPairReferenceAt_eq` on the bonds which the tests of the box read, those of the tree `T^r_0`
and of `𝐁_0`. -/
theorem boxPairReferenceAt_eq_of_mem (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    ℓ.boxPairReferenceAt P X 𝔫 R s z' W' i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R s z W i b.1 b.2 :=
  H.boxPairReferenceAt_eq hX hW hW' (hX.le_and_mem_bondsWithin_of_mem hL hb).1
    (hX.mem_bondsMeeting_treatedBox_of_mem hL hb) (hX.mem_bondsWithin_treatedBox_of_mem hL hb)

end AreBoxCentres

/-- **A centre with the outer field of a box** (Core, before `def:box-pair`): let `z` be a centre of
the box of `X` at the field `Vt` (`Label.IsSmallOld.IsBoxAt`), and `z'` another centre of this box,
at which `boxGauge` is the Core's `u₀`, whose outer field is `Vt` on the bonds in `X` with no end in
the box.  Then the objects of the box are the same for both. -/
theorem IsSmallOld.IsBoxAt.areBoxCentres {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
    {B₃ B₃' ϑ εp εb α : ℝ} {z z' : BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
    (H : hX.IsBoxAt hL 𝔫 R s B₃ ϑ εp εb α z Vt) (h' : ℓ.IsBoxPairCentreAt P X 𝔫 R s z' B₃')
    (hu' : ℓ.IsBoxGaugeAt P X 𝔫 z')
    (hz' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z'.outer b.1 b.2 = Vt b.1 b.2) :
    ℓ.AreBoxCentres P X 𝔫 R s z z' where
  exists_left := ⟨_, H.isBoxPairCentreAt⟩
  exists_right := ⟨_, h'⟩
  isBoxGaugeAt_left := H.isBoxGaugeAt
  isBoxGaugeAt_right := hu'
  isBoxDefinedAt := ⟨(CubeTestParams.hasBoxBackground_iff_of_mem_extensions H.outer_mem).2
    (H.boxBackgroundProperty.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _),
      H.isBoxPairCentreAt.isFreeDefined⟩
  outer_eq b hb := (hz' b hb).trans (H.outer_eq hb).symm

namespace IsSmallOld

/-! ### The data `D_h` of the stages -/

omit [NeZero N] in
/-- **The data `D_h` of the stages are regular if and only if those of the label are** (Core,
`def:box-fluctuation`(v)): the sequence of the data has the layers of the scales up to `h` only,
where the data of the stages are those of the label. -/
theorem isRegularData_boxHalfData_stageData_iff {V : Data G C.toScales} {m : ℕ} {a : ℝ}
    {Y : Finset (Site C.size)} :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) Y
        (ℓ.boxHalfData P X (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) a ↔
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) Y (ℓ.boxHalfData P X V) a := by
  refine isRegularData_congr_of_forall_le (n := P.oldOrder n) (fun i hi ↦ ?_)
    (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫)
  have h := stageData_apply_of_le_oldOrder (ℓ := ℓ) (X := X) (hr := 𝔫.cubeTest.hr) V m hi
  funext μ y
  by_cases hik : i ≤ C.k
  · by_cases hb : (μ, y) ∈ C.bondsMeeting i hik (ℓ.oldNbhd X (P.oldOrder n) 1)
    · rw [boxHalfData_of_mem hik hb, boxHalfData_of_mem hik hb, h]
    · rw [boxHalfData_of_notMem hik hb, boxHalfData_of_notMem hik hb]
  · simp [boxHalfData, Data.piecewise, hik]

end IsSmallOld

end Label

/-! ### The centre of a box at small plaquettes -/

/-- **At small plaquettes `Label.boxPairCentreAt` is a centre of the box with the gauge `u₀` of the
Core** (Core, before `def:box-pair`, `prop:box-general`(iii)): for numbers `c₉`, `B₈` of
`prop:free-data` and `c₁₀`, `C₁₄` of `prop:box-general`(i) there is `0 < c₁₀' ≤ c₁₀` such that the
conclusions of `HasSupportMovedMinimiser.exists_isBoxPairCentreAt` and of
`HasSupportMovedMinimiser.exists_isBoxGaugeAt` hold for every field whose plaquettes in `X` are at
most `ε`, `M^{16} ε ≤ 5 c₁₀'` and `M^5 R_n ε ≤ 5 c₁₀'`. -/
theorem HasSupportMovedMinimiser.exists_isBoxPairCentreAt_isBoxGaugeAt {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ R : SignedPerm (Fin 4),
      ℓ.IsBoxPairCentreAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) K.B₃ ∧
      ℓ.IsBoxGaugeAt P X 𝔫
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) := by
  obtain ⟨c, C', hcle, -, hb', hl⟩ := hS.exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₁, ha₁, hle₁, H₁⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb'
  obtain ⟨a₂, ha₂, -, H₂⟩ := hS.exists_isBoxGaugeAt hL28 hK hMc hc hb' hl
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, (min_le_left _ _).trans (hle₁.trans hcle), ?_⟩
  intro C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 V hV R
  have h₁ : 5 * min a₁ a₂ ≤ 5 * a₁ := by linarith [min_le_left a₁ a₂]
  have h₂ : 5 * min a₁ a₂ ≤ 5 * a₂ := by linarith [min_le_right a₁ a₂]
  have H := (H₁ C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε (h16.trans h₁) (h5.trans h₁) V hV R).1
  exact ⟨H, H₂ C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε (h16.trans h₂) (h5.trans h₂) V hV R _
    H.restrict_field⟩

end CoreLean.WilsonLoop
