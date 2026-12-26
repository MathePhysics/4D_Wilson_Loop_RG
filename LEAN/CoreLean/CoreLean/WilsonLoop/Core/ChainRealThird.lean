module

public import CoreLean.WilsonLoop.Core.ChainReal
public import CoreLean.WilsonLoop.Core.LabelDataAtNewBackground
public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains
public import CoreLean.WilsonLoop.Core.ThirdLinkGauged

/-!
# The third configuration of the chain at the new background

The statement of `prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on the
third configuration of the chain: at the new background `U_n`, `c₁` is the restriction of the
background `U^{(0)}_n` of the term.  "The third configuration is treated in the same way, with the
sequence of the label: on the outer bonds of `Y₁`, which do not meet `𝒲₂`, `𝒢(𝐇₁; c₂) =
𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2}) = U^{(0)}_n`; on the inner bonds in a component the data
`𝖵^{(0)}[U_n]` is the data of the label, by `lem:label-data-background`, and elsewhere it consists
of the averages of `U_n`, which are the data of the label there, the two labels agreeing outside
`𝒵`."

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.LabelDataHyp`: the hypotheses on the fields of the term in a
  component, those of `lem:label-data-background`, at the new background.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_labelData_apply_eq`: under them the data of the
  label in the component are the data of the label at the pair of the new background.
* `CoreLean.WilsonLoop.Label.RChoice.ThirdLinkHyp.pairLabelData_eq`: `𝖵^{(0)}[U_n]` is the data of
  the label on all inner bonds.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.gaugedMove_eq_backgroundField`: the gauged move of
  the third link is `U^{(0)}_n` on the outer bonds.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_thirdConfig_eq`: `prop:chain-real` for `c₁`.

## Implementation notes

* **The two supports.**  `c₁` is formed on `Y₁ ∩ (W⁺ ∪ 𝒵)` (`Label.AreSmallOld.thirdConfig`), and
  `U^{(0)}_n` is a minimal configuration on `W⁺` only, continued by its datum of the layer `0`; a
  treated component may leave `W⁺`.  The comparison of minimisers of two sequences
  (`prop:comparison`(i)) needs the smaller support `Y₁ ∩ W⁺` inside `W⁺`, and the minimiser on
  `Y₁ ∩ (W⁺ ∪ 𝒵)` restricts to it.  So `thm:minimiser` and the collar of `def:support` are
  hypotheses on both sets.  They hold together at the numbers of the theorem, for every `Y₁` which
  `def:chain-pair` admits (`BoundaryParams.IsOfMinimiser.minimiserHyp_labelSeqOn` and
  `.minimiserHyp_labelSeqOn_chainNewSupport` in `Core/ChainMinimiserSetting.lean`).
* **The domains.**  The Core has `Y₁^∼ ⊂ Y₂`.  Here `Y₁ ⊆ Y₂` is enough: the blocks of the outer
  bonds lie in `Y₁`, in `W⁺` and outside `𝒲₃` (`Core/ThirdConfigDomains.lean`), and the gauged move
  is local on unions of blocks.
* **The gauge of the field `V^{(N)}`** (`boxTree_eq` of `LabelDataHyp`) is not named in the
  proposition; `lem:third-exists` assumes it: "the field `F` in the gauge of
  Definition `def:box-fluctuation`(iv)".

## References

* Core, `prop:chain-real`, `lem:label-data-background`, `lem:third-link-identity`,
  `def:chain-pair`(i), (v), `def:label-data`, `def:box-pair`, `def:box-fluctuation`(iv),
  `lem:third-exists`, `prop:comparison`(i), `thm:support`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier]

/-! ### The data of a component -/

section Component

variable [NeZero N] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The fields of the term in a component at the new background** (Core, `prop:chain-real` with
`lem:label-data-background`): the hypotheses on a treated component `X` under which its data of the
label at the pair of `U_n` are those of the label.  Here `V₀` are the data of the label, `V''` those
of the term, `V_n` is the field after the operation, `U` a gauge field which continues the new
background, `F` the field of the label on the bonds with an end in `W_h^{∼1}`, `A` the fields of the
operations, and `Z` the centre of the recursion of `def:label-data` for the data `𝖵^{(0)}_X[U_n]` at
the pair. -/
structure IsSmallOld.LabelDataHyp (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ) (z : BoxPairCentre C n G) (B₃ : ℝ)
    (V₀ V'' : Data G C.toScales) (Vn : GField G (C.cellNum n)) (U : GField G C.size)
    (F : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) : Prop where
  /-- The centre of the box at the pair (before `def:box-pair`). -/
  isBoxPairCentre : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃
  /-- The gauge transformation of `def:box-pair`(iii) at the centre has values in `G`. -/
  isMoveGaugeReal :
    𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z
  /-- The outer field of the box is `V_n`. -/
  outer_eq : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = Vn b.1 b.2
  /-- `V''` is the field `V^{(N)}` of the last stage on the bonds of `T^{(n)}` in `X` with no end in
  `Λ_X` (`def:successive-sequences`(ii); `CoreTerm.HasStageField` for a term). -/
  stageData_eq : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X),
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 = V'' n b.1 b.2
  /-- `Π^Θ_X ≠ 0`. -/
  operationGaugeProduct_ne_zero : hX.operationGaugeProduct hL 𝔫 R s V₀ A ≠ 0
  /-- `V^{(N)}` is in the gauge of `def:box-fluctuation`(iv): `V^{(N)} = V_0[U_n]` on the bonds of
  the tree `T^r_0`.  Neither `prop:chain-real` nor `lem:label-data-background` names this
  hypothesis; `lem:third-exists` does ("the field `F` in the gauge of Definition
  `def:box-fluctuation`(iv)"). -/
  boxTree_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
    ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n) i b.1 b.2
  /-- The centre consists of bases of the background field (`def:label-data`(ii)). -/
  isBackgroundCentre : hX.IsBackgroundCentre hL 𝔫 Z
  /-- The data of the centre are `𝖵^{(N)}_X[U_n]` (`def:label-data`(i)), formed with the logarithm
  `B'` of `V^{(N)}V_0[U_n]⁻¹`: the pair is real, and it is its own centre. -/
  centreData_eq : Z.data.toComplex = hX.lastStageData hL 𝔫 (C.complexAverages U.toConfig n)
    (ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n))
    ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth).toComplex.bondRows
      (ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n))) F.toComplex
  /-- The coordinates of the centre are the `g_jB_j` at `V₀`. -/
  centreCoord_eq : Z.coord = hX.labelCoordinates hL 𝔫 V₀

/-- **The data of the label in a component at the new background** (Core,
`lem:label-data-background` in the proof of `prop:chain-real`): under (H1)-(H3) and `thm:minimiser`
on `W⁺ ∪ 𝒵`, at a continuation `U` of the new background, the data `𝖵^{(0)}_X[U_n]` are `V₀` on the
bonds of the layers of the label with both ends in `X^{∼-1}`.  The averages of `U_n` on the bonds
of `T^{(n)}` in `X` with no end in `Λ_X` are its data (`exists_complexAverages_eq_chainBoxData`),
which is `V''` there, and the outer field of the box is `V_n`, equal to `V''` on these bonds. -/
theorem RChoice.ChainHyp.exists_labelData_apply_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ F : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ} {eMc : ℕ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : K'.IsStageFieldConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c')
      (_ : K'.IsLabelPairConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c')
      (_ : 𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc) (_ : 𝔫.UsesMeanTransports),
      0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 → 2 * P.aStar ≤ c' →
      (∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c') →
      (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔫.cubeTest.hr (ℓ.chainNewSupport ρ.treated)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃ →
      0 ≤ B₃ → B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {R : SignedPerm (Fin 4)} {s : ℝ}
        {z : BoxPairCentre C n G} {A : (j : ℕ) → Form1 N (C.cellNum j)}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V₀ i b.1 b.2) →
      (hρ X hX).LabelDataHyp hL 𝔫 R s z B₃' V₀ V Vn U F A Z →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          (hρ X hX).pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms 0 i b.1 b.2 =
            (V₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_complexAverages_eq_chainBoxData hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔫} h𝔫 {hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ F VΛ Vn B₃ B₃' eMc}
    H hc' hp hS h𝔱 hκ hκ' hP hδ HU hB₃ hεc {U} hU {X} hX {R s z A Z} hF hD i hi b hb hbX ↦ ?_⟩
  have hin : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedRegion ρ.treated) ∧
          b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated) :=
    fun b hb ↦ ⟨Scales.bondsWithin_mono (unionSites_subset_treatedRegion hX)
      (Scales.mem_outerBonds.1 hb).1, hρ.notMem_bondsMeeting_treatedBoxRegion hX hb⟩
  have hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 := fun b hb ↦ by
    rw [hD.outer_eq b hb, hD.stageData_eq b hb]
    exact H.newField_eq b (Scales.mem_bondsMeeting.2 (Or.inl
      (Scales.mem_bondsWithin.1 (hin b hb).1).1)) (hin b hb).2
  have hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 := fun b hb ↦ by
    have hbZ := Scales.mem_bondsWithin.1 (hin b hb).1
    have hbn : b ∈ (hρ.chainNewSeq hL).layerBonds n ℓ.ord_le := by
      rw [DomainSeq.mem_layerBonds]
      simp [AreSmallOld.chainNewSeq_Ω, chainNewΩ, hbZ.1]
    rw [hD.stageData_eq b hb, havg hCL h𝔫 H HU hB₃ hεc hU n ℓ.ord_le b hbn
      (Scales.bondsWithin_mono subset_union_right (hin b hb).1) fun h ↦
        (hin b hb).2 (mem_chainBoxBonds.1 h).2, chainBoxData_of_notMem ℓ.ord_le (hin b hb).2]
  exact hp.pairLabelData_newBackground hc' hS h𝔱 hκ hκ' (hρ X hX) hL hP hδ hD.isBoxPairCentre
    hD.isMoveGaugeReal V₀ F A hz hVn hF hD.operationGaugeProduct_ne_zero hD.boxTree_eq
    hD.isBackgroundCentre hD.centreData_eq hD.centreCoord_eq hi hb hbX

end Component

/-! ### The third configuration -/

variable [NeZero N] {P : OperationParams} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ} {Y₁ : Finset (Site C.size)}

/-- **On the inner bonds the data `𝖵^{(0)}[U_n]` are the data of the label** (Core, the proof of
`prop:chain-real`): on the bonds of the layers of the label in `Y₁ ∩ (W⁺ ∪ 𝒵)`, for a field `U`
whose averages are the data `𝖵^Λ` off the boxes, as those of the new background are
(`exists_complexAverages_eq_chainBoxData`), if the field of the label and the data in the components
are `V₀` on their bonds.  Every other bond has its ends in the components in `Ω_n`, so that the
label and the new sequence have the same layers there, and `𝖵^{(0)} = V'' = 𝖵^Λ`. -/
theorem RChoice.ThirdLinkHyp.pairLabelData_eq (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (hY : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {U : GField G C.size}
    (hU : ∀ i hi, ∀ b ∈ (hρ.chainNewSeq hL).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.chainNewSupport ρ.treated) →
      b ∉ ℓ.chainBoxBonds P ρ.treated i hi →
      C.complexAverages U.toConfig i b.1 b.2 =
        (ℓ.chainBoxData P ρ.treated V VΛ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {Z : ℓ.ChainCentre G}
    (hF : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn ρ.treated Y₁) 1) →
        Z.oldField i b.1 b.2 = V₀ i b.1 b.2)
    {A : ℓ.ChainArguments N} (hconf : A.config = U.toConfig)
    (hlabel : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
        A.labelData X i b.1 b.2 = (V₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.chainNewSupport ρ.treated)) :
    Z.pairLabelData P ρ.treated A Y₁ i b.1 b.2 = V₀ i b.1 b.2 := by
  rw [ChainCentre.pairLabelData]
  by_cases h₁ : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn ρ.treated Y₁) 1)
  · rw [gluedLabelData_of_mem_chainNbhd h₁, Data.toComplex_apply, hF i hi b hb h₁]
  by_cases h₂ : ∃ X ∈ ℓ.componentsIn ρ.treated Y₁, b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
  · obtain ⟨X, hX, hbX⟩ := h₂
    rw [hρ.gluedLabelData_of_mem_componentInterior hX h₁ hbX]
    exact hlabel X hX i hi b hb hbX
  push Not at h₂
  rw [gluedLabelData_of_notMem h₁ h₂, hconf]
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hends : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ Y₁ ∩ ℓ.chainNewSupport ρ.treated := by
    rintro y (rfl | rfl)
    exacts [hbY'.1, hbY'.2]
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  -- the ends in the components lie in `Ω_n`
  have hΩ : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.treatedRegion ρ.treated → (C.cells i hi).centre y ∈ ℓ.Ω n := by
    intro y hy hyZ
    obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 hyZ
    exact (hρ X hX).mem_Ω_of_notMem_bondsWithin_componentInterior hin
      (h₂ X (mem_componentsIn.2 ⟨hX, hY X hX ⟨_, mem_inter.2 ⟨hyX, (mem_inter.1 (hends y hy)).1⟩⟩⟩))
      hy hyX
  have hplus : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) →
      (C.cells i hi).centre y ∈ ℓ.supportPlus := by
    intro y hy
    rcases mem_union.1 (mem_inter.1 (hends y hy)).2 with h | h
    · exact h
    · have h1 : 1 ≤ n := by
        obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h
        exact (Nat.zero_le _).trans_lt (hρ X hX).oldOrder_lt
      exact ℓ.hasCollar_supportPlus.Ω_one_subset (ℓ.toDomainSeq.Ω_anti h1 (hΩ y hy h))
  obtain ⟨hold, hnew, hΛ⟩ := hρ.mem_layerBonds_of_label hL hb hΩ
  rw [hU i hi b hnew (Scales.bondsWithin_mono inter_subset_right hbY) fun h ↦
      hΛ (mem_chainBoxBonds.1 h).2, chainBoxData_of_notMem hi hΛ,
    H₀.data_eq i hi b hb hold (Scales.mem_bondsWithin.2 ⟨hplus _ (Or.inl rfl),
      hplus _ (Or.inr rfl)⟩)]

/-- **On a domain the gauged move of the third link is the background of the label** (Core, the
proof of `prop:chain-real`: "on the outer bonds of `Y₁`, which do not meet `𝒲₂`, `𝒢(𝐇₁; c₂) =
𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2}) = U^{(0)}_n`"), for a union `Y₁` of cells of `T^{(n)}`
and a configuration `c₂` which is `U_{1,2}` on the bonds of `Y₁ ∩ (𝒴 ∩ W⁺)`, on the bonds of
`Y₁ ∩ W⁺` outside `𝒲₃`.  The gauged move is local on unions of blocks of the label
(`DomainSeq.gaugedMove_congr`), and the complement of `𝒲₃` is one. -/
theorem RChoice.ChainHyp.gaugedMove_eq_backgroundField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L) (hKm : K.IsMoveSmall G C.L)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) {PN : PropagatorNumbers C.L K'.R₂}
    (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K) {heM₁ : K'.eM₁ ≤ C.mT + C.k}
    (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂) (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    (hY₁ : (C.cells n ℓ.ord_le).IsUnion Y₁) {c₂ : Config N C.size}
    (hc₂ : ∀ b ∈ bondsIn (Y₁ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)),
      c₂ b.1 b.2 = hρ.chainCutField 𝔟 hL V W₀ b.1 b.2)
    {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (Y₁ ∩ (ℓ.supportPlus ∩ (ℓ.chainNbhd P ρ.treated 3)ᶜ))) :
    ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅) c₂
        b.1 b.2 = (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀).toConfig b.1 b.2 := by
  have hblock : ℓ.toDomainSeq.IsBlockUnion
      (Y₁ ∩ (ℓ.supportPlus ∩ (ℓ.chainNbhd P ρ.treated 3)ᶜ)) :=
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hY₁ fun x _ ↦ DomainSeq.sc_le_of_notMem
      (D := ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1
        (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)).inter
      ((DomainSeq.isBlockUnion_of_Ω_one_subset ℓ.hasCollar_supportPlus.Ω_one_subset).inter
        (hρ.isBlockUnion_chainNbhd (by norm_num)).compl)
  have hsub : Y₁ ∩ (ℓ.supportPlus ∩ (ℓ.chainNbhd P ρ.treated 3)ᶜ) ⊆
      Y₁ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) := by
    rw [inter_comm ℓ.supportPlus]
    exact inter_subset_inter subset_rfl (inter_subset_inter
      (compl_subset_compl.2 (chainNbhd_mono (by norm_num))) subset_rfl)
  obtain ⟨h₀, h₁⟩ := mem_bondsIn.1 hb
  simp only [mem_inter, mem_compl] at h₀ h₁
  have hbW : b ∈ bondsIn ℓ.supportPlus := mem_bondsIn.2 ⟨h₀.2.1, h₁.2.1⟩
  rw [DomainSeq.gaugedMove_congr hblock (W' := (hρ.chainCutField 𝔟 hL V W₀).toConfig)
      (fun b hb ↦ hc₂ b (bondsIn_mono hsub hb)) (fun _ _ ↦ rfl) hb,
    ← H.background_eq_gaugedMove H₀ hα₀ hα₁ hn hK hKm h𝔱 hE W hW HU HUc
      AreSmallOld.restrict_chainCutField hbW (Or.inr h₀.2.2) (Or.inr h₁.2.2), GField.toConfig_apply]
  exact congrArg _ (extend_of_mem _ _ hbW).symm

/-- **The third configuration of the chain at the new background is `U^{(0)}_n`** (Core,
`prop:chain-real`, the statement on `c₁`): there is `c > 0`, depending on `G`, `r` and `L`, with
the following property.  Let the hypotheses of `lem:third-link-identity` hold
(`ChainHyp.background_eq_gaugedMove`), let `Y₁ ⊆ Y₂` be a union of cells of `T^{(n)}` which
contains the treated components which it meets, let `U` be a continuation of the new background
`U_n`, and let the averages of `U^{(0)}_n` on the layers of the sequence of the label localised to
`Y₁` be regular with the constant `ε`, where `B₃ε₁, B₃ε ≤ c`.  Let the pair be that of `U`, let the
field and the data of the label in the components of `Y₁` be `V₀` at the pair
(`exists_labelData_apply_eq`), let `c₂ = U_1` on `Y₂ ∩ (𝒴 ∩ W⁺)` (`exists_secondConfig_eq`), and
let `𝐇₁ = 𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`.  Then `c₁ = U^{(0)}_n` on the bonds of `Y₁ ∩ (W⁺ ∪ 𝒵)`,
for every regular centre of the third link at which the averages of `U^{(0)}_n` lie in the polydisc
of the centre.

* **The supports.**  `thm:minimiser` and the collar are taken on `Y₁ ∩ (W⁺ ∪ 𝒵)`, where `c₁` is
  formed, and on `Y₁ ∩ W⁺`: the background is minimal on `W⁺` only, and the comparison with the
  localised sequence needs a support inside `W⁺`.  Both hold at the numbers of the theorem
  (`BoundaryParams.IsOfMinimiser.minimiserHyp_labelSeqOn_chainNewSupport`,
  `.minimiserHyp_labelSeqOn`).
* **The background** is continued off `W⁺` by its datum of the layer `0` (`Label.backgroundField`),
  which is the value of `c₁` there, too. -/
theorem RChoice.ChainHyp.exists_thirdConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {B₃ ε : ℝ} {Y₁ Y₂ Y₃ : Finset (Site C.size)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀), 0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L → K.IsMoveSmall G C.L →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      ∀ {PN : PropagatorNumbers C.L K'.R₂}, HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K →
      ∀ {heM₁ : K'.eM₁ ≤ C.mT + C.k} (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂),
      W.sites = ℓ.support →
      ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃ →
      (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
        ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃ →
      (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (ℓ.labelSeqOn 𝔟 Y₁).MinimiserUniquenessHyp 𝔟.hr (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (ℓ.labelSeqOn 𝔟 Y₁).HasCollar (Y₁ ∩ ℓ.chainNewSupport ρ.treated) →
      (ℓ.labelSeqOn 𝔟 Y₁).MinimiserUniquenessHyp 𝔟.hr (Y₁ ∩ ℓ.supportPlus) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (ℓ.labelSeqOn 𝔟 Y₁).HasCollar (Y₁ ∩ ℓ.supportPlus) →
      (C.cells n ℓ.ord_le).IsUnion Y₁ →
      (∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      Y₁ ⊆ Y₂ → 0 ≤ B₃ → B₃ * ε₁ ≤ c → B₃ * ε ≤ c →
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Z : ℓ.ChainCentre G},
      (ℓ.labelSeqOn 𝔟 Y₁).IsCentreFor 𝔟.hr 𝔟.hG (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z) (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) ε →
      (∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn ρ.treated Y₁) 1) →
          Z.oldField i b.1 b.2 = V₀ i b.1 b.2) →
      ∀ {A : ℓ.ChainArguments N}, A.config = U.toConfig →
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          A.labelData X i b.1 b.2 = (V₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      (∀ b ∈ bondsIn (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)),
        hρ.secondConfig 𝔟 hL ℓ.supportPlus Y₂ Y₃ Z A b.1 b.2 =
          hρ.chainCutField 𝔟 hL V W₀ b.1 b.2) →
      A.form₁ = ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅ →
      ∀ b ∈ bondsIn (Y₁ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A b.1 b.2 =
          ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀ b.1 b.2 := by
  obtain ⟨c₁, hc₁, hlink⟩ := DomainSeq.exists_linkMinimiser_eq hr L
  obtain ⟨c₂, hc₂, havg⟩ := exists_complexAverages_eq_chainBoxData hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ
    Vn B₃ ε Y₁ Y₂ Y₃} H H₀ hα₀ hα₁ hn hK hKm h𝔱 {PN} hE {heM₁} W hW HU HUc HUn HY hcolY HY' hcolY'
    hY₁ hYX hYY hB₃ hε₁c hεc {U} hU {Z} hZ hF {A} hconf hlabel hsec hform b hb ↦ ?_⟩
  subst h𝔟
  -- the background is the minimiser in the axial gauge on `Y₁ ∩ (W⁺ ∪ 𝒵)`
  have hV₀ := H₀.isRegularData.mono H.ε₁_le_a₁v
  have hbg : ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀ = (axialMinimiser 𝔟.hr ℓ.toDomainSeq
      ℓ.supportPlus 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v V₀).extend V₀.background := by
    rw [backgroundField_eq, background_of_ord_ne_zero _ _ hn, HU.measurableAxialMinimiser_eq]
  have hmin := HU.restrict_extend_background_eq_axialMinimiser (𝔱 := 𝔟.𝔱) HU.hasCollar HY' hcolY' HY
    hcolY inter_subset_right (inter_subset_inter subset_rfl subset_union_left)
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) hV₀ (hbg ▸ hZ.isRegularData.mono hZ.le)
  rw [← hbg, h𝔱] at hmin
  refine hlink hCL HY hcolY hZ.isRegularCentre hZ.nonneg hZ.le (hεc.trans (min_le_left _ _)) hB₃
    hZ.isRegularData (h𝔱 ▸ hmin) hZ.dataRows_mem hZ.norm_lt (fun i hi b hb hbY hbD ↦ ?_)
    (fun i hi b hb hbY hbD ↦ ?_) b hb
  · -- the inner bonds
    rw [H₀.pairLabelData_eq hYX (havg hCL rfl H HUn hB₃ (hε₁c.trans (min_le_right _ _)) hU) hF
      hconf hlabel hbD hbY, hbg, DomainSeq.averages_extend_background_of_mem_layerBonds
        (HU.isMinimal_axialMinimiser 𝔟.𝔱 hV₀).1.2 HU.hasCollar HU.two_mul_L_le hi hbD]
  · -- the outer bonds: the background is the gauged move, which is local on the unions of blocks
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hcells := HY.containsLayerBlocks i hi b hb hbY'.1 hbY'.2
    have hY := hcells.trans inter_subset_left
    intro b' hb'
    rw [hform]
    exact H.gaugedMove_eq_backgroundField H₀ hα₀ hα₁ hn hK hKm h𝔱 hE W hW HU HUc hY₁
      (fun b hb ↦ hsec b (bondsIn_mono (inter_subset_inter hYY subset_rfl) hb))
      (bondsIn_mono (subset_inter hY
        (hρ.bondCells_subset_of_mem_layerBonds_labelSeqOn hL hYX hb hbD hY)) hb')

end Label

end CoreLean.WilsonLoop
