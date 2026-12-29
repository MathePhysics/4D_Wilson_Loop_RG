module

public import CoreLean.WilsonLoop.Core.ChainReal
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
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

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_complexAverages_eq_stageData`: the averages of
  `U_n` on the outer bonds of a component are the field of the last stage.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_labelData_apply_eq`: the data of the label in a
  component are the data of the label at the pair of the new background.
* `CoreLean.WilsonLoop.Label.RChoice.ThirdLinkHyp.pairLabelData_eq`: `𝖵^{(0)}[U_n]` is the data of
  the label on all inner bonds.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.gaugedMove_eq_backgroundField`: the gauged move of
  the third link is `U^{(0)}_n` on the outer bonds.
* `CoreLean.WilsonLoop.Label.restrict_backgroundField_eq_axialMinimiser`: `U^{(0)}_n` is on the
  domain of the link the minimiser in the axial gauge for its averages.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_thirdConfig_eq`: `prop:chain-real` for `c₁`.

## Implementation notes

* **The support.**  `c₁` is formed on `Y₁ ∩ W⁺` (`Label.AreSmallOld.thirdConfig`): the background
  of the label is a minimal configuration on `W⁺` only, and its data are regular there only.  The
  theorem `thm:minimiser` at the support is not a hypothesis: it holds at the numbers `K'`
  (`MinimiserConstants.IsMinimalOrbit`) for every union `Y₁` of cubes which `def:chain-pair` admits
  (`BoundaryParams.IsOfMinimiser.minimiserHyp_labelSeqOn` in `Core/ChainMinimiserSetting.lean`).
* **The domains.**  The Core has `Y₁^∼ ⊂ Y₂`.  Here `Y₁ ⊆ Y₂` is enough: the blocks of the outer
  bonds lie in `Y₁`, in `W⁺` and outside `𝒲₃` (`Core/ThirdConfigDomains.lean`), and the gauged move
  is local on unions of blocks.
* **The data of a component.**  `LabelDataHyp` asks that `B'` of `def:label-data`(i) is defined at
  the pair of `U_n`.  This is weaker than the gauge of `def:box-fluctuation`(iv), which
  `lem:third-exists` assumes ("the field `F` in the gauge of Definition
  `def:box-fluctuation`(iv)"), and is given by it through `Π^Θ_X ≠ 0`
  (`Label.IsSmallOld.norm_bondRows_boxPairReferenceAt_lt`).  In another gauge it can fail.  Neither
  `prop:chain-real` nor `lem:label-data-background` names a gauge, but `prop:chain-regular`, which
  gives the hypotheses of the first, takes the fields of the term in this one (its proof).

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

/-- **The averages of the new background on the outer bonds of a component** (Core, the proof of
`prop:chain-real`, for `lem:label-data-background`): there is `c > 0`, depending on `G`, `r` and
`L`, such that under (H1)-(H3) and `thm:minimiser` on `W⁺ ∪ 𝒵`, for `B₃ε₁ ≤ c` and a continuation
`U` of the new background, the averages of `U_n` at the bonds of `T^{(n)}` in `X` with no end in
`Λ_X` are the field `V^{(N)}` of the last stage, if this is the datum `V` of the term there. -/
theorem RChoice.ChainHyp.exists_complexAverages_eq_stageData {r : ℝ} (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams} {K' : MinimiserConstants G 𝔟.r C.L}
      {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
      {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn), K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          ℓ.stageData P.toOperationParams X 𝔟.hr V₀ P.depth n b.1 b.2 = V n b.1 b.2) →
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔟.hr V₀ P.depth n b.1 b.2 := by
  obtain ⟨c, hc, havg⟩ := exists_hasChainBoxAverages hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ Vn} H hK hεc {U} hU
    {X} hX hV b hb ↦ ?_⟩
  have hin : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedRegion ρ.treated) :=
    Scales.bondsWithin_mono (unionSites_subset_treatedRegion hX) (Scales.mem_outerBonds.1 hb).1
  have hΛ := hρ.notMem_bondsMeeting_treatedBoxRegion hX hb
  have hbZ := Scales.mem_bondsWithin.1 hin
  have hbn : b ∈ (hρ.chainNewSeq hL).layerBonds n ℓ.ord_le := by
    rw [DomainSeq.mem_layerBonds]
    simp [AreSmallOld.chainNewSeq_Ω, chainNewΩ, hbZ.1]
  rw [hV b hb, havg hCL h𝔟 H hK hεc hU n ℓ.ord_le b hbn
    (Scales.bondsWithin_mono subset_union_right hin) fun h ↦ hΛ (mem_chainBoxBonds.1 h).2,
      chainBoxData_of_notMem ℓ.ord_le hΛ]

/-- **The data of the label in a component at the new background** (Core,
`lem:label-data-background` in the proof of `prop:chain-real`): under (H1)-(H3) and `thm:minimiser`
on `W⁺ ∪ 𝒵`, at a continuation `U` of the new background, the data `𝖵^{(0)}_X[U_n]` are `V₀` on the
bonds of the layers of the label with both ends in `X^{∼-1}`.  Here `V₀` are the data of the label,
`V` those of the term, equal to the field `V^{(N)}` of the last stage on the bonds of `T^{(n)}` in
`X` with no end in `Λ_X` (`def:successive-sequences`(ii); `CoreTerm.HasStageField` for a term), and
the reference field of the box is `V_0[U_n]`.  The averages of `U_n` on these bonds are its data
(`exists_complexAverages_eq_stageData`), which is `V` there.  The centre `z` of the box is free: any
`z` at whose reference field the hypotheses `LabelDataHyp` hold will do, as `Z` is formed with the
same field. -/
theorem RChoice.ChainHyp.exists_labelData_apply_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ F : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : K'.IsStageFieldConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c')
      (_ : K'.IsLabelPairConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG c')
      (_ : 𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc) (_ : 𝔫.UsesMeanTransports),
      0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 → 2 * P.aStar ≤ c' →
      (∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c') →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {R : SignedPerm (Fin 4)} {s : ℝ}
        {z : BoxPairCentre C n G} {A : (j : ℕ) → Form1 N (C.cellNum j)}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 = V n b.1 b.2) →
      (hρ X hX).LabelDataHyp hL 𝔫 R s V₀ F A
        (ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n)) →
      (hρ X hX).IsLabelDataCentre hL 𝔫 V₀ F (C.complexAverages U.toConfig n)
        (ℓ.boxPairReferenceAt P X 𝔫 R s z (C.complexAverages U.toConfig n)) Z →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          (hρ X hX).pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms 0 i b.1 b.2 =
            (V₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_complexAverages_eq_stageData hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔫} h𝔫 {hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ F VΛ Vn eMc}
    H hc' hp hS h𝔱 hκ hκ' hP hδ hεc {U} hU {X} hX {R s z A Z} hV hD hZ i hi b hb hbX ↦ ?_⟩
  exact hp.pairLabelData_newBackground (hρ X hX) hL hc' hS h𝔱 hκ hκ' hP hδ
    (havg hCL h𝔫 H hS.isMinimalOrbit hεc hU hX hV) hD hZ hi hb hbX

end Component

/-! ### The third configuration -/

variable [NeZero N] {P : OperationParams} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {Y₁ : Finset (Site C.size)}

/-- **On the inner bonds the data `𝖵^{(0)}[U_n]` are the data of the label** (Core, the proof of
`prop:chain-real`): on the bonds of the layers of the label in `Y₁ ∩ W⁺`, for a field `U`
whose averages are the data `𝖵^Λ` off the boxes, as those of the new background are
(`exists_hasChainBoxAverages`), if the field of the label and the data in the components
are `V₀` on their bonds.  Every other bond has its ends in the components in `Ω_n`, so that the
label and the new sequence have the same layers there, and `𝖵^{(0)} = V'' = 𝖵^Λ`. -/
theorem RChoice.ThirdLinkHyp.pairLabelData_eq (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (hY : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {U : GField G C.size}
    (hU : hρ.HasChainBoxAverages hL V VΛ U.toConfig)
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
    (hbY : b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus)) :
    Z.pairLabelData P ρ.treated A Y₁ i b.1 b.2 = V₀ i b.1 b.2 := by
  refine hρ.gluedLabelData_eq (hi := hi) (fun h₁ ↦ ?_) (fun X hX hbX ↦ hlabel X hX i hi b hb hbX)
    fun h ↦ ?_
  · rw [Data.toComplex_apply, hF i hi b hb h₁]
  have hplus : ℓ.supportPlus ⊆ ℓ.chainNewSupport ρ.treated := subset_union_left
  have hbY' := Scales.bondsWithin_mono (inter_subset_inter (subset_refl Y₁) hplus) hbY
  obtain ⟨hold, hnew, hΛ, hplus⟩ := hρ.mem_layerBonds_of_notMem_componentInterior hL hY hb hbY' h
  rw [hconf, hU i hi b hnew (Scales.bondsWithin_mono inter_subset_right hbY') fun h ↦
      hΛ (mem_chainBoxBonds.1 h).2, chainBoxData_of_notMem hi hΛ, H₀.data_eq i hi b hb hold hplus]

/-- **On a domain the gauged move of the third link is the background of the label** (Core, the
proof of `prop:chain-real`: "on the outer bonds of `Y₁`, which do not meet `𝒲₂`, `𝒢(𝐇₁; c₂) =
𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2}) = U^{(0)}_n`"), for a union `Y₁` of cells of `T^{(n)}`
and a configuration `c₂` which is `U_{1,2}` on the bonds of `Y₁ ∩ (𝒴 ∩ W⁺)`, on the bonds of
`Y₁ ∩ W⁺` outside `𝒲₃`.  The gauged move is local on unions of blocks of the label
(`DomainSeq.gaugedMove_congr`), and the complement of `𝒲₃` is one. -/
theorem RChoice.ChainHyp.gaugedMove_eq_backgroundField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) {PN : PropagatorNumbers C.L K'.R₂}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hN : K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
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
    ← H.background_eq_gaugedMove H₀ hα₀ hα₁ hn hK hN h𝔱 AreSmallOld.restrict_chainCutField hbW
      (Or.inr h₀.2.2) (Or.inr h₁.2.2), GField.toConfig_apply]
  exact congrArg _ (extend_of_mem _ _ hbW).symm

/-- **The background of the label is the minimiser in the axial gauge, continued by its datum**
(Core, `def:density`(i)), at the numbers of `thm:minimiser` and the orders `n ≥ 1`. -/
theorem backgroundField_eq_extend_axialMinimiser
    {𝔟 : BoundaryParams C G} {K' : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K')
    (hK' : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hn : n ≠ 0) (V₀ : Data G C.toScales) :
    ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀ = (axialMinimiser 𝔟.hr ℓ.toDomainSeq
      ℓ.supportPlus 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v V₀).extend V₀.background := by
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := hW ▸ h𝔟.minimiserHyp hK' 𝔟.eMc_le_eM _ W
  rw [backgroundField_eq, background_of_ord_ne_zero _ _ hn, HU.measurableAxialMinimiser_eq]

/-- **The background of the label is on `Y₁ ∩ W⁺` the minimiser in the axial gauge for its own
averages** (Core, the proof of `prop:chain-real` for `c₁`), if these are regular there with the
constant `a^v_1`. -/
theorem restrict_backgroundField_eq_axialMinimiser
    {𝔟 : BoundaryParams C G}
    {K' : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K')
    (hK' : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hn : n ≠ 0)
    {Y₁ : Finset (Site C.size)} {hg : 𝔟.eMc + 1 ≤ C.mT + C.k}
    (hY : (C.grid (𝔟.eMc + 1) hg).IsUnion Y₁) {V₀ : Data G C.toScales}
    (hV₀ : IsRegularData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V₀ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.supportPlus)
      (Data.averages 𝔟.hr (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀)) 𝔟.a₁v) :
    restrict (Y₁ ∩ ℓ.supportPlus) (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) =
      axialMinimiser 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.supportPlus) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v
        (Data.averages 𝔟.hr (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀)) := by
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := hW ▸ h𝔟.minimiserHyp hK' 𝔟.eMc_le_eM _ W
  have HY := h𝔟.minimiserHyp_labelSeqOn hK' (ℓ := ℓ) hY
  rw [backgroundField_eq_extend_axialMinimiser h𝔟 hK' hn] at hreg ⊢
  exact HU.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages HU.hasCollar
    HY.toMinimiserUniquenessHyp HY.hasCollar inter_subset_right
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) hV₀ (restrict_extend _ _) hreg

/-- **The third configuration of the chain at the new background is `U^{(0)}_n`** (Core,
`prop:chain-real`, the statement on `c₁`): there is `c > 0`, depending on `G`, `r` and `L`, with the
following property.  Let the hypotheses of `lem:third-link-identity` hold
(`ChainHyp.background_eq_gaugedMove`) and `thm:minimiser` at the numbers
(`MinimiserConstants.IsMinimalOrbit`), let `Y₁ ⊆ Y₂` be a union of
cubes of the side `L M_c a_n` which contains the treated components which it meets, let `U` be a
continuation of the new background `U_n`, and let the averages of `U^{(0)}_n` on the layers of the
sequence of the label localised to `Y₁` be regular with the constant `ε`, where `B₃ε₁, B₃ε ≤ c`.
Let the pair be that of `U`, let the field and the data of the label in the components of `Y₁` be
`V₀` at the pair (`exists_labelData_apply_eq`), let `c₂ = U_1` on `Y₂ ∩ (𝒴 ∩ W⁺)`
(`exists_secondConfig_eq`), and let `𝐇₁ = 𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`.  Then `c₁ = U^{(0)}_n` on
all bonds, for every regular centre of the third link at which the averages of `U^{(0)}_n` lie in
the polydisc of the centre, and whose field is `U^{(0)}_n` off `Y₁ ∩ W⁺`.

* **The support.**  `thm:minimiser` is used on `Y₁ ∩ W⁺`; it holds there by `IsMinimalOrbit`, as
  `Y₁` is a union of cubes of the side `L M_c a_n`, and so are the unions of cubes of `π_n` and of
  the side `(M/L)a_n` (`BoundaryParams.IsOfMinimiser.minimiserHyp_labelSeqOn`).
* **The background** is continued off `W⁺` by its datum of the layer `0` (`Label.backgroundField`),
  which is the value of `c₁` there, too. -/
theorem RChoice.ChainHyp.exists_thirdConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {ε : ℝ} {Y₁ Y₂ Y₃ : Finset (Site C.size)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) {PN : PropagatorNumbers C.L K'.R₂},
      0 < α₀ → 0 ≤ α₁ → n ≠ 0 → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      (C.grid (𝔟.eMc + 1 + n) (𝔟.eMc_add_one_add_le ℓ.ord_le)).IsUnion Y₁ →
      (∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      Y₁ ⊆ Y₂ → K'.B₃ * ε₁ ≤ c → K'.B₃ * ε ≤ c →
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Z : ℓ.ChainCentre G},
      (ℓ.labelSeqOn 𝔟 Y₁).IsCentreFor 𝔟.hr 𝔟.hG (Y₁ ∩ ℓ.supportPlus) 𝔟.a₀v 𝔟.a₁v
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z) (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀) ε →
      (∀ b ∉ bondsIn (Y₁ ∩ ℓ.supportPlus), Z.field₁ b.1 b.2 =
        ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀ b.1 b.2) →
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
      hρ.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A =
        (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀).toConfig := by
  obtain ⟨cl, hcl, hlink⟩ := DomainSeq.exists_linkMinimiser_eq hr L
  obtain ⟨ca, hca, havg⟩ := exists_hasChainBoxAverages hr L
  refine ⟨min cl ca, lt_min hcl hca, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ
    Vn ε Y₁ Y₂ Y₃} H H₀ {PN} hα₀ hα₁ hn hK' hN h𝔱 hY₁ hYX hYY hε₁c hεc {U} hU {Z} hZ hoff hF
    {A} hconf hlabel hsec hform ↦ ?_⟩
  subst h𝔟
  -- `thm:minimiser` on the supports
  have h𝔟 := H.isOfMinimiser
  have hY : (C.grid (𝔟.eMc + 1) (by
      have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)).IsUnion Y₁ :=
    hY₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_right _ _))
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := hW ▸ h𝔟.minimiserHyp hK' 𝔟.eMc_le_eM _ W
  have HY := h𝔟.minimiserHyp_labelSeqOn hK' (ℓ := ℓ) hY
  -- the background is the minimiser in the axial gauge on `Y₁ ∩ W⁺`
  have hV₀ := H₀.isRegularData.mono H.ε₁_le_a₁v
  have hbg := backgroundField_eq_extend_axialMinimiser (ℓ := ℓ) h𝔟 hK' hn V₀
  have hmin := restrict_backgroundField_eq_axialMinimiser h𝔟 hK' hn hY hV₀
    (hZ.isRegularData.mono hZ.le)
  rw [h𝔱] at hmin
  have key : hρ.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A =
      (ℓ.labelSeqOn 𝔟 Y₁).complexAxialMinimiser 𝔟.hG (Y₁ ∩ ℓ.supportPlus)
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).data (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).field
        (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).radius (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).bound
        ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus)) (Data.averages 𝔟.hr
          (ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀))
            (ℓ.thirdLink P ρ.treated 𝔟 Y₁ Z).data).toLayer (ℓ.labelSeqOn 𝔟 Y₁)) ∧
      ∀ b ∈ bondsIn (Y₁ ∩ ℓ.supportPlus), hρ.thirdConfig 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A b.1 b.2 =
        ℓ.backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 V₀ b.1 b.2 := by
    refine hlink hCL HY.toMinimiserUniquenessHyp HY.hasCollar hZ.isRegularCentre hZ.nonneg hZ.le
      (hεc.trans (min_le_left _ _)) K'.B₃_nonneg hZ.isRegularData (h𝔱 ▸ hmin) hZ.dataRows_mem
      hZ.norm_lt (fun i hi b hb hbY hbD ↦ ?_) (fun i hi b hb hbY hbD ↦ ?_)
    · -- the inner bonds
      rw [H₀.pairLabelData_eq hYX (havg hCL rfl H hK' (hε₁c.trans (min_le_right _ _)) hU) hF
        hconf hlabel hbD hbY, hbg, DomainSeq.averages_extend_background_of_mem_layerBonds
          (HU.isMinimal_axialMinimiser 𝔟.𝔱 hV₀).1.2 HU.hasCollar HU.two_mul_L_le hbD]
    · -- the outer bonds: the background is the gauged move, which is local on the unions of blocks
      have hbY' := Scales.mem_bondsWithin.1 hbY
      have hcells := HY.containsLayerBlocks i hi b hb hbY'.1 hbY'.2
      have hcY := hcells.trans inter_subset_left
      intro b' hb'
      rw [hform]
      exact H.gaugedMove_eq_backgroundField H₀ hα₀ hα₁ hn hK' hN h𝔱
        (hY₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _)))
        (fun b hb ↦ hsec b (bondsIn_mono (inter_subset_inter hYY subset_rfl) hb))
        (bondsIn_mono (subset_inter hcY
          (subset_inter (bondCells_subset_supportPlus_of_mem_layerBonds_labelSeqOn hb hbD)
            (hρ.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb hbD hcY)))
              hb')
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn (Y₁ ∩ ℓ.supportPlus)
  · exact key.2 _ hb
  -- off the support both are the continuation
  have hrows := RetainedVariational.rowPolydisc_subset_rowPolydiscC hZ.dataRows_mem
  rw [← DomainSeq.layerRows_toLayer] at hrows
  rw [key.1, hZ.isRegularCentre.isBase.complexAxialMinimiser_apply_of_notMem_bondsIn HY.hasCollar
    hrows hb]
  exact congrArg Subtype.val (hoff _ hb)

end Label

end CoreLean.WilsonLoop
