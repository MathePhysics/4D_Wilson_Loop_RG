module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainNumbers
public import CoreLean.WilsonLoop.Core.ChainReal
public import CoreLean.WilsonLoop.Core.LinkAverages

/-!
# The regular centres of the first two links of the chain

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) "holds for every regular
centre of the links in whose polydiscs" the averages of the members lie.  Here such centres are
given for the first two links, at the pair of the new background: the centre `Z` is formed of `U_n`,
the box fields and the reference data as `def:chain-pair` forms the chain, with the vanishing forms.

The data of a link differ from the averages of its member on the outer bonds only.  There they are
the averages of the configuration from which the link starts, `U_n` for the first link and the
field of the first centre for the second, and the member is the gauged move of that configuration
(`cor:chain-gauged`), so that the averages differ by a constant times the size `C_dε₁` of the rows
(`Core/LinkAverages.lean`).  Then `exists_isCentreFor_localisedSeq` applies, with the members
regular near the domains.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundCentre`: the fields of `Z` which enter the first
  two links, for the new background.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_deviationOnLayersLe_firstLink_secondLink`: the
  data of the two links are near the averages of the members.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_isCentreFor_firstLink_secondLink`: one `Z` is
  a centre of the first link for `U_{n,Λ}` and of the second link for `U_{1,2}`.

## Implementation notes

* **One radius.**  The links of `Z` have one radius `C_dε`.  `ε` is any number between a constant
  times `ε₁` and the bounds of `thm:background-field`.  The constant depends on the numbers of
  `thm:minimiser` and `thm:background-field`, and `ε₁` is chosen after these, so that
  `ε = a^v_1/C'_d` is possible.
* **The domains.**  The layers of `def:chain-pair` are used for `Y₂` and `Y₃`: the continuation of
  the first configuration is regular near `Y₃` as `Y_3^∼ ⊂ Y ⊂ W⁺ ∪ 𝒵`, and the averages of the
  outer bonds of the second link are taken in the domains of the first one as `Y_2^∼ ⊂ Y_3`.
* **`U_1` and `U_{1,2}`.**  The member of the second link is the restriction `U_1` of `U_{1,2}` to
  the outer region `𝒴`.  The statements are for its continuation `U_{1,2}`
  (`AreSmallOld.chainCutField`), which is in `𝔘(B₃ε₁)` of the cut sequence on all of `W⁺` by
  `thm:minimiser`(i), its data `𝖵^c` being regular there (H1).  So nothing is asked at the boundary
  of `𝒴`.
* **The numbers.**  `15 N ≤ C'_d` is not in the Core.  It gives `30 N B₃ε ≤ a^v_0`
  (`MinimiserConstants.thirty_mul_B₃_mul_le_a₀v`), and there are such numbers
  (`MinimiserConstants.eventually_exists_isChainCentreNumbers`).

## References

* Core, `prop:chain-real`, `def:chain-pair`, `cor:chain-gauged`, `prop:chain-domains`,
  `thm:minimiser`, `thm:background-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The centre of the first two links at the new background** (Core, `def:chain-pair`(ii)–(iv),
`prop:chain-real`): the field is a continuation of `U_n`, the fields of the boxes are `V^r_Λ`, the
reference data are `V_0`, and the configurations of the two links are the minimal configurations in
the axial gauge for the data of the link at `Z`, continued off their supports by the members
`U_{n,Λ}` and `U_{1,2}`.  The radius is `C_dε` and the bound `B₆`. -/
structure RChoice.IsNewBackgroundCentre (ρ : ℓ.RChoice) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (hρ : ρ.TreatsSmallOld P) (Kd : BackgroundFieldNumbers) (ε : ℝ) (V W₀ : Data G C.toScales)
    (VΛ Vn : GField G (C.cellNum n)) (Y₂ Y₃ : Finset (Site C.size)) (Z : ℓ.ChainCentre G) :
    Prop where
  /-- The field is a continuation of `U_n`. -/
  restrict_base : restrict (ℓ.chainNewSupport ρ.treated) Z.base = ρ.chainNewMember 𝔟 hL hρ V Vn
  /-- The fields of the boxes are `V^r_Λ`. -/
  boxField_eq : Z.boxField = VΛ
  /-- The reference data of the boxes are `V_0`. -/
  cutReference_eq : Z.cutReference = W₀
  /-- The configuration of the first link, continued by `U_{n,Λ}`. -/
  field₃_eq : Z.field₃ = (axialMinimiser 𝔟.hr (hρ.newSeqOn 𝔟 hL Y₃)
    (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
      (hρ.firstLink 𝔟 hL Z).data).extend (hρ.chainBoxField 𝔟 hL V VΛ)
  /-- The configuration of the second link, continued by `U_{1,2}`. -/
  field₂_eq : Z.field₂ = (axialMinimiser 𝔟.hr (hρ.outerSeqOn 𝔟 hL Y₂)
    (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.hG
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
        (hρ.secondLink 𝔟 hL Z).data).extend (hρ.chainCutField 𝔟 hL V W₀)
  /-- The radius of the polydiscs is `C_dε`. -/
  radius_eq : Z.radius = Kd.Cd * ε
  /-- The bound is `B₆`. -/
  bound_eq : Z.bound = Kd.B₆

namespace RChoice.ChainHyp

variable {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
  {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-! ### The members are regular -/

/-- **`U_n ∈ 𝔘(B₃ε₁)`** on `W⁺ ∪ 𝒵` (Core, `thm:minimiser`(i) with (H1)). -/
theorem restrict_mem_regularFields_of_eq_chainNewMember
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    restrict (ℓ.chainNewSupport ρ.treated) U ∈
      regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG (K'.B₃ * ε₁) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  rw [hU, RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
  exact HU.axialMinimiser_mem_regularFields _ H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_new

/-- **`U_{n,Λ} ∈ 𝔘(B₃ε₁)`** on `W⁺ ∪ 𝒵` (Core, `thm:minimiser`(i) with (H1)). -/
theorem restrict_chainBoxField_mem_regularFields
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) :
    restrict (ℓ.chainNewSupport ρ.treated) (hρ.chainBoxField 𝔟 hL V VΛ) ∈
      regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG (K'.B₃ * ε₁) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  rw [AreSmallOld.restrict_chainBoxField, AreSmallOld.chainBoxMember,
    HU.measurableAxialMinimiser_eq]
  exact HU.axialMinimiser_mem_regularFields _ H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_box

/-- **`U_{1,2} ∈ 𝔘(B₃ε₁)`** of the outer part of the cut sequence on `W⁺` (Core, `thm:minimiser`(i)
with (H1)): it is so for the cut sequence, whose domains contain those of the outer part. -/
theorem restrict_chainCutField_mem_regularFields
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) :
    restrict ℓ.supportPlus (hρ.chainCutField 𝔟 hL V W₀) ∈
      regularFields outerSeq[hρ, hL, 𝔟] ℓ.supportPlus 𝔟.hG (K'.B₃ * ε₁) := by
  have HU := H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL
  rw [AreSmallOld.restrict_chainCutField, AreSmallOld.chainCutMember,
    HU.measurableAxialMinimiser_eq]
  exact regularFields_subset_of_Ω_subset
    (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
    (HU.axialMinimiser_mem_regularFields _ H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_cut)

/-! ### The data of the links on the inner bonds -/

/-- **On the inner bonds the data of the first link are the averages of `U_{n,Λ}`** (Core, the proof
of `prop:chain-real`), for the averages of a continuation of `U_n`: off the boxes they are `𝖵^Λ`
(`averages_eq_chainBoxData_of_notMem`). -/
theorem chainBoxData_averages_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi (ℓ.chainNewSupport ρ.treated)) :
    ℓ.chainBoxData P ρ.treated (Data.averages 𝔟.hr U) VΛ i b.1 b.2 =
      Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) i b.1 b.2 := by
  rw [H.averages_chainBoxField_of_mem
    (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp hi hb hbW]
  by_cases h₁ : b ∈ ℓ.chainBoxBonds P ρ.treated i hi
  · rw [chainBoxData, chainBoxData, Data.piecewise_apply_of_mem hi h₁,
      Data.piecewise_apply_of_mem hi h₁]
  · rw [chainBoxData, Data.piecewise_apply_of_notMem hi h₁, Data.averages_apply_of_le _ _ hi,
      H.averages_eq_chainBoxData_of_notMem hK hU hi hb hbW h₁]

/-- **On the inner bonds the data of the second link are the averages of `U_{1,2}`** (Core, the
proof of `prop:chain-real`), for the averages of a continuation of `U_n`: where `𝖵^c` is not given
anew, they are `𝖵^Λ = V''` (`averages_eq_chainBoxData_of_notMem`).  It is
`pairCutData_eq_averages_chainCutField` for the averages with values in `G`. -/
theorem chainCutData_averages_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ outerSeq[hρ, hL, 𝔟].layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) :
    ℓ.chainCutData P ρ.treated (Data.averages 𝔟.hr U) W₀ i b.1 b.2 =
      Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) i b.1 b.2 := by
  rw [H.averages_chainCutField_of_mem
    (H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL) hi hb hbW, chainCutData,
    chainCutData]
  simp only [Data.piecewise_eq_layerValues]
  refine LayerValues.piecewise_apply_congr hi fun h₁ ↦
    LayerValues.piecewise_apply_congr hi fun h₂ ↦ ?_
  have hΛ := AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq _ _ hb
    (Scales.bondsWithin_mono inter_subset_left hbW) h₁ h₂
  rw [Data.averages_apply_of_le _ _ hi, H.averages_eq_chainBoxData_of_notMem hK hU hi
    (hρ.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL _ _ hb hΛ)
    (Scales.bondsWithin_mono (inter_subset_right.trans subset_union_left) hbW) h₁,
    chainBoxData_of_notMem hi hΛ]

/-! ### The outer bonds -/

/-- **On the outer bonds of the first link the averages of `U_{n,Λ}` are near those of `U_n`**
(Core, `cor:chain-gauged`, `prop:chain-domains`(iii)): there are `c > 0` and `A ≥ 1`, depending on
`G`, `r_G` and `L` only, such that for `B₃ε₁ ≤ c` and `B₆C_dε₁ ≤ t ≤ c` they are within `A t`. -/
theorem exists_bondDeviation_averages_chainBoxField_le {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * ε₁ ≤ c →
      ∀ {t : ℝ}, Kd.B₆ * (Kd.Cd * ε₁) ≤ t → t ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Y : Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)},
      b ∈ (hρ.newSeqOn 𝔟 hL Y).layerBonds j hj → b ∉ (hρ.chainNewSeq hL).layerBonds j hj →
      bondDeviation (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) (Data.averages 𝔟.hr U j) b ≤
        ENNReal.ofReal (A * t) := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c, A, hc, hA, hdev⟩ := DomainSeq.exists_bondDeviation_averages_le hr hG L
  refine ⟨c, A, hc, hA, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H {PN} hK hS
    h𝔱 hεc {t} ht htc {U} hU {Y j hj b} hb hbD ↦ ?_⟩
  subst h𝔟
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq_union hK hρ hL).toMinimiserUniquenessHyp
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hsub : ℓ.support ∪ ℓ.treatedRegion ρ.treated ⊆ ℓ.chainNewSupport ρ.treated :=
    union_subset_union_left ℓ.support_subset_supportPlus
  obtain ⟨hbW, hbΩ⟩ := DomainSeq.bondCells_subset_of_notMem_layerBonds HU.two_mul_L_le
    H.hasCollar_chainNewUnion AreSmallOld.chainNewSeq_Ω_succ hb hbD
  refine hdev hCL (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega) HU.two_mul_L_le
    H.hasCollar_chainNewUnion (H.isSupportBackgroundBase_chainNew hS HU HUn hU)
    (mul_nonneg K'.B₃_nonneg H.ε₁_pos.le) hεc
    (restrict_mem_regularFields_of_subset hsub (H.restrict_mem_regularFields_of_eq_chainNewMember hK
      hU))
    (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg
      H.norm_toLayer_chainBoxData_newData_sub_one_le H.norm_dataRows_chainBoxData_newData_le)
    ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg H.Cd_mul_ε₁_nonneg).2
      H.norm_dataRows_chainBoxData_newData_le) Kd.B₆_nonneg).trans ht) htc
    (restrict_mem_regularFields_of_subset hsub (H.restrict_chainBoxField_mem_regularFields hK))
    hbW hbΩ fun b' hb' ↦ ?_
  have hbS := bondsIn_mono (hbW.trans hsub) hb'
  rw [← H.chainBoxMember_eq_complexAxialMinimiser hK hS h𝔱 hU hbS]
  exact congrArg _ (extend_of_mem _ _ hbS)

/-- **On the outer bonds of the second link the averages of `U_{1,2}` are near those of `U_{n,Λ}`**
(Core, `cor:chain-gauged`, `prop:chain-domains`(iii), `eq:member-on-boundary`): there are `c > 0`
and `A ≥ 1`, depending on `G`, `r_G` and `L` only, such that for `B₃ε₁ ≤ c` and `B₆C_dε₁ ≤ t ≤ c`
they are within `A t`. -/
theorem exists_bondDeviation_averages_chainCutField_le {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * ε₁ ≤ c →
      ∀ {t : ℝ}, Kd.B₆ * (Kd.Cd * ε₁) ≤ t → t ≤ c →
      ∀ {Y : Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)},
      b ∈ (hρ.outerSeqOn 𝔟 hL Y).layerBonds j hj → b ∉ outerSeq[hρ, hL, 𝔟].layerBonds j hj →
      bondDeviation (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) j)
        (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) b ≤ ENNReal.ofReal (A * t) := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c, A, hc, hA, hdev⟩ := DomainSeq.exists_bondDeviation_averages_le hr hG L
  refine ⟨c, A, hc, hA, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H {PN} hK hS
    h𝔱 hεc {t} ht htc {Y j hj b} hb hbD ↦ ?_⟩
  subst h𝔟
  have HO := H.isOfMinimiser.minimiserHyp_chainOuterSeq hK hρ hL
  have HU := HO.toMinimiserUniquenessHyp
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hsub : ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support ⊆ ℓ.supportPlus :=
    inter_subset_right.trans ℓ.support_subset_supportPlus
  obtain ⟨hbW, hbΩ⟩ := DomainSeq.bondCells_subset_of_notMem_layerBonds HU.two_mul_L_le
    HO.hasCollar (AreSmallOld.chainOuterSeq_Ω_succ _ _) hb hbD
  refine hdev hCL (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega) HU.two_mul_L_le
    HO.hasCollar (H.isSupportBackgroundBase_chainOuter hS HU HUn AreSmallOld.restrict_chainBoxField)
    (mul_nonneg K'.B₃_nonneg H.ε₁_pos.le) hεc
    (regularFields_subset_of_Ω_subset
      (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (restrict_mem_regularFields_of_subset (hsub.trans subset_union_left)
        (H.restrict_chainBoxField_mem_regularFields hK)))
    (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg
      H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le
      H.norm_dataRows_chainCutData_chainOuterAverages_le)
    ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg H.Cd_mul_ε₁_nonneg).2
      H.norm_dataRows_chainCutData_chainOuterAverages_le) Kd.B₆_nonneg).trans ht) htc
    (restrict_mem_regularFields_of_subset hsub (H.restrict_chainCutField_mem_regularFields hK))
    hbW hbΩ fun b' hb' ↦ ?_
  exact H.chainCutField_eq_complexAxialMinimiser hK hS h𝔱 AreSmallOld.restrict_chainBoxField
    (bondsIn_mono (hbW.trans inter_subset_left) hb') fun _ ↦ rfl

/-- **The blocks of the outer bonds of the second link lie well inside `Y₃`** (Core,
`def:chain-pair`: `Y_2^∼ ⊂ Y_3`): they lie in the domain of their layer of the new sequence
localised to `Y₃`, on which the first configuration is given, and in its support. -/
theorem bondCells_subset_newSeqOn_of_notMem_layerBonds
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {Y₂ Y₃ : Finset (Site C.size)} (hY₂ : (C.pi n ℓ.ord_le).IsUnion Y₂)
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (hρ.outerSeqOn 𝔟 hL Y₂).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)))
    (hbD : b ∉ outerSeq[hρ, hL, 𝔟].layerBonds j hj) :
    C.bondCells hj b ⊆ Y₃ ∩ ℓ.chainNewSupport ρ.treated ∧
      C.bondCells hj b ⊆ (hρ.newSeqOn 𝔟 hL Y₃).Ω j := by
  have HO := H.isOfMinimiser.minimiserHyp_chainOuterSeq hK hρ hL
  obtain ⟨hbY, hbY'⟩ := Scales.mem_bondsWithin.1 hbW
  have hcells := (H.isOfMinimiser.minimiserHyp_outerSeqOn hK hρ hL hY₂).containsLayerBlocks j hj b
    hb hbY hbY'
  have hjn : j ≤ n :=
    DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hbΩ := (DomainSeq.bondCells_subset_of_notMem_layerBonds HO.two_mul_L_le HO.hasCollar
    (AreSmallOld.chainOuterSeq_Ω_succ _ _) hb hbD).2
  refine ⟨hcells.trans (inter_subset_inter ((CubeGrid.subset_enlargeSites _ 1 _).trans hY)
    (inter_subset_right.trans subset_union_left)), fun x hx ↦ ?_⟩
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter]
  refine ⟨hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le j (hbΩ hx),
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le hY
      (mem_inter.1 hbY).1 ((C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans ?_) hjn⟩
  have := Nat.pow_le_pow_right C.L_pos hjn
  omega

/-! ### The centres -/

/-- **The data of the first two links are near the averages of their members** (Core,
`def:chain-pair`(iii), (iv), `cor:chain-gauged`).  There are `c > 0` and `A ≥ 1`, depending on `G`,
`r_G` and `L` only, with the following property.  Let (H1)–(H3) hold, with `thm:minimiser` and
`thm:background-field` at numbers with `B₃a^v_1 ≤ c`, let `Y₂, Y₃` be unions of cubes of `π_n` with
`Y_2^∼ ⊂ Y_3`, let `B₆C_dε₁ ≤ T` with `A(1 + B₆)T ≤ c`, and let `Z` be formed at the new background
(`IsNewBackgroundCentre`).  Then the data of the first link deviate from the averages of `U_{n,Λ}`
by at most `A T`; and if this link is a centre for `U_{n,Λ}`, the data of the second one deviate
from the averages of `U_{1,2}` by at most `A(1 + B₆)T`. -/
theorem exists_deviationOnLayersLe_firstLink_secondLink {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * 𝔟.a₁v ≤ c →
      ∀ {Y₂ Y₃ : Finset (Site C.size)}, (C.pi n ℓ.ord_le).IsUnion Y₂ →
      (C.pi n ℓ.ord_le).IsUnion Y₃ → (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃ →
      ∀ {T : ℝ}, Kd.B₆ * (Kd.Cd * ε₁) ≤ T → A * ((1 + Kd.B₆) * T) ≤ c →
      ∀ {ε ε₃ : ℝ} {Z : ℓ.ChainCentre G}, ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z →
      (hρ.firstLink 𝔟 hL Z).data.DeviationOnLayersLe (hρ.newSeqOn 𝔟 hL Y₃)
        (Y₃ ∩ ℓ.chainNewSupport ρ.treated) (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ))
          (A * T) ∧
      ((hρ.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (hρ.firstLink 𝔟 hL Z) (hρ.chainBoxField 𝔟 hL V VΛ) ε₃ →
        (hρ.secondLink 𝔟 hL Z).data.DeviationOnLayersLe (hρ.outerSeqOn 𝔟 hL Y₂)
          (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))
          (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) (A * ((1 + Kd.B₆) * T))) := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔟} ↦ absurd 𝔟.hG hG⟩
  obtain ⟨c₁, A₁, hc₁, hA₁, hbox⟩ := exists_bondDeviation_averages_chainBoxField_le (G := G) hr L
  obtain ⟨c₂, A₂, hc₂, hA₂, hcut⟩ := exists_bondDeviation_averages_chainCutField_le (G := G) hr L
  obtain ⟨c₃, A₃, hc₃, hA₃, hfield⟩ := DomainSeq.exists_bondDeviation_averages_field_le hr hG L
  -- the factor is at least `A₁`, `A₂`, `2A₁` and `2A₁A₃`
  obtain ⟨A, hA₁A, hA₂A, h₂A, h₃A⟩ : ∃ A : ℝ, A₁ ≤ A ∧ A₂ ≤ A ∧ 2 * A₁ ≤ A ∧ A₃ * (2 * A₁) ≤ A :=
    ⟨A₂ + A₃ * (2 * A₁), by nlinarith, by nlinarith, by nlinarith, by linarith⟩
  refine ⟨min c₁ (min (min c₂ c₃) (1 / 2)), A, by positivity, hA₁.trans hA₁A, ?_⟩
  intro C hCL n ℓ P 𝔟 h𝔟 hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn H PN hK hS h𝔱 hBc Y₂ Y₃ hY₂ hY₃ hY T
    hT hATc ε ε₃ Z hZ
  subst h𝔟
  have HY₃ := H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY₃
  simp only [le_min_iff] at hBc hATc
  obtain ⟨hBc₁, ⟨hBc₂, hBc₃⟩, -⟩ := hBc
  obtain ⟨hAT₁, ⟨hAT₂, hAT₃⟩, hAT₄⟩ := hATc
  have hB₆ := Kd.B₆_nonneg
  have hT₀ : 0 ≤ T := (mul_nonneg hB₆ H.Cd_mul_ε₁_nonneg).trans hT
  have hA₀ : 0 ≤ A := by linarith
  have hBT : 0 ≤ Kd.B₆ * T := mul_nonneg hB₆ hT₀
  have hsum : A * ((1 + Kd.B₆) * T) = A * T + A * (Kd.B₆ * T) := by ring
  have hAT : 0 ≤ A * T := mul_nonneg hA₀ hT₀
  have hABT : 0 ≤ A * (Kd.B₆ * T) := mul_nonneg hA₀ hBT
  have hTA : T ≤ A * T := le_mul_of_one_le_left hT₀ (hA₁.trans hA₁A)
  have hε₁B : K'.B₃ * ε₁ ≤ K'.B₃ * 𝔟.a₁v := mul_le_mul_of_nonneg_left H.ε₁_le_a₁v K'.B₃_nonneg
  have hδ : 0 ≤ A₁ * T := mul_nonneg (by linarith) hT₀
  have hδA : A₁ * T ≤ A * T := mul_le_mul_of_nonneg_right hA₁A hT₀
  have hbδ : Kd.B₆ * (2 * (A₁ * T)) ≤ A * (Kd.B₆ * T) :=
    (by ring : _ = 2 * A₁ * (Kd.B₆ * T)).trans_le (mul_le_mul_of_nonneg_right h₂A hBT)
  have hδ₂ : A₁ * T ≤ 1 / 2 := by linarith
  have hT₂ : T ≤ c₂ := by linarith
  have hbδ₃ : Kd.B₆ * (2 * (A₁ * T)) ≤ c₃ := by linarith
  -- the first link
  have hdev : (hρ.firstLink 𝔟 hL Z).data.DeviationOnLayersLe (hρ.newSeqOn 𝔟 hL Y₃)
      (Y₃ ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) (A₁ * T) := by
    refine DomainSeq.realLinkData_deviationOnLayersLe (fun j hj b hb hbW hbD ↦ ?_)
      fun j hj b hb hbW hbD ↦ ?_
    · rw [hZ.boxField_eq]
      exact H.chainBoxData_averages_eq hK hZ.restrict_base hbD
        (Scales.bondsWithin_mono inter_subset_right hbW)
    · rw [bondDeviation_comm]
      exact hbox hCL rfl H hK hS h𝔱 (hε₁B.trans hBc₁) hT (by linarith) hZ.restrict_base hb hbD
  refine ⟨hdev.mono hδA subset_rfl, fun hfirst ↦ ?_⟩
  -- the second link
  have hmin := H.restrict_chainBoxField_eq_axialMinimiser hK hY₃ hfirst.nonneg hfirst.le
    hfirst.isRegularData
  rw [h𝔱] at hmin
  refine DomainSeq.realLinkData_deviationOnLayersLe (fun j hj b hb hbW hbD ↦ ?_)
    fun j hj b hb hbW hbD ↦ ?_
  · rw [hZ.cutReference_eq]
    exact H.chainCutData_averages_eq hK hZ.restrict_base hbD
      (Scales.bondsWithin_mono inter_subset_right hbW)
  · obtain ⟨hcW, hcΩ⟩ := H.bondCells_subset_newSeqOn_of_notMem_layerBonds hK hY₂ hY hb hbW hbD
    have h₃ := hfield hCL (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)
      HY₃.toMinimiserUniquenessHyp HY₃.hasCollar K'.B₃_nonneg hBc₃ hmin hfirst
      (hZ.bound_eq.symm ▸ hB₆ : 0 ≤ Z.bound) hδ hδ₂ hdev (hZ.bound_eq ▸ le_rfl) hbδ₃ hcW hcΩ
    have h₂ := hcut hCL rfl H hK hS h𝔱 (hε₁B.trans hBc₂) hT hT₂ hb hbD
    rw [bondDeviation_comm] at h₂
    refine (bondDeviation_le_add _ (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ) j) _ _).trans
      ((add_le_add h₃ h₂).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) hT₀), hsum, add_comm (A * T)]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (mul_le_mul_of_nonneg_right hA₂A hT₀))
    exact (by ring : _ = A₃ * (2 * A₁) * (Kd.B₆ * T)).trans_le (mul_le_mul_of_nonneg_right h₃A hBT)

/-- **One regular centre for the first two links of the chain** (Core, `def:chain-pair`(iii), (iv),
`prop:chain-real`).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the
following property.  Let (H1)–(H3) hold, with `thm:minimiser` and `thm:background-field` at numbers
with `B₃a^v_1 ≤ c` and `15 N ≤ C'_d`.  Let `Y₂, Y₃` be unions of cubes of `π_n`, with the layers of
`def:chain-pair` (`HasChainCollars`) and `Y ⊂ W⁺ ∪ 𝒵`, as the pair "on the bonds of `Y`" is there
the restriction of that of `U_n`, which is given on `W⁺ ∪ 𝒵`.  Let
`A (B₃ + B₆C_d(1 + B₆))ε₁ ≤ ε` and `C'_dε ≤ a^v_1`, and let `Z` be formed at the new background with
the radius `C_dε` (`IsNewBackgroundCentre`).  Then the first link of `Z` is a centre for `U_{n,Λ}`
and the second one for `U_{1,2}` (`DomainSeq.IsCentreFor`), whose averages are regular with
`2L²B₃ε₁`. -/
theorem exists_isCentreFor_firstLink_secondLink {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * 𝔟.a₁v ≤ c → 15 * N ≤ Kd.Cd' →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).IsUnion Y₂ →
      (C.pi n ℓ.ord_le).IsUnion Y₃ → ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y →
      Y ⊆ ℓ.chainNewSupport ρ.treated →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆)) * ε₁) ≤ ε → Kd.Cd' * ε ≤ 𝔟.a₁v →
      ∀ {Z : ℓ.ChainCentre G}, ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z →
      (hρ.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (hρ.firstLink 𝔟 hL Z) (hρ.chainBoxField 𝔟 hL V VΛ)
          (2 * ((L : ℝ) ^ 2 * (K'.B₃ * ε₁))) ∧
      (hρ.outerSeqOn 𝔟 hL Y₂).IsCentreFor 𝔟.hr 𝔟.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.a₀v 𝔟.a₁v
        (hρ.secondLink 𝔟 hL Z) (hρ.chainCutField 𝔟 hL V W₀)
          (2 * ((L : ℝ) ^ 2 * (K'.B₃ * ε₁))) := by
  obtain ⟨c₀, A₀, hc₀, hA₀, hcentre⟩ := exists_isCentreFor_localisedSeq (G := G) hr L
  obtain ⟨c₁, A₁, hc₁, hA₁, hdev⟩ := exists_deviationOnLayersLe_firstLink_secondLink (G := G) hr L
  refine ⟨min c₀ c₁, A₀ * A₁, by positivity, one_le_mul_of_one_le_of_one_le hA₀ hA₁, ?_⟩
  intro C hCL n ℓ P 𝔟 h𝔟 hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn H PN hK hS h𝔱 hBc hN Y₁ Y₂ Y₃ Y hY₂ hY₃
    hY hYW ε hAε hε Z hZ
  subst h𝔟
  have hO := H.isOfMinimiser
  simp only [le_min_iff] at hBc
  -- the numbers
  have hB₆ := Kd.B₆_nonneg
  have hB₃₁ : 0 ≤ K'.B₃ * ε₁ := mul_nonneg K'.B₃_nonneg H.ε₁_pos.le
  obtain ⟨T, hT⟩ : ∃ T, T = Kd.B₆ * (Kd.Cd * ε₁) := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T := hT ▸ mul_nonneg hB₆ H.Cd_mul_ε₁_nonneg
  have hBT₀ : 0 ≤ (1 + Kd.B₆) * T := mul_nonneg (by linarith) hT₀
  have hδ₃ : 0 ≤ A₁ * T := mul_nonneg (by linarith) hT₀
  have hδ₂ : 0 ≤ A₁ * ((1 + Kd.B₆) * T) := mul_nonneg (by linarith) hBT₀
  have h₂ε : A₀ * (K'.B₃ * ε₁ + A₁ * ((1 + Kd.B₆) * T)) ≤ ε := by
    refine le_trans ?_ hAε
    rw [show A₀ * A₁ * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆)) * ε₁) =
      A₀ * (A₁ * (K'.B₃ * ε₁) + A₁ * ((1 + Kd.B₆) * T)) by rw [hT]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left hB₃₁ hA₁) _)
      (by linarith)
  have h₃ε : A₀ * (K'.B₃ * ε₁ + A₁ * T) ≤ ε := by
    refine le_trans ?_ h₂ε
    gcongr
    exact le_mul_of_one_le_left hT₀ (by linarith)
  have hδε : A₁ * ((1 + Kd.B₆) * T) ≤ ε := by
    refine le_trans ?_ h₂ε
    exact (le_add_of_nonneg_left hB₃₁).trans
      (le_mul_of_one_le_left (add_nonneg hB₃₁ hδ₂) hA₀)
  have hε₀ : 0 ≤ ε := hδ₂.trans hδε
  have hεa : ε ≤ K'.B₃ * 𝔟.a₁v :=
    (Kd.le_of_Cd'_mul_le hε₀ hε).trans (le_mul_of_one_le_left
      (H.ε₁_pos.le.trans H.ε₁_le_a₁v) K'.one_le_B₃)
  have hεa₀ : 30 * N * K'.B₃ * ε ≤ 𝔟.a₀v :=
    hO.a₀v_eq ▸ K'.thirty_mul_B₃_mul_le_a₀v hN hε₀ (hO.a₁v_eq ▸ hε)
  obtain ⟨hdev₃, hdev₂⟩ := hdev hCL rfl H hK hS h𝔱 hBc.2 hY₂ hY₃ hY.second hT.ge
    (hδε.trans (hεa.trans hBc.2)) (ε₃ := 2 * ((L : ℝ) ^ 2 * (K'.B₃ * ε₁))) hZ
  -- the first link
  have hfirst : (hρ.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated)
      𝔟.a₀v 𝔟.a₁v (hρ.firstLink 𝔟 hL Z) (hρ.chainBoxField 𝔟 hL V VΛ)
        (2 * ((L : ℝ) ^ 2 * (K'.B₃ * ε₁))) := by
    obtain ⟨W, hW⟩ := hO.exists_support_chainNewSeq_eq_chainNewSupport hρ hL
    rw [← hW]
    exact (hcentre hCL rfl hO hK hS W 𝔟.eMc_le_eM ℓ.ord_le (𝔟.isUnion_grid_of_isUnion_pi hY₃) hε₀
      (hεa.trans hBc.1) hε hεa₀ (𝔟.eMc_le_eM.trans (Nat.le_add_right _ n))
      ((CubeGrid.enlargeSites_mono _ 1 inter_subset_left).trans (hY.third.trans hYW)) hB₃₁ hδ₃ h₃ε
      (H.restrict_chainBoxField_mem_regularFields hK) (by rw [hW]; exact hdev₃)
      (by rw [hW]; exact hZ.field₃_eq) hZ.radius_eq hZ.bound_eq).1
  refine ⟨hfirst, ?_⟩
  -- the second link
  have hdev₂ := hdev₂ hfirst
  have hnbhd := hρ.enlargeSites_inter_chainOuterRegion_subset 𝔟.eMc_add_two_le
    (hm := 𝔟.eMc_le_eM.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))
    (hY.second.trans ((CubeGrid.subset_enlargeSites _ 1 _).trans (hY.third.trans hYW)))
  obtain ⟨W, hW⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact (hcentre hCL rfl hO hK hS (hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le
      (hO.M₁_eq.symm ▸ K'.M₁_pos) hO.eM₁_le_eM hO.R₂_mul_M₁_le W) le_rfl ℓ.ord_le
    (𝔟.isUnion_grid_of_isUnion_pi hY₂) hε₀ (hεa.trans hBc.1) hε hεa₀ le_rfl
    (by rw [← hW] at hnbhd; exact hnbhd.trans hW.le)
    hB₃₁ hδ₂ h₂ε (H.restrict_chainCutField_mem_regularFields hK)
    (by rw [← hW] at hdev₂; exact hdev₂)
    (by have h := hZ.field₂_eq; rw [← hW] at h; exact h) hZ.radius_eq hZ.bound_eq).1

end RChoice.ChainHyp

end CoreLean.WilsonLoop.Label
