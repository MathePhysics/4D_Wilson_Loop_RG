module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.CentredMinimiserRegular
public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.Core.ChainRegularTerm
public import CoreLean.WilsonLoop.Core.ChainSecondMaps
public import CoreLean.WilsonLoop.Core.WilsonPartFields
public import CoreLean.WilsonLoop.Core.WilsonTailAtBody
public import CoreLean.WilsonLoop.Core.LocalReference

/-!
# The new background is the reference field of the first two configurations

The propositions `prop:first-configuration` and `prop:second-configuration` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) are for a pair over a gauge field `U` which is a
reference field, with centres for the minimisers (`Label.AreSmallOld.IsFirstCentre`,
`Label.AreSmallOld.IsSecondCentre`).  The Core uses them at the new background `U = U_n`.  This file
proves these hypotheses there, for the domains `Y₂` and `Y₃` of the two configurations:

* `U_n` is a reference field by `lem:reference-field`(i), where `lem:local-reference`(i) is a
  hypothesis (`MinimiserConstants.IsLocalReferenceConstants`), with the constant `C_Rα` for every
  `α ≤ c_R` with `U_n ∈ 𝔘(α)`;
* it is in the axial gauge of the new sequence, as a minimal configuration;
* the centre of the reference field consists of the averages of `U_n` and of `U_n`, for both
  configurations, with the radius `C_dε` and the bound `B₆`;
* the centres of the two links are regular with the same radius and bound, for every centre of the
  chain formed at the new background (`ChainHyp.exists_isCentreFor_firstLink_secondLink`);
* the fields and the reference data of the boxes are those at `M^n(U_n)`.

**The number `α`.**  One has `U_n ∈ 𝔘(B₃ε₁)`, where `ε₁` is a multiple of `a_⋆`
(`ChainHyp.restrict_mem_regularFields_of_eq_chainNewMember`).  Where the plaquettes of `U_n` have
the bound (E1) of `def:evaluation-pairs` with a radius `ρ`, one has `U_n ∈ 𝔘(2L²B₃ρ)`
(`ChainHyp.restrict_mem_regularFields_of_plaqDev_le`), and this number tends to zero with `γ`; so
also with the bounds of `eq:layer-plaquettes-all` in the layers
(`ChainHyp.restrict_mem_regularFields_of_layerPlaquettesLE`).  The Core needs the second one at the
pairs of `𝔈_n(Y; θρ)`, where the constant of the reference field is a summand of
`eq:second-smallness`.

The hypothesis (b) of `prop:second-configuration`, the gauges of the boxes (`IsBoxFrame`), is not
proved here: in the Core it is `lem:box-gauge`.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.fieldAverage_eq_newField`: `M^n(U_n) = V_n` in a
  treated component, for the averages of the gauge field.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.restrict_mem_regularFields_of_plaqDev_le`: `U_n` is
  as regular as its plaquettes are small.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isFirstCentre`: the hypotheses of
  `prop:first-configuration` on the reference field.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isSecondCentre`: those of `prop:second-configuration`,
  given the gauges of the boxes.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:reference-field`,
  `lem:local-reference`, `def:chain-pair`, `prop:chain-real`, `lem:box-gauge`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The centre of a reference field formed of its own averages** (Core, before
`eq:localised-minimiser`): if the averages of a gauge field `F` with `F` as their minimal
configuration are a regular centre on `Y'`, they are the centre of the restriction of `F` to the set
`𝔖.X`, on which the reference field is given. -/
theorem LocalisedSetting.isReferenceCentre_averages {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {F : GField G S.size} {a b : ℝ}
    (hF : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v ⟨Data.averages hr F, F, a, b⟩)
    (hcells : 𝔖.D'.ContainsLayerBlocks 𝔖.Y) (ha : ν.radius ≤ a) (hb : b = ν.bound) :
    𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X F) ⟨Data.averages hr F, F, a, b⟩ where
  toIsRegularCentre := hF
  data_eq i hi c hc hcY := by
    have hcY' := Scales.mem_bondsWithin.1 hcY
    exact Data.averages_apply_congr_of_restrict_eq (W := 𝔖.X) (restrict_extend _ _).symm hi
      ((hcells i hi c hc hcY'.1 hcY'.2).trans 𝔖.Y_subset_X)
  radius_le := ha
  bound_eq := hb

namespace Label.RChoice

variable {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ ε : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ChainHyp

/-! ### The averages in the components -/

/-- **`M^n(U_n) = V_n` in a treated component** (Core, `prop:chain-real`), for the averages of a
continuation `U` of `U_n`.  For the holomorphic averages see `exists_complexAverages_eq_newField`.
-/
theorem fieldAverage_eq_newField
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U b.1 b.2 = Vn b.1 b.2 :=
  (H.averages_eq_newData hK hU ℓ.ord_le (hρ.mem_layerBonds_chainNewSeq hL hX hb)
    (Scales.bondsWithin_mono ((unionSites_subset_treatedRegion hX).trans subset_union_right)
      hb)).trans (newData_self_of_mem_bondsWithin hX hb)

/-! ### The axial gauge -/

/-- **`U_n` is in the axial gauge of the new sequence** (Core, `prop:first-configuration`): on a
union `T ⊆ W⁺ ∪ 𝒵` of cubes of `π_n` the steps of the chains are `1`.  They read `U_n` in `T` only.
-/
theorem chainStep_eq_one (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {T : Finset (Site C.size)} (hT : (C.pi n ℓ.ord_le).IsUnion T)
    (hTW : T ⊆ ℓ.chainNewSupport ρ.treated) {x : Site C.size} (hx : x ∈ T) {m : ℕ}
    (hm : m < (hρ.chainNewSeq hL).toDomSeq.sc x) :
    𝔫.𝔱.chainStep 𝔫.cubeTest.hr ((restrict T U).extend 1) m x = 1 := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hax : (hρ.chainNewSeq hL).IsAxialGaugeOn (ℓ.chainNewSupport ρ.treated) 𝔫.𝔱 𝔫.cubeTest.hr
      (ρ.newData V Vn) (restrict (ℓ.chainNewSupport ρ.treated) U) := by
    rw [hU, RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
    exact HU.isAxialGaugeOn_axialMinimiser _ (H.isRegularData_new.mono H.ε₁_le_a₁v)
  have hmn : m + 1 ≤ n := not_lt.1 fun h ↦ by
    have := ((hρ.chainNewSeq hL).toDomSeq.mem_iff x (m + 1)).2 hm
    have := (hρ.chainNewSeq hL).Ω_anti h this
    simp [AreSmallOld.chainNewSeq_Ω_succ] at this
  refine Eq.trans ?_ (hax x m hm)
  refine TransportRule.chainStep_congr _ _ (hmn.trans ℓ.ord_le) (T := T)
    (hT.of_dvd ((C.cells_side_dvd_cells _ ℓ.ord_le hmn).trans (C.cells_side_dvd_pi ℓ.ord_le)))
      (fun μ y hy hy' ↦ ?_) hx
  have hyT : (μ, y) ∈ bondsIn T := mem_bondsIn.2 ⟨hy, hy'⟩
  exact Subtype.ext ((eqOnBondsIn_toConfig_extend_restrict T U 1 _ hyT).trans
    (eqOnBondsIn_toConfig_extend_restrict _ U _ _ (bondsIn_mono hTW hyT)).symm)

/-! ### The regularity from the plaquettes -/

/-- **The new background is as regular as its plaquettes are small** (Core, `lem:two-minimisers`(i),
`thm:minimiser`(i)): if `|U_n(∂p) - 1| ≤ α(a₀/a_i)²` for the plaquettes `p` in the domains `Ω_i` of
the new sequence, `i ≤ n`, which is the condition (E1) of `def:evaluation-pairs`, and
`2L²α ≤ a^v_1`, then `U_n ∈ 𝔘(2L²B₃α)` on `W⁺ ∪ 𝒵`.  For the averages of `U_n` are regular with
`2L²α`, and `U_n` is the minimiser in the axial gauge for them. -/
theorem restrict_mem_regularFields_of_plaqDev_le
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {α : ℝ} (hα : 0 ≤ α) (hαa : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v)
    (hplaq : (hρ.chainNewSeq hL).PlaqDevLE (ℓ.chainNewSupport ρ.treated) α U n) :
    restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields (hρ.chainNewSeq hL)
      (ℓ.chainNewSupport ρ.treated) 𝔫.toBoundaryParams.hG (K'.B₃ * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  exact HU.restrict_mem_regularFields_of_plaqDev_le (hρ.hasCollar_chainNewSupport hL)
    (H.isRegularData_new.mono H.ε₁_le_a₁v)
    (hU.trans (by rw [RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]))
    AreSmallOld.chainNewSeq_Ω_succ hα (H.isOfMinimiser.le_regAvgSmallConst_of_two_mul_le hαa) hαa
      hplaq

/-- **The new background is as regular as its plaquettes in the layers are small** (Core,
`prop:history-regular`(ii), `lem:two-minimisers`(i), `thm:minimiser`(i)):
`restrict_mem_regularFields_of_plaqDev_le` for the bounds `A_j(U_n) ≤ β_j ≤ α` of
`eq:layer-plaquettes-all` in the layers of the new label.  Along the runs of the histories these are
`ParameterConstants.TubeSetting.layerPlaquettesLE_of_chainNewMember_fresh`. -/
theorem restrict_mem_regularFields_of_layerPlaquettesLE
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {α : ℝ} (hα : 0 ≤ α) (hαa : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v) {β : ℕ → ℝ}
    (hβ : ∀ j ≤ n, β j ≤ α)
    (hplaq : (ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).LayerPlaquettesLE U β) :
    restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields (hρ.chainNewSeq hL)
      (ℓ.chainNewSupport ρ.treated) 𝔫.toBoundaryParams.hG (K'.B₃ * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  have hLR := C.lt_L_mul_R_of_le_L hL n
  refine H.restrict_mem_regularFields_of_plaqDev_le hK hU hα hαa fun i _ p hp ↦
    hplaq.plaqDev_le hα hβ ((mem_plaquettesIn.1 hp).2.trans (inter_subset_inter ?_ ?_))
  · exact (hρ.supportPlus_rLabel hLR).ge
  · exact (congrArg (fun D ↦ D.Ω i) (hρ.rLabel_toDomainSeq_eq_chainNewSeq hL ρ rfl hLR)).ge

/-! ### The first configuration -/

section First

variable {ν : FlowNumbers} {cR CR : ℝ} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

local notation "𝔖₃" => AreSmallOld.firstSetting hρ (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

local notation "𝔖₂" => AreSmallOld.secondSetting hρ (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The hypotheses of `prop:first-configuration` on the reference field hold at the new
background** (Core), with the constant `C_Rα` for `U_n ∈ 𝔘(α)`.  Two fields of the conclusion are
taken as given: `isRegularCentre`, that the centre of the first link is regular (`hlink`), and
`boxField_eq`, the values of the field of the boxes (`hbox`).  At the fields of a term both hold
(`Label.RChoice.IsChainRegularTerm.boxesBackground_eq_boxPairBackgroundAt` for the second). -/
theorem isFirstCentre
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG)
    (hS : HasSupportMovedMinimiser K' 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG Kd)
    (h𝔱 : 𝔫.UsesMeanTransports) (hn : n ≠ 0)
    (hR : K'.IsLocalReferenceConstants 𝔫.toBoundaryParams.hG 𝔫.toBoundaryParams.eMc cR CR)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ 𝔫.cubeTest.a₁v)
    (hν₀ : ν.a₀v = 𝔫.cubeTest.a₀v) (hν₁ : ν.a₁v = 𝔫.cubeTest.a₁v) (hνr : ν.radius ≤ Kd.Cd * ε)
    (hνb : ν.bound = Kd.B₆) (hY₃ : Y₃.Nonempty)
    (hYW : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      ℓ.chainNewSupport ρ.treated)
    (hYs : (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion ρ.treated)
    {T₂ : Finset (Site C.size)}
    (hZ : ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε V W₀ VΛ Vn T₂
      ((C.pi n ℓ.ord_le).unionSites Y₃) Z)
    (hlink : (hρ.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsRegularCentre
      𝔫.cubeTest.hr 𝔫.cubeTest.hG
        ((C.pi n ℓ.ord_le).unionSites Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v (hρ.firstLink 𝔫.toBoundaryParams hL Z))
    (hbox : ∀ X ∈ ρ.treated, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X,
      Z.boxField.toConfig b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X)
        (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig b.1 b.2)
    {α : ℝ} (hα : 0 ≤ α) (hαc : α ≤ cR) (hreg : SupportField.restrict (ℓ.chainNewSupport ρ.treated)
      Z.base ∈ regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
        𝔫.toBoundaryParams.hG α) :
    hρ.IsFirstCentre hL 𝔫 R s ν Y₃ z
      ⟨Data.averages 𝔫.cubeTest.hr Z.base, Z.base, Kd.Cd * ε, Kd.B₆⟩ Z (CR * α) := by
  have hO := H.isOfMinimiser
  have hsub : (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ ℓ.chainNewSupport ρ.treated :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hYW
  have hinter := inter_eq_left.2 hsub
  have hE : (𝔖₃).Y = (C.pi n ℓ.ord_le).unionSites Y₃ := inter_eq_left.2 hYs
  have hXE : (𝔖₃).X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) :=
    inter_eq_left.2 hYW
  have hun := CubeGrid.isUnion_unionSites (g := C.pi n ℓ.ord_le) Y₃
  have HY := hO.minimiserHyp_newSeqOn hK hρ hL hun
  have hcentre := H.isRegularCentre_averages hK hS h𝔱.transport_eq hε hCd' hZ.restrict_base hun
  rw [hinter] at hcentre hlink HY
  have hsupp : ∃ heM₁, (𝔖₃).IsSupport K'.eM₁ heM₁ K'.R₂ := by
    exact ⟨_, AreSmallOld.isSupport_firstSetting (h𝒳 := hρ) (hL := hL) (Y := Y₃)
      (𝔟 := 𝔫.toBoundaryParams) (hO.M₁_eq.symm ▸ K'.M₁_pos) hO.eM₁_le_eM hO.R₂_mul_M₁_le⟩
  have href : (𝔖₃).IsRefinement K'.M₁ n (C.pi n ℓ.ord_le)
      ((C.pi n ℓ.ord_le).unionSites Y₃) := by
    rw [← hO.M₁_eq]
    exact AreSmallOld.isRefinement_firstSetting (h𝒳 := hρ) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
      (CubeGrid.unionSites_mem_nonemptyUnions hY₃)
  exact {
    isReferenceField := hR.isReferenceField_restrict rfl (𝔖 := 𝔖₃)
      𝔫.toBoundaryParams.eMc_le_eM le_rfl ℓ.ord_le (Nat.one_le_iff_ne_zero.2 hn)
      𝔫.toBoundaryParams.eMc_add_two_le href hsupp inter_subset_right
      (fun _ _ _ ↦ inter_subset_left) hα hαc hreg
    nonneg := mul_nonneg hR.nonneg hα
    chainStep_eq_one := by
      intro x hx m hm
      rw [← h𝔱.transport_eq]
      have h := H.chainStep_eq_one hK hZ.restrict_base (CubeGrid.isUnion_enlargeSites _ 1 _) hYW
        (mem_inter.1 hx).1 hm
      rw [← hXE] at h
      exact h
    isReferenceCentre := by
      refine LocalisedSetting.isReferenceCentre_averages ?_ (by rw [hE]; exact HY.containsLayerBlocks)
        hνr hνb.symm
      rw [hν₀, hν₁, hE]
      exact hcentre
    isRegularCentre := by
      rw [hν₀, hν₁, hE]
      exact hlink
    radius_le := hνr.trans_eq hZ.radius_eq.symm
    bound_eq := hZ.bound_eq.trans hνb.symm
    boxField_eq := hbox }

/-! ### The second configuration -/

/-- **The hypotheses of `prop:second-configuration` on the reference field hold at the new
background** (Core), with the constant `C_Rα` for `U_n ∈ 𝔘(α)`.  Three fields of the conclusion are
taken as given: `isRegularCentre`, that the centre of the second link is regular (`hlink`),
`cutReference_eq`, the reference data of the boxes (`hbox`), and `exists_isBoxFrame`, the hypothesis
(b) on the gauges of the boxes (`hframe`).  At the fields of a term the first two hold
(`Label.RChoice.IsChainRegularTerm.reference_eq_boxPairReferenceAt` for the second). -/
theorem isSecondCentre
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG)
    (hS : HasSupportMovedMinimiser K' 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG Kd)
    (h𝔱 : 𝔫.UsesMeanTransports) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hR : K'.IsLocalReferenceConstants 𝔫.toBoundaryParams.hG 𝔫.toBoundaryParams.eMc cR CR)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ 𝔫.cubeTest.a₁v)
    (hν₀ : ν.a₀v = 𝔫.cubeTest.a₀v) (hν₁ : ν.a₁v = 𝔫.cubeTest.a₁v) (hνr : ν.radius ≤ Kd.Cd * ε)
    (hνb : ν.bound = Kd.B₆) (hY₂ : ℓ.IsConfigDomain ρ.treated Y₂)
    (hYW : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      ℓ.chainNewSupport ρ.treated)
    (hYp : ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams ρ.treated 2) ∩
      ℓ.supportPlus = ((C.pi n ℓ.ord_le).unionSites Y₂ \
        ℓ.chainNbhd P.toOperationParams ρ.treated 2) ∩ ℓ.linkSupport) {T₃ : Finset (Site C.size)}
    (hZ : ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε V W₀ VΛ Vn
      ((C.pi n ℓ.ord_le).unionSites Y₂) T₃ Z)
    (hlink : (hρ.outerSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        ((C.pi n ℓ.ord_le).unionSites Y₂ ∩
          (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v
            𝔫.cubeTest.a₁v (hρ.secondLink 𝔫.toBoundaryParams hL Z))
    (hbox : ∀ X ∈ ρ.treated, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X,
      Z.cutReference.toComplex n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X)
        (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig n b.1 b.2)
    {α : ℝ} (hα : 0 ≤ α) (hαc : α ≤ cR) (hreg : SupportField.restrict (ℓ.chainNewSupport ρ.treated)
      Z.base ∈ regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
        𝔫.toBoundaryParams.hG α)
    {tΛ : ℝ} (hframe : ∀ X ∈ ρ.treated, X ⊆ Y₂ → ∃ v A, IsBoxFrame C.toScales G n
      ((1 + ν.βd) / 2) tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A) :
    hρ.IsSecondCentre hL 𝔫 R s ν Y₂ z
      ⟨Data.averages 𝔫.cubeTest.hr Z.base, Z.base, Kd.Cd * ε, Kd.B₆⟩ Z (CR * α) tΛ := by
  have hO := H.isOfMinimiser
  have hinter := AreSmallOld.inter_chainOuterRegion_inter_eq (P := P) hYp
  have hun := CubeGrid.isUnion_unionSites (g := C.pi n ℓ.ord_le) Y₂
  have HY := hO.minimiserHyp_outerSeqOn hK hρ hL hun
  have href := AreSmallOld.isRefinement_secondSetting (h𝒳 := hρ) (𝔟 := 𝔫.toBoundaryParams)
    (hL := hL) h1 hn hY₂.nonempty hY₂.subset_of_nonempty_inter
  have hhole := AreSmallOld.isHoleRefinement_secondSetting (h𝒳 := hρ) (𝔟 := 𝔫.toBoundaryParams)
    (hL := hL) h1 hn hY₂.nonempty hY₂.subset_of_nonempty_inter
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K'.M₁_pos
  have hsupp : ∃ heM₁, (𝔖₂).IsSupport K'.eM₁ heM₁ K'.R₂ :=
    ⟨_, AreSmallOld.isSupport_outerSetting hhole hM₁ hO.eM₁_le_eM hO.R₂_mul_M₁_le⟩
  obtain ⟨W', hW'⟩ : ∃ W' : (hρ.outerSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).Support K'.eM₁ hO.eM₁_le K'.R₂, W'.sites =
        (C.pi n ℓ.ord_le).unionSites Y₂ ∩
          (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus) := by
    obtain ⟨S, hS⟩ := hO.exists_support_toDomainSeq_eq_supportPlus ℓ
    exact ⟨(hρ.chainOuterInterSupport hL 𝔫.toBoundaryParams.M₁_le
      𝔫.toBoundaryParams.eMc_add_two_le hM₁ hO.eM₁_le_eM hO.R₂_mul_M₁_le S).localisedInter
        (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hun) (hO.eM₁_le_eMc.trans (Nat.le_succ _))
          hM₁ hO.R₂_mul_M₁_le, congrArg (fun T ↦ (C.pi n ℓ.ord_le).unionSites Y₂ ∩
            (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ T)) hS⟩
  have hcentre := H.isRegularCentre_averages_of_support hK hS h𝔱.transport_eq hε hCd'
    hZ.restrict_base le_rfl le_rfl W' (hW'.subset.trans
      ((inter_subset_right.trans inter_subset_right).trans subset_union_left))
    fun j ↦ (DomainSeq.localisedSeq_Ω_subset j).trans
      (AreSmallOld.chainOuterSeq_Ω_subset_chainNewSeq_Ω _ _ _ _ j)
  rw [hW', hinter] at hcentre
  rw [hinter] at hlink HY
  exact {
    isReferenceField := hR.isReferenceField_restrict rfl (𝔖 := 𝔖₂)
      𝔫.toBoundaryParams.eMc_le_eM le_rfl ℓ.ord_le (by omega)
      𝔫.toBoundaryParams.eMc_add_two_le (hO.M₁_eq ▸ href) hsupp inter_subset_right
      (fun i _ _ ↦ inter_subset_left.trans (chainOldΩ_subset_chainNewΩ i))
      hα hαc hreg
    isReferenceCentre := by
      refine LocalisedSetting.isReferenceCentre_averages ?_ HY.containsLayerBlocks hνr hνb.symm
      rw [hν₀, hν₁]
      exact hcentre
    exists_isBoxFrame := hframe
    isRegularCentre := by
      rw [hν₀, hν₁]
      exact hlink
    cutReference_eq := hbox }

end First

end ChainHyp

/-! ### At the fields of a term -/

section Term

variable {B₃ ϑ εp εb α a : ℝ} {Vt : GField G (C.cellNum n)}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
  {v : Site C.size → G.carrier}

/-- **The fields of the boxes are those at `M^n(U_n)`** (Core, `def:chain-pair`, `def:box-pair`):
`V^r_Λ[M^n(U_n)]` is the background `V^r_Λ` of the term, on the bonds with an end in the box.  It
reads `M^n(U_n) = V_n` on the bonds in the component with no end in the box, where `V_n` is the
block field `Vt`. -/
theorem IsChainRegularTerm.boxesBackground_eq_boxPairBackgroundAt
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    (hK : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hsmall : K.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁)
    (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    (ρ.boxesBackground 𝔫 R s P Vt).toConfig b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X)
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U).toConfig b.1 b.2 := by
  have hbX := (hρ X hX).treatedBoxBonds_subset_bondsWithin hb
  refine .trans ?_ (CubeTestParams.boxPairBackground_apply_congr (W := Vt.toConfig)
    (fun c hc ↦ ?_) hbX)
  · exact (congrArg ((↑) : G.carrier → GLN) (boxesBackground_of_mem hρ hX hb)).trans
      ((H.isInGaugeOfBoxes.isBoxAt X hX).boxPairBackgroundAt_eq hbX).symm
  · exact congrArg ((↑) : G.carrier → GLN) (((H.chainHyp hsmall hVn).fieldAverage_eq_newField hK hU
      hX (Scales.mem_outerBonds.1 hc).1).trans (H.newField_eq_field hVn hX hc)).symm

/-- **The reference data of the boxes are those at `M^n(U_n)`** (Core, `def:chain-pair`,
`def:box-pair`(iv)), on the bonds of `T^{(n)}` with an end in the box. -/
theorem IsChainRegularTerm.reference_eq_boxPairReferenceAt
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    (hK : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hsmall : K.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁)
    (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    W₀.toComplex n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X)
      (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le U).toConfig n b.1 b.2 :=
  (H.reference_eq X hX b hb).trans (CubeTestParams.boxPairReference_apply_congr
    ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) (fun _ hc ↦
      congrArg ((↑) : G.carrier → GLN) (((H.chainHyp hsmall hVn).fieldAverage_eq_newField hK hU
        hX (Scales.mem_outerBonds.1 hc).1).trans (H.newField_eq_field hVn hX hc)).symm)
      (hi := ℓ.ord_le) ((hρ X hX).treatedBoxBonds_subset_bondsWithin hb))

end Term

end Label.RChoice

end CoreLean.WilsonLoop
