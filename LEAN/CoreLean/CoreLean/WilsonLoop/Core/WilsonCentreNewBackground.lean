module

public import CoreLean.WilsonLoop.Core.BoxCentreChange
public import CoreLean.WilsonLoop.Core.OperationTestsBox
public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs
public import CoreLean.WilsonLoop.Core.WilsonTailAtNewBackground

/-!
# The centres of the Wilson tail at the new background — `lem:component-hypotheses`(ii)

`lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies
`lem:wilson-tail` to the configurations of a treated component `X` at a pair of 𝔈_n over the new
background `U_n`.  The conditions on the centres of the body are
`Label.AreSmallOld.IsWilsonTailCentreAt`, with the centre of the box and those of the data of the
label formed as in `lem:wilson-configurations`, with a bound `ε` of the plaquettes, in the use
`ĝ_n^{1/2}`.  `prop:chain-real` has a centre of the body at the fields of a term
(`Label.RChoice.IsNewBackgroundBodyCentre`), whose box is formed with `5ε_n`.  Here is the step from
the second to the first.  `Core/WilsonTailCentreExists.lean` has the existence of the former.

## Main statements

* `Label.RChoice.IsChainRegularTerm.isRealFields_newBackgroundFields`: the fields of a term satisfy
  the hypotheses of `lem:label-data-real` at the new background.
* `Label.RChoice.IsChainRegularTerm.exists_isRegularData_thirdLink`: the regular data of the third
  link at the centre of `prop:chain-real` are regular with the number `ε_⋆` of the chain.
* `Label.RChoice.ChainHyp.plaqSmallOn_averages`,
  `Label.RChoice.IsChainRegularTerm.exists_averages_eq_field`: the averages of the new background
  in a treated component.
* `Label.RChoice.IsNewBackgroundBodyCentre.isWilsonPartCentreAt`,
  `Label.AreSmallOld.IsFirstCentre.of_areBoxCentres`,
  `Label.AreSmallOld.IsSecondCentre.of_areBoxCentres`: the change of the centre of the box.

## Implementation notes

* **Two boxes.**  The objects of a box at a gauge field do not depend on the polydiscs of its centre
  (`Label.AreBoxCentres`), so that the chain formed with one box is a chain for the other.
* **The data of the label.**  Those at the two centres of the label are equal, since the data
  `𝖵^{(N)}_X` read the box only through its reference field.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-configurations`, `lem:label-data-real`,
  `prop:chain-real`, `def:box-pair`, `def:chain-pair`, `prop:first-configuration`,
  `prop:second-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}

/-! ### The change of the centre of the box -/

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {s : ℝ} {ν : FlowNumbers}
  {z z' : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G}

/-- **The hypotheses of `prop:first-configuration` on the reference field for another centre of the
box** of `X` with the same outer field (Core), on the domains of the body. -/
theorem IsFirstCentre.of_areBoxCentres {t : ℝ} {k : ℕ}
    (H : h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X k) z Zr Z t) (hX : X ∈ 𝒳) (hk : k ≤ 3)
    (hz : ℓ.AreBoxCentres P X 𝔫 (R X) s (z X) (z' X))
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Data.averages 𝔫.cubeTest.hr Z.base n b.1 b.2 = (z X).outer b.1 b.2) :
    h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X k) z' Zr Z t :=
  { H with
    boxField_eq := fun X' hX' hXk b hb ↦ by
      rw [H.boxField_eq X' hX' hXk b hb]
      obtain rfl := h𝒳.eq_of_subset_bodyCubes hX hk hX' hXk
      rw [← Data.averages_apply_of_le _ _ ℓ.ord_le]
      have hV' (b) (hb) := congrArg ((↑) : G.carrier → GLN) (hV b hb)
      exact (hz.boxPairBackgroundAt_eq (h𝒳 X' hX') hV' hV' hb).symm }

/-- **The hypotheses of `prop:second-configuration` on the reference field for another centre of the
box** of `X` with the same outer field (Core), on the domains of the body. -/
theorem IsSecondCentre.of_areBoxCentres {t tΛ : ℝ} {k : ℕ}
    (H : h𝒳.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X k) z Zr Z t tΛ) (hX : X ∈ 𝒳) (hk : k ≤ 3)
    (hz : ℓ.AreBoxCentres P X 𝔫 (R X) s (z X) (z' X))
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Data.averages 𝔫.cubeTest.hr Z.base n b.1 b.2 = (z X).outer b.1 b.2) :
    h𝒳.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X k) z' Zr Z t tΛ :=
  { H with
    cutReference_eq := fun X' hX' hXk b hb ↦ by
      rw [H.cutReference_eq X' hX' hXk b hb]
      obtain rfl := h𝒳.eq_of_subset_bodyCubes hX hk hX' hXk
      rw [← Data.averages_apply_of_le _ _ ℓ.ord_le]
      have hV' (b) (hb) := congrArg ((↑) : G.carrier → GLN) (hV b hb)
      exact (hz.boxPairReferenceAt_eq (h𝒳 X' hX') hV' hV' le_rfl hb
        fun h ↦ absurd h (lt_irrefl n)).symm }

end AreSmallOld

namespace IsSmallOld

omit [NeZero N] in
/-- **Off `W⁺` the field of the label on the layer zero in `X` is the field `F`** (Core,
`def:label`, the convention after `def:successive-sequences`, `def:label-data`(i)): for the data
`W = 𝖵^{(N)}_X` of the last stage formed with `F`, at a bond of `X` which does not lie in `W⁺` and
has no end in `Ω₁`, the field `c^{(0)}_X`, continued by the data of the layer zero, is `F`.  Such a
bond meets `W_h^{∼1}` and lies in `W_h^{∼3}`. -/
theorem realLabelField_zero_apply_of_notMem_bondsIn {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {W F : Data G C.toScales}
    {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F.toComplex)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) (hbW : b ∉ bondsIn ℓ.supportPlus)
    (h₀ : b.2 ∉ ℓ.Ω 1) (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) :
    hX.realLabelField hL 𝔫 W B 0 b.1 b.2 = F.background b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have hbs : (μ, x) ∉ bondsIn (ℓ.componentSupport X) := fun h ↦
    hbW (bondsIn_mono (ℓ.componentSupport_subset_supportPlus X) h)
  -- an end off `W⁺` lies in every `W_h^{∼k}`
  have hold {y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X) (hyW : y ∉ ℓ.supportPlus)
      (k : ℕ) : y ∈ ℓ.oldNbhd X (P.oldOrder n) k := by
    by_contra h
    exact hyW (ℓ.componentSupport_subset_supportPlus X
      (hX.mem_componentSupport_of_notMem_oldNbhd hy h))
  have hW' : x ∉ ℓ.supportPlus ∨ x + unit _ μ ∉ ℓ.supportPlus :=
    not_and_or.1 fun h ↦ hbW (mem_bondsIn.2 h)
  have h3 : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 ∧ x + unit _ μ ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    rcases hW' with h | h
    · exact ⟨hold hx h 3, hX.mem_oldNbhd_succ_of_dinf_le_one (hold hx h 2)
        ((Blocks.dinf_comm _ _).trans_le (dinf_add_unit x μ))⟩
    · exact ⟨hX.mem_oldNbhd_succ_of_dinf_le_one (hold hx' h 2) (dinf_add_unit x μ), hold hx' h 3⟩
  have h1 : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 ∨ x + unit _ μ ∈ ℓ.oldNbhd X (P.oldOrder n) 1 :=
    hW'.imp (fun h ↦ hold hx h 1) fun h ↦ hold hx' h 1
  have hc := C.centre_cells_zero_cast x
  have hce := C.centre_cells_zero_cast_add_unit x μ
  have hΩ := hX.stageLocalSeq_zero_Ω_subset hL 𝔫 1
  have hl : (μ, x.cast C.cellNum_zero.symm) ∈
      (hX.stageLocalSeq hL 𝔫 0).layerBonds 0 (Nat.zero_le _) := by
    rw [DomainSeq.mem_layerBonds]
    exact ⟨.inl (DomainSeq.Ω_zero _ ▸ mem_univ _),
      fun h ↦ h₀ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hc (hΩ h)),
      fun h ↦ h₁ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hce (hΩ h))⟩
  have hY : (μ, x.cast C.cellNum_zero.symm) ∈
      C.bondsWithin 0 (Nat.zero_le _) (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    Scales.mem_bondsWithin.2
      ⟨Eq.subst (motive := (· ∈ ℓ.oldNbhd X (P.oldOrder n) 3)) hc.symm h3.1,
        Eq.subst (motive := (· ∈ ℓ.oldNbhd X (P.oldOrder n) 3)) hce.symm h3.2⟩
  have hM : (μ, x.cast C.cellNum_zero.symm) ∈
      C.bondsMeeting 0 (Nat.zero_le _) (ℓ.oldNbhd X (P.oldOrder n) 1) :=
    Scales.mem_bondsMeeting.2 (h1.imp
      (Eq.subst (motive := (· ∈ ℓ.oldNbhd X (P.oldOrder n) 1)) hc.symm)
      (Eq.subst (motive := (· ∈ ℓ.oldNbhd X (P.oldOrder n) 1)) hce.symm))
  calc hX.realLabelField hL 𝔫 W B 0 μ x = (hX.realLabelData hL 𝔫 W B 0).background μ x :=
        SupportField.extend_of_notMem _ _ hbs
    _ = hX.realLabelData hL 𝔫 W B 0 0 μ (x.cast C.cellNum_zero.symm) :=
        GField.cast_apply_eq C.cellNum_zero _ μ x
    _ = F 0 μ (x.cast C.cellNum_zero.symm) := realLabelData_apply_of_mem_bondsMeeting hW B hl hY hM
    _ = F.background μ x := (GField.cast_apply_eq C.cellNum_zero _ μ x).symm

end IsSmallOld

namespace RChoice

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- The chain of the body at the fields of the new background is the chain of its centre. -/
theorem IsNewBackgroundBodyCentre.chainAt_newBackgroundFields {s : ℝ} {Kd : BackgroundFieldNumbers}
    {εs ε' : ℝ} {Va W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
    {U : GField G C.size} {𝒵 𝒵' : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd εs ε' Va W₀ V₀ VΛ Vn U X 𝒵)
    (hchain : 𝒵'.chain = 𝒵.chain) {f : ComponentFields C n P.toOperationParams G}
    (hf : f.old = V₀) : 𝒵'.chainAt f = 𝒵.chain := by
  rw [BodyCentre.chainAt, hchain, hf, ← H.chain.oldField_eq]

/-- **The centres of `lem:wilson-configurations` with the chain of the new background** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-configurations`, `prop:chain-real`).  Let `𝒵` be a
centre of the body at the new background `U = U_n`, and `𝒵'` centres at the gauge field `U` as in
`lem:wilson-configurations`, with the chain of `𝒵`, at fields `f` which are in `X` those of the
term.  Let the centres of the box in `𝒵` and `𝒵'` have the same outer field, which is the field of
the averages of `U`.  If the regular data of the third link of `𝒵` are regular with `ε_⋆`, then `𝒵'`
is a centre of the Wilson part at `U`: the data of the label at its centre are those of the chain,
and its `c₁` has the radius `C_dε_⋆`. -/
theorem IsNewBackgroundBodyCentre.isWilsonPartCentreAt {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs ε' : ℝ}
    {Va W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
    {𝒵 𝒵' : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (H : IsNewBackgroundBodyCentre hρ hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Kd εs ε' Va W₀ V₀ VΛ Vn U
      X 𝒵) (hX : X ∈ ρ.treated)
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hf : f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) V₀ U)
    (H' : hρ.IsWilsonCentreAt hL 𝔫 R hX 𝒵' f K Kd c₉ B₈ ε U) (hchain : 𝒵'.chain = 𝒵.chain)
    (hz : ℓ.AreBoxCentres P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (𝒵'.box X))
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = (z X).outer b.1 b.2)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        C.complexAverages U.toConfig n b.1 b.2 = (z X).outer.toConfig b.1 b.2)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)
          𝒵.chain).data εs) :
    hρ.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵' f K Kd c₉ B₈ ε εs U := by
  have hXc : X ∈ ℓ.componentsIn ρ.treated (ℓ.bodyDomain X 0) := by
    rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3)]
    exact mem_singleton_self X
  have hchainAt := H.chainAt_newBackgroundFields hchain (f := f X) (by rw [hf]; rfl)
  have hc := H.chain.isLabelDataCentre X hXc
  -- the two centres of the label have the same data and coordinates
  have hdata : (𝒵.label X).data = (𝒵'.label X).data := by
    refine Data.toComplex_injective ?_
    rw [hc.data_eq, H'.label.data_eq, Label.IsSmallOld.lastStageDataAt_eq, hf]
    refine (hρ X hX).lastStageData_congr hL 𝔫 (fun b hb ↦ (hVn b hb).trans
      (congrArg ((↑) : G.carrier → GLN) (hV b hb)).symm) (fun i hi b hb ↦ ?_)
      (fun _ _ _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl
    rw [← H'.label.box_eq]
    exact (hz.boxPairReferenceAt_eq_of_mem (hρ X hX) hVn
      (fun b hb ↦ congrArg ((↑) : G.carrier → GLN) (hV b hb)) hL (.inr hb)).symm
  have hcoord : (𝒵.label X).coord = (𝒵'.label X).coord := by
    have h := H'.label.coord_eq
    rw [hf, IsSmallOld.starForms_newBackgroundFields, ← hc.coord_eq] at h
    funext m hm
    exact (lieForm_injective _ _ (congrFun₂ h m hm)).symm
  exact { H' with
    chain_base := hchain ▸ H.chain.base_eq
    chain_labelData := by rw [hchain, H.chain.hasLabelData X hXc, hdata, hcoord]
    body_isRegularData := by rwa [AreSmallOld.bodyCentre, hchainAt]
    body_field := fun b hb hbW h₀ h₁ ↦ by
      have hfo : (f X).old = V₀ := by rw [hf]; rfl
      rw [hchain, H.chain.field₁_eq, SupportField.extend_of_notMem _ _
        (fun h ↦ hbW (bondsIn_mono inter_subset_right h)), Label.backgroundField_eq,
        SupportField.extend_of_notMem _ _ hbW,
        H'.label.isRegularCentre.field_eq 0 (P.oldOrder_le n),
        (hρ X hX).realLabelField_zero_apply_of_notMem_bondsIn H'.label.data_eq _ hb hbW h₀ h₁, hfo]
    body :=
      { data_eq := rfl
        restrict_field := by
          rw [AreSmallOld.bodyCentre, hchainAt]
          exact (congrArg _ H.chain.field₁_eq).trans (SupportField.restrict_extend _ _)
        radius_eq := by rw [AreSmallOld.bodyCentre, hchainAt]; exact H.chain.radius_eq
        bound_eq := by rw [AreSmallOld.bodyCentre, hchainAt]; exact H.chain.bound_eq } }

/-! ### The averages of the new background in a treated component -/

/-- **The plaquettes of the averages of the new background in a treated component** (Core,
`def:evaluation-pairs`, the condition (E1); `def:regular-data`): if `U_n ∈ 𝔘(α)` on `W⁺ ∪ 𝒵` and
`2L²α ≤ a^v_1`, the plaquettes of `M^n(U)` in a treated component are at most `2L²α`, for every
continuation `U` of `U_n`. -/
theorem ChainHyp.plaqSmallOn_averages {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}
    {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
    {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔫.toBoundaryParams.hr 𝔫.toBoundaryParams.hG) {α : ℝ} (hα : 0 ≤ α)
    (hαa : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields
      (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α) (hX : X ∈ ρ.treated) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (2 * ((C.L : ℝ) ^ 2 * α))
      (Data.averages 𝔫.cubeTest.hr U n) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have h := isRegularData_averages_extend_of_mem_regularFields 𝔫.cubeTest.hr (hρ.chainNewSeq hL)
    HU.two_mul_L_le (hρ.hasCollar_chainNewSupport hL) (hρ.chainNewSeq hL) (fun _ ↦ subset_rfl)
    subset_rfl 𝔫.cubeTest.hG hα (H.isOfMinimiser.le_regAvgSmallConst_of_two_mul_le hαa) hU U
  rw [SupportField.extend_restrict] at h
  exact h.plaqSmallOn (hρ.unionSites_subset_chainNewSeq_Ω hL hX)
    (by simp [AreSmallOld.chainNewSeq_Ω_succ])
    ((unionSites_subset_treatedRegion hX).trans subset_union_right)

/-- **The averages of the new background are the block field of the term on the bonds in a treated
component with no end in its box** (Core, the proof of `lem:wilson-part`): there is `c > 0`,
depending on `G`, `r_G` and `L`, such that for `B₃a^v_1 ≤ c` this holds for the real and the
holomorphic averages of every continuation of `U_n`, at every field `V_n` after the operation. -/
theorem IsChainRegularTerm.exists_averages_eq_field {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {ε₁ α₀ α₁ a : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG → K'.B₃ * K'.a₁v ≤ c →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {U : GField G C.size}, SupportField.restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
        Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = Vt b.1 b.2 ∧
          C.complexAverages U.toConfig n b.1 b.2 = Vt.toConfig b.1 b.2 := by
  obtain ⟨c, hc, havg⟩ := ChainHyp.exists_complexAverages_eq_newField (G := G) hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc ε₁ α₀ α₁ a R s B₃ ϑ εp εb α z Vt V W₀ v Θ H hK hcK hsm Vn
    hVn U hU X hX b hb
  have Hc := H.chainHyp hsm hVn
  have hU' := hU.trans H.chainNewMember_gauge.symm
  have hbX := (Scales.mem_outerBonds.1 hb).1
  have hε : ε₁ ≤ K'.a₁v := Hc.ε₁_le_a₁v.trans_eq Hc.isOfMinimiser.a₁v_eq
  have hf := H.newField_eq_field hVn hX hb
  exact ⟨(Hc.averages_eq_newField hK hU' hX hbX).trans hf,
    (havg hCL h𝔫 Hc hK ((mul_le_mul_of_nonneg_left hε K'.B₃_nonneg).trans hcK) hU' hX b hbX).trans
      (congrArg ((↑) : G.carrier → GLN) hf)⟩

/-! ### The fields of a term at the new background -/

namespace IsChainRegularTerm

section

variable {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers} {ε₁ α₀ a : ℝ}
  {s B₃ ϑ εp εb α : ℝ} {Vt : GField G (C.cellNum n)} {V W₀ : Data G C.toScales}
  {v : Site C.size → G.carrier}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}

/-- **The fields of a term satisfy the hypotheses of `lem:label-data-real` at the new background**
(Core, `prop:chain-regular`, `def:box-fluctuation`(iv), (v), `lem:label-data-background`): for the
data `V^v` of the label in the gauge of the boxes, a gauge field `U` whose averages of the order `n`
are the outer field of the box on the bonds in `X` with no end in it, and a bound `ε` of the
plaquettes of `M^n(U)` in `X`.

* The field `B'` of the box has values in `𝔤` and is smaller than `δ'_n`, as `V^{(N)}` is the
  reference field on the tree.
* The coordinates `g_jB_j` are smaller than `δ'_j` since `Π^Θ_X ≠ 0`.
* The data `D_h` of `V^v` are regular with `a_⋆`: they read the orders up to `h` only, where the
  data `V^{(N)}` of the label are those of `V^v`. -/
theorem isRealFields_newBackgroundFields
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    (hX : X ∈ ρ.treated) {eMc : ℕ} {c' : ℝ}
    (hO : K'.IsStageNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n)
    (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤) (hδ : P.δ' n ≤ 𝔫.cubeTest.r) {U : GField G C.size}
    (hU : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        C.complexAverages U.toConfig n b.1 b.2 = Vt.toConfig b.1 b.2)
    {ε : ℝ} (hplaq : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
      (Data.averages 𝔫.cubeTest.hr U n)) :
    (hρ X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U n) (V.gauge v)
      ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) (V.gauge v) U).box
        ((hρ X hX).labelCoordinates hL 𝔫 (V.gauge v)) := by
  have HB := H.isInGaugeOfBoxes.isBoxAt X hX
  have hU' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦
    (hU b hb).trans (congrArg ((↑) : G.carrier → GLN) (H.field_eq_stageData hX hb))
  have hlabel := H.isGaugeOfBoxes.labelDataHyp X hX _ hU' V fun _ _ _ _ _ ↦ rfl
  refine ⟨hplaq, fun i hi b hb ↦ ?_,
    fun m hm ↦ (IsSmallOld.norm_lieForm_labelCoordinates_lt_δ' hO
      hlabel.operationGaugeProduct_ne_zero hm).le, ?_⟩
  · have hlt := H.isGaugeOfBoxes.norm_bondRows_lt X hX _ hU' i hi b hb
    have hdev := hlabel.norm_sub_one_lt i hi b hb
    -- the reference field has its values in `G`
    have href : ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n) i b.1
        b.2 = (ℓ.boxReferenceData P X 𝔫 (R X) s (z X).outer i b.1 b.2 : GLN) :=
      (CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites ℓ X)
        (W' := (z X).outer.toConfig) (fun c hc ↦ (hU c hc).trans
          (congrArg ((↑) : G.carrier → GLN) (HB.outer_eq hc)).symm)
          ((hρ X hX).bondsMeeting_treatedBox_subset_bondsWithin hi
            ((hρ X hX).le_and_mem_bondsWithin_of_mem hL (R := R X) (.inr hb)).1
              ((hρ X hX).mem_bondsMeeting_treatedBox_of_mem hL (R := R X) (.inr hb)))).trans
        (HB.isBoxPairCentreAt.boxPairReferenceAt_eq_boxReferenceData HB.isBoxGaugeAt (hρ X hX) hL
          (.inr hb))
    refine ⟨?_, hlt.le⟩
    simp only [IsSmallOld.newBackgroundFields]
    rw [ComplexData.bondRows_toComplex href] at hlt ⊢
    rw [href] at hdev
    refine bondLog_mem_lie 𝔫.cubeTest.hr ((bondDeviation_le_of_norm_bondLog_le ?_ hlt.le).trans
      (ENNReal.ofReal_le_ofReal hδ))
    rwa [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one]
  · refine IsSmallOld.isRegularData_boxHalfData_stageData_iff.1
      ((hρ X hX).isRegularData_boxHalfData_stageData hL hε HB.isBoxPairCentreAt HB.isBoxGaugeAt
        (fun b hb ↦ (HB.outer_eq hb).trans ((H.field_eq_stageData hX hb).trans
          (H.stageData_gauge_eq hX hb).symm))
        (H.isGaugeOfBoxes.stageData_eq X hX _ fun b hb ↦ congrArg ((↑) : G.carrier → GLN)
          ((HB.outer_eq hb).trans (H.field_eq_stageData hX hb)))
        hlabel.operationGaugeProduct_ne_zero)

end

/-- **The data of the third link at the centre of `prop:chain-real` are regular with `ε`** (Core,
`def:chain-pair`(v), `prop:chain-real`), the number of the chain: there are `c > 0` and `A ≥ 1`,
depending on `G`, `r_G` and `L`, such that this holds in the setting of `exists_isChainRealTerm`, at
every field `V_n` after the operation, every treated component and every centre of the body at the
new background. -/
theorem exists_isRegularData_thirdLink {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      n ≠ 0 → 0 < a → a ≤ ε₁ → K'.B₃ * a ≤ α₀ → 0 ≤ α₁ →
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        α₁ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') ≤ ε → Kd.Cd' * ε ≤ K'.a₁v →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated → ∀ {ε' : ℝ} {U : GField G C.size}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (ρ.boxesBackground 𝔫 R s P Vt) Vn U X 𝒵 →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)
          𝒵.chain).data ε := by
  obtain ⟨c₁, A, hc₁, hA, Hthird⟩ := ChainHyp.exists_isCentreFor_thirdLink (G := G) hr L
  obtain ⟨c₂, hc₂, Hlabel⟩ := IsChainRegularTerm.exists_labelDataHyp (G := G) hr L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ hn ha haε
    haα hα₁ H hthird PN hN _ hO hK ε hAε hε Vn hVn X hX ε' U 𝒵 H𝒵
  have Hc := H.chainHyp hK hVn
  have hmin := hO.minimiserSetting.isMinimalOrbit
  have hα₀ : 0 < α₀ := (mul_pos K'.B₃_pos ha).trans_le haα
  -- the hypotheses of the third link in the gauge of the boxes
  have H₀ := (H.thirdLinkHyp hO.minimiserSetting hn ha.le haε Hc.ε₁_le_a₁v haα).gauge
    (H.minimiserUniquenessHyp hmin hVn) Hc.ε₁_le_a₁v v hthird
  have hXc {X' : Finset (C.pi n ℓ.ord_le).Idx}
      (hX' : X' ∈ ℓ.componentsIn ρ.treated (ℓ.bodyDomain X 0)) : X' ∈ ρ.treated :=
    (mem_componentsIn.1 hX').1
  have hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn := by
    rw [← H𝒵.chain.base_eq]
    exact H𝒵.chain.restrict_base.trans H.chainNewMember_gauge
  refine (Hthird hCL h𝔫 Hc H₀ hα₀ hα₁ hn (hN.of_B₃_mul_a₁v_le
    (hN.B₃_mul_a₁v_le.trans (min_le_left _ _))) hO
    (hρ.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams) ?_
    (hε.trans_eq Hc.isOfMinimiser.a₁v_eq.symm) H𝒵.chain.toIsNewBackgroundCentre H𝒵.chain.field₁_eq
    (R := R) (s := s) (z := z) (Θ := Θ) (ZX := 𝒵.label) (fun X' hX' b hb ↦ ?_) (fun X' hX' ↦ ?_)
    (fun X' hX' ↦ ?_) H𝒵.chain.hasLabelData).2
  · refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by linarith)).trans hAε
    exact mul_nonneg (by linarith [K'.B₃_nonneg])
      (by linarith [hO.two_mul_aStar_le, P.aStar_pos])
  · have hb' := hρ.notMem_bondsMeeting_treatedBoxRegion (hXc hX') hb
    rw [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting H.isGaugeOfBoxes.eq_one_of_notMem _
      hb', Data.gauge_apply_of_notMem_bondsMeeting H.isGaugeOfBoxes.eq_one_of_notMem _ hb']
    exact (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ (hXc hX') ℓ.ord_le
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)).symm
  · rw [H𝒵.chain.oldField_eq, H𝒵.chain.base_eq]
    exact (Hlabel hCL h𝔫 H hmin (hN.B₃_mul_a₁v_le.trans (min_le_right _ _)) hK hVn hU
      (hXc hX')).2 (F := V) fun _ _ _ _ _ ↦ rfl
  · rw [H𝒵.chain.oldField_eq, H𝒵.chain.base_eq]
    exact H𝒵.chain.isLabelDataCentre X' hX'

end IsChainRegularTerm

end RChoice

end Label

end CoreLean.WilsonLoop
