module

public import CoreLean.WilsonLoop.Core.ChainThirdCentre
public import CoreLean.WilsonLoop.Core.LabelDataCentre

/-!
# One centre for the chain, and the chain at the new background

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) "holds for every regular
centre of the links in whose polydiscs" the averages of the members lie.  This file shows that there
is such a centre, one for the three links and with one radius, so that the proposition has no
hypothesis on the centres.

The centre is built link after link, as `def:chain-pair` forms the chain: the gauge field `U`, a
continuation of `U_n`, the objects of the boxes, the data of the label in the components, and then
the minimal configurations of the first, the second and the third link, each for the data which the
one before it gives.  The data of the label come from centres `ZX X` of the recursion of
`def:label-data`, which exist by the regularity of its data (`lem:label-data-real`(i)).

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundChainCentre`: `Z`, with the `ZX X`, is formed at
  the new background.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isLabelDataCentre`: the centres `ZX X` exist.
* `CoreLean.WilsonLoop.Label.RChoice.exists_isNewBackgroundChainCentre`: `Z` exists.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_isCentreFor_links`: it is a centre of the three
  links for `U_{n,Λ}`, `U_{1,2}` and `U^{(0)}_n`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainConfig_eq`: **`prop:chain-real`**.

## Implementation notes

* **No circle.**  The reference field of the box of a component `X` is `V_0[U_n]`, formed at a
  centre `z X` of the box (`Label.boxPairReferenceAt`).  It reads the averages of `U`, which is
  given before `Z`, and not the configurations of the links.  So `LabelDataHyp`, the only hypothesis
  on it, does not mention `Z`.
* **The numbers.**  One `ε` serves the three links.  It is at least a constant times the bounds of
  the data, and at most `a^v_1/C'_d`.  The numbers `2a_⋆` and `δ'_j` enter through the number `c'`
  of the stages, which bounds them (`MinimiserConstants.IsStageSetting`).  For numbers with such an
  `ε` see `MinimiserConstants.eventually_exists_isChainCentreNumbers`.

## References

* Core, `prop:chain-real`, `def:chain-pair`, `def:label-data`, `lem:label-data-background`,
  `lem:label-data-real`(i), `lem:support-moved-minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The centres of the data of the label -/

/-- **The centre of the recursion of `def:label-data` at the new background exists** (Core,
`lem:label-data-background`, `lem:label-data-real`(i), `lem:support-moved-minimiser`).  There are
`c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let the
hypotheses of `MinimiserConstants.IsStageFieldConstant.exists_labelData_newBackground` hold, and let
`a = A(2B₃a_⋆ + 4δ'_h)` have `C'_d a ≤ a^v_1`, with `2B₃a_⋆ ≤ c` and `4δ'_h ≤ c`.  Then there is a
centre with the data `𝖵^{(N)}_X[U_n]` and the coordinates `g_jB_j` (`IsLabelDataCentre`), whose data
are regular with the constant `a` at every stage (`IsRegularCentre`). -/
theorem IsSmallOld.exists_isLabelDataCentre {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers},
      HasSupportMovedMinimiser K hr hG Kd → ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {c' : ℝ}, K.IsStageFieldConstant hr hG c' → K.IsStageSetting hr hG eMc c' 𝔫 P n →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
      (hL : 28 ≤ C.L), K.B₃ * (2 * P.aStar) ≤ c → 4 * P.δ' (P.oldOrder n) ≤ c →
      Kd.Cd' * (A * (K.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n))) ≤ K.a₁v →
      ∀ {R : SignedPerm (Fin 4)} {s : ℝ} {Vn : Config N (C.cellNum n)} {V F : Data G C.toScales}
      {Θ : (j : ℕ) → Form1 N (C.cellNum j)} {V₀ : ComplexData N C.toScales},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
      hX.LabelDataHyp hL 𝔫 R s V F Θ V₀ →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        hX.IsLabelDataCentre hL 𝔫 V F Vn V₀ Z ∧
          hX.IsRegularCentre hL 𝔫 Kd (A * (K.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n))) Z := by
  obtain ⟨c, A, hc, hA, hreg⟩ := exists_isRegularData_realLabelData hr hG L
  refine ⟨c, A, hc, hA, ?_⟩
  intro K Kd hS eMc hMc C 𝔫 n ℓ P c' hc' hO X hX hL hac hδc haK R s Vn V F Θ V₀ hVn H
  have ha : 0 ≤ 2 * P.aStar := by have := P.aStar_pos; linarith
  have hδ : 0 ≤ 4 * P.δ' (P.oldOrder n) := by have := P.δ'_pos (P.oldOrder n); linarith
  have haB : 2 * P.aStar ≤ K.B₃ * (2 * P.aStar) := le_mul_of_one_le_left ha K.one_le_B₃
  have hw : 0 ≤ K.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n) := by linarith
  have hwA := le_mul_of_one_le_left hw hA
  have haw := Kd.le_of_Cd'_mul_le (hw.trans hwA) haK
  obtain ⟨W, hW, hstage⟩ := hc'.exists_labelData_newBackground hX hL hO.minimiserSetting
    hO.usesMeanTransports hO.κs_pos hO.κs_le hO.two_mul_aStar_le (fun j hj hjn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hO.δ'_le hjn) hVn H
  obtain ⟨Z, rfl, hB, hZ⟩ := hX.exists_isRegularCentre hL 𝔫 Kd fun m hm ↦
    hreg hO.minimiserSetting hO.κs_pos hO.κs_le (by linarith) hac hδc
      H.operationGaugeProduct_ne_zero hstage hm
  exact ⟨Z, ⟨hS.isBackgroundCentre hMc hO.minimiserSetting (hw.trans hwA) haK hZ, hW, hB⟩, hZ⟩

/-! ### The centre of the chain -/

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **The centre of the chain at the new background** (Core, the last sentence of `def:chain-pair`,
`prop:chain-real`), for the three links.  The gauge field is `U`, a continuation of `U_n`.  The
objects of the boxes and the configurations of the first two links are those of
`IsNewBackgroundCentre`.  The field of the label is `F`, and its data in the components `X ⊆ Y₁` are
the data `𝖵^{(0)}_X[U]` of `def:label-data` from the centres `ZX X`, formed with the field `V₀` of
the label and the reference fields `V_0[U]` of the boxes at `z X`.  The configuration of the third
link is minimal for the data of the link at `Z`, continued by `U^{(0)}_n`.  The radius of all the
links is `C_dε`.  The isometry `R X` is one for each component; a constant family gives the
statement with one. -/
structure RChoice.IsNewBackgroundChainCentre (ρ : ℓ.RChoice) (𝔫 : StageNumbers C G)
    (hL : 28 ≤ C.L) (hρ : ρ.TreatsSmallOld P.toOperationParams) (Kd : BackgroundFieldNumbers)
    (ε : ℝ) (V W₀ V₀ F : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) (U : GField G C.size)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
    (Y₁ Y₂ Y₃ : Finset (Site C.size))
    (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G) : Prop
    extends ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ Z where
  /-- The gauge field is `U`. -/
  base_eq : Z.base = U
  /-- The field of the label is `F`. -/
  oldField_eq : Z.oldField = F
  /-- The `ZX X` are the centres of the recursion of `def:label-data`. -/
  isLabelDataCentre : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
    (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 V₀ F (C.complexAverages U.toConfig n)
      (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n)) (ZX X)
  /-- The data in the components are `𝖵^{(0)}_X[U]`. -/
  hasLabelData : Z.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁)
    (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 ZX
  /-- The configuration of the third link, continued by `U^{(0)}_n`. -/
  field₁_eq : Z.field₁ = (axialMinimiser 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
    (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data).extend
          (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀)

/-- **The centre of the chain at the new background exists** (Core, the last sentence of
`def:chain-pair`), for all centres `ZX X` of the recursion of `def:label-data`: the configurations
of the three links are formed one after the other, and the data of a link do not read its own
configuration and those of the later links.  The isometry `R X` is one for each component; a
constant family gives the statement with one. -/
theorem RChoice.exists_isNewBackgroundChainCentre {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L}
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} (Kd : BackgroundFieldNumbers)
    (ε : ℝ) {V : Data G C.toScales} (W₀ : Data G C.toScales) {V₀ F : Data G C.toScales}
    (VΛ : GField G (C.cellNum n)) {Vn : GField G (C.cellNum n)} {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Y₁ : Finset (Site C.size)} (Y₂ Y₃ : Finset (Site C.size))
    {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZX : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 V₀ F (C.complexAverages U.toConfig n)
        (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n)) (ZX X)) :
    ∃ Z : ℓ.ChainCentre G,
      ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε V W₀ V₀ F VΛ Vn U R s z Y₁ Y₂ Y₃ ZX Z := by
  classical
  let Z₀ : ℓ.ChainCentre G :=
    { base := U
      boxField := VΛ
      cutReference := W₀
      labelData := fun X ↦ if hX : X ∈ ℓ.componentsIn ρ.treated Y₁ then
        (hρ X (mem_componentsIn.1 hX).1).realLabelData hL 𝔫 (ZX X).data (ZX X).coord 0 else V₀
      oldField := F
      field₃ := U
      field₂ := U
      field₁ := U
      radius := Kd.Cd * ε
      bound := Kd.B₆ }
  let Z₃ : ℓ.ChainCentre G :=
    { Z₀ with
      field₃ := (axialMinimiser 𝔫.cubeTest.hr (hρ.newSeqOn 𝔫.toBoundaryParams hL Y₃)
        (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (hρ.firstLink 𝔫.toBoundaryParams hL Z₀).data).extend
              (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ) }
  let Z₂ : ℓ.ChainCentre G :=
    { Z₃ with
      field₂ := (axialMinimiser 𝔫.cubeTest.hr (hρ.outerSeqOn 𝔫.toBoundaryParams hL Y₂)
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (hρ.secondLink 𝔫.toBoundaryParams hL Z₃).data).extend
              (hρ.chainCutField 𝔫.toBoundaryParams hL V W₀) }
  exact ⟨{ Z₂ with
      field₁ := (axialMinimiser 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z₂).data).extend
              (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) },
    { restrict_base := hU
      boxField_eq := rfl
      cutReference_eq := rfl
      field₃_eq := rfl
      field₂_eq := rfl
      radius_eq := rfl
      bound_eq := rfl
      base_eq := rfl
      oldField_eq := rfl
      isLabelDataCentre := hZX
      hasLabelData := fun _ hX ↦ dite_eq_left hX
      field₁_eq := rfl }⟩

/-- **There is one regular centre for the three links of the chain** (Core, `prop:chain-real`,
`def:chain-pair`).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the
following property.  Let the hypotheses of `exists_chainConfig_eq` hold, among them, for the number
`c'` of the stages,
`A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + (B₃ + 4)c') ≤ ε` and `C'_dε ≤ a^v_1`.  Then
there are centres `ZX X` of the data of the label and a `Z`, formed at the new background with the
radius `C_dε` (`IsNewBackgroundChainCentre`), whose three links are centres for `U_{n,Λ}`, `U_{1,2}`
and `U^{(0)}_n` (`DomainSeq.IsCentreFor`), with some constants of their averages.  The isometry
`R X` is one for each component; a constant family gives the statement with one. -/
theorem RChoice.ChainHyp.exists_isCentreFor_links {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁ V W₀ V₀), 0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd K c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ Y → Y ⊆ ℓ.chainNewSupport ρ.treated →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        K.B₂ * (K.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') ≤ ε → Kd.Cd' * ε ≤ 𝔫.cubeTest.a₁v →
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {F : Data G C.toScales},
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
        ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 =
              V n b.1 b.2) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 (R X) s V₀ F (Θ X)
          (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n))) →
      ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G),
        ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε V W₀ V₀ F VΛ Vn U R s z Y₁ Y₂ Y₃ ZX Z ∧
        (∃ ε₃, (hρ.newSeqOn 𝔫.toBoundaryParams hL Y₃).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
          (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
          (hρ.firstLink 𝔫.toBoundaryParams hL Z) (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ)
            ε₃) ∧
        (∃ ε₂, (hρ.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
          (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (hρ.secondLink 𝔫.toBoundaryParams hL Z)
          (hρ.chainCutField 𝔫.toBoundaryParams hL V W₀) ε₂) ∧
        ∃ ε₀, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
          (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
          (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) ε₀ := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {_} _ {_ _ _ 𝔫} ↦ absurd 𝔫.cubeTest.hG hG⟩
  obtain ⟨c₁, A₁, hc₁, hA₁, hlinks⟩ := exists_isCentreFor_firstLink_secondLink (G := G) hr L
  obtain ⟨c₂, A₂, _, hc₂, hA₂, -, hthird⟩ := exists_isCentreFor_thirdLink (G := G) hr L
  obtain ⟨c₃, A₃, hc₃, hA₃, hthird'⟩ := exists_isCentreFor_thirdLink_of_plaqDev_le (G := G) hr L
  obtain ⟨c₄, A₄, hc₄, hA₄, hlabel⟩ := IsSmallOld.exists_isLabelDataCentre hr hG L
  obtain ⟨c₅, hc₅, havg⟩ := exists_complexAverages_eq_stageData (G := G) hr L
  refine ⟨min (min c₁ c₂) (min c₃ (min c₄ c₅)), A₁ + A₂ + A₃ + A₄, by positivity, by linarith, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ VΛ Vn eMc H H₀ hα₀ hα₁ hn PN hN hCd hO
    Y₁ Y₂ Y₃ Y hD hYW ε hAε hε U hU R s z Θ F hV hDX
  subst h𝔫 hCL
  have hK := hO.minimiserSetting.isMinimalOrbit
  have h𝔱 := hO.usesMeanTransports
  have ha₁ : 𝔫.cubeTest.a₁v = K'.a₁v := H.isOfMinimiser.a₁v_eq
  have hBc := hN.B₃_mul_a₁v_le
  simp only [le_min_iff] at hBc
  obtain ⟨⟨hBc₁, hBc₂⟩, hBc₃, hBc₄, hBc₅⟩ := hBc
  -- the numbers: every summand is at most the sum `t`, and `A t ≤ ε`
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K'.one_le_B₃
  have hCd₀ := zero_le_one.trans Kd.one_le_Cd
  have hε₁ := H.ε₁_pos
  have ha : 0 ≤ 2 * P.aStar := by have := P.aStar_pos; linarith
  have hx₂ : 0 ≤ K.B₂ * (K.Cpf * α₀ + α₁) := mul_nonneg hN.isPos.B₂_nonneg
    (add_nonneg (mul_nonneg hN.isPos.Cpf_nonneg hα₀.le) hα₁)
  have hx₁ : 0 ≤ (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ := by positivity
  have hw : 0 ≤ (K'.B₃ + 4) * c' := mul_nonneg (by linarith) hN.c_pos.le
  obtain ⟨t, ht⟩ : ∃ t, t = (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
    K.B₂ * (K.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c' := ⟨_, rfl⟩
  rw [← ht] at hAε
  have ht₀ : 0 ≤ t := by linarith
  have hle {k x : ℝ} (hk : 0 ≤ k) (hkA : k ≤ A₁ + A₂ + A₃ + A₄) (hx : x ≤ t) : k * x ≤ ε :=
    ((mul_le_mul_of_nonneg_left hx hk).trans (mul_le_mul_of_nonneg_right hkA ht₀)).trans hAε
  have hwε : (K'.B₃ + 4) * c' ≤ ε := by
    have h := hle zero_le_one (by linarith) (by linarith : (K'.B₃ + 4) * c' ≤ t)
    rwa [one_mul] at h
  have hεa : ε ≤ K'.a₁v := (Kd.le_of_Cd'_mul_le (hw.trans hwε) hε).trans_eq ha₁
  have hεB : ε ≤ K'.B₃ * K'.a₁v := hεa.trans (le_mul_of_one_le_left K'.a₁v_pos.le hB₃)
  have hε₁a : K'.B₃ * ε₁ ≤ K'.B₃ * K'.a₁v :=
    mul_le_mul_of_nonneg_left (H.ε₁_le_a₁v.trans_eq ha₁) K'.B₃_nonneg
  have hB₃c' : K'.B₃ * (2 * P.aStar) ≤ K'.B₃ * c' :=
    mul_le_mul_of_nonneg_left hO.two_mul_aStar_le K'.B₃_nonneg
  have hc'₀ := hN.c_pos.le
  -- the centres of the data of the label
  have hδ (hh : P.oldOrder n < n) : P.δ' (P.oldOrder n) ≤ c' := hO.δ'_le (m := 0) hh
  have hwc' (hh : P.oldOrder n < n) :
      K'.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n) ≤ (K'.B₃ + 4) * c' := by
    linarith [hδ hh]
  have hex (X) : ∃ Z' : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
      ∀ hX : X ∈ ℓ.componentsIn ρ.treated Y₁,
        (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 V₀ F
          (C.complexAverages U.toConfig n)
          (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n)) Z' := by
    by_cases hX : X ∈ ℓ.componentsIn ρ.treated Y₁
    swap
    · exact ⟨⟨V₀, fun _ _ ↦ 0, fun _ ↦ 1, 0, 0⟩, fun h ↦ absurd h hX⟩
    have hX' := hρ X (mem_componentsIn.1 hX).1
    have hh := hX'.oldOrder_lt
    have hMc : C.L * K'.R₂ * K'.M₁ ≤ C.L ^ eMc :=
      hO.minimiserSetting.eMc_eq ▸ H.isOfMinimiser.L_mul_R₂_mul_M₁_le
    have hδ₀ := (P.δ'_pos (P.oldOrder n)).le
    have hBa : 0 ≤ K'.B₃ * (2 * P.aStar) := mul_nonneg K'.B₃_nonneg ha
    obtain ⟨Z', hZ', -⟩ := hlabel hN.hasSupportMovedMinimiser hMc hN.isStageFieldConstant hO hX' hL
      (by linarith [hwc' hh]) (by linarith [hwc' hh])
      ((mul_le_mul_of_nonneg_left (hle (by linarith) (by linarith)
        ((hwc' hh).trans (by linarith))) Kd.Cd'_pos.le).trans (hε.trans_eq ha₁))
      (havg rfl rfl H hK (hε₁a.trans hBc₅) hU (mem_componentsIn.1 hX).1 (hV X hX)) (hDX X hX)
    exact ⟨Z', fun _ ↦ hZ'⟩
  choose ZX hZX using hex
  obtain ⟨Z, hZ⟩ := RChoice.exists_isNewBackgroundChainCentre Kd ε W₀ VΛ hU Y₂ Y₃ hZX
  have h₀ := hZ.toIsNewBackgroundCentre
  -- the first two links
  have h₁₂ := hlinks rfl rfl H hK hN.hasSupportBackgroundField h𝔱 (ha₁ ▸ hBc₁) hCd hD.isUnion₂
    hD.isUnion₃ hD.toHasChainCollars hYW (hle (by linarith) (by linarith) (by
      have h : Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ≤ Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) (by positivity)
      have := mul_le_mul_of_nonneg_right (add_le_add_right h K'.B₃) hε₁.le
      linarith)) hε h₀
  refine ⟨ZX, Z, hZ, ⟨_, h₁₂.1⟩, ⟨_, h₁₂.2⟩, ?_⟩
  -- the third link, with the data in the components if there are any
  have hDZ : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 (R X) s V₀ Z.oldField (Θ X)
        (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages Z.base.toConfig n)) := by
    rw [hZ.oldField_eq, hZ.base_eq]
    exact hDX
  by_cases hh : P.oldOrder n < n
  · refine ⟨_, (hthird rfl rfl H H₀ hα₀ hα₁ hn (hN.of_B₃_mul_a₁v_le hBc₂) hCd hO hD hYW
      (hle (by linarith) (by linarith) (by linarith [hwc' hh])) hε h₀ hZ.field₁_eq hV hDZ
        ?_ hZ.hasLabelData).1⟩
    rw [hZ.oldField_eq, hZ.base_eq]
    exact hZ.isLabelDataCentre
  · have hno (X) : X ∉ ℓ.componentsIn ρ.treated Y₁ := fun hX ↦
      hh (hρ X (mem_componentsIn.1 hX).1).oldOrder_lt
    exact ⟨_, (hthird' rfl rfl H H₀ hα₀ hα₁ hn hK hN.toIsExpansionNumbers
      hN.hasSupportBackgroundField h𝔱 (ha₁ ▸ hBc₃) hCd hD hYW le_rfl
      (hle (by linarith) (by linarith) (by linarith)) hε h₀ hZ.field₁_eq
      (hρ.oldField_eq_of_labelDataHyp hDZ) (fun X hX ↦ absurd hX (hno X))
      fun X hX ↦ absurd hX (hno X)).1⟩

/-- **The chain at the new background** (Core, `prop:chain-real`).  There are `c > 0` and `A ≥ 1`,
depending on `G`, `r_G` and `L` only, with the following property.  Let

* the hypotheses of `lem:third-link-identity` hold (`ChainHyp`, `ThirdLinkHyp`);
* the numbers be those of the chain (`IsChainNumbers`, with `B₃a^v_1 ≤ c`), with `15 N ≤ C'_d`, and
  those of the operation (`IsStageSetting`, with `thm:minimiser`), for a number `c'` of the stages;
* the domains be as in `def:chain-pair`, with `Y ⊂ W⁺ ∪ 𝒵`;
* `A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + (B₃ + 4)c') ≤ ε` and `C'_dε ≤ a^v_1`;
* `U` be a continuation of `U_n`, and `Π^Θ_X` not vanish in the components `X ⊆ Y₁`, with the
  hypotheses of `lem:label-data-background` (`LabelDataHyp`) for the field `F` of the label.

Then there is a centre `Z` of the chain, formed at the new background with the radius `C_dε`
(`IsNewBackgroundChainCentre`), such that at the arguments of the new background, with the data of
`def:label-data` in the components, `c₃`, `c₂` and `c₁` are the restrictions of `U_{n,Λ}`, `U_1` and
`U^{(0)}_n`, to `Y₃ ∩ (W⁺ ∪ 𝒵)`, `Y₂ ∩ (𝒴 ∩ W⁺)` and `Y₁ ∩ (W⁺ ∪ 𝒵)`.

There is such an `ε` at the numbers of
`MinimiserConstants.eventually_exists_isChainCentreNumbers`.  For
given centres of the links see `exists_chainConfig_eq_of_isCentreFor`.  The isometry `R X` is one
for each component; a constant family gives the statement with one. -/
theorem RChoice.ChainHyp.exists_chainConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ c' : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ}
      -- the hypotheses of `lem:third-link-identity`
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁ V W₀ V₀), 0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      -- the theorems at the numbers, and the numbers of the operation
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd K c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      -- the domains, and the size of the data
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ Y → Y ⊆ ℓ.chainNewSupport ρ.treated →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        K.B₂ * (K.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') ≤ ε → Kd.Cd' * ε ≤ 𝔫.cubeTest.a₁v →
      -- the fields of the term in the components
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {F : Data G C.toScales},
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
        ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 =
              V n b.1 b.2) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 (R X) s V₀ F (Θ X)
          (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n))) →
      -- the centre and the arguments
      ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G),
        ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε V W₀ V₀ F VΛ Vn U R s z Y₁ Y₂ Y₃ ZX Z ∧
        ∀ {A : ℓ.ChainArguments N},
        ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd K ε₁ α₁ V W₀ V₀ VΛ Vn U A →
        A.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁)
          (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1) hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex)
            (fun X ↦ (ZX X).coord.toForms) →
        hρ.IsChainOf 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A
          (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ)
          (hρ.chainCutField 𝔫.toBoundaryParams hL V W₀) (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀) := by
  obtain ⟨c₁, A, hc₁, hA, hlinks⟩ := exists_isCentreFor_links (G := G) hr L
  obtain ⟨c₂, hc₂, hchain⟩ := exists_chainConfig_eq_of_isCentreFor (G := G) hr L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd K ε₁ α₀ α₁ c' V W₀ V₀ VΛ Vn eMc H H₀ hα₀ hα₁ hn PN hN hCd hO
    Y₁ Y₂ Y₃ Y hD hYW ε hAε hε U hU R s z Θ F hV hDX
  obtain ⟨ZX, Z, hZ, ⟨ε₃, h₃⟩, ⟨ε₂, h₂⟩, ε₀, h₁⟩ := hlinks hCL h𝔫 H H₀ hα₀ hα₁ hn
    (hN.of_B₃_mul_a₁v_le (hN.B₃_mul_a₁v_le.trans (min_le_left _ _))) hCd hO hD hYW hAε hε hU hV hDX
  obtain rfl := hZ.oldField_eq
  exact ⟨ZX, Z, hZ, fun hA hAX ↦ hchain hCL h𝔫 H H₀ hα₀ hα₁ hn
    (hN.of_B₃_mul_a₁v_le (hN.B₃_mul_a₁v_le.trans (min_le_right _ _))) hO hD h₃ h₂ h₁ hU hV hDX
      hZ.isLabelDataCentre hA hAX⟩

end CoreLean.WilsonLoop.Label
