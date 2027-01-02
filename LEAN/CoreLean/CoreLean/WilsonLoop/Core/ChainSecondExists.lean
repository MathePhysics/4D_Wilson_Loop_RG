module

public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.ChainFirstOutput
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.ChainSecondHolomorphic

/-!
# The second configuration of the chain over a base

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`, for given numbers of
`prop:free-data`, `prop:box-pair`, `lem:collar-flow` and `lem:chain-link`.

## Main definitions

* `Label.AreSmallOld.IsSecondOutput` gives the conclusions at a single pair.

## Main statements

* `Label.AreSmallOld.exists_isLinkCentre_of_isFirstOutput`: the regular data of the second
  configuration are the centre of a link, from the first configuration at the centre.
* `Label.AreSmallOld.IsFirstFrame.unitNorm_secondForm_le`: the bound of `𝔞` in (iv).
* `MinimiserConstants.exists_isSecondConfig`: the proposition with (i)–(iv) and the last sentence.

## References

* Core, `prop:second-configuration` and its proof, `prop:first-configuration`, `prop:box-pair`,
  `lem:collar-flow`, `lem:chain-link`, `eq:second-smallness`, `eq:second-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks LatticeKappa LatticePaths SequenceIndex SmallFieldBlocks Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

omit [CompactSpace G.carrier] [NeZero N] in
/-- The conclusions (i)–(iii) of `prop:second-configuration` with a larger constant. -/
theorem IsSecondSource.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
    {Z : ℓ.ChainCentre G} {K K' ς : ℝ} {J : LinkArgument N C.toScales} {h h₀ : Site C.size → GLN}
    (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀) (hK : K ≤ K') (hς : 0 ≤ ς) :
    h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K' ς J h h₀ :=
  have ha (i j) : 0 ≤ C.spacing i / C.spacing j := (div_pos (C.spacing_pos i) (C.spacing_pos j)).le
  { H with
    inner_le := fun x hx ↦ (H.inner_le x hx).trans (by have := ha (P.oldOrder n) n; gcongr)
    exponent_le_of_lt := fun i hi hin b hb hbY ↦
      (H.exponent_le_of_lt i hi hin b hb hbY).trans (by have := ha i n; gcongr)
    exponent_le := fun b hb hbY ↦ (H.exponent_le b hb hbY).trans (by gcongr)
    transform := fun x hx ↦ (H.transform x hx).imp fun _ ↦
      .imp_right <| .imp_left (·.trans (by gcongr)) }

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The form `𝔞` with its first differences** (Core, `prop:second-configuration`(iv),
`eq:box-frame-field`): `a_n‖𝔞‖ + a_n²‖∇_{U^v}𝔞‖ ≤ 8 (Ks + τ₀ + t_Λ)` at the sites of `𝒵'' ∩ X`,
for every component `X` in `Y₂`. -/
theorem IsFirstFrame.unitNorm_secondForm_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {K τ₀ s t β : ℝ}
    {B : FlowBase N C.toScales}
    {h₀ h₀' : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {y₃ A' : Form1 N C.size} {k₃ v : Site C.size → GLN}
    (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hB : IsBaseRep (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
      𝔫.cubeTest.hG ν.βd τ₀ ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1).toConfig B.form B.config)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ β t Z.base.toConfig h₀' v A') (hYY : Y₂ ⊆ Y) (hKs : 0 ≤ K * s)
    (hτ₀ : 0 ≤ τ₀) (hsmall : K * s + τ₀ + t ≤ 1 / 2048)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) {x : Site C.size}
    (hx : x ∈ ℓ.reducedRegion P.toOperationParams X n) :
    unitNorm (Z.base.toConfig.gauge v) (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A') (C.spacing n) x ≤
      8 * (K * s + τ₀ + t) := by
  -- the site is an inner site of the box
  have hM : 2 < C.M * C.L ^ n := by
    have h₁ : C.L ≤ C.M := Nat.le_self_pow (by have := 𝔫.eMc_add_two_le; omega) _
    exact (by omega : 2 < C.M).trans_le (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hbox (z) (hz : dinf x z ≤ 2) : z ∈ ℓ.treatedBox P.toOperationParams X := by
    by_contra h
    have := (h𝒳 X hX).distGE_reducedRegion_self x hx z (mem_compl.2 h)
    omega
  have hstep (z : Site C.size) (μ) : dinf z (z + unit _ μ) ≤ 1 := by
    rw [dinf_comm]
    exact dinf_add_unit z μ
  have h₁ (μ) : dinf x (x + unit _ μ) ≤ 1 := hstep x μ
  have h₂ (μ κ) : dinf x (x + unit _ μ + unit _ κ) ≤ 2 :=
    (dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (h₁ μ) (hstep _ κ))
  have hxX := hbox x (by simp)
  have hin : IsInnerSite (ℓ.treatedBox P.toOperationParams X) x := fun κ ↦
    ⟨mem_bondsIn.2 ⟨hxX, hbox _ ((h₁ κ).trans one_le_two)⟩, fun μ ↦ mem_bondsIn.2
      ⟨hbox _ ((h₁ μ).trans one_le_two), hbox _ (h₂ μ κ)⟩⟩
  -- the norms of the two forms in the unit `a_n`
  have hxY : x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    h𝒳.treatedBox_subset_inter hX (hXY.trans hYY) hxX
  have hU := SupportField.eqOnBondsIn_toConfig_extend_restrict (h𝒳.firstSetting 𝔫.toBoundaryParams
    hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base 1
  have hsc := sc_firstSetting_D_of_mem_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
    hX (hXY.trans hYY) hxX
  have hn₁ := (hK.isFormBoundAt x hxY).1
  have hn₂ := hB.unitNorm_le x hxY
  rw [DomainSeq.spacingAt, hsc, unitNorm_congr hU (LocalisedSetting.Y_subset_X _ hxY)
    (LocalisedSetting.add_unit_mem_X _ hxY)] at hn₁ hn₂
  have hF := hv.isBoxFrame X hX hXY
  rw [unitNorm_congr_of_isInnerSite
    (fun b hb ↦ secondForm_of_mem hX hXY (mem_bondsIn.1 hb).1) hin]
  exact (unitNorm_frameForm_le (GField.isGField_toConfig _) hv.gauge_mem
    (C.spacing_monotone n.zero_le) (fun μ ↦ hF.gauge_eq (μ, x) (hin μ).1) (hF.unitNorm_le x hin)
      (by linarith)).trans (by linarith)

/-- **The regular data of the second configuration are the centre of a link** (Core, the proof of
`prop:second-configuration`, "The regular data and the link"), in terms of the number `ς`: there is
`a > 0`, depending on `G`, `r` and `L` only, and for `K₁ ≥ 1` and `ϑ_f > 0` there is `c > 0`, such
that, if `a^v_0` and the polydisc of the first link are small in terms of `a`, the first link has
the properties `IsFirstOutput` with the constant `K₁` at the centre of the chain, the constants `t`,
`τ₀`, `t_Λ` and the bound `ϑ` of `prop:box-pair` are at most `ς`, and `Mς ≤ c`, then the regular
data of `c₂` are the centre of a link with the transformation `h₀`. -/
theorem exists_isLinkCentre_of_isFirstOutput {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) : ∃ a > (0 : ℝ), ∀ {K₁ ϑf : ℝ}, 1 ≤ K₁ → 0 < ϑf → ∃ c > (0 : ℝ),
      ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
        {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}
        {B₃ : ℝ},
      𝔫.cubeTest.r = r → 1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).MinimiserHyp
        𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
          𝔫.cubeTest.hG ν.a₀v ν.a₁v B₃ →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {Cfl Cl e ϑ τ₀ t tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A₀ : Form1 N C.size}
        {k₃ v : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t → h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ z Zr₂ Z t tΛ →
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 Z.arguments h₀ y₃ k₃ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      0 ≤ ϑ → 0 ≤ t → 0 ≤ τ₀ → 0 ≤ tΛ → ϑ ≤ ς → t ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkCentre
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (SupportField.restrict _ Z.base)
          (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v)
            (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) := by
  obtain ⟨a₁, ha₁, H₁⟩ := exists_isSecondFrame_of_isFirstOutput (G := G) hr hG L
  obtain ⟨a₂, ha₂, K₂, hK₂, H₂⟩ := exists_isLinkCentre_secondLink (G := G) hr hG L
  refine ⟨min a₁ a₂, by positivity, fun {K₁ ϑf} hK₁ hϑf ↦ ?_⟩
  obtain ⟨c, hc, K, hK, H₁⟩ := H₁ hK₁
  refine ⟨min (min c a₂) (min (a₂ / (2 * K₁ + 3 * K)) (ϑf / (K₂ * (2 * K₁ + 3 * K)))),
    by positivity, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Zr₂ Z Wp B₃ hr' h1 hn hD hmin ha₀ hBd hsm
    Cfl Cl e ϑ τ₀ t tΛ ς B 𝔄 y₃ A₀ k₃ v θ h₀ hZ hZ₂ hF hv hθ hϑ ht hτ₀ htΛ hϑς htς hτς
    htΛς hς
  simp only [le_min_iff] at hς
  have hq := (le_div_iff₀ (by positivity)).1 hς.2.1
  have hq' := (le_div_iff₀ (by positivity)).1 hς.2.2
  have hM := C.one_le_cast_M
  have hς₀ : 0 ≤ ς := ht.trans htς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hYY := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hD.enlargeSites_subset
  obtain ⟨F, hw⟩ := H₁ hCL hmT hD hmin.hasCollar ha₀ hBd (hsm.mono (min_le_left _ _)) hF hv hθ
    hϑ hτ₀ htΛ hϑς hτς htΛς hς.1.1
  obtain ⟨A, hAe, hA⟩ := (hF.isFirstFrame.mono_domain hD.subset_shrink).exists_form_base hYY
  have hsum : K₁ * (τ₀ + ς) + K * ς + K * (C.M * ς) + K * ς ≤ (2 * K₁ + 3 * K) * (C.M * ς) := by
    have h₁ : K₁ * (τ₀ + ς) ≤ K₁ * (C.M * ς + C.M * ς) := by gcongr; linarith
    have h₂ : K * ς ≤ K * (C.M * ς) := by gcongr
    linarith
  -- the field of the first link is regular with the constant `a^v_0`
  have hreg : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
      Z.field₃ ∈ regularFields
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔫.cubeTest.hG
        ν.a₀v :=
    Set.mem_of_eq_of_mem hZ.isRegularCentre.restrict_field
      (hmin.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
          hZ.isRegularCentre.isRegularData).1.1
  refine H₂ hCL hmT hr' h1 hn hD ht ((htς.trans hςM).trans hς.1.2) hZ ha₀
    (hsm.a₀v_le.trans (min_le_right _ _)) hreg hZ₂.isRegularCentre hAe hA F
      (fun x hx μ ↦ secondForm_eq_zero hx μ) hv.gauge_mem hw (by positivity) (by positivity)
        (by positivity) (by positivity) (hsum.trans (by linarith)) ?_
  calc _ ≤ K₂ * ((2 * K₁ + 3 * K) * (C.M * ς)) := by gcongr
    _ ≤ _ := by linarith

/-- **The conclusions at one pair** of Core `prop:second-configuration`. The maps of the
two links have already been evaluated. In particular `u₀` is the reference transformation
of the boxes, `e` the error of the first link and `h` the transformation of the second. -/
structure IsSecondOutput {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (Zr₂ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G) (Wp : Finset (Site C.size))
    (Cfl Cl e C₂₈ ϑcol ϑf ϑ cg : ℝ) (Cβ : ℝ → ℝ) (t τ₀ ς : ℝ) (B : FlowBase N C.toScales)
    (𝔄 : Form1 N C.size) (A : ℓ.ChainArguments N)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → GLN) (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) (u₀ : Site C.size → GLN)
    (y₃ : Form1 N C.size) (k₃ : Site C.size → GLN) (χ₂ : Site C.size → ℝ)
    (J : LinkArgument N C.toScales) (h : Site C.size → GLN) (𝒜 : Form1 N C.size)
    (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales) (υ : Site C.size → GLN)
    (y₂ : Form1 N C.size) (g₂ k₂ : Site C.size → GLN) : Prop where
  /-- The first configuration and its bound in `eq:first-configuration`. -/
  firstConfig : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃
  /-- The second configuration and its bound in `eq:second-configuration`. -/
  secondConfig : h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl e 𝔄 A J y₂ k₂
  /-- The support and estimates of (i)–(iii). -/
  source : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ ς J h
    (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v)
  /-- The representation in each box in (iv). -/
  frame : h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y)
    (expMul (C.spacing 0 : ℂ) y₃ B.config)
    (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A)
    A.config A.boxField A.cutReference θ u₀ k₃ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀)
    (C₂₈ * ς) (C₂₈ * (C.M * ς))
  /-- Admissibility of the input of the second link. -/
  linkArgument : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂)
      𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ τ₀ ϑ J
  /-- The conclusions of `lem:chain-link` at that input. -/
  chainLink : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂)
      𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr₂ χ₂ τ₀
        ϑ J 𝒜 E υ
  /-- The conclusions of `lem:collar-flow` for the second link. -/
  collarFlow : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ
      (SupportField.restrict _ Z.base) Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y₂ g₂
  /-- The first frame on the second domain. -/
  firstFrame : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z C₂₈ τ₀ ς B h₀ y₃ k₃
  /-- The norm estimate in (iv) on the reduced regions. -/
  unitNorm_le : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ x ∈ ℓ.reducedRegion P.toOperationParams X n,
    unitNorm (Z.base.toConfig.gauge v) (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) (C.spacing n)
      x ≤ C₂₈ * ς

end Label.AreSmallOld

namespace MinimiserConstants

/-- **The second configuration over a base, with the output of the first link** (Core,
`prop:first-configuration`, `prop:second-configuration`): the statement of `exists_isSecondConfig`
below, and for the same maps of the first link the properties `Label.AreSmallOld.IsFirstOutput`, with a
constant `K₁`, for every pair with the hypotheses `Label.AreSmallOld.IsFirstArgument`.  The second
field of the chain is formed in the frame of the first configuration, so that these properties are used
before the hypotheses `Label.AreSmallOld.IsSecondArgument` on the second field are known. -/
theorem exists_isSecondConfig_isFirstOutput {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ),
        200000 * (N * (C₂₈ * ϑ₄)) ≤ 1 ∧
        ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
          (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
        ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ Wp =
          ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport →
        ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (t tΛ : ℝ)
          (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
          (Zr Zr₂ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G), t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∀ χ₃ χ₂, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y) χ₃ →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
        ∃ y₁ g₁ 𝒜₁ E₁ υ₁ y₂ g₂ 𝒜₂ E₂ υ₂,
        ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n), ∃ v A₀ θ,
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCollarFlowMap
            𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (SupportField.restrict _ Z.base) Zr t y₁ g₁ ∧
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainLinkMap n
            ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
              (SupportField.restrict _ Z.base) Zr χ₃ 𝒜₁ E₁ υ₁ ∧
          h𝒳.IsFirstConfigMap hL 𝔫 Y
            (h𝒳.IsFirstAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁)
            (fun B 𝔄 H₃ ↦ y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 H₃))
            (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁) ∧
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ
              (SupportField.restrict _ Z.base) Zr₂ t y₂ g₂ ∧
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y₂)
              𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr₂ χ₂
                𝒜₂ E₂ υ₂ ∧
          ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ ∧
          IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
            (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ ∧
          h𝒳.IsSecondConfigMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y Y₂ z v A₀ θ
            (h𝒳.IsSecondAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y Y₂ z Zr Zr₂ Z ν hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
                (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄
                (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁))
            (fun B 𝔄 H₃ ↦ y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 H₃))
            (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁)
            (fun J ↦ y₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩) (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂) ∧
          (∀ (τ₀ ς : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size) (A : ℓ.ChainArguments N),
            h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
            (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
              ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
                (C.complexAverages A.config n) n b.1 b.2) →
            ∀ m, 0 ≤ m → h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ m →
            τ₀ + m + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ϑ₁ →
            ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
            h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr Z Wp Cfl Cl
              (6400 * B₈ * (C.M : ℝ) ^ p * ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B 𝔄 A h₀
                (y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 A.form₃))
                (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃) ∧
            h𝒳.IsNearOneOutside hL 𝔫 ν Y Y₂ Z Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε) (2 * |cg|) 𝔄 A.form₃ (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃)) ∧
          ∀ (τ₀ ς : ℝ) (B : FlowBase N C.toScales) (g₀ : Site C.size → GLN)
            (𝔄 A' y₃ : Form1 N C.size) (k₃ : Site C.size → GLN) (A : ℓ.ChainArguments N),
          y₃ = y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 A.form₃) →
          k₃ = h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃ →
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr₂ Z t τ₀ tΛ
            (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₀ 𝔄 A k₃ →
          C.M * ς ≤ ϑ₄ → ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
          ∀ (J : LinkArgument N C.toScales) (h : Site C.size → GLN),
          J = ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₂ v A₀ θ B g₀ A y₃ k₃ →
          h = ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v A k₃ →
          h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε)
            C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ
            (ℓ.referenceTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z A.config) y₃ k₃ χ₂ J h
            (𝒜₂ J) (E₂ J) (υ₂ J) (y₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩) (g₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩)
            (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂ J h) := by
  obtain ⟨a₁, ha₁, H₁⟩ := exists_isFirstOutput (G := G) hr hG L
  obtain ⟨a₂, ha₂, H₂⟩ := Label.AreSmallOld.exists_isSecondSource (G := G) hr hG L
  obtain ⟨a₃, ha₃, H₃⟩ := Label.AreSmallOld.exists_isSecondFrame_of_isFirstOutput (G := G) hr hG L
  obtain ⟨a₄, ha₄, H₄⟩ := Label.AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) hr hG L
  obtain ⟨a₅, ha₅, H₅⟩ := Label.AreSmallOld.exists_isFirstArgument_arguments (G := G) hr L
  obtain ⟨a₆, ha₆, H₆⟩ := Label.AreSmallOld.exists_fieldAverage_eq_complexAverages (G := G) hr L
  obtain ⟨a₇, ha₇, H₇⟩ := Label.AreSmallOld.exists_isSecondDefined (G := G) hr hG L
  refine ⟨min (min a₁ a₂) (min (min a₃ a₇) a₄), by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  -- without `a^v_0 ≤ a` there are no centres with small numbers
  by_cases haK : K.a₀v ≤ min (min a₁ a₂) (min (min a₃ a₇) a₄)
  swap
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    refine ⟨1, one_pos, 1 / (200000 * N), by positivity, 1, one_pos, 1, le_rfl, 1, le_rfl,
      1, le_rfl, le_of_eq (by field_simp), ?_⟩
    intro C 𝔫 _ _ _ _ n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp _ _ _ _ ε _ _ _ _ R t tΛ z Zr Zr₂ Z _ _ _ _
      hsm
    exact absurd (hν₀ ▸ hsm.a₀v_le) haK
  simp only [le_min_iff] at haK
  obtain ⟨ϑ₁, hϑ₁, c, hc₀, C₃, hC₃, K₁, hK₁, H₁⟩ := H₁ hK hMc haK.1.1 hν₀ hν₁ hδ hBd hc hfl hl hc₁₀
    hbox
  obtain ⟨c₂, hc₂, K₂, hK₂, H₂⟩ := H₂ hK₁
  obtain ⟨c₃, hc₃, K₃, hK₃, H₃⟩ := H₃ hK₁
  obtain ⟨c₄, hc₄, H₄⟩ := H₄ hK₁ hl.pos_f
  obtain ⟨c₇, hc₇, H₇⟩ := H₇ hK₁
  have hϑcol := hfl.pos
  have hϑl := hl.pos
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hC₂₈ : 1 ≤ max (max K₂ K₃) (24 * K₁) := le_max_of_le_left (le_max_of_le_left hK₂)
  have hC₂₈₀ := zero_lt_one.trans_le hC₂₈
  refine ⟨min (min (ϑ₁ / 2) (min ϑcol ϑ)) (min (min a₅ c₇) a₆), by positivity,
    min (min (min (ϑ₁ / 2) (ϑ / (2 * K₂))) (min (min c₂ (min c₃ c₇))
      (min (c₄ / 2) (1 / (6144 * K₁))))) (1 / (200000 * (N * max (max K₂ K₃) (24 * K₁)))),
    by positivity, c, hc₀, C₃, hC₃, max (max K₂ K₃) (24 * K₁), hC₂₈,
    K₁, hK₁, ?_, ?_⟩
  · calc _ ≤ 200000 * (N * (max (max K₂ K₃) (24 * K₁) *
          (1 / (200000 * (N * max (max K₂ K₃) (24 * K₁)))))) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hYp₂ ε hε h16 h5 h14 R t tΛ
    z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  have hYc₂ := hD.second.nonempty
  have hY₂ := hD.second.subset_of_nonempty_inter
  have hYY := hD.enlargeSites_subset
  have hsm' := hsm.toHasSmallPolydisc
  have hsm₂ := hsm'.mono ((min_le_left _ _).trans (min_le_right a₁ a₂))
  have hsm₃ := hsm'.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left a₃ a₇)))
  have hsm₇ := hsm'.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right a₃ a₇)))
  have hsm₄ := hsm'.mono ((min_le_right _ _).trans (min_le_right _ a₄))
  simp only [le_min_iff] at ht
  have hCL := h𝔫.L_eq
  have hmT := C.two_le_mT
  have hn1 : 1 ≤ n := by omega
  have ht₀ := hZ.nonneg
  have hM := C.one_le_cast_M
  have hB₈ := hc.one_le
  have hM7 : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hϑ₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  -- the maps of the two lemmata, the gauges of the boxes and the cut-off
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, h₀, hyg₁, hAE₁, hol₁, H₁⟩ := H₁ C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂
    Wp hn1 hD ε hε h16 h5 h14 R t z Zr Z (ht.1.1.trans (half_le_self hϑ₁.le)) hZ
      (hsm.bound_mul_radius_reference_le.trans ((min_le_left _ _).trans (min_le_left _ _))) χ₃ hχ₃
  obtain ⟨y₂, g₂, hyg₂⟩ := hfl.hasCollarFlow_secondSetting h𝔫 hMc h𝒳 hL h1 hn hYc₂ hY₂ t ht.1.2.1 _
    hZ₂.isReferenceField Zr₂ hZ₂.isReferenceCentre
  obtain ⟨𝒜₂, E₂, υ₂, hAE₂⟩ := hl.hasChainLink_secondSetting h𝔫 hMc h𝒳 hL h1 hn hYc₂ hY₂ t ht.1.2.2
    _ hZ₂.isReferenceField (hZ.chainStep_secondSetting_eq_one hYY) Zr₂ hZ₂.isReferenceCentre χ₂ hχ₂
  obtain ⟨v, A₀, hv⟩ := h𝒳.exists_isSecondBoxes hZ₂.exists_isBoxFrame h₀
  obtain ⟨θ, hθ⟩ := exists_isHoleCutoff C.toScales (P.oldOrder n)
    (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.one_le_eMc
  have hmin := hK.minimiserHyp_firstSetting h𝔫 hMc h𝒳 hL Y
  rw [← hν₀, ← hν₁] at hmin
  have ha₀ : 0 ≤ ν.a₀v := hν₀ ▸ K.a₀v_pos.le
  have hBd' : 0 ≤ Z.bound := hZ.bound_eq ▸ hBd
  have hle₁ : min (min (ϑ₁ / 2) (min ϑcol ϑ)) (min (min a₅ c₇) a₆) ≤ ϑ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self hϑ₁.le)
  have hle₂ : 2 * min (min (ϑ₁ / 2) (min ϑcol ϑ)) (min (min a₅ c₇) a₆) ≤ ϑ₁ := by
    linarith only [(min_le_left (min (ϑ₁ / 2) (min ϑcol ϑ)) (min (min a₅ c₇) a₆)).trans
      (min_le_left (ϑ₁ / 2) (min ϑcol ϑ))]
  -- the numbers of a pair, and the properties of its first configuration
  have key {τ₀ ς : ℝ} {B : FlowBase N C.toScales} {g₀ : Site C.size → GLN} {𝔄 A' : Form1 N C.size}
      {A : ℓ.ChainArguments N} (hA : h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr
        c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε
          (min (min (ϑ₁ / 2) (min ϑcol ϑ)) (min (min a₅ c₇) a₆)) B 𝔄 A' A)
      (hA₂ : h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr₂ Z t τ₀ tΛ
        (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₀ 𝔄 A
          (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃))
      (hς : C.M * ς ≤ ϑ₁ / 2) : 0 ≤ τ₀ ∧ 0 ≤ ς ∧ ς ≤ C.M * ς ∧
        t + τ₀ + tΛ + (C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤ ς ∧
        ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
          h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr Z Wp Cfl Cl
            (6400 * B₈ * (C.M : ℝ) ^ p * ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B 𝔄 A h₀
              (y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 A.form₃))
              (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃) := by
    obtain ⟨m₃, m₂, hm₃, hm₀, hm₂₀, -, hle⟩ := hA₂.exists_le
    have hτ₀ := hA.nonneg
    have hς₀ : 0 ≤ ς := by linarith
    have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
    exact ⟨hτ₀, hς₀, hςM, by linarith, fun p hp ↦ (H₁ τ₀ ς B 𝔄 A' A (hA.mono le_rfl hle₁) hA₂.cutReference_eq m₃
      hm₀ hm₃ (by linarith) (by linarith) p hp).1⟩
  refine ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, hyg₁, hAE₁, hol₁.mono fun _ _ _ h ↦
    h.mono le_rfl hle₁, hyg₂, hAE₂, hv, hθ, Label.AreSmallOld.isSecondConfigMap h1 hn hYc₂ hY₂ hYY
      hθ hv.gauge_mem hyg₂ hAE₂ hol₁ ?_, fun τ₀ ς B 𝔄 A' A hA hV m hm hm' hle hς ↦
        H₁ τ₀ ς B 𝔄 A' A (hA.mono le_rfl hle₁) hV m hm hm' hle (hς.trans hle₁), ?_⟩
  · -- the data of the second link at a pair
    rintro B g₀ 𝔄 A ⟨τ₀, ς, A', hA, hA₂, hς⟩
    simp only [le_min_iff] at hς
    obtain ⟨⟨⟨hς₁, hς₂⟩, ⟨hς₃, hς₄⟩, hς₅, hς₆⟩, -⟩ := hς
    rw [le_div_iff₀ (by positivity)] at hς₂
    obtain ⟨hτ₀, hς₀, hςM, hle, hF⟩ := key hA hA₂ hς₁
    have hF := hF 7 (.inl rfl)
    have hK₂ς := mul_le_mul_of_nonneg_right hK₂ (hς₀.trans hςM)
    exact ⟨⟨τ₀, A', A, rfl, hA.mono le_rfl hle₁⟩, ⟨τ₀, by linarith,
      (H₂ hCL hmT h1 hn hD hmin.hasCollar ha₀ hBd' hsm₂ hδ hβ₀
        hβ₁ hF hv hθ hZ₂.isReferenceField hA₂ hϑ₀ (by positivity) ht₀ hτ₀ htΛ hς₃).2.1.mono
          (by linarith)⟩, H₇ hCL hmT h1 hn hD hmin.hasCollar ha₀ hBd' hsm₇
            hZ.isReferenceField hF hv hθ hA.config_eq hϑ₀ ht₀ hτ₀ htΛ
              (by linarith) ht.2.1.2 (by linarith) (by linarith) hς₄.2⟩
  rintro τ₀ ς B g₀ 𝔄 A' y₃ k₃ A rfl rfl hA hA₂ hς p hp J h rfl rfl
  simp only [le_min_iff] at hς
  obtain ⟨⟨⟨hς₁, hς₂⟩, ⟨hς₃, hς₄, -⟩, hς₅, hς₆⟩, -⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hς₂
  obtain ⟨hτ₀, hς₀, hςM, hle, hF⟩ := key hA hA₂ hς₁
  -- the first configuration at the pair and at the centre
  have hF := hF p hp
  obtain ⟨hm, hA'⟩ := H₅ hCL h𝔫.r_eq ht₀ ht.2.1.1 hτ₀ hε.le hδ hZ hA hA₂.unitNorm_form_le
    (ϑ₂ := ϑ₁) (by linarith) hle₂
  have hF' := (H₁ τ₀ (2 * ς) _ _ 0 Z.arguments hA'
    (fun X hX hXY b hb ↦ (hZ₂.cutReference_eq X hX hXY b hb).trans ?_) τ₀ hτ₀ hm (by linarith)
      (by linarith) 7 (.inl rfl)).1
  · -- the numbers
    have hcen := H₄ hCL hmT h𝔫.r_eq h1 hn hD hmin ha₀ hBd' hsm₄
      hZ hZ₂ hF' hv hθ hϑ₀ ht₀ hτ₀ htΛ (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)
    obtain ⟨hsrc, hJ, hdata⟩ := H₂ hCL hmT h1 hn hD hmin.hasCollar ha₀ hBd' hsm₂
      hδ hβ₀ hβ₁ hF hv hθ hZ₂.isReferenceField hA₂ hϑ₀
        (by positivity) ht₀ hτ₀ htΛ hς₃
    obtain ⟨hfr, -⟩ := H₃ hCL hmT hD hmin.hasCollar ha₀ hBd' hsm₃
      hF hv hθ hϑ₀ hτ₀ htΛ (by linarith) (by linarith) (by linarith) hς₄
    have hK₂ς : K₂ * ς ≤ K₂ * (C.M * ς) := by gcongr
    have hMς := mul_le_mul_of_nonneg_right hK₂ (hς₀.trans hςM)
    have hJ' := hJ.mono (show K₂ * (C.M * ς) ≤ ϑ by linarith)
    have hlink := hAE₂.isChainLink τ₀ (by linarith) ϑ le_rfl _ hJ'
    refine {
      firstConfig := hF.isFirstConfig
      secondConfig := hF.isFirstConfig.isSecondConfig hYp₂ hYY hδ hfl.nonneg hl.nonneg
        (by positivity) hyg₂ hAE₂ hJ ?_ (by positivity) (by linarith) hcen hsrc.reference_mem
          hsrc.transform hdata
      source := hsrc.mono ((le_max_left _ _).trans (le_max_left _ _)) hς₀
      frame := hfr.mono ?_ ?_
      linkArgument := hJ'
      chainLink := hlink
      collarFlow := hyg₂.isCollarFlow τ₀ _ hlink.isFlowArgument
      firstFrame := (hF.isFirstFrame.mono_domain hD.subset_shrink).mono ?_ hς₀ hτ₀
      unitNorm_le := fun X hX hXY x hx ↦ ?_ }
    · linarith
    · gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (by linarith : K₁ ≤ 24 * K₁).trans (le_max_right _ _)
    · have hsum : K₁ * ς + τ₀ + tΛ ≤ 3 * (K₁ * ς) := by
        have := mul_le_mul_of_nonneg_right hK₁ hς₀
        linarith
      have hK₁ς : K₁ * ς ≤ 1 / 6144 := by
        have := (le_div_iff₀ (by positivity)).1 hς₆
        have := mul_le_mul_of_nonneg_left hςM (zero_le_one.trans hK₁)
        linarith
      refine ((hF.isFirstFrame.mono_domain hD.subset_shrink).unitNorm_secondForm_le
        hF.isFlowBase.isBaseRep hv hD.second_subset_first (by positivity) hτ₀ (by linarith) hX hXY
          hx).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hς₀)
      linarith
  · -- the averages of the reference field are the holomorphic ones
    have hav : fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base =
        fieldAverage C.toScales hr n ℓ.ord_le Z.base := by rw [h𝔫.cubeTest_eq]; rfl
    refine CubeTestParams.boxPairReference_apply_congr
      ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) (fun d hd ↦ ?_)
      ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl hb)
    rw [hav]
    have hreg : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩
        (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base ∈ regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔫.cubeTest.hG t :=
      restrict_mem_regularFields_of_subset (LocalisedSetting.Y_subset_X
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)))
          hZ.isReferenceField.mem_regularFields
    exact H₆ hCL h𝒳 hL (Y := Y) (hG := 𝔫.cubeTest.hG) (t := t) (U := Z.base) ht₀ ht.2.2 hreg X hX
      (CubeGrid.unionSites_subset_unionSites.1 ((CubeGrid.unionSites_mono hXY).trans
        (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hYY))) d (mem_sdiff.1 hd).1

/-- **The second configuration over a base** (Core, `prop:second-configuration`): there is `a > 0`,
depending on `G`, `r` and `L` only, with the following property.  Let `K` be numbers of
`thm:minimiser`, and take numbers of `prop:free-data`, `prop:box-pair`, `lem:collar-flow` and
`lem:chain-link` for them.  There are `ϑ₁, ϑ₄, c > 0` and `C'₃, C₂₈ ≥ 1`, with `ϑ₄` so small that
`C₂₈ϑ₄ ≤ 1/(200000 N)`, with the following property.

Let `h ≥ 1` and let `Y₂`, `Y₃` be domains of `𝐃_n` which contain the components which they meet,
with `Y₂^∼ ⊆ Y₃` (`Label.AreConfigDomains`).  Let `ε > 0` with `eq:box-general-smallness` and
`C₂₄M⁷ε ≤ c₁₄`.  Let `U` be a reference field as in `Label.AreSmallOld.IsFirstCentre` and
`Label.AreSmallOld.IsSecondCentre` (the hypotheses (a) and (b) on it), with a constant `t ≤ ϑ₁`, at
centres whose numbers `a^v_0`, `ρ` and `B₆ρ` are at most `a`
(`Label.ChainCentre.HasSmallNumbers`; the Core has chosen `a^v_0` and the radius `ρ` small before,
and this is where we use it).  Then for all cut-offs `χ₃`, `χ₂` there are
the maps `𝔶`, `g` of `lem:collar-flow` and `𝒜`, `E`, `υ` of `lem:chain-link` for the two links, the
transformations `h₀₃` of the boxes, the gauges `v`, `A₀` of `U` in the boxes, which are the given
ones up to constants, and the function `θ_∂`, all chosen before the pair, such that for every pair
with the hypotheses `Label.AreSmallOld.IsFirstArgument` and `Label.AreSmallOld.IsSecondArgument` at
a number `ς`, the number `eq:second-smallness`, with `Mς ≤ ϑ₄`:

* the first configuration is defined and `eq:first-configuration` holds; its field `𝔶₃` and its
  transformation `k₃` are holomorphic in the parameters on which `W₀`, `𝔄` and `𝐇₃` depend
  holomorphically, and have values in `𝔤` and in `G` for real data
  (`Label.AreSmallOld.IsFirstConfigMap`, for the last sentence of the proposition);
* the second configuration is defined and `eq:second-configuration` holds, with the field and the
  transformation of the two lemmata at the data `Label.secondPairArgument` (for the field
  `𝔄 = 𝔶₃`, the form `𝐇'₂` and the form `𝒜°` and the function `E°`) and with
  `h = Label.secondPairTransform`;
* `𝒜°`, `E°` and `h = eh₀` have the properties (i)–(iii) with the constant `C₂₈`; the transformation
  `h₀` is formed with `h₀₃` and `v`, and does not depend on the pair;
* the properties (iv) hold: those of `Label.AreSmallOld.IsSecondFrame`, among them
  `W₃^v = e^{ia₀𝔞}` on the bonds of a box, and `a_n‖𝔞‖ + a_n²‖∇_{U^v}𝔞‖ ≤ C₂₈ς` at the sites of
  `𝒵'' ∩ X` for the components `X` in `Y₂`; the other two clauses of (iv),
  `(e^{ia₀𝒜°}W₃)^v = e^{ia₀(1 - θ_∂)𝔞}` on the bonds of a box and `h = h₀ = v` on `𝒵''`, follow from
  the definitions of `𝒜°`, `h` and `h₀`
  (`Label.AreSmallOld.IsSecondFrame.gauge_expMul_innerForm_eq`, `Label.secondTransform_of_mem`,
  `Label.AreSmallOld.secondReference_of_mem`);
* the data of the second link satisfy the hypotheses of `lem:chain-link`, so that the second link
  has the conclusions of the two lemmata (`LocalisedSetting.IsChainLink`,
  `LocalisedSetting.IsCollarFlow` for the field `𝔶₂`), and the first configuration has the frame
  `Label.AreSmallOld.IsFirstFrame`.  The Core uses these facts in the proofs of
  `prop:third-configuration` and `lem:second-pair-frame`.

The form `𝔞 = Label.secondForm` is `0` off the boxes of the components in `Y₂`.  So
`𝒜° = -θ_∂Ad_v⁻¹𝔞` is `0` there for the function `θ_∂` around all of `𝒲₂`, and it does not matter
that `𝒲₂` has parts outside `Y₂`.

The last sentence of the proposition is `Label.AreSmallOld.IsSecondConfigMap`: `𝔞`, `𝒜°`, `E°`,
`h`, `𝔶₂` and `k₂` are holomorphic in the parameters on which `W₀`, `𝔄`, `𝐇₃` and
`𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` depend holomorphically, and for real data the values of the forms are in `𝔤` and
those of the transformations in `G`. -/
theorem exists_isSecondConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        200000 * (N * (C₂₈ * ϑ₄)) ≤ 1 ∧
        ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
          (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
        ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ Wp =
          ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport →
        ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (t tΛ : ℝ)
          (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
          (Zr Zr₂ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G), t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∀ χ₃ χ₂, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y) χ₃ →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
        ∃ y₁ g₁ 𝒜₁ E₁ υ₁ y₂ g₂ 𝒜₂ E₂ υ₂,
        ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n), ∃ v A₀ θ,
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCollarFlowMap
            𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (SupportField.restrict _ Z.base) Zr t y₁ g₁ ∧
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainLinkMap n
            ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
              (SupportField.restrict _ Z.base) Zr χ₃ 𝒜₁ E₁ υ₁ ∧
          h𝒳.IsFirstConfigMap hL 𝔫 Y
            (h𝒳.IsFirstAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁)
            (fun B 𝔄 H₃ ↦ y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 H₃))
            (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁) ∧
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlowMap 𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ
              (SupportField.restrict _ Z.base) Zr₂ t y₂ g₂ ∧
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y₂)
              𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr₂ χ₂
                𝒜₂ E₂ υ₂ ∧
          ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ ∧
          IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
            (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ ∧
          h𝒳.IsSecondConfigMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y Y₂ z v A₀ θ
            (h𝒳.IsSecondAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y Y₂ z Zr Zr₂ Z ν hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t tΛ ε ϑ₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
                (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄
                (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁))
            (fun B 𝔄 H₃ ↦ y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 H₃))
            (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁)
            (fun J ↦ y₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩) (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂) ∧
          ∀ (τ₀ ς : ℝ) (B : FlowBase N C.toScales) (g₀ : Site C.size → GLN)
            (𝔄 A' y₃ : Form1 N C.size) (k₃ : Site C.size → GLN) (A : ℓ.ChainArguments N),
          y₃ = y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 A.form₃) →
          k₃ = h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁ B 𝔄 A.form₃ →
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr₂ Z t τ₀ tΛ
            (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₀ 𝔄 A k₃ →
          C.M * ς ≤ ϑ₄ → ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
          ∀ (J : LinkArgument N C.toScales) (h : Site C.size → GLN),
          J = ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₂ v A₀ θ B g₀ A y₃ k₃ →
          h = ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v A k₃ →
          h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ p * ε)
            C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ
            (ℓ.referenceTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z A.config) y₃ k₃ χ₂ J h
            (𝒜₂ J) (E₂ J) (υ₂ J) (y₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩) (g₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩)
            (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂ J h) := by
  obtain ⟨a, ha, H⟩ := exists_isSecondConfig_isFirstOutput (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, K₁, -, hN, H⟩ :=
    H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  refine ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC₂₈, hN, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hYp₂ ε hε h16 h5 h14 R t tΛ
    z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, h₉⟩ :=
    H C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hYp₂ ε hε h16 h5 h14 R t tΛ
      z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  exact ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end MinimiserConstants

end CoreLean.WilsonLoop
