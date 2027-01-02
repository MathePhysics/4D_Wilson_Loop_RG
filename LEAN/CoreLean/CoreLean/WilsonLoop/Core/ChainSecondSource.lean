module

public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainSecondOuter

/-!
# The data of the second link at a pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`: from
what the second link uses of the first configuration, of `prop:box-pair` and of the gauges of the
reference field in the boxes, all with constants which are multiples of one number `ς`, we obtain
the conclusions (i)–(iii) of the proposition, the hypotheses of `lem:chain-link`, and the form
`h𝖥h⁻¹` of the data of the second configuration.

## Main definitions

* `Label.AreSmallOld.IsFirstOutput`: what the second link uses of the first one.
* `Label.secondPairArgument`, `Label.secondPairTransform`: the data and the transformation `h` of
  the second link at a pair.

## Main statements

* `Label.AreSmallOld.exists_isSecondFrame_of_isFirstOutput`: the frame of the second link and
  `h = eh₀`.
* `Label.AreSmallOld.exists_isSecondSource`: (i)–(iii), the hypotheses of `lem:chain-link`, and the
  form of the data.

## References

* Core, `prop:second-configuration` and its proof, `prop:first-configuration`, `prop:box-pair`,
  `lem:chain-link`, `eq:second-objects`, `eq:second-smallness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (ℓ P 𝒳) in
/-- **The transformation `h` of the second link at a pair** (Core, `prop:second-configuration`): `v`
on `𝒵''` and `u₀[𝐔]k₃` elsewhere. -/
def secondPairTransform (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (v : Site C.size → GLN)
    (A : ℓ.ChainArguments N) (k₃ : Site C.size → GLN) : Site C.size → GLN :=
  ℓ.secondTransform P.toOperationParams 𝒳 (ℓ.referenceTransform P 𝒳 𝔫 R s z A.config) k₃ v

variable (ℓ P 𝒳) in
/-- **The data of the second link at a pair** (Core, `prop:second-configuration`): the base `W₀`
with its transformation `g₂` for the refinement, the field `𝔶₃` of the first configuration, the form
`𝒜° = -θ_∂ Ad_v⁻¹𝔞`, for the form `𝔞` of `W₃^v = e^{ia₀𝔞}` and the gauges `v`, `A₀` of the
reference field in the boxes, the form `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`, and the function `E°`. -/
def secondPairArgument (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (v : Site C.size → GLN) (A₀ : Form1 N C.size) (θ : Site C.size → ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → GLN) (A : ℓ.ChainArguments N) (y₃ : Form1 N C.size)
    (k₃ : Site C.size → GLN) : LinkArgument N C.toScales :=
  ℓ.secondLinkArgument P.toOperationParams 𝒳 ⟨B.config, B.form, g₂⟩ y₃ A.form₂
    (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) θ (ℓ.referenceTransform P 𝒳 𝔫 R s z A.config) k₃ v
      A.cutReference A.config

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ν : FlowNumbers)
  (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
  (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr : MinimiserCentre G C.toScales)
  (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- **What the second link uses of the first one** (Core, the proof of `prop:second-configuration`),
with the constant `K` of the frame, the constant `τ₀` of the base, the bound `ϑ` of
`prop:box-pair` and the number `ς`: `eq:first-configuration` with the field `𝔶₃` and the
transformation `k₃`, the frame of the first configuration in the cubes of `Y₃` which touch no cube
outside `Y₃`, the base for the first link and the distance of its transformation from `1`, the
averages of `𝐔` in the components and the fields of the boxes, which are defined, in the boxes of
the components in `Y₃` the conclusion of `prop:box-pair` and the fields `V^r_Λ[𝐔]` of the pair,
and in those of the components in `Y₂` the reference data `V₀[𝐔]`. -/
structure IsFirstOutput (Wp : Finset (Site C.size)) (Cfl Cl e K ϑ τ₀ ς : ℝ)
    (B : FlowBase N C.toScales) (𝔄 : Form1 N C.size) (A : ℓ.ChainArguments N)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (y₃ : Form1 N C.size) (k₃ : Site C.size → GLN) : Prop where
  /-- The transformations of the boxes are `1` outside the boxes. -/
  transform_eq_one : ∀ X ∈ 𝒳, X ⊆ Y → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
    (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1
  isFirstConfig : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃
  isFirstFrame : h𝒳.IsFirstFrame hL 𝔫 ν Y (Cubes.shrink 1 Y) Z K τ₀ ς B h₀ y₃ k₃
  /-- At the points of the determining set outside the components `k₃` is as close to `1` as the source of the link on the block is small (Core, `lem:kept-anchors`(ii)). -/
  norm_sub_one_le : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳), bc (𝔖₃).D'.toDomSeq x = x → (∀ X ∈ 𝒳, x ∉ (C.pi n ℓ.ord_le).unionSites X) →
    ∀ m : ℝ, (∀ w ∈ (𝔖₃).Y, bc (𝔖₃).D'.toDomSeq w = x → h𝒳.firstBound hL 𝔫 ν Y Z Cfl Cl e 𝔄 A.form₃ w ≤ m) → K * m ≤ 1 → k₃ x ∈ G.complexified ∧ ‖(k₃ x : Mat) - 1‖ ≤ K * m
  isFlowBase : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B
  norm_gauge_sub_one_le : ∀ x ∈ (𝔖₃).Y, ‖(B.gauge x : Mat) - 1‖ ≤ K * ς
  areBoxFieldsDefined : ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R s Y z A.config
  boxPair : ∀ X (hX : X ∈ 𝒳), X ⊆ Y → (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X)
    (C.complexAverages A.config n) ϑ
  boxField_eq : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
    ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) b.1 b.2
  cutReference_eq : ∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
    ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2

end Defs

omit [CompactSpace G.carrier] [NeZero N] in
/-- The frame of the second link with larger constants. -/
theorem IsSecondFrame.mono {P : OperationParams} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G}
    {hL : 28 ≤ C.L} {Y : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ : Finset (Site C.size)}
    {W c₃ U : Config N C.size} {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {θ : Site C.size → ℝ} {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝔞 : Form1 N C.size} {t δ t' δ' : ℝ}
    (F : h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ) (ht : t ≤ t') (hδ : δ ≤ δ') :
    h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t' δ' :=
  { F with isFirstConfigInBox := fun X hX hXY ↦ (F.isFirstConfigInBox X hX hXY).mono ht hδ }

/-- **The frame of the second link and the factor `e`** (Core, the proof of
`prop:second-configuration`), in terms of the number `ς`: there is `a > 0`, depending on `G`, `r`
and `L` only, and for `K₁ ≥ 1` there are `c > 0` and `K ≥ 1`, depending on `K₁` too, such that, if
`a^v_0` and the polydisc of the first link are small in terms of `a`, the first link has the
properties `IsFirstOutput` with the constant `K₁`, the bound `ϑ` of `prop:box-pair` and the
constants `τ₀` and `t_Λ` are at most `ς`, and `Mς ≤ c`, then the frame holds with `a_n‖𝔞‖ ≤ Kς` and
`‖u₀[𝐔]k₃v⁻¹ - 1‖ ≤ KMς`, and `h = eh₀` on `Y₂` with `‖e - 1‖ ≤ Kς`. -/
theorem exists_isSecondFrame_of_isFirstOutput {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) : ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ →
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {Cfl Cl e ϑ τ₀ β tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A₀ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ β tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → ϑ ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y)
        (expMul (C.spacing 0 : ℂ) y₃ B.config)
        (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A) A.config
        A.boxField A.cutReference θ (ℓ.referenceTransform P 𝒳 𝔫 R s z A.config) k₃ v
        (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) (K * ς) (K * (C.M * ς)) ∧
      ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
        ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ K * ς ∧
        ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃ x = w * h𝒳.secondReference
          𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v x := by
  obtain ⟨c, hc, K₅, hK₅, H⟩ := exists_isSecondFrame (G := G) hr hG L
  refine ⟨c, hc, fun {K₁} hK₁ ↦ ⟨min c (min (c / (K₁ + 3)) (1 / (K₁ * (1 + K₁)))), by positivity,
    4 * (K₁ + 3) ^ 2 * K₅, by nlinarith, ?_⟩⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z Wp hD hcol ha₀ hBd hsm Cfl Cl e ϑ
    τ₀ β tΛ ς B 𝔄 y₃ A₀ A k₃ v θ h₀ hF hv hθ hϑ hτ₀ ht hϑς hτς htς hς
  simp only [le_min_iff] at hς
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hς₀ : 0 ≤ ς := hϑ.trans hϑς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hK₀ : 0 < K₁ := by linarith
  have h₁ := (le_div_iff₀ (by positivity)).1 hς.2.1
  have h₂ := (le_div_iff₀ (by positivity)).1 (hςM.trans hς.2.2)
  have hsum : C.M * (ϑ + K₁ * ς + τ₀ + tΛ) ≤ (K₁ + 3) * (C.M * ς) := by
    calc _ ≤ C.M * (ς + K₁ * ς + ς + ς) := by gcongr
      _ = _ := by ring
  have hK : K₁ + 3 ≤ (K₁ + 3) ^ 2 * K₅ := by nlinarith [sq_nonneg (K₁ + 3)]
  have hY := hD.second.subset_of_nonempty_inter
  have hY₂ := hD.enlargeSites_subset
  have hYY := hD.second_subset_first
  have hfr := hF.isFirstFrame.mono_domain hD.subset_shrink
  have hbox := fun X (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) ↦ hF.boxPair X hX (hXY.trans hYY)
  refine ⟨(H hCL hmT hD hcol ha₀ hBd hsm hF.isFirstConfig hfr hF.isFlowBase hbox
    (fun X hX hXY ↦ hF.boxField_eq X hX (hXY.trans hYY)) hF.cutReference_eq hv hθ hK₀.le hς₀ hτ₀
      hϑ ht (hsum.trans (by linarith))).mono ?_ ?_, fun x hx ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_right hK hς₀
    linarith
  · have h₃ := mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hK₅)
    have h₄ : 0 ≤ (K₁ + 3) * K₅ * (C.M * ς) := by positivity
    have h₅ : (K₁ + 3) * ((K₁ + 3) * K₅ * (C.M * ς)) = (K₁ + 3) ^ 2 * K₅ * (C.M * ς) := by ring
    nlinarith
  · have hγ := hF.norm_gauge_sub_one_le x (mem_inter.2
      ⟨hY₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩)
    obtain ⟨w, hw, hwn, hwe⟩ := hfr.exists_secondTransform_eq hY (R := R) (s₀ := s)
      (z := z) (U := A.config) hbox hϑ v hx hγ (by linarith)
    refine ⟨w, hw, hwn.trans ?_, hwe⟩
    have h₃ : (K₁ + 3) ^ 2 ≤ (K₁ + 3) ^ 2 * K₅ := le_mul_of_one_le_right (by positivity) hK₅
    have h₄ := mul_le_mul_of_nonneg_right h₃ hς₀
    nlinarith [mul_nonneg hK₀.le hς₀, mul_nonneg (sq_nonneg K₁) hς₀]

section First

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {K τ₀ s : ℝ} {B : FlowBase N C.toScales} {y₃ : Form1 N C.size}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The configuration `W₃ = e^{ia₀𝔶₃}W₀` before the second link is a small move of the reference
field on `Y₂ ∩ (W' ∪ 𝒵)`** (Core, the proof of `prop:second-configuration`), in the units of the new
sequence. -/
theorem IsFirstFrame.exists_form_base (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y) :
    ∃ A : Form1 N C.size, EqOnBondsIn
        ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
        (expMul (C.spacing 0 : ℂ) y₃ B.config) (expMul (C.spacing 0 : ℂ) A Z.base.toConfig) ∧
      ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC ∧
        (h𝒳.chainNewSeq hL).spacingAt b.2 * ‖A b.1 b.2‖ ≤ K * (τ₀ + s) := by
  obtain ⟨A, hA, hAe, hAb⟩ := hK.exists_form
  have hTY : (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) ⊆
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    inter_subset_inter_right hY
  have hYX := hTY.trans (LocalisedSetting.Y_subset_X _)
  exact ⟨A, (hAe.mono hYX).trans
    (((SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1).mono hYX).expMul _ _),
    fun b hb ↦ ⟨hA b (bondsIn_mono hYX hb),
      (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le b.1).trans
        (hAb b.2 (hTY (mem_bondsIn.1 hb).1)).1⟩⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- `n_{𝔶₃}(x) ≤ K s` in the norms of the second link, for the constant of the frame of the first
configuration. -/
theorem IsFirstFrame.weightedUnitNorm_le (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (hδ : 0 ≤ ν.rate) (hKs : 0 ≤ K * s) (x : Site C.size) :
    (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig y₃ x ≤ K * s :=
  LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ hKs (fun y hy ↦
    (unitNorm_secondSetting_le hY₂ y₃ hy).trans
      (hK.unitNorm_le y (mem_inter.2 ⟨hY₂ (mem_inter.1 (mem_inter.1 hy).1).1, mem_inter.2
        ⟨secondSetting_X_subset_firstSetting_X hY₂ (mem_inter.1 hy).1,
          siteNbhd_mono (secondSetting_Y_subset_firstSetting_Y hY₂) le_rfl (mem_inter.1 hy).2⟩⟩))) x

/-- **The gauged moves at the boundary bonds of the second link** (Core, the proof of
`prop:second-configuration`, "Outer bonds"), with the frame of the first configuration: there is
`ρ > 0`, depending on `G` and `L` only, such that `𝒢(𝐇₂; c₃) = 𝒢(𝐇'₂; W₃)^{k₃}` on the blocks of a
boundary bond, `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`, if the constants of the reference field and of the frame and
`n^∂_{𝐇'₂}` are at most `ρ`. -/
theorem exists_gaugedMove_firstConfig_eq (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G},
      1 ≤ P.oldOrder n → P.oldOrder n < n → Y₂.Nonempty →
      (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y →
      Cubes.IsUnionOfComponents 𝒳 Y₂ →
      ∀ {K τ₀ s t γ : ℝ} {B : FlowBase N C.toScales} {y₃ H₂ : Form1 N C.size}
        {k₃ : Site C.size → GLN} {c₃ : Config N C.size}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃ →
      IsReferenceField (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
        𝔫.cubeTest.hG t (SupportField.restrict _ Z.base) → t ≤ ρ → K * (τ₀ + s) ≤ ρ →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
        ‖(B.gauge x : Mat) - 1‖ ≤ γ) →
      K * (s + γ) ≤ 1 / 4 →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) c₃
        ((expMul (C.spacing 0 : ℂ) y₃ B.config).gauge k₃) →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y,
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).unitNormOn
          ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).boundarySites
            n ((C.pi n ℓ.ord_le).unionSites Y₂)) ν.rate ((SupportField.restrict (h𝒳.secondSetting
              𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig
                (AdF1 (fun x ↦ (k₃ x)⁻¹) H₂) x ≤ ρ) →
      ∀ {i : ℕ} {hi : i ≤ C.k},
        ∀ b ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).boundaryBonds n ((C.pi n ℓ.ord_le).unionSites Y₂) i hi,
        b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂) →
        EqOnBondsIn (C.bondCells hi b) ((h𝒳.chainOldSeq hL).gaugedMove H₂ c₃)
          (((h𝒳.chainOldSeq hL).gaugedMove (AdF1 (fun x ↦ (k₃ x)⁻¹) H₂)
            (expMul (C.spacing 0 : ℂ) y₃ B.config)).gauge k₃) := by
  obtain ⟨ρ, hρ, H⟩ := exists_gaugedMove_eq_gauge_of_mem_boundaryBonds G L
  refine ⟨ρ, hρ, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z h1 hn hYc hYY hY K τ₀ s t γ B y₃ H₂ k₃ c₃ h₀ hK hU ht hq hγ
    hs hc₃ hm i hi b hb hbY
  obtain ⟨A, hAe, hA⟩ := hK.exists_form_base hYY
  refine H hCL 𝔫.one_le_eMc h1 hn hYc hY hU ht (fun b hb ↦ ⟨(hA b hb).1, ?_⟩)
    (fun x hx X ↦ (hK.norm_Ad_le hx (hγ x hx) hs X).1) hc₃ (hAe.trans ?_) hm b hb hbY
  · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((hA b hb).2.trans hq)
    exact DomainSeq.spacingAt_le_of_Ω_subset (fun i ↦ chainOldΩ_subset_chainNewΩ i) _
  · exact ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1).mono
      (inter_subset_inter ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
        (union_subset_union_left ℓ.linkSupport_subset_supportPlus))).symm.expMul _ _

end First

/-- **The data of the second link at a pair** (Core, the proof of `prop:second-configuration`,
"Outer bonds", "The transformation, the field, and the function", "The form of the data" and "The
hypotheses of Lemma `lem:chain-link`"), in terms of the number `ς`: there is `a > 0`, depending on
`G`, `r` and `L` only, and for `K₁ ≥ 1` there are `c > 0` and `K ≥ 1`, depending on `K₁` too, with
the following property.  Let `a^v_0` and the polydisc of the first link be small in terms of `a`,
let the hypotheses of the proposition on the reference field and on the pair hold
(`IsReferenceField`, `IsSecondArgument`), let the first link have the properties `IsFirstOutput`
with the constant `K₁`, let `v`, `A₀` be gauges of the reference field in the boxes, and `Mς ≤ c`.
Then

* `𝒜°`, `E°` and `h = eh₀` have the properties (i)–(iii) of the proposition with the constant `K`;
* the data of the second link satisfy the hypotheses of `lem:chain-link` with the constant `KMς`;
* the data of the second configuration are `h𝖥h⁻¹`, `𝖥` the data `eq:link-data`. -/
theorem exists_isSecondSource {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ),
      ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      0 ≤ ν.rate → 0 ≤ ν.βd → ν.βd ≤ 1 →
      ∀ {Cfl Cl e ϑ τ₀ t tΛ e₃ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A₀ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v g₂ : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      IsReferenceField (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
        𝔫.cubeTest.hG t (SupportField.restrict _ Z.base) →
      h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₂ 𝔄 A k₃ →
      0 ≤ ϑ → 0 ≤ e₃ → 0 ≤ t → 0 ≤ τ₀ → 0 ≤ tΛ → C.M * ς ≤ c →
      h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς (ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A y₃ k₃)
        (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
        (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v) ∧
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkArgument n
        ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ τ₀
          (K * (C.M * ς)) (ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A y₃ k₃) ∧
      ∀ i hi, ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi,
        b ∈ C.bondsWithin i hi
          (((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport) →
        outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData
            (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂
              (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A)
                i b.1 b.2 =
          ((h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).linkData n
            ((C.pi n ℓ.ord_le).unionSites Y₂)
              (ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A y₃ k₃)).transform
                (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃) i b.1 b.2 := by
  obtain ⟨a, ha', Hframe⟩ := exists_isSecondFrame_of_isFirstOutput (G := G) hr hG L
  obtain ⟨c₂, hc₂, K₂, hK₂, Hexp⟩ := IsSecondFrame.exists_secondExponent hG L
  obtain ⟨ρ, hρ, Hout⟩ := exists_gaugedMove_firstConfig_eq G L
  refine ⟨a, ha', fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K, hK, Hframe⟩ := Hframe hK₁
  have hK₀ : 0 < K₁ := by linarith
  refine ⟨min (min c₁ (c₂ / K)) (min (min ρ (ρ / (2 * K₁)))
    (min (1 / (4 * K₁ * (1 + K₁))) (1 / (2048 * (K₁ + 2))))), by positivity,
    2600 * (K₁ + 3) + K₂ * K + K, by nlinarith, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Zr₂ Z Wp h1 hn hD hcol ha₀ hBd hsm
    hδ hβ₀ hβ₁ Cfl Cl e ϑ τ₀ t tΛ e₃ ς B 𝔄 y₃ A₀ A k₃ v g₂ θ h₀ hF hv hθ hU hA hϑ he₃ ht hτ₀
    htΛ hς
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₂⟩, ⟨hς₃, hς₄⟩, hς₅, hς₆⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hς₂ hς₄ hς₅ hς₆
  have hYc := hD.second.nonempty
  have hY := hD.second.subset_of_nonempty_inter
  have hY₂ := hD.enlargeSites_subset
  obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, hm₂, hle⟩ := hA.exists_le
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  have hTY : (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) ⊆
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    inter_subset_inter_right hYY
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hMς : 0 ≤ C.M * ς := hς₀.trans hςM
  obtain ⟨Fr, htr⟩ := Hframe hCL hmT hD hcol ha₀ hBd hsm hF hv hθ hϑ hτ₀
    htΛ (by linarith) (by linarith) (by linarith) hς₁
  have hKς : K * ς ≤ K * (C.M * ς) := mul_le_mul_of_nonneg_left hςM (by linarith)
  have hexp {i : ℕ} {hi : i ≤ C.k} := Hexp hCL hmT 𝔫.one_le_eMc h1 hn hYc hY hY₂ Fr
    (by positivity) (by linarith) (by positivity) (by linarith) (i := i) (hi := hi)
  have hfr := hF.isFirstFrame.mono_domain hD.subset_shrink
  have h𝔞 (x) (hx : ∀ X ∈ 𝒳, X ⊆ Y₂ → x ∉ ℓ.treatedBox P.toOperationParams X) :=
    secondForm_eq_zero (v := v) (y₃ := y₃) (S₀ := B.form) (A := A₀) hx
  -- (i)
  have hsum : K₁ * ς + τ₀ + tΛ ≤ (K₁ + 2) * ς := by linarith
  have hsum₀ : 0 ≤ K₁ * ς + τ₀ + tΛ := by positivity
  obtain ⟨hin₀, hin⟩ := hfr.innerForm_le hF.isFlowBase.isBaseRep hv hθ hY₂ hβ₀ hβ₁ (by positivity)
    hτ₀ htΛ (by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hςM (by positivity : 0 ≤ K₁ + 2)
      linarith)
  have hratio {i : ℕ} (hi : i ≤ n) : 0 ≤ C.spacing i / C.spacing n ∧
      C.spacing i / C.spacing n ≤ 1 :=
    ⟨(div_pos (C.spacing_pos i) (C.spacing_pos n)).le,
      (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hi)⟩
  have hin' : 1300 * (K₁ * ς + τ₀ + tΛ) ≤ 1300 * ((K₁ + 2) * ς) := by linarith
  have hwy := hfr.weightedUnitNorm_le hY₂ hδ (by positivity)
  have hwi := LocalisedSetting.weightedUnitNorm_le_of_unitNorm_le hδ
    (by positivity : 0 ≤ 1300 * ((K₁ + 2) * ς)) fun y hy ↦
      (hin y hy).1.trans ((mul_le_of_le_one_right (by positivity) (hratio hn.le).2).trans hin')
  have hq : K₁ * (τ₀ + ς) ≤ ρ := by
    have h₁ : K₁ * (τ₀ + ς) ≤ K₁ * (C.M * ς + C.M * ς) := by gcongr; linarith
    linarith
  have houter {i : ℕ} {hi : i ≤ C.k} := Hout hCL h1 hn hYc hYY hY (H₂ := A.form₂) hfr hU
    (by linarith) hq (fun x hx ↦ hF.norm_gauge_sub_one_le x (hTY hx)) (by
      have := mul_le_mul_of_nonneg_left hςM (by positivity : 0 ≤ 4 * K₁ * (1 + K₁))
      linarith) (fun b hb ↦ hF.isFirstConfig.eq_gauge b (bondsIn_mono hTY hb))
    (fun x hx ↦ (hm₂ x hx).trans (by linarith)) (i := i) (hi := hi)
  -- the numbers of the link
  have hKK : 0 < K₂ * K := by positivity
  have hsM : (1302 * K₁ + 2607 + K) * ς ≤ (1302 * K₁ + 2607 + K) * (C.M * ς) :=
    mul_le_mul_of_nonneg_left hςM (by positivity)
  have hrest : 0 ≤ (1298 * K₁ + 5193) * (C.M * ς) := by positivity
  -- the fields on the bonds
  have hbond (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).X) : C.spacing 0 * (‖B.form b.1 b.2‖ + ‖y₃ b.1 b.2‖ +
        ‖innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) b.1 b.2‖ +
          ‖AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂ b.1 b.2‖) ≤ (K₁ + 5 + K) * ς := by
    have ha := C.spacing_pos 0
    have h₁ := hA.norm_le b hb
    have hbX : b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).X :=
      bondsIn_mono (secondSetting_X_subset_firstSetting_X hY₂) hb
    have n₁ : 0 ≤ C.spacing 0 * ‖B.form b.1 b.2‖ := by positivity
    have n₂ : 0 ≤ C.spacing 0 * ‖𝔄 b.1 b.2‖ := by positivity
    have n₃ : 0 ≤ C.spacing 0 * ‖A.form₃ b.1 b.2‖ := by positivity
    have n₄ : 0 ≤ C.spacing 0 * ‖AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂ b.1 b.2‖ := by positivity
    have h₂ : C.spacing 0 * ‖y₃ b.1 b.2‖ ≤ (K₁ + 4) * ς := by
      by_cases hbY : b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).Y
      · refine ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _))
          (norm_nonneg _)).trans (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ b.2).le b.1)).trans
            ((hF.isFirstFrame.isFormBoundAt b.2 (mem_bondsIn.1 hbY).1).1.trans ?_)
        linarith
      · have h₃ := hF.isFirstConfig.norm_form_le b hbX hbY
        have h₄ : 0 ≤ K₁ * ς := by positivity
        linarith
    have h₃ : C.spacing 0 * ‖innerForm θ v
        (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A₀) b.1 b.2‖ ≤ K * ς :=
      (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le n)) (norm_nonneg _)).trans
        (Fr.mul_norm_innerForm_le (by positivity) h𝔞 b.1 b.2)
    linarith
  have hE {i : ℕ} {hi : i ≤ C.k} (b) (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi) (hbY) (E) (hE) :=
    hexp (i := i) (hi := hi) b hb hbY E hE
  have hlink := Fr.isLinkArgument (Zr := Zr₂) (B := ⟨B.config, B.form, g₂⟩) (y₃ := y₃)
    (H₂ := A.form₂) (s₁ := (1302 * K₁ + 2607 + K) * ς) (s₂ := K₂ * K * (C.M * ς)) hY h𝔞
      hA.isFlowBase rfl
      (fun b hb ↦ hF.isFirstConfig.form_mem b
        (bondsIn_mono (secondSetting_X_subset_firstSetting_X hY₂) hb)) hA.form_mem
      (fun x _ ↦ hF.isFirstConfig.gauge_mem x)
      (fun x hx ↦ by
        have h₄ : 0 ≤ (K₁ + 6 + K) * ς := by positivity
        linarith [hwy x, hwi x, hm₂ x hx]) (by positivity)
      { mem := fun _ _ b hb hbY ↦ (hE b hb hbY _ rfl).1
        eq_zero := fun _ _ b hb hbY ↦ (hE b hb hbY _ rfl).2.1
        norm_le := fun i hi b hb hbY ↦ by
          obtain ⟨-, -, h₃, h₄, -⟩ := hE b hb hbY _ rfl
          have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
            (D := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
              (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
          rcases hin.lt_or_eq with h | h
          · refine (h₃ h).trans ((mul_le_of_le_one_right (by positivity) (hratio hin).2).trans ?_)
            have := mul_le_mul_of_nonneg_left hKς (by linarith : 0 ≤ K₂)
            linarith
          · exact (h₄ h).trans_eq (mul_assoc _ _ _).symm }
      (fun b hb ↦ (hbond b hb).trans (by
        have h₄ : 0 ≤ (1301 * K₁ + 2602) * ς := by positivity
        have h₅ : 0 ≤ K₂ * K * (C.M * ς) := by positivity
        linarith))
  have hK₂K : K₂ * K ≤ 2600 * (K₁ + 3) + K₂ * K + K := by linarith
  have hKK' : K ≤ 2600 * (K₁ + 3) + K₂ * K + K := by linarith
  refine ⟨?_, ?_, fun i hi b hb hbY ↦ ?_⟩
  · refine
      { inner_eq_zero := hin₀
        inner_le := fun x hx ↦ ?_
        exponent_eq_zero := fun i hi b hb hbY h ↦ ?_
        exponent_le_of_lt := fun i hi hin b hb hbY ↦ ?_
        exponent_le := fun b hb hbY ↦ ?_
        transform := fun x hx ↦ ?_
        reference_mem := h𝒳.secondReference_mem hv.gauge_mem }
    · obtain ⟨h₁, h₂⟩ := hin x hx
      refine (add_le_add h₁ h₂).trans ?_
      have hr := (hratio hn.le).1
      have h₃ : 0 ≤ (2600 + K₂ * K + K) * ς * (C.spacing (P.oldOrder n) / C.spacing n) := by
        positivity
      have h₄ := mul_le_mul_of_nonneg_right hin' hr
      linarith
    · rcases h with h | h
      exacts [(hE b hb hbY _ rfl).2.1 h, secondExponent_of_notMem h]
    · refine ((hE b hb hbY _ rfl).2.2.1 hin).trans ?_
      have hr := (hratio hin.le).1
      calc _ = K₂ * K * (C.spacing i / C.spacing n) * ς := by ring
        _ ≤ _ := by gcongr
    · refine ((hE b hb hbY _ rfl).2.2.2.1 rfl).trans ?_
      calc _ = K₂ * K * C.M * ς := by ring
        _ ≤ _ := by gcongr
    · obtain ⟨w, hw, hwn, hwe⟩ := htr x hx
      exact ⟨w, hw, hwn.trans (by gcongr), hwe⟩
  · obtain ⟨s₁, s₂, hs, h⟩ := hlink.exists_le
    exact { hlink with
      exists_le := ⟨s₁, s₂, hs.trans (by linarith), h⟩
      norm_le := fun b hb ↦ (hlink.norm_le b hb).trans (by linarith) }
  · exact Fr.linkData_eq_transform (B := ⟨B.config, B.form, g₂⟩) h1 hn hYc hY rfl hb hbY
      (hE b hb hbY _ rfl).2.2.2.2 fun h ↦ houter b h
        (Scales.bondsWithin_mono (inter_subset_left.trans sdiff_subset) hbY)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
