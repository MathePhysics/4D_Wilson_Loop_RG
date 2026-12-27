module

public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainSecondMaps
public import CoreLean.WilsonLoop.Core.ChainSecondSource

/-!
# What the second link uses of the first configuration

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
first configuration on `Y₂`" and "The reference data of a box": `prop:first-configuration`, the
estimates of its frame, the bound of the transformation of the base, and `prop:box-pair`, with one
constant and one choice of the maps of the two lemmata, for all pairs over one reference field.  We
use it at the pair and at the centre of the chain.

## Main definitions

* `Label.AreSmallOld.IsSourceBound`: `sup(n_𝔄 + n^∂_𝐇) ≤ m` on `Y₃`.

## Main statements

* `Label.AreSmallOld.IsFirstArgument.mono`, `Label.AreSmallOld.IsFirstAdmissible.mono`,
  `Label.AreSmallOld.IsFirstFrame.mono`: the constants.
* `MinimiserConstants.exists_isFirstOutput`: the properties
  `Label.AreSmallOld.IsFirstOutput`.

## References

* Core, `prop:second-configuration` and its proof, `prop:first-configuration`, `prop:box-pair`,
  `lem:collar-flow`, `lem:chain-link`, `eq:second-frame-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Bound

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label.AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (ν : FlowNumbers) (Y : Finset (C.pi n ℓ.ord_le).Idx) (Z : ℓ.ChainCentre G)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- **`sup_x (n_𝔄(x) + n^∂_𝐇(x)) ≤ m`** (Core, `eq:first-smallness`, `eq:second-smallness`), for the
new sequence and the sites `x` of the domain `Y₃`. -/
def IsSourceBound (𝔄 H : Form1 N C.size) (m : ℝ) : Prop :=
  ∀ x ∈ (𝔖₃).Y, (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
    (𝔖₃).unitNormOn ((𝔖₃).boundarySites n (𝔖₃).Y) ν.rate ((U₃).extend 1).toConfig H x ≤ m

end Label.AreSmallOld

end Bound

section Mono

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {r : ℝ} {hr : G.IsLogRadius r}
  {c₉ B₈ ρ B₆ C₃ C₃' ε : ℝ} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- The condition on the form `A'` with a smaller constant `C'₃`. -/
theorem Label.IsBoxArgument.mono {U : GField G C.size} {A : Form1 N C.size}
    (h : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z) (hC : C₃' ≤ C₃) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃' ε Y U A z :=
  { h with
    norm_le := fun X hX hXY b hb ↦ (h.norm_le X hX hXY b hb).trans' (by
      have := (C.spacing_pos n).le
      gcongr) }

namespace Label.AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Z : ℓ.ChainCentre G}
variable {B : FlowBase N C.toScales}

/-- The hypotheses of `prop:first-configuration` with a smaller constant `C'₃` and a larger bound
`ϑ₁`. -/
theorem IsFirstArgument.mono [NeZero N] {s t τ₀ ϑ₁ ϑ₁' : ℝ} {Zr : MinimiserCentre G C.toScales}
    {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N}
    (h : h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    (hC : C₃' ≤ C₃) (hϑ : ϑ₁ ≤ ϑ₁') :
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃' t τ₀ ε ϑ₁' B 𝔄 A' A :=
  { h with
    isBoxArgument := h.isBoxArgument.mono hC
    exists_le := h.exists_le.imp fun _ hm ↦ hm.imp_right (·.trans hϑ) }

/-- The triples of the first configuration with a smaller constant `C'₃` and a larger bound `ϑ₁`. -/
theorem IsFirstAdmissible.mono [NeZero N] {s t ϑ₁ ϑ₁' : ℝ} {Zr : MinimiserCentre G C.toScales}
    {𝔄 H₃ : Form1 N C.size}
    (h : h𝒳.IsFirstAdmissible hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t ε ϑ₁ B 𝔄 H₃)
    (hC : C₃' ≤ C₃) (hϑ : ϑ₁ ≤ ϑ₁') :
    h𝒳.IsFirstAdmissible hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃' t ε ϑ₁' B 𝔄 H₃ :=
  h.imp fun _ ↦ .imp fun _ ↦ .imp fun _ ↦ .imp_right (·.mono hC hϑ)

omit [CompactSpace G.carrier] in
/-- The frame of the first configuration with a larger constant. -/
theorem IsFirstFrame.mono {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {K K' τ₀ s : ℝ}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {y : Form1 N C.size} {k : Site C.size → GLN}
    (h : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y k) (hK : K ≤ K') (hs : 0 ≤ s)
    (hτ₀ : 0 ≤ τ₀) : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K' τ₀ s B h₀ y k where
  isFormBoundAt x hx := (h.isFormBoundAt x hx).mono (by gcongr)
  exists_form := h.exists_form.imp fun A ↦ .imp_right <| .imp_right fun hA x hx ↦
    (hA x hx).mono (by gcongr)
  gauge_eq x hx γ hγ h₁ := by
    have hγ₀ := (norm_nonneg _).trans hγ
    have hle : K * (s + γ) ≤ K' * (s + γ) := by gcongr
    exact (h.gauge_eq x hx γ hγ (hle.trans h₁)).imp fun _ ↦ .imp_right <| .imp_left (·.trans hle)

end Label.AreSmallOld

end Mono

namespace MinimiserConstants

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **What the second link uses of the first configuration** (Core, the proof of
`prop:second-configuration`): there is `a > 0`, depending on `G`, `r` and `L` only, with the
following property.  Let `K` be numbers of `thm:minimiser` with `a^v_0 ≤ a`, and take numbers of
`prop:free-data`, `lem:collar-flow`, `lem:chain-link` and `prop:box-pair` for them.  There are
`ϑ₁ > 0`, `c > 0` and `C'₃, K₁ ≥ 1` such that, in the setting and under the hypotheses of
`prop:first-configuration` (`MinimiserConstants.IsFreeDataConstants.exists_isFirstConfig`, with the
holomorphy and the real values) on the reference field, with a domain `Y₂` whose neighbourhood
`Y₂^∼` lies in `Y₃` and with `C₂₄M⁷ε ≤ c₁₄`, the maps of the two lemmata and the
transformations `h₀` of the boxes can be chosen
before the pair, such that at every pair with the hypotheses of the proposition, with the reference
data `V₀[𝐔]` in the components in `Y₂`, and with
`τ₀ + sup(n_𝔄 + n^∂_{𝐇₃}) + C₂₅M⁷ε ≤ ς ≤ ϑ₁`, the first configuration has the properties
`Label.AreSmallOld.IsFirstOutput` with the constant `K₁` and the bound `C₂₄M⁷ε`. -/
theorem exists_isFirstOutput (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → K.a₀v ≤ a → ν.a₀v = K.a₀v →
      ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl → 0 < c₁₀ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ ϑ₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ),
        ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
          (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
        1 ≤ n → Cubes.IsConn Y → (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) →
        (C.pi n ℓ.ord_le).unionSites Y ⊆ Wp ∪ ℓ.treatedRegion 𝒳 →
        (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
          (C.pi n ℓ.ord_le).unionSites Y →
        ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (t : ℝ)
          (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
          (Zr : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G), t ≤ ϑ₁ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t → Zr.bound * Zr.radius ≤ a →
        ∀ χ, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y) χ →
        ∃ y g 𝒜 E υ, ∃ h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n),
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCollarFlowMap
            𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (SupportField.restrict _ Z.base) Zr t y g ∧
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsChainLinkMap n
            ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl
              (SupportField.restrict _ Z.base) Zr χ 𝒜 E υ ∧
          h𝒳.IsFirstConfigMap hL 𝔫 Y
            (h𝒳.IsFirstAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁)
            (fun B 𝔄 H₃ ↦ y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E B 𝔄 H₃))
            (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜 E υ g) ∧
          ∀ (τ₀ ς : ℝ) (B : FlowBase N C.toScales) (𝔄 A' : Form1 N C.size)
            (A : ℓ.ChainArguments N),
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
          (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
            ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
              (C.complexAverages A.config n) n b.1 b.2) →
          ∀ m, h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ m →
          τ₀ + m + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ς → ς ≤ ϑ₁ →
          ∀ p : ℕ, (p = 7 ∨ p = 6 ∧ ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
          h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr Z Wp Cfl Cl
            (6400 * B₈ * (C.M : ℝ) ^ p * ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς B 𝔄 A h₀
              (y (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜 E B 𝔄 A.form₃))
              (h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜 E υ g B 𝔄 A.form₃) := by
  obtain ⟨a, Kγ, ha, hKγ, Hγ⟩ := LocalisedSetting.exists_norm_gauge_sub_one_le (G := G) hr hG L
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc haK hν₀ hν₁ hδ hBd hc hfl hl
    hc₁₀ hbox
  obtain ⟨ϑ₁, hϑ₁, c₁, hc₁, C₃, hC₃, H₁⟩ := hc.exists_isFirstConfig hfl hl
  obtain ⟨c₂, hc₂, C₃', hC₃', H₂⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  have hCfl := hfl.nonneg
  have hCl := hl.nonneg
  have hB₈ := hc.one_le
  refine ⟨min ϑ₁ (min (min ϑ 1) (min a c₂)), by have := hl.pos; positivity,
    min (min c₁ c₂) (5 * c₁₀), by positivity, max C₃ C₃', hC₃.trans (le_max_left _ _),
    max (32 * (1 + Cl) * (1 + Cfl + |cg|)) Kγ, le_max_of_le_left ?_, ?_⟩
  · have := abs_nonneg cg
    nlinarith [mul_nonneg hCl (by positivity : 0 ≤ Cfl + |cg|)]
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp hn hYc hY hYp hY₂ ε hε h16 h5 h14 R t z Zr Z ht hZ
    hZr χ hχ
  simp only [le_min_iff] at ht h16 h5
  obtain ⟨y, g, 𝒜, E, υ, h₀, hyg, hAE, hol, H⟩ := H₁ C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y Wp hn hYc hY hYp ε
    hε h16.1.1 h5.1.1 R (Kd.trivialRadius K.a₁v) Kd.B₆ t z Zr Z ht.1 hZ χ hχ
  refine ⟨y, g, 𝒜, E, υ, h₀, hyg, hAE, hol.mono fun _ _ _ h ↦
    h.mono (le_max_left C₃ C₃') (min_le_left _ _), fun τ₀ ς B 𝔄 A' A hA hcut m hm hς hςϑ p hp ↦ ?_⟩
  simp only [le_min_iff] at hςϑ
  obtain ⟨x₀, hx₀⟩ := CubeGrid.unionSites_nonempty.2 hYc.nonempty
  have ht₀ : 0 ≤ t := (hZ.isReferenceField.unitGauge x₀ hx₀).nonneg
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le).trans
    (hA.isFlowBase.isBaseRep.unitNorm_le x₀ hx₀)
  have hm₀ : 0 ≤ m := (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg
    LocalisedSetting.unitNormOn_nonneg).trans (hm x₀ hx₀)
  have hM7 : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hς₀ : 0 ≤ ς := by linarith
  have hXY {X} (h : X ⊆ Y₂) : X ⊆ Y := CubeGrid.unionSites_subset_unionSites.1
    ((CubeGrid.unionSites_mono h).trans (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂))
  have hA₁ := hA.mono (le_max_left C₃ C₃') (min_le_left _ _)
  have hA₂ := hA.isBoxArgument.mono (le_max_right C₃ C₃')
  refine
    { isFirstConfig := (H τ₀ B 𝔄 A' A hA₁ p hp).2.2
      isFirstFrame := (hA.isFirstFrame hY hY₂ hCfl hCl hδ hyg hAE
        (H τ₀ B 𝔄 A' A hA₁ 7 (.inl rfl)).2.1
        (by positivity) (by positivity) hm hm₀ (by linarith) hτ₀ (by linarith) (by linarith)
          (by linarith) (by linarith)).mono (le_max_left _ _) hς₀ hτ₀
      isFlowBase := hA.isFlowBase
      norm_gauge_sub_one_le := fun x hx ↦ ?_
      areBoxFieldsDefined := (H τ₀ B 𝔄 A' A hA₁ p hp).1
      boxPair := fun X hX hXY₂ ↦ ?_
      boxField_eq := fun X hX hXY₂ ↦ hA.boxField_eq X hX (hXY hXY₂)
      cutReference_eq := hcut }
  · have hmin := hK.minimiserHyp_firstSetting h𝔫 hMc h𝒳 hL Y
    rw [← hν₀, ← hν₁] at hmin
    obtain rfl := h𝔫.r_eq
    refine (Hγ h𝔫.L_eq _ ν K.B₃ hmin.toMinimiserUniquenessHyp hmin.hasCollar
      (hν₀ ▸ K.a₀v_pos.le) (hν₀ ▸ haK) _ Zr t τ₀ B hZ.isReferenceField ht₀ ht.2.2.1
      hZ.chainStep_eq_one hZ.isReferenceCentre (hZ.isReferenceCentre.bound_eq ▸ hBd) hZr
      hA.isFlowBase (by linarith) x hx).1.trans ?_
    exact mul_le_mul (le_max_right _ _) (by linarith) hτ₀ (by positivity)
  · rw [hA.isBoxArgument.centre_eq X hX (hXY hXY₂)]
    have hmove := (H₂ C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16.1.2 h5.1.2 Z.base t ht₀ ht.2.2.2
      (restrict_mem_regularFields_of_subset ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
        hZ.isReferenceField.mem_regularFields) A' hA.move_mem A.config (fun b hb ↦
          (hA.config_eq_move b hb).trans (by simp only [expMul, moveC, Pi.smul_apply, smul_smul]))
      R _ _ z hA₂ X hX (hXY hXY₂)).1
    exact hbox C hL 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P X (h𝒳 X hX) ε hε h16.2 h5.2 h14 _
      (hA.isBoxArgument.plaq X hX (hXY hXY₂)) (R X) _ (hmove.mono sdiff_subset le_rfl)

end MinimiserConstants

end CoreLean.WilsonLoop
