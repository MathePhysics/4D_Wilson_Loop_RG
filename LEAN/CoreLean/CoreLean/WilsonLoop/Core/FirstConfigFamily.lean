module

public import CoreLean.WilsonLoop.Core.ChainFirstNearBoxes
public import CoreLean.WilsonLoop.Core.ChainRowsHolomorphic
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# The first configuration and the second constraint field along a holomorphic family

Core, `prop:second-configuration`, its last sentence, and `def:chain-fields`: along a family of pairs for which the first link has its conclusions, the configuration `c₃` is holomorphic on every bond, and so is the constraint field of `𝐇₂`.

* `Label.AreSmallOld.analyticAt_firstConfig`: the configuration `c₃`. Off the domain of the link it is the field of the centre.
* `Label.AreSmallOld.exists_analyticAt_secondFieldRows_of_isFirstOutput`: **the constraint field of the second field**.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open AverageHolo RetainedGauge RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The first configuration is holomorphic along a family** (Core, `prop:second-configuration`, its last sentence) for which the first link has the conclusions of `prop:first-configuration`, if the configuration of the base, the field `𝔶₃` and the transformation `k₃` are. -/
theorem analyticAt_firstConfig {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
    (hcol : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)))
    {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {e₀ : 𝓔} {Cfl Cl e : ℝ} {B : 𝓔 → FlowBase N C.toScales} {𝔄 y₃ : 𝓔 → Form1 N C.size} {A : 𝓔 → ℓ.ChainArguments N} {k₃ : 𝓔 → Site C.size → GLN}
    (hF : ∀ᶠ e' in 𝓝 e₀, h𝒳.IsFirstConfig hL 𝔫 ν Y Z ℓ.linkSupport Cfl Cl e (B e') (𝔄 e') (A e') (y₃ e') (k₃ e'))
    (hW : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, AnalyticAt ℂ (fun e' ↦ ((B e').config b.1 b.2 : Mat)) e₀) (hy : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, AnalyticAt ℂ (fun e' ↦ y₃ e' b.1 b.2) e₀)
    (hk : ∀ x, AnalyticAt ℂ (fun e' ↦ (k₃ e' x : Mat)) e₀) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun e' ↦ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z (A e') μ x : Mat)) e₀ := by
  by_cases hb : (μ, x) ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y
  · have hbX := bondsIn_mono (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y_subset_X hb
    have h₁ : AnalyticAt ℂ (fun e' ↦ ((expMul (C.spacing 0 : ℂ) (y₃ e') (B e').config).gauge (k₃ e') μ x : Mat)) e₀ := by
      simp only [Config.gauge, Units.val_mul]
      exact ((hk x).fun_mul (analyticAt_expMul (A := y₃) (U := fun e' ↦ (B e').config) (hy (μ, x) hbX) (hW (μ, x) hbX))).fun_mul (RelativeAverage.inv_analyticAt (hk (x + unit _ μ)))
    refine h₁.congr ?_
    filter_upwards [hF] with e' he
    exact congrArg Units.val (he.eq_gauge (μ, x) hb).symm
  · refine (analyticAt_const (v := ((h𝒳.firstLink 𝔫.toBoundaryParams hL Z).field.toConfig μ x : Mat))).congr ?_
    filter_upwards [hF] with e' he
    exact congrArg Units.val (he.isDefined.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn hcol he.isDefined.layerRows_mem hb).symm

/-- **The constraint field of the second field is holomorphic along a family** (Core, `def:chain-fields`, the proof of `lem:boundary-field-second`): there is `a > 0`, depending on `G`, `r`, and `L` only, and for `K₁ ≥ 1` there is `c > 0` with the following property. Let the hypotheses on the centres be those of `exists_isFirstConfigNearBoxes`, and let the first link have its conclusions along a family of pairs near a point, with numbers `t`, `ϑ`, `τ₀`, `t_Λ` at most `ς`, where `Mς ≤ c`. If the configuration of the pair and `c₃` are holomorphic at the point, then the constraint field of `𝐇₂` is, on the bonds of the layers which begin in `Y`. -/
theorem exists_analyticAt_secondFieldRows_of_isFirstOutput {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
      𝔫.cubeTest.r = r → (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) → (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {e₀ : 𝓔} {Cfl Cl e ϑ t τ₀ β tΛ ς : ℝ} {B : 𝓔 → FlowBase N C.toScales} {𝔄 y₃ : 𝓔 → Form1 N C.size} {A : 𝓔 → ℓ.ChainArguments N} {k₃ : 𝓔 → Site C.size → GLN} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t → (∀ᶠ e' in 𝓝 e₀, h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z ℓ.linkSupport Cfl Cl e K₁ ϑ τ₀ ς (B e') (𝔄 e') (A e') h₀ (y₃ e') (k₃ e')) →
      (∀ X ∈ 𝒳, X ⊆ Y → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) → (∀ X ∈ 𝒳, X ⊆ Y → ∃ v A₀, IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A₀) →
      (∀ᶠ e' in 𝓝 e₀, ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, (A e').cutReference n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages (A e').config n) n b.1 b.2) →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), AnalyticAt ℂ (fun e' ↦ ((A e').config b.1 b.2 : Mat)) e₀) →
      (∀ μ x, AnalyticAt ℂ (fun e' ↦ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z (A e') μ x : Mat)) e₀) →
      ∀ {eW : ℕ} {hw : eW ≤ 𝔫.toBoundaryParams.eMc} (c' : LBond outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom), (C.cells c'.scale c'.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].lbondSite c') ∈ (C.pi n ℓ.ord_le).unionSites Y →
      AnalyticAt ℂ (fun e' ↦ h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw (A e').cutReference (A e').config (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z (A e')) c') e₀ := by
  obtain ⟨a₁, ha₁, H₁⟩ := exists_isFirstConfigNearBoxes (G := G) hr hG L
  obtain ⟨a₂, ha₂, hav⟩ := exists_complexAverage_firstConfig_eq (G := G) hr hG L
  obtain ⟨c₀, hc₀, H₂⟩ := exists_analyticAt_secondFieldRows G L (K := (9 / 4 : ℝ) ^ 2) (by norm_num)
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := H₁ hK₁
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨min c₁ (c₀ / K), lt_min hc₁ (div_pos hc₀ hK₀), ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z hr𝔫 hY hcol ha₀ hBd hsm 𝓔 _ _ e₀ Cfl Cl e ϑ t τ₀ β tΛ ς B 𝔄 y₃ A k₃ h₀ hZ hF hout hbf hcut hϑ hτ₀ htΛ htς hϑς hτς htΛς hς hUa hca eW hw c' hc'
  have hς₁ : C.M * ς ≤ c₁ := hς.trans (min_le_left _ _)
  have hς₂ : K * (C.M * ς) ≤ c₀ := by
    have h := hς.trans (min_le_right _ _)
    rw [le_div_iff₀ hK₀] at h
    linarith only [h]
  have hς₀ : 0 ≤ K * (C.M * ς) := mul_nonneg hK₀.le (mul_nonneg (Nat.cast_nonneg _) (hϑ.trans hϑς))
  have hsm₁ : Z.HasSmallPolydisc ν.a₀v a₁ := hsm.mono (min_le_left _ _)
  have hsm₂ : Z.HasSmallPolydisc ν.a₀v a₂ := hsm.mono (min_le_right _ _)
  have hF₀ := hF.self_of_nhds
  have hnear := H₁ hCL hmT hr𝔫 rfl hcol ha₀ hBd hsm₁ hZ hF₀ hout hbf hcut.self_of_nhds hϑ hτ₀ htΛ htς hϑς hτς htΛς hς₁
  refine H₂ hCL (U := fun e' ↦ (A e').config) hY hnear hς₀ hς₂ hς₀ hς₂ hς₀ hς₂ (fun X _ _ b _ ↦ hca b.1 b.2) (fun X hX hXY b hbn hb ↦ ?_) c' hc'
  have hW (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) : AnalyticAt ℂ (fun e' ↦ (C.complexAverages (A e').config n b.1 b.2 : Mat)) e₀ :=
    AreBoxFieldsDefined.analyticAt_complexAverages (U := fun e' ↦ (A e').config) hF₀.areBoxFieldsDefined hUa hX hXY hb
  have hbX : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) := (h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hb
  have hdef := (hF₀.boxPair X hX hXY).isBoxPairDefined
  constructor
  · -- the reference data
    refine (hdef.analyticAt_boxPairReference (W := fun e' ↦ C.complexAverages (A e').config n) hW ℓ.ord_le le_rfl hbX fun h ↦ absurd h (lt_irrefl _)).congr ?_
    filter_upwards [hcut] with e' he
    exact congrArg Units.val (he X hX hXY b hb).symm
  · -- the average of `c₃` is the field of the box
    refine (hdef.toIsBoxFieldDefined.analyticAt_boxPairBackground (W := fun e' ↦ C.complexAverages (A e').config n) (h := LatticeSymm.ofSignedPerm (R X)) hW hbX).congr ?_
    filter_upwards [hF] with e' he
    have hbL := mem_layerBonds_newSeqOn_of_mem_bondsMeeting_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hb
    have hs := Scales.mem_bondsWithin.1 (h𝒳.treatedBoxBonds_subset_bondsWithin_shrink hX hXY hb)
    have hx := Scales.mem_bondsWithin.1 hbX
    have hz : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun _ h ↦ mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, h⟩)
    have hV := hav hCL hmT (CubeGrid.enlargeSites_unionSites_subset_iff.2 Subset.rfl) rfl hcol ha₀ hBd hsm₂ he.isFirstConfig n ℓ.ord_le b hbL (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hs.1, hz hx.1⟩, mem_inter.2 ⟨hs.2, hz hx.2⟩⟩)
    rw [pairBoxData_of_mem_treatedBoxBonds hX hb, he.boxField_eq X hX hXY b hb, ← Scales.complexAverages_of_le _ ℓ.ord_le] at hV
    exact congrArg Units.val hV.symm

end CoreLean.WilsonLoop.Label.AreSmallOld

end
