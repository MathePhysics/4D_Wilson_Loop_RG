module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.ChainBaseFlow
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.MinimiserBase
public import CoreLean.WilsonLoop.GaugeGroup.ExponentRadius

/-!
# A chain configuration as the base of a pair

Core, `def:evaluation-pairs`(ii), `lem:frame-base` and `def:chain-base`(iii).
Use the localised sequence and its support. The centre of the flow and the
centre at the prescribed regularity may have different radii.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
  {𝔖₁ : LocalisedSetting he R he' R'} {ν : FlowNumbers}
  {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t : ℝ}

/-- On the localised support, the centre data are regular with the constant
of the reference averages. If the field minimises for these averages, the
centre field agrees with it on that support (`lem:frame-base`(iii)). -/
theorem LocalisedSetting.IsReferenceCentre.chainBaseCentre
    (hZ : 𝔖₁.IsReferenceCentre hr hG ν U Z)
    (hD : K.Fits 𝔖₁.D') {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (hT : 𝔖₁.IsSupport K.eM₁ heM₁ K.R₂)
    (ha₀ : ν.a₀v = K.a₀v) (ha₁ : ν.a₁v = K.a₁v)
    (hU : IsReferenceField 𝔖₁ hG t U)
    (hmin : restrict 𝔖₁.Y (U.extend 1) = axialMinimiser hr 𝔖₁.D' 𝔖₁.Y hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr (U.extend 1)))
    (ht : 0 ≤ t) (hc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L) :
    IsRegularData hr 𝔖₁.D' 𝔖₁.Y Z.data (2 * ((S.L : ℝ) ^ 2 * t)) ∧
      EqOnBondsIn 𝔖₁.Y (U.extend 1).toConfig Z.field.toConfig := by
  have H : 𝔖₁.D'.HasCollar 𝔖₁.Y := hT.toSupport.hasCollar hD.two_le_R₂_mul
  have he : Z.data.EqOnLayers 𝔖₁.D' 𝔖₁.Y (Data.averages hr (U.extend 1)) :=
    ⟨fun i hi b hb hx hy ↦ hZ.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨hx, hy⟩)⟩
  have heq {ε : ℝ} : IsRegularData hr 𝔖₁.D' 𝔖₁.Y Z.data ε ↔
      IsRegularData hr 𝔖₁.D' 𝔖₁.Y (Data.averages hr (U.extend 1)) ε :=
    DomainSeq.isRegularData_congr_of_layerBonds hD.two_mul_L_le H.Ω_one_subset
      (hT.toSupport.isUnion_grid_one (one_le_two.trans K.two_le_eM₁)) he.layer
  refine ⟨heq.2 (isRegularData_averages_extend_of_mem_regularFields hr 𝔖₁.D' hD.two_mul_L_le
    H 𝔖₁.D 𝔖₁.Ω_subset 𝔖₁.Y_subset_X hG ht hc hU.mem_regularFields 1), ?_⟩
  have hz := hZ.restrict_field
  rw [ha₀, ha₁, he.axialMinimiser_eq_of_containsLayerBlocks heq
    (H.containsLayerBlocks hD.two_mul_L_le) H.Ω_one_subset, ← hmin] at hz
  have h := eqOnBondsIn_toConfig_extend_restrict 𝔖₁.Y Z.field 1
  rw [hz] at h
  exact (eqOnBondsIn_toConfig_extend_restrict 𝔖₁.Y (U.extend 1) 1).symm.trans h

/-- The base of a chain on the labelled set, given the move of the data and the
bound on the transformation of `lem:frame-base`(ii). The data may be the averages
of the configuration or the data of the link. -/
theorem HasSupportMovedMinimiser.exists_isFormedBase_of_chainMove
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
      (𝔖₁ : LocalisedSetting he R he' R') {ν : FlowNumbers} {nb : BaseNumbers} {Mc : ℕ},
      K.Fits 𝔖₁.D' → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ Mc → Mc ≤ S.L ^ e' →
      nb.ϱ ≤ 27 * (Mc : ℝ) → nb.Kd = Kd → nb.βd = ν.βd → 0 ≤ (1 + ν.βd) / 2 →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖₁.IsSupport K.eM₁ heM₁ K.R₂ →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    ∀ {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t : ℝ},
      IsReferenceField 𝔖₁ hG t U → 𝔖₁.IsReferenceCentre hr hG ν U Z →
      restrict 𝔖₁.Y (U.extend 1) = axialMinimiser hr 𝔖₁.D' 𝔖₁.Y hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr (U.extend 1)) →
      0 ≤ t → (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L →
      2 * ((S.L : ℝ) ^ 2 * t) ≤ nb.ε → Kd.Cd' * nb.ε ≤ K.a₁v → K.B₃ * nb.ε ≤ c →
    ∀ {Cfl cg τ₀ s : ℝ} {Cβ : ℝ → ℝ} {I : FlowArgument N S}
      {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖₁.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g →
      IsBaseRep 𝔖₁ hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config →
      𝔖₁.IsFlowSource ν.rate s U I.move I.exponent →
      max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)) ≤ nb.τ →
    ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)},
      (∀ l ≤ j, Λ l ⊆ 𝔖₁.D'.Ω l) → X ⊆ 𝔖₁.Y →
    ∀ {V : ComplexData N S} {δ γ : ℝ} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖₁.D'.IsMinimiserAtDefined hG 𝔖₁.Y ν.a₀v Z V →
      EqOnBondsIn X (expMul (S.spacing 0 : ℂ) y I.config)
        ((𝔖₁.D'.minimiserAt hG 𝔖₁.Y Z V).gauge v) →
      0 ≤ δ → δ ≤ Kd.Cd * nb.ε → δ ≤ c → Kd.B₆ * δ ≤ c → δ ≤ nb.η →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖₁.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖₁.Y)
        (Z.data.toComplex i) δ (V i)) →
      γ ≤ c → 2 * γ ≤ nb.η →
      (∀ x ∈ X, v x ∈ G.complexified ∧ ‖(v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ γ) →
      K.IsFormedBase hr hG nb S j Λ X (U.extend 1).toConfig
        (expMul (S.spacing 0 : ℂ) y I.config) := by
  obtain ⟨a, _, ha, _, H⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨b, hb⟩ := G.exists_isExponentRadius
  refine ⟨min a b, lt_min ha hb.pos, ?_⟩
  intro S hmT e e' R R' he he' _ 𝔖₁ ν nb Mc hD hR hM hMc hϱ hd hβ hβ₀ heM₁ hT ha₀ ha₁
    U Z t hU hZ hmin ht htc hε hCd hB Cfl cg τ₀ s Cβ I y g hfl hbase hs hτ
    j Λ X hΛ hX V δ γ v hdef hW hδ hδε hδc hBδ hδη hmove hγ hγη hv
  refine ⟨?_, hfl.chainBaseForm, ?_⟩
  · obtain ⟨hreg, heq⟩ := hZ.chainBaseCentre hD hT ha₀ ha₁ hU hmin ht htc
    have hε₀ : 0 ≤ nb.ε := le_trans (by positivity) hε
    have hz := hZ.restrict_field
    rw [ha₀, ha₁] at hz
    let Z' : MinimiserCentre G S := ⟨Z.data, Z.field, Kd.Cd * nb.ε, Kd.B₆⟩
    have hcen : 𝔖₁.D'.IsCentreAt hr hG 𝔖₁.Y K.a₀v K.a₁v Kd nb.ε Z.data Z' :=
      ⟨rfl, hz, rfl, rfl⟩
    have hdef' := (H hmT hD (hM.trans hMc) hR hT.toSupport hε₀ hCd
      (hB.trans (min_le_left _ _)) (hreg.mono hε) hcen hδ hδε
      (hδc.trans (min_le_left _ _)) (hBδ.trans (min_le_left _ _)) hmove).1
    rw [ha₀] at hdef
    have hC : 𝔖₁.D'.minimiserAt hG 𝔖₁.Y Z V = 𝔖₁.D'.centredMinimiser hG 𝔖₁.Y Z' V :=
      DomainSeq.centredMinimiser_eq_of_radius (Z := Z) (Z' := Z') rfl rfl hdef hdef'
    rw [hC] at hW
    have hsize : nb.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) :=
      hϱ.trans (by exact_mod_cast Nat.mul_le_mul hR hMc)
    rw [hd]
    refine ⟨e', he', R', inferInstance, 𝔖₁.D', heM₁, hT.toSupport, Z', V,
      fun x ↦ if x ∈ X then v x else 1, fun _ ↦ 1, ⟨hD, hR, hM.trans hMc, hsize⟩, hΛ, hX,
      hreg.mono hε, hcen, fun i hi ↦ (hmove i hi).mono Subset.rfl hδη,
      fun x ↦ ?_, ?_, fun d hd ↦ ?_⟩
    · by_cases hx : x ∈ X
      · simp only [hx, ↓reduceIte]
        obtain ⟨hmem, hn⟩ := hv x hx
        have hgb := hγ.trans (min_le_right _ _)
        have hn' : ‖(((v x)⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val - 1‖ ≤ γ := by
          simpa only [inv_inv] using hn
        refine ⟨invExponent (fun z ↦ (v z)⁻¹) x, ?_, ?_, ?_⟩
        · exact invExponent_mem_lieC (g := fun z ↦ (v z)⁻¹) (y := x) hb
            (inv_mem (show v x ∈ G.complexified ⊔ G.carrier from
              (show G.complexified ≤ G.complexified ⊔ G.carrier from le_sup_left) hmem))
            (hn'.trans hgb)
        · exact (norm_invExponent_le (g := fun z ↦ (v z)⁻¹) (y := x) hn'
            (hgb.trans hb.le_half)).trans hγη
        · exact (inv_inv _).symm.trans (expU_invExponent (g := fun z ↦ (v z)⁻¹)
            (y := x) (hn'.trans_lt ((hgb.trans hb.le_half).trans_lt (by norm_num)))).symm
      · exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le (hδ.trans hδη),
          by simp [hx]⟩
    · simpa only [Subgroup.coe_one, ← Pi.one_def, Config.gauge_one] using heq.mono hX
    · rw [hW d hd]
      simp only [Config.gauge, Subgroup.coe_one, mul_one, ite_eq_left (mem_bondsIn.1 hd).1,
        ite_eq_left (mem_bondsIn.1 hd).2]
      rfl
  · intro f f' T T' hf hf' 𝔖 hXY hsc
    have hle (x) (hx : x ∈ 𝔖.Y) : 𝔖.D.spacingAt x ≤ 𝔖₁.D'.spacingAt x :=
      S.spacing_monotone ((𝔖₁.D'.toDomSeq.mem_iff x _).1
        (hΛ _ (hsc x hx).1 (hsc x hx).2))
    rw [hβ]
    exact (hfl.chainBaseRep hbase hs hβ₀ (hXY.trans hX)
      (fun x hx ↦ (hle x hx).trans (𝔖₁.spacingAt_le x))
      (fun x hx ↦ (𝔖.spacingAt_le x).trans (hle x hx))).mono hτ

end CoreLean.WilsonLoop

end
