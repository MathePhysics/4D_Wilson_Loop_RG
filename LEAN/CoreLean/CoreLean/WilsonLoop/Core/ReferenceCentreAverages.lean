module

public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal

/-!
# The averages of the minimiser about the centre of a reference field

About the centre of a reference field with a small constant the minimiser `U_{Y'}(𝖣)` has the averages
`𝖣` on the bonds of the layers in `Y'`, for complex data `𝖣` near those of the centre (Core,
`def:chain-pair`(ii), `lem:collar-flow`).  For real data this is the constraint of the minimal
configuration, and both sides are holomorphic.  The smallness is that of the constant of the reference
field; the numbers `a^v_0`, `a^v_1` of the minimiser are those of `thm:minimiser`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_complexAverages_minimiserAt_of_reference`.

## References

* Core `def:chain-pair`(ii), `lem:complex-minimisers`, `lem:average-domain`(ii), `lem:collar-flow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SequenceIndex RetainedVariational BlockFormDirichlet

/-- **The averages of the minimiser about a reference centre** (Core, `def:chain-pair`(ii), and the
proof of `lem:collar-flow`, "`M(W_s) = 𝖣_s` on the layers"): there is `ϑ > 0` such that for a field `U`
regular with the constant `ϑ`, a reference centre `Z` of `U`, and complex data `𝖣` within `ϑ` of those of
`Z`, the averages of `U_{Y'}(𝖣)` on the bonds of the layers in `Y'` are `𝖣`. -/
theorem exists_complexAverages_minimiserAt_of_reference {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), 2 ≤ S.mT → K.Fits 𝔖.D' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG ϑ →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
        G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ (V i)) →
      ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        S.complexAverages (𝔖.D'.minimiserAt hG 𝔖.Y Z V) i b.1 b.2 = V i b.1 b.2 := by
  obtain ⟨cR, CR, hcR, hCR, hmoved⟩ :=
    retained_background_moved_data_regular_on G G.isClosed_mats L
  obtain ⟨cD, hcD, hdef⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  obtain ⟨cA, hcA, hadef⟩ := DomainSeq.exists_isAverageDefined_complexAxialMinimiser (N := N) hG L
  obtain ⟨cF, hcF, havg⟩ := exists_fieldAverage_extend_eq_complexAverage (N := N) hr L
  have hCR₀ : 0 < CR := by linarith only [hCR]
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have ha₁ := K.a₁v_pos
  have hav := avgDomainConst_pos (N := N) hr.pos (by omega : 0 < L)
  -- the constant of the data
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (min cR cD) (min cA (1 / 4)))
    (min (K.a₁v / CR) (min (avgDomainConst N r L / CR) (cF / (K.B₃ * CR)))) := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; positivity
  have hεl := hε.le
  simp only [le_min_iff] at hεl
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆, h₇⟩ := hεl
  have h₅' : CR * ε ≤ K.a₁v := (le_div_iff₀' hCR₀).1 h₅
  have h₆' : CR * ε ≤ avgDomainConst N r L := (le_div_iff₀' hCR₀).1 h₆
  have h₇' : K.B₃ * (CR * ε) ≤ cF := by
    have h := (le_div_iff₀' (by positivity : 0 < K.B₃ * CR)).1 h₇
    rwa [mul_assoc] at h
  obtain ⟨ϑ₁, s₁, hϑ₁, -, -, -, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε) (M := 0) (ρm := 1) hεp le_rfl one_pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min ν.radius ε) (min cD cA / (ν.bound + 1)) := ⟨_, rfl⟩
  have hsp : 0 < s := by rw [hs]; positivity
  have hsl := hs.le
  simp only [le_min_iff] at hsl
  obtain ⟨⟨hsr, hsε⟩, hsB⟩ := hsl
  have hsB' : ν.bound * s ≤ min cD cA := by
    have h := (le_div_iff₀' (by positivity : 0 < ν.bound + 1)).1 hsB
    linarith only [h, hsp]
  have hs₄ : s ≤ 1 / 4 := hsε.trans h₄
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨min ϑ₁ s, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hmT hfit heM₁ hsupp U hU Z hZ V hV i hi b hb hbY
  obtain rfl : S.L = L := hfit.L_eq
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hRM := H.two_mul_L_le
  have heM₁1 : 1 ≤ K.eM₁ := by have := K.two_le_eM₁; omega
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have hwide : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  obtain ⟨hV₀reg, hminreg, hV₀D, -⟩ := hreg 𝔖 hfit hsupp (regularFields_mono (min_le_left _ _) hU)
    hZ.data_eq
  have hZreg : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y K.a₀v K.a₁v Z := by
    rw [← hν₀, ← hν₁]; exact hZ.toIsRegularCentre
  have hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound :=
    hZreg.isBase
  have hU₀ : SupportField.restrict 𝔖.Y Z.field ∈ regularFields 𝔖.D' 𝔖.Y hG ε := by
    rw [hZreg.restrict_field]; exact hminreg
  obtain ⟨hbY₁, hbY₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hbc : S.bondCells hi b ⊆ 𝔖.Y := H.containsLayerBlocks i hi b hb hbY₁ hbY₂
  have hbΩ : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) :=
    Scales.mem_bondsMeeting.2 (𝔖.D'.mem_layerBonds.1 hb).1
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : LBond 𝔖.D'.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    V₀ = Z.data.toLayer 𝔖.D' := ⟨_, rfl⟩
  have hrow {B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ s) :
      WilsonLoop.layerRows (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B)
        (Z.data.toLayer 𝔖.D') = B :=
    DomainSeq.layerRows_retainedBackgroundMovedData ((hB.trans hs₄).trans_lt hlog)
  have hBs {B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (hB : ‖B‖ ≤ s) :
      Z.bound * ‖B‖ ≤ min cD cA := by
    rw [hZ.bound_eq]; exact (mul_le_mul_of_nonneg_left hB hνb).trans hsB'
  -- the minimiser and its average are defined at the complex rows
  have hdefB {B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
      (hB : B ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s) :
      𝔖.D'.IsComplexAxialMinimiserDefined hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B) ∧
        S.IsAverageDefined i hi (𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B)) b := by
    have hm : WilsonLoop.layerRows (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B)
        (Z.data.toLayer 𝔖.D') ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) Z.radius := by
      rw [hrow hB.2]; exact ⟨hB.1, hB.2.trans (hsr.trans hZ.radius_le)⟩
    have hn : Z.bound * ‖WilsonLoop.layerRows (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B)
        (Z.data.toLayer 𝔖.D')‖ ≤ min cD cA := by
      rw [hrow hB.2]; exact hBs hB.2
    refine ⟨hdef (S := S) rfl 𝔖.D' hRM 𝔖.Y H.hasCollar K.a₀v Z.radius Z.bound Z.data Z.field hbase ε
      hεp.le h₂ hU₀ _ (fun c ↦ ?_) hm (hn.trans (min_le_left _ _)),
      (hadef (S := S) rfl hmT 𝔖.D' hRM 𝔖.Y H.hasCollar K.a₀v Z.radius Z.bound Z.data Z.field hbase ε
        hεp.le h₃ hU₀ _ hm (hn.trans (min_le_right _ _)) i hi b hbΩ hbc).1⟩
    have hc : ‖B c‖ ≤ 1 / 4 := (norm_le_pi_norm B c).trans (hB.2.trans hs₄)
    rw [retainedBackgroundMovedData, mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hc.trans (by norm_num))).trans_lt
      (by linarith only [hc])
  have hmovedA (B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (c : LBond 𝔖.D'.toSeqDom) :
      AnalyticAt ℂ (fun B ↦ (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B c :
        Matrix (Fin N) (Fin N) ℂ)) B :=
    retained_background_moved_data_analyticAt (Z.data.toLayer 𝔖.D') B c
  -- the two sides are equal at the real rows, hence at the complex rows
  have key : Set.EqOn
      (fun B ↦ (S.complexAverage i hi (𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius
        Z.bound (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B)) b.1 b.2 :
          Matrix (Fin N) (Fin N) ℂ))
      (fun B ↦ (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B (𝔖.D'.toLBond hi b hb) :
        Matrix (Fin N) (Fin N) ℂ))
      (rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s) := by
    refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun B hB ↦ ?_)
      (fun B _ ↦ hmovedA B _) fun B hB ↦ ?_
    · exact Scales.IsAverageDefined.analyticAt (hdefB hB).2 fun c hc ↦
        (hdefB hB).1.analyticAt H.hasCollar.Ω_one_subset (hmovedA B) (bondsIn_mono hbc hc)
    obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Data G S,
        V₁.toLayer 𝔖.D' = retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B :=
      Data.exists_toLayer_eq (retainedBackgroundMovedData_mem_carrier (Z.data.toLayer_mem 𝔖.D') hB.1)
    have hV₁reg : IsRegularData hr 𝔖.D' 𝔖.Y V₁ (CR * ε) := by
      have h := (hmoved 𝔖.D'.toSeqDom rfl hRM (S.toTorus 𝔖.Y) hwide (Z.data.toLayer 𝔖.D') ε hεp.le h₁
        hV₀D (Z.data.toLayer_mem 𝔖.D') B (hB.2.trans hsε) hB.1).2
      rw [← hV₁] at h
      refine (hsupp.toSupport.isRegularData_iff hr heM₁1 hRM h₆').2 ?_
      rw [← 𝔖.D'.ef_preimage_toTorus]
      refine (supportedRegularData_iff_regularDataOn 𝔖.D'.toSeqDom
        (𝔖.D'.toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) (V₁.toLayer 𝔖.D') (CR * ε)).2 fun j i k x hp hx ↦ ?_
      exact h j i k x hp fun a b ↦ Set.image_preimage_subset _ _ (hx a b)
    have hdefV := (hdefB (rowPolydisc_subset_rowPolydiscC hB)).1
    rw [← hV₁] at hdefV
    obtain ⟨c, hc, hcr⟩ := DomainSeq.IsRegularCentre.exists_complexAxialMinimiser_eq (B₃ := K.B₃) hZreg
      H.toMinimiserUniquenessHyp H.hasCollar (hV₁reg.mono h₅') hdefV
    have hmem := H.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG)
      (by positivity : 0 ≤ CR * ε) h₅' hV₁reg
    have h2 := hmem.2 i hi b hb hbY₁ hbY₂
    have h3 := havg (S := S) rfl 𝔖.D' hRM hG (by positivity) h₇' hmem.1 (F := c) hcr V₁.background hi
      b hbΩ hbc
    rw [h2, ← hc, hV₁] at h3
    refine congrArg Units.val (h3.symm.trans ?_)
    rw [← hV₁, Data.toLayer_toLBond]
  -- the data near those of the centre
  have hVs := fun i (hi : i ≤ S.k) ↦ (hV i hi).mono subset_rfl (min_le_right ϑ₁ s)
  have hrV := DomainSeq.centredRows_mem_rowPolydiscC hG hsp.le (hs₄.trans_lt hlog) hVs
  have hmv := DomainSeq.isMoveOn_piecewise_centre (D := 𝔖.D') (W := 𝔖.Y) hG hsp.le hVs
  have hVrow : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) V
      Z.data.toComplex).toLayer 𝔖.D' = retainedBackgroundMovedData (Z.data.toLayer 𝔖.D')
        (𝔖.D'.centredRows 𝔖.Y Z V) := by
    funext c
    refine (expU_I_smul_layerRows_mul ?_).symm
    exact ((hmv _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [hs₄])
      (𝔖.D'.mem_layerBonds_lbondSite c)).trans_lt (by linarith only [hs₄])
  rw [Scales.complexAverages_of_le _ hi, DomainSeq.minimiserAt, hVrow]
  refine Units.ext ((key hrV).trans (congrArg Units.val ?_))
  refine (congrFun hVrow.symm _).trans ?_
  rw [ComplexData.toLayer_toLBond, ComplexData.piecewise_apply_of_mem hi hbY]

end CoreLean.WilsonLoop.LocalisedSetting
