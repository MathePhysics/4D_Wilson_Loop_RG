module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.ChainBaseMinimiser
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair

/-!
# The base of a chain at its own averages

Core, `lem:frame-base`(iii), `def:evaluation-pairs`(ii). The size of the
averages uses only the first condition of `eq:base`. The axial gauge gives
the bound on the transformation from the minimiser at these averages.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField RetainedVariational SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
  {𝔖₁ : LocalisedSetting he R he' R'} {ν : FlowNumbers}
  {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t : ℝ}

/-- For the averages in `lem:frame-base`(iii) a bound on the values of the form
suffices. No smallness of the current or its differences enters here. -/
theorem LocalisedSetting.exists_chainBaseAverages (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
      (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y →
    ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t q : ℝ},
      IsReferenceField 𝔖 hG t U → 𝔖.IsReferenceCentre hr hG ν U Z →
      0 ≤ t → t ≤ c → 0 ≤ q → q ≤ c →
    ∀ {P : Form1 N S.size} {W : Config N S.size},
      EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) P (U.extend 1).toConfig) →
      (∀ d ∈ bondsIn 𝔖.Y, P d.1 d.2 ∈ G.lieC) →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖P μ x‖ ≤ q) →
      ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
        (Z.data.toComplex i) (A * q) (S.complexAverages W i) := by
  rcases Nat.eq_zero_or_pos (L / 2) with hl | hl
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} h ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨a, ha, H⟩ := exists_fieldAverage_eq_complexAverage hr hl
  obtain ⟨b, hb, C, hC, F⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hl
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨min (min a b / (L : ℝ) ^ 2) (b / L), C * L + 1, by positivity,
    le_add_of_nonneg_left (by positivity), ?_⟩
  intro S hSL hmT e e' R R' he he' _ 𝔖 ν hRM hcol U Z t q hU hZ ht htc hq hqc P W
    hW hmem hsize i hi d hd
  subst hSL
  have hrad : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have ht' := (le_div_iff₀' (by positivity)).1 (htc.trans (min_le_left _ _))
  have hq' := (le_div_iff₀' hL).1 (hqc.trans (min_le_right _ _))
  obtain ⟨hd₁, hd₂⟩ := mem_inter.1 hd
  have hdΩ := Scales.mem_bondsMeeting.2 (𝔖.D'.mem_layerBonds.1 hd₁).1
  have hcells := hcol.containsLayerBlocks hRM i hi d hd₁
    (Scales.mem_bondsWithin.1 hd₂).1 (Scales.mem_bondsWithin.1 hd₂).2
  have hplaq : 𝔖.D'.PlaqDevLE 𝔖.Y t (U.extend 1) := fun j hj p hp ↦
    hU.mem_regularFields.1 j hj p (plaquettesIn_mono
      (inter_subset_inter 𝔖.Y_subset_X (𝔖.Ω_subset j)) hp)
  have hp := 𝔖.D'.plaqLeOnBlocks_of_plaqDev_le hRM ht hplaq hi hdΩ hcells
  have hnorm : S.NormLeOnBlocks hi d ((S.spacing 0 : ℂ) • P) (S.L * q) := by
    refine Scales.normLeOnBlocks_spacing_smul_iff.2 fun μ x hx _ ↦ ?_
    have hxΩ := 𝔖.D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hdΩ hx
    have hx' := (𝔖.D'.toDomSeq.mem_iff x _).1 (𝔖.D'.mem_toDomSeq_Ω.2 hxΩ)
    have hsp : S.spacing i ≤ S.L * 𝔖.D'.spacingAt x := by
      refine (S.spacing_monotone (by omega : i ≤ i - 1 + 1)).trans ?_
      rw [S.spacing_succ]
      exact mul_le_mul_of_nonneg_left (S.spacing_monotone hx') hL.le
    refine (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsize x (hcells hx) μ) hL.le
  have hE := F hrad hmT (hn := hi) (by positivity) (ht'.trans (min_le_right _ _)) hq'
    hp (fun b hb ↦ (G.lieCSubmodule hG).smul_mem _
      (hmem b (bondsIn_mono hcells hb))) hnorm
  have heq : EqOnBondsIn (S.bondCells hi d) W
      (AverageHolo.moveC (U.extend 1).toConfig ((S.spacing 0 : ℂ) • P)) := by
    intro b hb
    rw [hW b (bondsIn_mono hcells hb), expMul, AverageHolo.moveC, Pi.smul_apply,
      Pi.smul_apply, smul_smul]
  refine ⟨_, hE.mem_lieC, hE.norm_le.trans ?_, ?_⟩
  · rw [add_mul, one_mul, mul_assoc]; exact le_add_of_nonneg_right hq
  · rw [Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr heq, hE.complexAverage_eq,
        ← H hrad (by positivity) (ht'.trans (min_le_left _ _)) hp, Data.toComplex_apply,
        hZ.data_eq i hi d hd₁ hd₂, Data.averages_apply_of_le]

/-- The chain configuration as a formed base, using the equation, normalisation
and adjoint bounds of `lem:frame-base`(ii). The constants `A` and `B` bound the
move of the averages and the distance of the transformation from one. -/
theorem HasSupportMovedMinimiser.exists_isFormedBase_of_chainAverages
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A B : ℝ, 0 < c ∧ 1 ≤ A ∧ 0 < B ∧ ∀ {S : Scales}, 2 ≤ S.mT →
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
      ν.a₀v ≤ c → t ≤ c → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      (∀ x ∈ 𝔖₁.X, ∀ m < 𝔖₁.D.toDomSeq.sc x,
        (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
    ∀ {Cfl cg τ₀ s q : ℝ} {Cβ : ℝ → ℝ} {I : FlowArgument N S}
      {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖₁.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g →
      IsBaseRep 𝔖₁ hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config →
      𝔖₁.IsFlowSource ν.rate s U I.move I.exponent →
      max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)) ≤ q → q ≤ nb.τ →
    ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)},
      (∀ l ≤ j, Λ l ⊆ 𝔖₁.D'.Ω l) → X ⊆ 𝔖₁.Y →
    ∀ {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      let W := expMul (S.spacing 0 : ℂ) y I.config
      𝔖₁.D'.IsMinimiserAtDefined hG 𝔖₁.Y ν.a₀v Z (S.complexAverages W) →
      EqOnBondsIn 𝔖₁.Y W ((𝔖₁.D'.minimiserAt hG 𝔖₁.Y Z (S.complexAverages W)).gauge v) →
      (∀ x ∈ 𝔖₁.Y, v x ∈ G.complexified) →
      (∀ x ∈ 𝔖₁.Y, v (bc 𝔖₁.D'.toDomSeq x) = 1) →
      (∀ x ∈ 𝔖₁.Y, ∀ P : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad (v x) P‖ ≤ 2 * ‖P‖ ∧ ‖Ad (v x)⁻¹ P‖ ≤ 2 * ‖P‖) →
      0 ≤ q → q ≤ c → A * q ≤ Kd.Cd * nb.ε → A * q ≤ c →
      Kd.B₆ * (A * q) ≤ c → A * q ≤ nb.η → B * q ≤ c → 2 * (B * q) ≤ nb.η →
      K.IsFormedBase hr hG nb S j Λ X (U.extend 1).toConfig W := by
  obtain ⟨c₁, hc₁, H⟩ := hS.exists_isFormedBase_of_chainMove hK
  obtain ⟨c₂, A, hc₂, hA, F⟩ := LocalisedSetting.exists_chainBaseAverages hr hG L
  obtain ⟨c₃, B, hc₃, hB, J⟩ := LocalisedSetting.exists_norm_gauge_sub_one_le hr hG L
  refine ⟨min c₁ (min c₂ c₃), A, B, by positivity, hA, hB, ?_⟩
  intro S hmT e e' R R' he he' _ 𝔖₁ ν nb Mc hD hR hM hMc hϱ hd hβ hβ₀ heM₁ hT ha₀ ha₁
    U Z t hU hZ hmin ht htc hε hCd hBε ha ht' hZb hZr hax Cfl cg τ₀ s q Cβ I y g
    hfl hbase hs hq hτ j Λ X hΛ hX v W hdef hW hv hbc hAd hq₀ hqc hδε hδc hBδ hδη hγ hγη
  simp only [le_min_iff] at hBε ha ht' hZr hqc hδc hBδ hγ
  have H₁ := hK.minimiserHyp hD hT.toSupport
  have hu : 𝔖₁.D'.MinimiserUniquenessHyp hr 𝔖₁.Y hG ν.a₀v ν.a₁v K.B₃ := by
    rw [ha₀, ha₁]
    exact H₁.toMinimiserUniquenessHyp
  have h₀ : 0 ≤ ν.a₀v := ha₀.symm ▸ K.a₀v_pos.le
  have hrep := (hfl.isBaseRep_chainBaseForm hbase hs).mono hq
  have hflow : 𝔖₁.IsFlowBase hG ν U Z q ⟨W, hfl.chainBaseForm, v⟩ :=
    ⟨hrep, hdef, hW, hv, hbc, hAd⟩
  have hg := J hD.L_eq 𝔖₁ ν K.B₃ hu H₁.hasCollar h₀ ha.2.2 U Z t q _ hU ht ht'.2.2 hax
    hZ hZb hZr.2.2 hflow hqc.2.2
  have hmove := F hD.L_eq hmT 𝔖₁ hD.two_mul_L_le H₁.hasCollar hU hZ ht ht'.2.1 hq₀ hqc.2.1
    (hrep.eq.mono 𝔖₁.Y_subset_X) (fun d hd ↦ hrep.form_mem d (bondsIn_mono 𝔖₁.Y_subset_X hd))
    fun x hx μ ↦ (mul_le_mul_of_nonneg_right (𝔖₁.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖₁.D.spacingAt_pos x).le μ).trans (hrep.unitNorm_le x hx))
  exact H hmT 𝔖₁ hD hR hM hMc hϱ hd hβ hβ₀ hT ha₀ ha₁ hU hZ hmin ht htc hε hCd hBε.1
    hfl hbase hs (hq.trans hτ) hΛ hX hdef (hW.mono hX) (mul_nonneg (zero_le_one.trans hA) hq₀)
    hδε hδc.1 hBδ.1 hδη hmove hγ.1 hγη (fun x hx ↦ ⟨hv x (hX hx), (hg x (hX hx)).1⟩)

end CoreLean.WilsonLoop

end
