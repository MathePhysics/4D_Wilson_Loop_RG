module

public import CoreLean.WilsonLoop.Core.FlowModulusStep
public import CoreLean.WilsonLoop.Core.FlowStates
public import CoreLean.WilsonLoop.Core.FlowStepDatumLift

/-!
# The form `δ_s` of the flow is close to the move

At a state of the flow whose configuration `W_s` is a base, the form `δ_s` of the step differs from the move `𝒜` at a
site `x ∈ Y'` by at most `C₀(u + (b/a)^β(x)(n^β_𝒜(x) + e'_E(x)))`, with the modulus `(r/b)^β` of the first differences,
if the form of `W_s` and that of the path of the data differ by at most `u e^{δd'(x, ·)}` in the unit.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasModulusAt_stepForm_sub`

## References

* Core `lem:collar-flow`, "(ii), the closeness", `eq:flow-majorant`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Transports WalkLocal SFBounds Lattices SequenceIndex SequenceAverages PairConcrete BlockFormDirichlet
  RetainedGauge RetainedVariational SmallFieldBlocks

/-- **The form of a step at a state is close to the move** (Core, `lem:collar-flow`, "(ii), the closeness"). -/
theorem exists_hasModulusAt_stepForm_sub {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ϱ ϑ C₀ : ℝ, 0 < ϑ ∧ 0 ≤ C₀ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)},
        m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {τ₀ : ℝ} {I : FlowArgument N S}, IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config → τ₀ ≤ ϑ →
        𝔖.IsFlowSource δ ϑ U I.move I.exponent →
      ∀ {s : ℂ}, ‖s‖ ≤ 1 → ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {τ : ℝ}, 0 ≤ τ → τ ≤ ϑ →
        IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g) →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g))).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG (𝔖.flowConfig hG Z I s g)).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + βd) / 2) τ →
        (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt x *
          ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g) μ x -
            logForm (U.extend 1).toConfig
              (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) μ x‖ ≤ ϑ) →
        (∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x = x → g x ∈ G.complexified ∧
          ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ∧
          (𝔖.D'.toDomSeq.sc x = 0 → g x = 1)) →
        ∀ x ∈ 𝔖.Y, ∀ β, 0 < β → β ≤ βd → ∀ u : ℝ, 0 ≤ u →
        (∀ z ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt z *
          ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g) μ z -
            logForm (U.extend 1).toConfig
              (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) μ z‖ ≤ u * Real.exp (δ * 𝔖.D'.siteDist x z)) →
        HasModulusAt β (U.extend 1).toConfig (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g - I.move)
          (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
          (C₀ * (u + (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
            (𝔖.holderUnitNorm δ β (U.extend 1).toConfig I.move x + 𝔖.dataNorm (δ / 2) I.exponent x))) := by
  obtain ⟨δ₀, hδ₀, hflow⟩ := exists_flowForm_sub_bounds (N := N) hG hL C hβ hβ₁
  obtain ⟨cF, KF, hcF, hKF, hform⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  refine ⟨δ₀, hδ₀, fun {K} hK {ν} hν₀ hν₁ hνr hνb hνβ δ hδ hδ' ↦ ?_⟩
  subst hνβ
  obtain ⟨ϑP, CD, hϑP, hCD, hpair⟩ := exists_constraintPair_baseData (N := N) hr hG hL hK
  obtain ⟨ϱ, ϑF, C₀, hϑF, hC₀, hbd⟩ := hflow δ hδ hδ' (CD := CD) hCD.le
  obtain ⟨ϑE, hϑE, hlift⟩ := exists_stepForm_eq_lift (N := N) hr hG hL hK hν₀ hν₁ hνr hνb (ϑk := 1) one_pos
  have hKF₀ : 0 < KF := zero_lt_one.trans_le hKF
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑF ϑE) (min (min cF (1 / 256)) (ϑP / KF)) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ₁ : ϑ ≤ ϑF := hϑ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hϑ₂ : ϑ ≤ ϑE := hϑ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hϑ₃ : ϑ ≤ cF := hϑ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hϑ₄ : ϑ ≤ 1 / 256 := hϑ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hϑ₅ : KF * ϑ ≤ ϑP := (le_div_iff₀' hKF₀).1 (hϑ ▸ (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ϱ, ϑ, C₀, hϑ₀, hC₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U hU
    Z hZ τ₀ I hI hτ₀ hsrc s hs g τ hτ hτϑ hW hops hA₂ hg x hx β hβ₀ hβd u hu hun
  obtain rfl := hSL
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hmT : 2 ≤ S.mT := K.two_le_eM₁.trans (hfit.eM₁_le.trans he')
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hwide₀ : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  have hwide : (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) := hwide₀
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - C.P.size.m₁)) * S.L ^ C.P.size.m₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hcol₁ : (𝔖.D'.reblock C.P.size.m₁ he₁).HasCollar 𝔖.Y := hcol
  have hYX {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.Y) : b ∈ bondsIn 𝔖.X :=
    mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
  -- the data of the base
  have hbA (y : Site S.size) (hy : y ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt y *
      ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g) μ y‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le y) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos y).le μ).trans (hW.unitNorm_le y hy))
  have hmoveW := (hform (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htϑ.trans hϑ₃) hZ hτ
    (hτϑ.trans hϑ₃) (fun b hb ↦ hW.form_mem b (hYX hb)) hbA (fun b hb ↦ hW.eq b (hYX hb))).2
  have hϑP' : ϑ ≤ ϑP := (le_mul_of_one_le_left hϑ₀.le hKF).trans hϑ₅
  have hdL := (hpair 𝔖 hfit hsupp he₁ (regularFields_mono (htϑ.trans hϑP') hU.mem_regularFields) hZ
    (fun i hi ↦ (hmoveW i hi).mono subset_rfl ((mul_le_mul_of_nonneg_left hτϑ hKF₀.le).trans hϑ₅))).2
  obtain ⟨-, -, -, hpairW, hdatW, -, -⟩ := hlift 𝔖 rfl hR' hsize he₁ hsupp ht (htϑ.trans hϑ₂) hU hZ hI
    (hτ₀.trans hϑ₂) hsrc (s := s) ((mul_le_of_le_one_left hϑ₀.le hs).trans hϑ₂) (g := g) (hτϑ.trans hϑ₂) hW
  have hcutA : EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig
      (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g))) (𝔖.flowConfig hG Z I s g) :=
    fun b hb ↦ (𝔖.cutConfig_eq_expMul _ _ b hb).trans (hW.eq b (hYX hb)).symm
  have hcutA₂ := (𝔖.logForm_expMul_move hI hsrc hϑ₄ hτ₀ (mul_le_of_le_one_left hϑ₀.le hs)).1
  have hdataA {b : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom}
      (hb : b ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
      𝔖.baseData he₁ Z (𝔖.flowConfig hG Z I s g) b = layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom
        ((𝔖.cutConfig (U.extend 1).toConfig (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g))).cast
          (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) b := by
    refine Eq.trans ?_ (((𝔖.D'.reblock C.P.size.m₁ he₁).layerData_cast _ b).trans
      ((𝔖.D'.reblock C.P.size.m₁ he₁).toLayer_complexAverages_congr hRM₁ hcol₁ hcutA hb)).symm
    exact ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
      (W := S.complexAverages (𝔖.flowConfig hG Z I s g)) (W' := Z.data.toComplex) b.2.1
      (b := (b.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite b))
      (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hb)
  -- the exponent at the bonds of the layers
  have key (c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
      (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y))
      (z : Site S.size) (hz : z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
        LayerBump.initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c) :
      (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈ 𝔖.D'.layerBonds c.scale c.2.1 ∧
      (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈ S.bondsWithin c.scale c.2.1 𝔖.Y ∧
      z = (S.cells c.scale c.2.1).centre ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) :=
    ⟨(𝔖.D'.reblock C.P.size.m₁ he₁).mem_layerBonds_lbondSite c,
      DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc,
      Site.cast_injective (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0
        (hz.trans ((𝔖.D'.reblock C.P.size.m₁ he₁).initialFine_eq_cast_levelEmbedding c))⟩
  have hmove (z : Site S.size) (hz : z ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D.spacingAt z * ‖I.move μ z‖ ≤ ϑF := by
    have h₁ := mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (c := I.move) (x := z) (𝔖.D.spacingAt_pos z).le μ
    have h₂ := le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := (U.extend 1).toConfig) (c := I.move) (x := z)
      (𝔖.Y_subset_plusSites hz)
    rw [𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₂
    have h₃ := hsrc.norm_le z hz
    have h₄ : 0 ≤ 𝔖.dataNorm δ I.exponent z := dataNorm_nonneg
    linarith only [h₁, h₂, h₃, h₄, hϑ₁]
  have hres := hbd 𝔖 rfl hee' hR hR' hϱ he₁ (n₀ := m₀) (g := gd) (Y₀ := Y₀) (M₁ := M₁) hm₀ hr' hcol hwide ht
    (htϑ.trans hϑ₁) hτ (hτϑ.trans hϑ₁) hU hW hops (θ := g) (V := 𝔖.baseData he₁ Z (𝔖.flowConfig hG Z I s g))
    (E := 𝔖.layerExponent he₁ I) hs hsrc.move_mem (fun z hz μ ↦ (hA₂ z hz μ).trans hϑ₁) hmove
    (fun z hz hzb ↦ ⟨(hg z hz hzb).1, (hg z hz hzb).2.1.trans (mul_le_mul_of_nonneg_right hϑ₁
      (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)), (hg z hz hzb).2.2⟩)
    (fun c hc z hz ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := key c hc z hz
      refine ⟨(hsrc.norm_exponent_le h₁ h₂).trans hϑ₁, fun hE ↦ ?_⟩
      by_contra hlt
      refine hE (hsrc.exponent_eq_zero c.scale c.2.1 _ h₁ h₂
        ⟨(𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c, Or.inl rfl, ?_⟩)
      have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
      rw [← h₃, lt_inv_mul_iff₀ hL₀]
      exact not_le.1 hlt)
    hpairW (fun c hc ↦ hdataA hc)
    (fun c hc ↦ by
      rw [← hdataA hc, ← hdatW c hc]
      refine ((𝔖.D'.reblock C.P.size.m₁ he₁).toLayer_gauge_cellGauge_eq (I.dataAt s) g c).trans ?_
      have h₁ : layerData (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom ((𝔖.cutConfig (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config))).cast
          (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) c =
          (S.complexAverages (expMul (S.spacing 0 : ℂ) (s • I.move) I.config)).toLayer
            (𝔖.D'.reblock C.P.size.m₁ he₁) c :=
        ((𝔖.D'.reblock C.P.size.m₁ he₁).layerData_cast _ c).trans
          ((𝔖.D'.reblock C.P.size.m₁ he₁).toLayer_complexAverages_congr hRM₁ hcol₁ hcutA₂ hc)
      rw [h₁]
      rfl)
    (fun c _ d m hm h ↦ hdL c d m hm h) x hx β hβ₀ hβd u (𝔖.dataNorm (δ / 2) I.exponent x) hu dataNorm_nonneg hun
    (fun c hc z hz ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := key c hc z hz
      have h₅ := (dataNorm_le_iff (𝔖 := 𝔖) (δ := δ / 2) (E := I.exponent) (x := x) dataNorm_nonneg).1 le_rfl
        c.scale c.2.1 _ h₁ h₂
      have h₆ : Real.exp (-(δ / 2) * 𝔖.D'.siteDist x z) * Real.exp (δ / 2 * 𝔖.D'.siteDist x z) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [← h₃] at h₅
      have h₇ := mul_le_mul_of_nonneg_right h₅ (Real.exp_pos (δ / 2 * 𝔖.D'.siteDist x z)).le
      rw [mul_right_comm, h₆, one_mul] at h₇
      refine h₇.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dataNorm_nonneg)
      exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) (𝔖.D'.siteDist_nonneg x z))
  refine ⟨hres.1, fun z γ hγ hd ↦ ?_⟩
  push_cast
  exact hres.2 z γ hγ hd

end CoreLean.WilsonLoop.LocalisedSetting

end

end
