module

public import CoreLean.WilsonLoop.Core.BaseDataChart
public import CoreLean.WilsonLoop.Core.FlowStateBase
public import CoreLean.WilsonLoop.Core.FlowStepCurve

/-!
# The bounds of the form of a step of the flow

At a configuration `W_s` of the flow which is a base over the reference field with a small constant, the
form `δ_s` of the step satisfies the first and the third condition of `eq:base` with a constant times
`n̄ = n_𝒜 + e_E` (Core, `lem:collar-flow`, `N(δ_s; x) ≤ C₀n̄(x)`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isFormBoundAt_stepForm`.

## References

* Core `lem:collar-flow`, `eq:flow-equation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal
  BlockFormDirichlet

/-- **The bounds of `δ_s`** (Core, `lem:collar-flow`, the continuity argument).  For the constants `C` of the
operators there is a rate `δ₀ > 0`, and for numbers of the minimiser and a rate `δ ≤ δ₀` there are numbers `ϱ`,
`ϑ > 0` and `C₀` with the following property.  Let `W_s` be a base over the reference field with a constant at
most `ϑ`, let its form differ from the form of `e^{isa₀𝒜}W₀` by at most `ϑ/a`, let `g - 1` be at most `ϑb/a` at the
points of the blocks, and let the sources be at most `ϑ`.  Then `δ_s` satisfies the first and the third condition
of `eq:base` at every site `x` of `Y'` with the constant `C₀(n_𝒜(x) + e_E(x))`. -/
theorem exists_isFormBoundAt_stepForm {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ϱ ϑ C₀ : ℝ, 0 < ϑ ∧ 0 ≤ C₀ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)},
        m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {ν : FlowNumbers} {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {I : FlowArgument N S}, 𝔖.IsFlowSource δ ϑ U I.move I.exponent →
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
        (∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x = x → ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ϑ * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x)) →
        ∀ x ∈ 𝔖.Y, 𝔖.IsFormBoundAt βd (U.extend 1).toConfig
          (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g) x x
          (C₀ * (𝔖.weightedUnitNorm δ (U.extend 1).toConfig I.move x + 𝔖.dataNorm δ I.exponent x)) := by
  obtain ⟨δ₀, hδ₀, hflow⟩ := exists_flowForm_bounds (N := N) hG hL C hβ hβ₁
  obtain ⟨cF, KF, hcF, hKF, hform⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  refine ⟨δ₀, hδ₀, fun {K} hK δ hδ hδ' ↦ ?_⟩
  obtain ⟨ϑP, CD, hϑP, hCD, hpair⟩ := exists_constraintPair_baseData (N := N) hr hG hL hK
  obtain ⟨ϱ, ϑF, C₀, hϑF, hC₀, hbd⟩ := hflow δ hδ hδ' (CD := CD) hCD.le
  have hKF₀ : 0 < KF := zero_lt_one.trans_le hKF
  refine ⟨ϱ, min ϑF (min cF (ϑP / KF)), C₀, lt_min hϑF (lt_min hcF (by positivity)), hC₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U hU
    ν Z hZ I hsrc s hs g τ hτ hτϑ hW hops hA₂ hg x hx
  obtain rfl := hSL
  have hϑ₁ : min ϑF (min cF (ϑP / KF)) ≤ ϑF := min_le_left _ _
  have hϑ₂ : min ϑF (min cF (ϑP / KF)) ≤ cF := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ₃ : min ϑF (min cF (ϑP / KF)) ≤ ϑP / KF := (min_le_right _ _).trans (min_le_right _ _)
  have hϑ₃' {z : ℝ} (hz : z ≤ min ϑF (min cF (ϑP / KF))) : KF * z ≤ ϑP :=
    (le_div_iff₀' hKF₀).1 (hz.trans hϑ₃)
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
  have hYX {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.Y) : b ∈ bondsIn 𝔖.X :=
    mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
  -- the data of the base
  have hbA (y : Site S.size) (hy : y ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D'.spacingAt y *
      ‖logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g) μ y‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le y) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos y).le μ).trans (hW.unitNorm_le y hy))
  have hmoveW := (hform (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htϑ.trans hϑ₂) hZ hτ
    (hτϑ.trans hϑ₂) (fun b hb ↦ hW.form_mem b (hYX hb)) hbA (fun b hb ↦ hW.eq b (hYX hb))).2
  have hKF₁ {z : ℝ} (hz₀ : 0 ≤ z) (hz : z ≤ min ϑF (min cF (ϑP / KF))) : z ≤ ϑP :=
    (le_mul_of_one_le_left hz₀ hKF).trans (hϑ₃' hz)
  have hdL := (hpair 𝔖 hfit hsupp he₁ (regularFields_mono (hKF₁ ht htϑ) hU.mem_regularFields) hZ
    (fun i hi ↦ (hmoveW i hi).mono subset_rfl (hϑ₃' hτϑ))).2
  -- the exponent at the bonds of the layers
  have key (c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
      (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y))
      (z : Site S.size) (hz : z.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 =
        LayerBump.initialFine (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom c) :
      (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈ 𝔖.D'.layerBonds c.scale c.2.1 ∧
      (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈ S.bondsWithin c.scale c.2.1 𝔖.Y ∧
      z = (S.cells c.scale c.2.1).centre ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∧
      bc 𝔖.D'.toDomSeq z = z := by
    have h₁ : z = (S.cells c.scale c.2.1).centre
        ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) := by
      refine Site.cast_injective (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0 (hz.trans ?_)
      exact (𝔖.D'.reblock C.P.size.m₁ he₁).initialFine_eq_cast_levelEmbedding c
    have h₂ : (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈
        𝔖.D'.layerBonds c.scale c.2.1 :=
      (𝔖.D'.reblock C.P.size.m₁ he₁).mem_layerBonds_lbondSite c
    refine ⟨h₂, DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc, h₁, ?_⟩
    rw [h₁]
    exact DomainSeq.cellGauge_centre_of_notMem (D := 𝔖.D') (fun y ↦ y) c.2.1
      ((DomainSeq.mem_layerBonds 𝔖.D').1 h₂).2.1
  have hcY {c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom}
      (hc : (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈
        S.bondsWithin c.scale c.2.1 𝔖.Y) :
      (S.cells c.scale c.2.1).centre ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) ∈ 𝔖.Y :=
    (Scales.mem_bondsWithin.1 hc).1
  unfold stepForm
  refine hbd 𝔖 rfl hee' hR hR' hϱ he₁ (n₀ := m₀) (g := gd) (Y₀ := Y₀) (M₁ := M₁) hm₀ hr' hcol hwide ht
    (htϑ.trans hϑ₁) hτ (hτϑ.trans hϑ₁) hU hW hops hs hsrc.move_mem
    (fun z hz μ ↦ (hA₂ z hz μ).trans hϑ₁) (fun c hc z hz ↦ ?_) (fun c _ d m hm h ↦ hdL c d m hm h) x hx
    (𝔖.dataNorm δ I.exponent x) dataNorm_nonneg (fun c hc z hz ↦ ?_)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := key c hc z hz
    have hzY : z ∈ 𝔖.Y := by rw [h₃]; exact hcY h₂
    refine ⟨(hg z hzY h₄).trans (mul_le_mul_of_nonneg_right hϑ₁
      (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le)),
      (hsrc.norm_exponent_le h₁ h₂).trans hϑ₁, fun hE ↦ ?_⟩
    by_contra hlt
    refine hE (hsrc.exponent_eq_zero c.scale c.2.1 _ h₁ h₂
      ⟨(𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c, Or.inl rfl, ?_⟩)
    have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    rw [← h₃, lt_inv_mul_iff₀ hL₀]
    exact not_le.1 hlt
  · obtain ⟨h₁, h₂, h₃, -⟩ := key c hc z hz
    have h₅ := (dataNorm_le_iff (𝔖 := 𝔖) (δ := δ) (E := I.exponent) (x := x) dataNorm_nonneg).1 le_rfl
      c.scale c.2.1 _ h₁ h₂
    have h₆ : Real.exp (-δ * 𝔖.D'.siteDist x z) * Real.exp (δ * 𝔖.D'.siteDist x z) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [← h₃] at h₅
    have h₇ := mul_le_mul_of_nonneg_right h₅ (Real.exp_pos (δ * 𝔖.D'.siteDist x z)).le
    rw [mul_right_comm, h₆, one_mul] at h₇
    exact h₇

end CoreLean.WilsonLoop.LocalisedSetting
