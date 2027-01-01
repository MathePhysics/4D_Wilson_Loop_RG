module

public import CoreLean.WilsonLoop.Core.FlowRealStep
public import CoreLean.WilsonLoop.Core.FlowStates

/-!
# The transformation of the flow off `Ω'₁`

Core, `lem:collar-flow`(i): "`g = 1` at the sites outside `Ω'₁`".  There the gauge function `κ` of a step and the
site factors vanish, and the points of the blocks are the sites, where `g₀ = 1`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.moveGaugeDeriv_eq_zero`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_gaugeFunction_eq_zero`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowGauge_eq_one`.

## References

* Core `lem:collar-flow`, `eq:flow-gauge-equation`, `eq:site-factors`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Lattices SeqDom SequenceIndex SequenceAverages PairConcrete RetainedGauge RetainedVariational
  BlockFormDirichlet SmallFieldBlocks Filter

open scoped Matrix.Norms.L2Operator Topology

/-- The derivative of the transformation of a gauged move vanishes at the sites off `Ω₁`. -/
theorem moveGaugeDeriv_eq_zero {N : ℕ} {T : Lattices.SeqDom} (U : Config N (SequenceAverages.N0 T))
    (A : Form1 N (SequenceAverages.N0 T)) {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∉ T.Ω 1) :
    moveGaugeDeriv T U A x = 0 := by
  have h : (fun A : Form1 N (SequenceAverages.N0 T) ↦ (principalAdmissibleTransformation T .mean U
      (AverageHolo.moveC U (aC T • A)) x : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ 1 := by
    funext A
    rw [principalAdmissibleTransformation, admissibleTransformationWith_eq_one_of_not_mem _ _ _ _ _ hx,
      Units.val_one]
  rw [moveGaugeDeriv, h, fderiv_fun_const]
  simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, smul_zero]

/-- **The gauge function of a step vanishes off `Ω'₁`** (Core, `lem:collar-flow`: "`κ` vanishes at the sites
outside `Ω'₁`"), at a state whose configuration is a base, for a transformation in the complex group. -/
theorem exists_gaugeFunction_eq_zero {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) {ϑk : ℝ}
    (hϑk : 0 < ϑk) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {Cm : ℝ} {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
          Form1 N S.size → Site S.size → Matrix (Fin N) (Fin N) ℂ},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {I : FlowArgument N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {s : ℂ} {τ₀ τ δ m : ℝ},
        0 ≤ m → ‖s‖ * m ≤ ϑ → 0 ≤ τ → τ ≤ ϑ → τ₀ ≤ ϑ →
        IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config →
        𝔖.IsFlowSource δ m U I.move I.exponent →
        IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g) →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g))).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG (𝔖.flowConfig hG Z I s g)).cast
            (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) ((1 + ν.βd) / 2) τ →
        (∀ x ∈ 𝔖.Y, g x ∈ G.complexified) →
        (∀ x ∈ 𝔖.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ,
          ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖) →
      ∀ x, x ∉ 𝔖.D'.Ω 1 → 𝔨 (I.dataAt s) g
        (Form1.restrictOn (· ∈ 𝔖.Y) (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g)) x = 0 := by
  obtain ⟨ϑ₁, hϑ₁, hstep⟩ :=
    exists_stepForm_eq_lift (N := N) hr hG hL hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  obtain ⟨cM, KM, hcM, -, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨c₀, CΛ, hc₀, -, hΛ⟩ := exists_moveGaugeDeriv_bounds (N := N) G hG hL
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₁ (cM / 2)) (min c₀ ϑk) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨p₁, p₂⟩, p₅, p₇⟩ := hϑl
  have hq : 2 * ϑ ≤ cM := by linarith only [p₂]
  refine ⟨ϑ, hϑp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize he₁ heM₁ hsupp t ht htϑ U hU Z hZ Cm 𝔨 h𝔨 I g s τ₀ τ δ m
    hm hs hτ hτϑ hτ₀ hI hsrc hW hops hgG hgAd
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
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  -- the facts at the state
  obtain ⟨-, hmove₀, -, -, -, hdiffc, hlift⟩ := hstep 𝔖 rfl hR' hsize he₁ hsupp ht
    (htϑ.trans p₁) hU hZ hI (hτ₀.trans p₁) hsrc (hs.trans p₁) (hτϑ.trans p₁) hW
  have hcplx (i : ℕ) (b : Fin 4 × Site (S.cellNum i)) {V' : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}
      (h : ∃ B ∈ G.lieC, ‖B‖ ≤ ε ∧ V' = expU (Complex.I • B) * Z.data.toComplex i b.1 b.2) :
      V' ∈ G.complexified := by
    obtain ⟨B, hB, -, hVB⟩ := h
    rw [hVB]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨B, hB, rfl⟩)
      (G.carrier_le_complexified (Z.data i b.1 b.2).2)
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Form1 N S.size, A = logForm (U.extend 1).toConfig W := ⟨_, rfl⟩
  have hWY : EqOnBondsIn 𝔖.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) := fun b hb ↦ by
    rw [hWdef]; exact ite_eq_left hb
  rw [← hWdef, ← hAdef] at hW hops hlift
  have hAlie : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC := fun b hb ↦ hW.form_mem b (hYX hb)
  have hAs : ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ τ := fun x hx μ ↦
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hW.unitNorm_le x hx))
  -- the transformation at the points of the blocks
  obtain ⟨n, hn⟩ : ∃ n : Site S.size → Matrix (Fin N) (Fin N) ℂ,
    n = 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hnG (x : Site S.size) (hx : x ∈ 𝔖.Y) : n x ∈ G.lieC := by
    obtain ⟨k₁, -, -⟩ := hΛ 𝔖 rfl hRM hcol he₁ ht (htϑ.trans p₅) hU hAlie
      (fun b hb ↦ hsrc.move_mem b (hYX hb)) (fun x hx μ ↦ (hAs x hx μ).trans (hτϑ.trans p₅)) hm x hx
      (fun y hy _ μ ↦ hsrc.mul_norm_move_le hy μ)
    rw [hn]
    unfold stepPoint
    rw [← hWdef, ← hAdef]
    exact GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hgG x hx))
      ((G.lieCSubmodule hG).neg_mem k₁)
  -- the curve of data
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ComplexData N S, V = fun σ ↦ (I.dataAt (s + σ)).gauge
    (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) • n x)) := ⟨_, rfl⟩
  have hV₀ : V 0 = I.dataAt s := by
    rw [hV]
    funext i
    by_cases hi : i ≤ S.k
    · funext μ y
      simp only [add_zero, zero_smul, expU_zero]
      rw [ComplexData.gauge_apply_of_le _ _ hi]
      change (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
      rw [one_mul, inv_one, mul_one]
    · simp only [add_zero, zero_smul, expU_zero]
      exact dite_eq_right hi
  have hnear : ∀ᶠ σ : ℂ in 𝓝 0, ‖s + σ‖ * m ≤ 2 * ϑ := by
    have h₁ : ContinuousAt (fun σ : ℂ ↦ ‖s + σ‖ * m) 0 := by fun_prop
    refine (h₁.eventually (gt_mem_nhds ?_)).mono fun _ h₂ ↦ h₂.le
    beta_reduce
    rw [add_zero]
    linarith only [hs, hϑp]
  have hdat' {σ : ℂ} (hσ : ‖s + σ‖ * m ≤ 2 * ϑ) := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht
    (htϑ.trans (by linarith only [hq, hϑp])) hZ (by positivity) hq hI
    (hτ₀.trans (by linarith only [hϑp])) hsrc (s := s + σ) hσ
  have hdiff (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
      (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) :
      DifferentiableAt ℂ (fun σ ↦ (V σ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    rw [hV]
    exact 𝔖.differentiableAt_dataAt_gauge
      ((hdat' hnear.self_of_nhds).1 i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2) n
  have hVcplx : ∀ᶠ σ in 𝓝 (0 : ℂ), ∀ i (hi : i ≤ S.k),
      ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y, V σ i b.1 b.2 ∈ G.complexified := by
    filter_upwards [hnear] with σ hσ i hi b hb
    rw [hV]
    refine hcol.gauge_cellGauge_mem G.complexified (fun x hx ↦ ?_) (Finset.mem_inter.1 hb).2
      (hcplx i b ((hdat' hσ).2 i hi b hb))
    have h₁ : σ • (-Complex.I) • n x = Complex.I • ((-σ) • n x) := by
      rw [smul_smul, smul_smul]; congr 1; ring
    rw [h₁]
    exact Subgroup.subset_closure
      ⟨_, (G.lieCSubmodule hG).smul_mem (-σ) (hnG x hx), rfl⟩
  -- the datum
  obtain ⟨d, hd⟩ : ∃ d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ,
    d = 𝔖.stepDatum hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  rw [← hd] at hlift
  have hderd : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      HasDerivAt (fun σ ↦ 𝔖.dataConstraint he₁ ((V σ).gauge (𝔖.D'.cellGauge g))
        ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c) (d c) 0 := fun c hc ↦ by
    rw [hV, hn, hd]
    exact (hdiffc c hc).hasDerivAt
  obtain ⟨-, hκ, -, -, -⟩ := h𝔨.derivative hτ (hτϑ.trans p₇) hmove₀
    hgG hgAd hW hWY hops (V := V) hV₀ hdiff hVcplx
    (d := d) hderd rfl
  intro x hx
  rw [hlift]
  exact hκ x hx

/-- **The transformation of the flow is `1` off `Ω'₁`** (Core, `lem:collar-flow`(i)): if the configurations after
the `n` steps satisfy the bounds of a state, then after each step the transformation is `1` at the sites of `Y'` off
`Ω'₁`. -/
theorem exists_flowGauge_eq_one {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (C : BaseConstants N L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate)
    (hβ₁ : ν.βd < 1) {ϑk Cy c : ℝ} (hϑk : 0 < ϑk) (hCy : 0 ≤ Cy) (hc : 0 ≤ c) :
    ∃ ϑ ϱ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
        ϱ ≤ (S.L : ℝ) ^ e' → S.L ≤ R * S.L ^ e → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + ν.βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {Cm : ℝ} {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
          Form1 N S.size → Site S.size → Matrix (Fin N) (Fin N) ℂ},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∀ {ϑ' : ℝ}, 0 ≤ ϑ' → ϑ' ≤ ϑ → ∀ {n : ℕ}, 0 < n → ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I →
        (∀ k ≤ n, 𝔖.IsFlowState hG ν.rate ν.βd Cy c (U.extend 1).toConfig Z I ((k : ℝ) / n)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k)) → ∀ k ≤ n,
        ∀ x ∈ 𝔖.Y, x ∉ 𝔖.D'.Ω 1 →
          𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k x = 1 := by
  obtain ⟨ϑB, Cτ, ϱ, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ hβ₁ hCy hc
  obtain ⟨ϑ₂, hϑ₂, hzero⟩ :=
    exists_gaugeFunction_eq_zero (N := N) hr hG hL C hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  -- the threshold
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = min ϑk ϑ₂ := ⟨_, rfl⟩
  have hpp : 0 < p₀ := by rw [hp₀]; positivity
  have p₁ : p₀ ≤ ϑk := hp₀ ▸ min_le_left _ _
  have p₄ : p₀ ≤ ϑ₂ := hp₀ ▸ min_le_right _ _
  have hCτ₀ : 0 < Cτ := zero_lt_one.trans_le hCτ
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min ϑB (p₀ / (2 * Cτ)) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑB' : ϑ ≤ ϑB := by rw [hϑ]; exact min_le_left _ _
  have hϑQ : 2 * Cτ * ϑ ≤ p₀ := by
    rw [← le_div_iff₀' (by positivity), hϑ]; exact min_le_right _ _
  have r₁ : Cτ * (ϑ + ϑ) ≤ p₀ := by linarith only [hϑQ]
  have r₃ : ϑ ≤ p₀ := by
    have h₁ : 1 * ϑ ≤ Cτ * ϑ := mul_le_mul_of_nonneg_right hCτ hϑ₀.le
    linarith only [h₁, hϑQ, hϑ₀]
  refine ⟨ϑ, ϱ, hϑ₀, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize hϱ hRM₁ hX he₁ heM₁ hsupp t ht htϑ U hU hops Z hZ Cm 𝔨 h𝔨 ϑ'
    hϑ'₀ hϑ' n hn τ₀ I hI hst k
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : Cτ * (t + ϑ') ≤ p₀ :=
    (mul_le_mul_of_nonneg_left (add_le_add htϑ hϑ') hCτ₀.le).trans r₁
  have hτ₀ : 0 ≤ Cτ * (t + ϑ') := by positivity
  -- the point of the block of a site off `Ω'₁`
  have hsc {x : Site S.size} (hx : x ∉ 𝔖.D'.Ω 1) : 𝔖.D'.toDomSeq.sc x = 0 := by
    by_contra h
    exact hx (𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 h)))
  have hbc {x : Site S.size} (hx : x ∉ 𝔖.D'.Ω 1) : bc 𝔖.D'.toDomSeq x = x := by
    refine bc_eq_self_of_inLat (S := 𝔖.D'.toDomSeq) (y := x) ?_
    rw [hsc hx]
    exact fun ν ↦ ⟨(x ν).val, by simp⟩
  induction k with
  | zero =>
    intro _ x hxY hx
    have h₁ := hI.isFlowBase.gauge_bc x hxY
    rwa [hbc hx] at h₁
  | succ k ih =>
    intro hk x hxY hx
    have hk' : k ≤ n := by omega
    have hs₀ : 0 ≤ (k : ℝ) / n := by positivity
    have hs₁ : (k : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hk'
    have hsn : ‖(((k : ℝ) / n : ℝ) : ℂ)‖ * ϑ' ≤ p₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs₀]
      exact ((mul_le_mul_of_nonneg_right hs₁ hϑ'₀).trans_eq (one_mul ϑ')).trans (hϑ'.trans r₃)
    obtain ⟨h₁, -, hAd, -⟩ := hbase 𝔖 hSL hR' hsize hϱ hRM₁ hX hsupp ht (htϑ.trans hϑB') hU hZ hϑ'₀
      (hϑ'.trans hϑB') hI hs₀ hs₁ (hst k hk')
    have h₂ := hzero 𝔖 hSL hR' hsize he₁ hsupp ht (htϑ.trans (r₃.trans p₄)) hU hZ h𝔨 (I := I)
      (g := 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) (s := (((k : ℝ) / n : ℝ) : ℂ))
      (δ := ν.rate) hϑ'₀ (hsn.trans p₄) hτ₀ (hτ.trans p₄) (hI.le.trans (hϑ'.trans (r₃.trans p₄)))
      hI.isFlowBase.isBaseRep hI.isFlowSource h₁ (hops hτ₀ (hτ.trans p₁) h₁) (hst k hk').gauge_mem hAd x hx
    have e₃ : (((k : ℝ) / n : ℝ) : ℂ) = (k : ℂ) / n := by push_cast; rfl
    rw [e₃] at h₂
    have h₃ : 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I ((k : ℂ) / n)
        (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) (bc 𝔖.D'.toDomSeq x) = 0 := by
      rw [hbc hx, stepPoint, moveGaugeDeriv_eq_zero, neg_zero, Ad, mul_zero, zero_mul]
      rw [(𝔖.D'.reblock C.P.size.m₁ he₁).ef_mem_toSeqDom_Ω, Site.cast_cast_symm]
      exact hx
    change 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I (n : ℂ)⁻¹ ((k : ℂ) / n)
      (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) x = 1
    rw [stepGauge, h₂, h₃, ih hk' x hxY hx]
    simp only [smul_zero, expU_zero, mul_one]

end CoreLean.WilsonLoop.LocalisedSetting
