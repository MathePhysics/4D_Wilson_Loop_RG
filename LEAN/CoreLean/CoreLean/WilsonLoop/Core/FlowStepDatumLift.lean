module

public import CoreLean.WilsonLoop.Core.BaseDataChart
public import CoreLean.WilsonLoop.Core.FlowStepData
public import CoreLean.WilsonLoop.Core.ReferenceCentreAverages
public import CoreLean.WilsonLoop.Core.ReferenceCentreDefined
public import CoreLean.WilsonLoop.Core.StepPointBounds

/-!
# The form of a step as the lift of the derivative of the data

Core, `lem:collar-flow`, `eq:flow-gauge-equation`: at a state of the flow the form `δ_s` of a step is, on the
bonds of `Y'`, the lift `H₁[W_s]` of the derivative at `σ = 0` of the constraint field of the transformed data
`𝖣_{s+σ}` against `𝖣_s`.  In this form `δ_s` depends on the data only, so that its holomorphy in the
parameters and its values in `𝔤` are those of the constraint field and of the lift.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.stepDatum`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_stepForm_eq_lift`.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:constraint-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal
  BlockFormDirichlet Filter Metric

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The lift `H₁` reads its data on the bonds of the layers in the domain. -/
theorem _root_.CoreLean.WalkLocal.dirichletH1_congr_of_mem_retained {S₁ : Lattices.SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) {Ω : Set (CoreLean.Tor (CoreLean.Lattices.ellT S₁.L S₁.mT))}
    (V : Config N (SequenceAverages.N0 S₁)) (J : Form1 N (SequenceAverages.N0 S₁))
    {d d' : LBond S₁ → Mat} (h : ∀ c ∈ retainedLayerBonds S₁ Ω, d c = d' c) :
    dirichletH1 hG Ω V J d = dirichletH1 hG Ω V J d' := by
  have h₁ : retainedLayerRestrictL Ω d = retainedLayerRestrictL Ω d' :=
    funext fun c ↦ h c.val c.property
  rw [← dirichletH1_extend_restrict hG V J d, h₁, dirichletH1_extend_restrict hG V J d']

/-- The lift reads its data on the bonds of the layers in the support. -/
theorem lift_congr [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {hG : G.LieInput} {e₁ : ℕ}
    (he₁ : e₁ ≤ e') {U W : Config N S.size} {A : Form1 N S.size}
    {d d' : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat}
    (h : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y), d c = d' c) :
    𝔖.lift hG he₁ U A W d = 𝔖.lift hG he₁ U A W d' :=
  congrArg (fun F ↦ Form1.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm F)
    (dirichletH1_congr_of_mem_retained hG _ _ h)

/-- **The datum of a step** (Core, `lem:collar-flow`, `eq:flow-datum`): the derivative at `σ = 0` of the
constraint field of the data at `s + σ`, transformed at the points of the blocks by the step and then by
`g_s`, against the transformed data at `s`. -/
def stepDatum [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (U : Config N S.size) (Z : MinimiserCentre G S) (I : FlowArgument N S) (s : ℂ)
    (g : Site S.size → (Mat)ˣ) : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat := fun c ↦
  deriv (fun σ : ℂ ↦ 𝔖.dataConstraint he₁
    (((I.dataAt (s + σ)).gauge (𝔖.D'.cellGauge fun x ↦
      expU (σ • (-Complex.I) • 𝔖.stepPoint hG he₁ U Z I s g x))).gauge (𝔖.D'.cellGauge g))
    ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c) 0

/-- **The form of a step is the lift of its datum** (Core, `lem:collar-flow`, `eq:flow-gauge-equation`): there
is `ϑ > 0`, which depends on the numbers of the centre and on a bound `ϑ_k > 0`, such that at a state whose
configuration `W_s` is a base with a constant `τ ≤ ϑ` the averages which enter `𝖣_s` are defined, `𝖣_s` is a move of
the data of the centre of the size `ϑ_k`, the minimiser at `𝖣_s` is defined, the constraint field is holomorphic
at the averages of `W_s`, which are the transformed data, and `δ_s` is the lift of the datum on the bonds
of `Y'`. -/
theorem exists_stepForm_eq_lift {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) {ϑk : ℝ}
    (hϑk : 0 < ϑk) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {τ₀ δ m : ℝ} {I : FlowArgument N S},
        IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config → τ₀ ≤ ϑ →
        𝔖.IsFlowSource δ m U I.move I.exponent →
      ∀ {s : ℂ}, ‖s‖ * m ≤ ϑ → ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      ∀ {τ : ℝ}, τ ≤ ϑ → IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) b) ∧
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) ϑk (I.dataAt s i)) ∧
      𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z (I.dataAt s) ∧
      AnalyticAt ℂ (constraintPair (𝔖.baseData he₁ Z (𝔖.flowConfig hG Z I s g))) (0, 0) ∧
      (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        ((I.dataAt s).gauge (𝔖.D'.cellGauge g)).toLayer (𝔖.D'.reblock e₁ he₁) c =
          𝔖.baseData he₁ Z (𝔖.flowConfig hG Z I s g) c) ∧
      (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        DifferentiableAt ℂ (fun σ : ℂ ↦ 𝔖.dataConstraint he₁
          (((I.dataAt (s + σ)).gauge (𝔖.D'.cellGauge fun x ↦ expU (σ • (-Complex.I) •
            𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g x))).gauge (𝔖.D'.cellGauge g))
          ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c) 0) ∧
      Form1.restrictOn (· ∈ 𝔖.Y) (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g) =
        𝔖.lift hG he₁ (U.extend 1).toConfig
          (logForm (U.extend 1).toConfig (𝔖.flowConfig hG Z I s g)) (𝔖.flowConfig hG Z I s g)
          (𝔖.stepDatum hG he₁ (U.extend 1).toConfig Z I s g) := by
  obtain ⟨cM, KM, hcM, hKM, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨cF, KF, hcF, hKF, hform⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  obtain ⟨cS, hcS, hstep⟩ := exists_hasDerivAt_dataConstraint_step (N := N) G hG hL
  obtain ⟨ϑP, CD, hϑP, -, hpair⟩ := exists_constraintPair_baseData (N := N) hr hG hL hK
  obtain ⟨ϑ₄, hϑ₄, hav⟩ :=
    exists_complexAverages_minimiserAt_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  obtain ⟨ϑ₅, hϑ₅, hdef⟩ :=
    exists_isMinimiserAtDefined_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  -- the threshold
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = min (min (min cM cF) (cS / 4))
    (min (min (1 / 256) ϑP) (min (min ϑ₄ ϑ₅) ϑk)) := ⟨_, rfl⟩
  have hpp : 0 < p := by rw [hp]; positivity
  have hpl := hp.le
  simp only [le_min_iff] at hpl
  obtain ⟨⟨⟨p₁, p₂⟩, p₄⟩, ⟨p₅, p₆⟩, ⟨p₇, p₈⟩, p₉⟩ := hpl
  have hKM₀ : 0 < KM := zero_lt_one.trans_le hKM
  have hKF₀ : 0 < KF := zero_lt_one.trans_le hKF
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = p / (2 * KM * KF) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑD : 2 * KM * KF * ϑ ≤ p := (le_div_iff₀' (by positivity)).1 hϑ.le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * ϑ := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hKMq : KM * q ≤ p := by
    have h₁ : KM * q * 1 ≤ KM * q * KF := mul_le_mul_of_nonneg_left hKF (by positivity)
    have h₂ : KM * q * KF = 2 * KM * KF * ϑ := by rw [hq]; ring
    linarith only [h₁, h₂, hϑD]
  have hqp : q ≤ p := (le_mul_of_one_le_left hq₀.le hKM).trans hKMq
  have hϑq : 2 * ϑ ≤ q := hq.ge
  have hϑ₀p : ϑ ≤ p := by linarith only [hϑq, hqp, hϑp]
  have hKFϑ : KF * ϑ ≤ p := by
    have h₁ : KF * ϑ * 1 ≤ KF * ϑ * (2 * KM) := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le one_le_two hKM) (by positivity)
    have h₂ : KF * ϑ * (2 * KM) = 2 * KM * KF * ϑ := by ring
    linarith only [h₁, h₂, hϑD]
  refine ⟨ϑ, hϑp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize e₁ he₁ heM₁ hsupp t ht htϑ U hU Z hZ τ₀ δ m I
    hI hτ₀ hsrc s hs g τ hτϑ hW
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
  have hwide : (𝔖.D'.reblock e₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) := hwide₀
  have hUt := hU.mem_regularFields
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  -- the data of the base and the configuration
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Form1 N S.size, A = logForm (U.extend 1).toConfig W := ⟨_, rfl⟩
  have hWY : EqOnBondsIn 𝔖.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) := fun b hb ↦ by
    rw [hWdef]; exact ite_eq_left hb
  rw [← hWdef, ← hAdef] at hW ⊢
  have hAlie : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC := fun b hb ↦ hW.form_mem b (hYX hb)
  have hAs : ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ τ := fun x hx μ ↦
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hW.unitNorm_le x hx))
  have hWA : EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) :=
    fun b hb ↦ hW.eq b (hYX hb)
  have hcutA : EqOnBondsIn 𝔖.Y (𝔖.cutConfig (U.extend 1).toConfig A) W :=
    fun b hb ↦ (𝔖.cutConfig_eq_expMul _ _ b hb).trans (hWA b hb).symm
  -- the data at `s`
  obtain ⟨hdef₀, hmove₀⟩ := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht
    (htϑ.trans (hϑ₀p.trans p₁)) hZ hq₀.le (hqp.trans p₁) hI
    (hτ₀.trans (by linarith only [hϑq, hϑp])) hsrc (s := s)
    (hs.trans (by linarith only [hϑq, hϑp]))
  have hmono : ∀ c : ℝ, p ≤ c → ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) c (I.dataAt s i) :=
    fun c hc i hi ↦ (hmove₀ i hi).mono subset_rfl (hKMq.trans hc)
  have hdefM := hdef 𝔖 hfit hsupp (regularFields_mono (htϑ.trans (hϑ₀p.trans p₈)) hUt) hZ (hmono ϑ₅ p₈)
  -- the averages of the configuration
  have havW := 𝔖.complexAverages_eq_gauge_of_eq
    (fun i hi b hb hbY ↦ H.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
      (Scales.mem_bondsWithin.1 hbY).2)
    (hav 𝔖 hmT hfit hsupp (regularFields_mono (htϑ.trans (hϑ₀p.trans p₇)) hUt) hZ (hmono ϑ₄ p₇)) hWY
  have hmoveW := (hform (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htϑ.trans (hϑ₀p.trans p₂)) hZ
    hϑp.le (hϑ₀p.trans p₂) hAlie (fun x hx μ ↦ (hAs x hx μ).trans hτϑ) hWA).2
  have hpairW := (hpair 𝔖 hfit hsupp he₁ (regularFields_mono (htϑ.trans (hϑ₀p.trans p₆)) hUt) hZ
    (W := W) fun i hi ↦ (hmoveW i hi).mono subset_rfl (hKFϑ.trans p₆)).1
  have hbd (c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom)
      (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
      𝔖.baseData he₁ Z W c = (S.complexAverages W).toLayer (𝔖.D'.reblock e₁ he₁) c :=
    ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
      (W := S.complexAverages W) (W' := Z.data.toComplex) c.2.1
      (b := (c.1.2.2, (𝔖.D'.reblock e₁ he₁).lbondSite c))
      (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)
  -- the derivative of the datum
  obtain ⟨hA₂W, hA₂⟩ := 𝔖.logForm_expMul_move hI hsrc (hqp.trans p₅)
    (hτ₀.trans (by linarith only [hϑq, hϑp])) (hs.trans (by linarith only [hϑq, hϑp]))
  have hdd := hstep 𝔖 rfl hmT hRM hcol he₁ hwide ht
    (htϑ.trans (hϑ₀p.trans (p₄.trans (by linarith only [hcS])))) hU (W := W) (I := I) (s := s) (g := g)
    (fun b hb ↦ ⟨hAlie b hb, (hA₂ b.2 (mem_bondsIn.1 hb).1 b.1).1⟩)
    (fun x hx μ ↦ ⟨(hAs x hx μ).trans (hτϑ.trans (hϑ₀p.trans (p₄.trans (by linarith only [hcS])))),
      (hA₂ x hx μ).2.trans (by linarith only [hqp, p₄])⟩) hcutA hA₂W havW
    (V := 𝔖.baseData he₁ Z W) hpairW hbd
    (υ := fun σ x ↦ expU (σ • (-Complex.I) • 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g x))
    (fun σ x ↦ by unfold stepPoint; rw [← hWdef, ← hAdef])
  have hRM₁ : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hresΔ := 𝔖.restrictOn_flowForm (hG := hG) (he₁ := he₁) hRM₁
    (retainedFluctuation_wideDom_of_isWide hwide) (U := (U.extend 1).toConfig) (W := W) (A := A)
    (A₂ := logForm (U.extend 1).toConfig (expMul (S.spacing 0 : ℂ) (s • I.move) I.config))
    (H := I.move) (V := 𝔖.baseData he₁ Z W) (θ := g) (E := 𝔖.layerExponent he₁ I) (s := s)
  rw [𝔖.moveC_cast_cutForm] at hresΔ
  refine ⟨hdef₀, hmono ϑk p₉, hdefM, hpairW, fun c hc ↦ ?_, fun c hc ↦ (hdd c hc).differentiableAt, ?_⟩
  · rw [hbd c hc]
    exact (havW c.scale c.2.1 (c.1.2.2, (𝔖.D'.reblock e₁ he₁).lbondSite c)
      ((𝔖.D'.reblock e₁ he₁).mem_layerBonds_lbondSite c)
      (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)).symm
  · unfold stepForm
    rw [← hWdef, ← hAdef]
    exact hresΔ.trans (𝔖.lift_congr he₁ fun c hc ↦ (hdd c hc).deriv.symm)

end CoreLean.WilsonLoop.LocalisedSetting
