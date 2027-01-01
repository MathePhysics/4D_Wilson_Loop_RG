module

public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
public import CoreLean.WilsonLoop.Core.ConstraintFieldReal
public import CoreLean.WilsonLoop.Core.FlowStepDatumLift
public import CoreLean.WilsonLoop.Core.StepPointBounds
public import CoreLean.WilsonLoop.Core.MinimiserDerivative
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# A step of the flow at real arguments

Core, `lem:collar-flow` (the last sentence of (i)): for a gauge field `W₀` and a transformation with values in
`G`, and for `𝒜`, `E` with values in `𝔤`, the data `𝖣_s` at a real `s` are in `G`, the configuration `W_s` is in
`G`, the datum of a step is in `𝔤`, and the transformation after the step is in `G`.

## Main statements

* `CoreLean.WilsonLoop.FlowArgument.dataAt_mem_carrier`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_deriv_constraintField_baseData_mem_lie`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_stepGauge_mem`.

## References

* Core `lem:collar-flow`, `eq:constraint-field`, `lem:logarithm`, `lem:average-domain`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge RetainedVariational BlockFormDirichlet
  SmallFieldBlocks Filter

open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponent in `𝔤^c` of a quotient of two elements of `G` is in `𝔤` (Core, `lem:logarithm`). -/
theorem mem_lie_of_eq_expU_smul_mul (hG : G.LieInput) {a : ℝ} (ha : 0 < a) {B : Mat} (hB : B ∈ G.lieC)
    (hn : a * ‖B‖ < Real.log 2) {W U : (Mat)ˣ} (hW : W ∈ G.carrier) (hU : U ∈ G.carrier)
    (h : W = expU ((Complex.I * (a : ℂ)) • B) * U) : B ∈ G.lie := by
  have h₁ : expU (Complex.I • ((a : ℂ) • B)) = W * U⁻¹ := by
    rw [h, mul_inv_cancel_right, smul_smul]
  have h₂ : (a : ℂ) • B ∈ G.lie := by
    refine GaugeGroup.mem_lie_of_expU_mem_unitaryGroup ((G.lieCSubmodule hG).smul_mem (a : ℂ) hB) ?_ ?_
    · rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    · rw [h₁]
      exact G.unitary _ (G.carrier.mul_mem hW (G.carrier.inv_mem hU))
  have h₃ := G.smul_mem_lie h₂ a⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul] at h₃

/-- `e^{-ihX} ∈ G` for `X ∈ 𝔤` and a real `h`. -/
theorem expU_ofReal_smul_neg_I_smul_mem {X : Mat} (hX : X ∈ G.lie) (h : ℝ) :
    expU ((h : ℂ) • (-Complex.I) • X) ∈ G.carrier := by
  have h₁ := GaugeGroup.expU_I_smul_mem (G.smul_mem_lie hX (-h))
  have h₂ : Complex.I • (((-h : ℝ) : ℂ) • X) = (h : ℂ) • (-Complex.I) • X := by
    rw [smul_smul, smul_smul, Complex.ofReal_neg]
    congr 1
    ring
  rwa [h₂] at h₁

/-- **The transform of data by a cell transformation at a bond of `Y'`** has its value in a subgroup which
contains the value of the data and those of the transformation on `Y'`. -/
theorem DomainSeq.HasCollar.gauge_cellGauge_mem [NeZero R'] {D' : DomainSeq S e' he' R'}
    {Y' : Finset (Site S.size)} (hcol : D'.HasCollar Y') (H : Subgroup (Mat)ˣ) {V : ComplexData N S}
    {g : Site S.size → (Mat)ˣ} (hg : ∀ x ∈ Y', g x ∈ H) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi Y') (hV : V i b.1 b.2 ∈ H) :
    (V.gauge (D'.cellGauge g)) i b.1 b.2 ∈ H := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [ComplexData.gauge_apply_of_le V (D'.cellGauge g) hi]
  exact H.mul_mem (H.mul_mem (hg _ (hcol.bc_mem h₁)) hV) (H.inv_mem (hg _ (hcol.bc_mem h₂)))

/-- **The data `𝖣_s` at a real `s` have values in `G`** (Core, `lem:collar-flow`): at a bond where the average is
defined and the value is in the complex group, for `W₀` with values in `G` and `𝒜`, `E` with values in `𝔤`. -/
theorem FlowArgument.dataAt_mem_carrier [CompactSpace G.carrier] {I : FlowArgument N S} {s : ℝ} {i : ℕ}
    {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hdef : S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) b)
    (hconf : ∀ b' ∈ bondsIn (S.bondCells hi b), I.config b'.1 b'.2 ∈ G.carrier)
    (hmove : ∀ b' ∈ bondsIn (S.bondCells hi b), I.move b'.1 b'.2 ∈ G.lie)
    (hE : I.exponent i b.1 b.2 ∈ G.lie) (hc : I.dataAt s i b.1 b.2 ∈ G.complexified) :
    I.dataAt s i b.1 b.2 ∈ G.carrier := by
  refine GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup (Subgroup.mem_sup_right hc) ?_
  have h₁ : expU ((s : ℂ) • Complex.I • I.exponent i b.1 b.2) ∈ G.carrier := by
    rw [smul_comm]
    exact GaugeGroup.expU_I_smul_mem (G.smul_mem_lie hE s)
  have h₂ := hdef.mem_unitaryGroup fun b' hb' ↦ by
    have h₃ : expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config b'.1 b'.2 ∈ G.carrier := by
      have h₄ := GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (hmove b' hb') (S.spacing 0 * s))
      have h₅ : Complex.I • (((S.spacing 0 * s : ℝ) : ℂ) • I.move b'.1 b'.2) =
          (Complex.I * (S.spacing 0 : ℂ)) • ((s : ℂ) • I.move b'.1 b'.2) := by
        rw [smul_smul, smul_smul, Complex.ofReal_mul, mul_assoc]
      rw [h₅] at h₄
      exact G.carrier.mul_mem h₄ (hconf b' hb')
    exact G.unitary _ h₃
  have h₃ : I.dataAt s i b.1 b.2 = expU ((s : ℂ) • Complex.I • I.exponent i b.1 b.2) *
      S.complexAverage i hi (expMul (S.spacing 0 : ℂ) ((s : ℂ) • I.move) I.config) b.1 b.2 := by
    unfold FlowArgument.dataAt
    rw [Scales.complexAverages_of_le _ hi]
  rw [h₃, Units.val_mul]
  exact mul_mem (G.unitary _ h₁) h₂

namespace LocalisedSetting

/-- **The derivative of the constraint field at the averages of a base is real** (Core, `lem:collar-flow`, real
arguments): there is a threshold such that at averages with values in `G`, which are moves of the data of the
centre below the threshold, the derivative of the constraint field at a retained bond, along a curve of data
which has values in `G` at real parameters on the retained bonds, is in `𝔤`. -/
theorem exists_deriv_constraintField_baseData_mem_lie {N : ℕ} [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), K.Fits 𝔖.D' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {ν : FlowNumbers} {U : SupportField G 𝔖.X},
        U ∈ regularFields 𝔖.D 𝔖.X hG ϑ → ∀ {Z : MinimiserCentre G S},
        𝔖.IsReferenceCentre hr hG ν U Z → ∀ {W : Config N S.size},
        (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) ϑ (S.complexAverages W i)) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
          S.complexAverages W i b.1 b.2 ∈ G.carrier) →
      ∀ {V : ℂ → LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ},
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          V 0 c = 𝔖.baseData he₁ Z W c) →
        (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          ContinuousAt (fun σ ↦ (V σ c : Matrix (Fin N) (Fin N) ℂ)) 0) →
        (∀ᶠ σ : ℝ in 𝓝 0, ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          V σ c ∈ G.carrier) →
      ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      ∀ {d : Matrix (Fin N) (Fin N) ℂ},
        HasDerivAt (fun σ ↦ constraintField (𝔖.D'.reblock e₁ he₁).toSeqDom .mean (V σ)
          (𝔖.baseData he₁ Z W) c) d 0 → d ∈ G.lie := by
  obtain ⟨ε₁, hε₁, hder⟩ := exists_deriv_constraintField_mem_lie_of_regular (N := N) G hL
  obtain ⟨ε₂, Cd, hε₂, hCd, hmoved⟩ := retained_background_moved_data_regular_on G G.isClosed_mats L
  have hCd₀ : 0 < Cd := by linarith only [hCd]
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min ε₂ (ε₁ / Cd) := ⟨_, rfl⟩
  have hε₀p : 0 < ε₀ := by rw [hε₀]; positivity
  have e₁' : ε₀ ≤ ε₂ := hε₀ ▸ min_le_left _ _
  have e₂' : Cd * ε₀ ≤ ε₁ := (le_div_iff₀' hCd₀).1 (hε₀ ▸ min_le_right _ _)
  obtain ⟨ϑ₁, s, hϑ₁, -, -, -, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε₀) (M := 0) (ρm := 1) hε₀p le_rfl one_pos
  refine ⟨min ϑ₁ (min ε₀ (1 / 2)), by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hfit heM₁ hsupp e₁ he₁ ν U hU Z hZ W hW hWG V hV₀ hVc hVG c hc d hd
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hwide : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  have hRM₁ : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM :=
    H.two_mul_L_le.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  obtain ⟨-, -, hdatareg, -⟩ := hreg 𝔖 hfit hsupp (regularFields_mono (min_le_left _ _) hU) hZ.data_eq
  -- the exponent of the move, in `𝔤`
  have hex (c : LBond 𝔖.D'.toSeqDom) : ∃ B ∈ G.lie, ‖B‖ ≤ ε₀ ∧
      expU (Complex.I • B) * Z.data.toLayer 𝔖.D' c =
        (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages W)
          Z.data.toComplex).toLayer 𝔖.D' c := by
    have hcl : ((c.1.2.2, 𝔖.D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
      𝔖.D'.layerBonds c.scale c.2.1 := 𝔖.D'.mem_layerBonds_lbondSite c
    by_cases hc : ((c.1.2.2, 𝔖.D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
        S.bondsWithin c.scale c.2.1 𝔖.Y
    · obtain ⟨B, hBl, hB, hBW⟩ := hW c.scale c.2.1 (c.1.2.2, 𝔖.D'.lbondSite c)
        (Finset.mem_inter.2 ⟨hcl, hc⟩)
      simp only [le_min_iff] at hB
      refine ⟨B, ?_, hB.2.1, hBW.symm.trans (ComplexData.piecewise_apply_of_mem
        (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (W := S.complexAverages W)
        (W' := Z.data.toComplex) (b := (c.1.2.2, 𝔖.D'.lbondSite c)) c.2.1 hc).symm⟩
      refine mem_lie_of_eq_expU_smul_mul (G := G) hG one_pos hBl ?_ (hWG c.scale c.2.1 _
        (Finset.mem_inter.2 ⟨hcl, hc⟩)) (Z.data c.scale c.1.2.2 (𝔖.D'.lbondSite c)).2 ?_
      · rw [one_mul]
        linarith only [hB.2.2, Real.log_two_gt_d9]
      · rw [Complex.ofReal_one, mul_one]
        exact hBW
    · refine ⟨0, G.zero_mem_lie, norm_zero.trans_le hε₀p.le, ?_⟩
      rw [smul_zero, expU_zero, one_mul]
      exact (ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
        (W := S.complexAverages W) (W' := Z.data.toComplex)
        (b := (c.1.2.2, 𝔖.D'.lbondSite c)) c.2.1 hc).symm
  choose B₀ hB₀l hB₀ hB₀V using hex
  have hB₀n : ‖B₀‖ ≤ ε₀ := (pi_norm_le_iff_of_nonneg hε₀p.le).2 hB₀
  have hbase : retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') B₀ =
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages W)
        Z.data.toComplex).toLayer 𝔖.D' := funext hB₀V
  have h := hmoved 𝔖.D'.toSeqDom hfit.L_eq H.two_mul_L_le (S.toTorus 𝔖.Y) hwide (Z.data.toLayer 𝔖.D')
    ε₀ hε₀p.le e₁' hdatareg (Z.data.toLayer_mem 𝔖.D') B₀ hB₀n hB₀l
  rw [hbase] at h
  have hin (b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom)
      (hb : criticalRegularConstraintUses (𝔖.D'.reblock e₁ he₁).toSeqDom c b) :
      b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y) :=
    retained_support_constraint_reads_inside (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) (S.toTorus 𝔖.Y)
      hwide hRM₁ c b hc hb
  exact hder (𝔖.D'.reblock e₁ he₁).toSeqDom hfit.L_eq hRM₁ (S.toTorus 𝔖.Y) hwide
    (𝔖.baseData he₁ Z W) (Cd * ε₀) (by positivity) e₂' h.2 h.1 V c (fun b hb ↦ hV₀ b (hin b hb))
    (fun b hb ↦ hVc b (hin b hb)) (hVG.mono fun σ hσ b hb ↦ hσ b (hin b hb)) d hd

/-- **A step of the flow at real arguments** (Core, `lem:collar-flow`, the last sentence of (i)): under the
conditions of `exists_analyticAt_stepGauge`, for `W₀` and the transformation `g` with values in `G`, for `𝒜` and `E`
with values in `𝔤`, and for real `s` and `h`, the configuration `W_s` and the transformation after the step have
values in `G`. -/
theorem exists_stepGauge_mem {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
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
      ∀ {I : FlowArgument N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {s h τ₀ τ δ m : ℝ},
        0 ≤ m → ‖(s : ℂ)‖ * m ≤ ϑ → 0 ≤ τ → τ ≤ ϑ → τ₀ ≤ ϑ →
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
        (∀ b ∈ bondsIn 𝔖.X, I.config b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, g x ∈ G.carrier) →
        (∀ b ∈ bondsIn 𝔖.X, I.move b.1 b.2 ∈ G.lie) →
        (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          I.exponent i b.1 b.2 ∈ G.lie) →
      (∀ b ∈ bondsIn 𝔖.X, 𝔖.flowConfig hG Z I s g b.1 b.2 ∈ G.carrier) ∧
      ∀ x ∈ 𝔖.Y, 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I h s g x ∈ G.carrier := by
  obtain ⟨ϑ₁, hϑ₁, hstep⟩ :=
    exists_stepForm_eq_lift (N := N) hr hG hL hK hν₀ hν₁ hνr hνb (ϑk := ϑk) hϑk
  obtain ⟨cM, KM, hcM, -, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨cF, KF, hcF, hKF, hform⟩ := exists_isMoveOn_averages_of_form (N := N) hr hG L
  obtain ⟨c₀, CΛ, hc₀, -, hΛ⟩ := exists_moveGaugeDeriv_bounds (N := N) G hG hL
  obtain ⟨ϑD, hϑD, hreal⟩ := exists_deriv_constraintField_baseData_mem_lie (N := N) hr hG hL hK
  have hKF₀ : 0 < KF := zero_lt_one.trans_le hKF
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₁ (cM / 2)) (min (min cF (ϑD / KF))
    (min (min c₀ ϑD) (min ϑk (1 / 8)))) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩, ⟨p₅, p₆⟩, p₇, p₈⟩ := hϑl
  have hKFϑ : KF * ϑ ≤ ϑD := (le_div_iff₀' hKF₀).1 p₄
  have hq : 2 * ϑ ≤ cM := by linarith only [p₂]
  refine ⟨ϑ, hϑp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hsize he₁ heM₁ hsupp t ht htϑ U hU Z hZ Cm 𝔨 h𝔨 I g s h τ₀ τ δ m
    hm hs hτ hτϑ hτ₀ hI hsrc hW hops hconfG hgG hmoveG hexpG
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
  have hRM₁ : 2 * S.L ≤ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom.mM :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  have hcells (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : bondsIn (S.bondCells hi b) ⊆ bondsIn 𝔖.X :=
    (bondsIn_mono (H.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
      (Scales.mem_bondsWithin.1 hbY).2)).trans hYX
  -- the facts at the state
  obtain ⟨hdef₀, hmove₀, hdefM, -, hVeq, hdiffc, hlift⟩ := hstep 𝔖 rfl hR' hsize he₁ hsupp ht
    (htϑ.trans p₁) hU hZ hI (hτ₀.trans p₁) hsrc (hs.trans p₁) (hτϑ.trans p₁) hW
  have hcplx (i : ℕ) (b : Fin 4 × Site (S.cellNum i)) {V' : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}
      (h : ∃ B ∈ G.lieC, ‖B‖ ≤ ε ∧ V' = expU (Complex.I • B) * Z.data.toComplex i b.1 b.2) :
      V' ∈ G.complexified := by
    obtain ⟨B, hB, -, hVB⟩ := h
    rw [hVB]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨B, hB, rfl⟩)
      (G.carrier_le_complexified (Z.data i b.1 b.2).2)
  have hdataG (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : I.dataAt s i b.1 b.2 ∈ G.carrier :=
    FlowArgument.dataAt_mem_carrier (hdef₀ i hi b hb hbY)
      (fun b' hb' ↦ hconfG b' (hcells i hi b hb hbY hb'))
      (fun b' hb' ↦ hmoveG b' (hcells i hi b hb hbY hb')) (hexpG i hi b hb hbY)
      (hcplx i b (hmove₀ i hi b (Finset.mem_inter.2 ⟨hb, hbY⟩)))
  -- the configuration
  have hWG : ∀ b ∈ bondsIn 𝔖.X, 𝔖.flowConfig hG Z I s g b.1 b.2 ∈ G.carrier := by
    intro b hb
    by_cases hbY : b ∈ bondsIn 𝔖.Y
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hbY
      have h₄ : 𝔖.flowConfig hG Z I s g b.1 b.2 =
          g b.2 * 𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s) b.1 b.2 *
            (g (b.2 + unit S.size b.1))⁻¹ := ite_eq_left hbY
      rw [h₄]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hgG _ h₁)
        (DomainSeq.minimiserAt_mem hdefM hdataG b.1 b.2)) (G.carrier.inv_mem (hgG _ h₂))
    · have h₄ : 𝔖.flowConfig hG Z I s g b.1 b.2 =
          expU ((Complex.I * (S.spacing 0 : ℂ)) • ((s : ℂ) • I.move b.1 b.2)) * I.config b.1 b.2 :=
        ite_eq_right hbY
      have h₅ := GaugeGroup.expU_I_smul_mem (G.smul_mem_lie (hmoveG b hb) (S.spacing 0 * s))
      have h₆ : Complex.I • (((S.spacing 0 * s : ℝ) : ℂ) • I.move b.1 b.2) =
          (Complex.I * (S.spacing 0 : ℂ)) • ((s : ℂ) • I.move b.1 b.2) := by
        rw [smul_smul, smul_smul, Complex.ofReal_mul, mul_assoc]
      rw [h₆] at h₅
      rw [h₄]
      exact G.carrier.mul_mem h₅ (hconfG b hb)
  refine ⟨hWG, ?_⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I s g := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Form1 N S.size, A = logForm (U.extend 1).toConfig W := ⟨_, rfl⟩
  have hWY : EqOnBondsIn 𝔖.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) := fun b hb ↦ by
    rw [hWdef]; exact ite_eq_left hb
  rw [← hWdef, ← hAdef] at hW hops hlift
  rw [← hWdef] at hWG hVeq
  have hAlie : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC := fun b hb ↦ hW.form_mem b (hYX hb)
  have hAs : ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ τ := fun x hx μ ↦
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans (hW.unitNorm_le x hx))
  have hAG : ∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lie := fun b hb ↦ by
    refine mem_lie_of_eq_expU_smul_mul hG (S.spacing_pos 0) (hAlie b hb) ?_ (hWG b (hYX hb))
      (((U.extend 1) b.1 b.2).2 : (U.extend 1).toConfig b.1 b.2 ∈ G.carrier) (hW.eq b (hYX hb))
    have h₁ := (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      (hAs b.2 (mem_bondsIn.1 hb).1 b.1)
    linarith only [h₁, hτϑ, p₈, Real.log_two_gt_d9]
  -- the transformation at the points of the blocks
  obtain ⟨n, hn⟩ : ∃ n : Site S.size → Matrix (Fin N) (Fin N) ℂ,
    n = 𝔖.stepPoint hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  have hnG (x : Site S.size) (hx : x ∈ 𝔖.Y) : n x ∈ G.lie := by
    obtain ⟨-, -, k₁⟩ := hΛ 𝔖 rfl hRM hcol he₁ ht (htϑ.trans p₅) hU hAlie
      (fun b hb ↦ hsrc.move_mem b (hYX hb)) (fun x hx μ ↦ (hAs x hx μ).trans (hτϑ.trans p₅)) hm x hx
      (fun y hy _ μ ↦ hsrc.mul_norm_move_le hy μ)
    have k₂ := k₁ hAG fun b hb ↦ hmoveG b (hYX hb)
    rw [hn]
    unfold stepPoint
    rw [← hWdef, ← hAdef]
    have k₃ := G.smul_mem_lie k₂ (-1)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at k₃
    exact GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hgG x hx)) k₃
  -- the curve of data
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ComplexData N S, V = fun σ ↦ (I.dataAt ((s : ℂ) + σ)).gauge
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
  have hnear : ∀ᶠ σ : ℂ in 𝓝 0, ‖(s : ℂ) + σ‖ * m ≤ 2 * ϑ := by
    have h₁ : ContinuousAt (fun σ : ℂ ↦ ‖(s : ℂ) + σ‖ * m) 0 := by fun_prop
    refine (h₁.eventually (gt_mem_nhds ?_)).mono fun _ h₂ ↦ h₂.le
    beta_reduce
    rw [add_zero]
    linarith only [hs, hϑp]
  have hdat' {σ : ℂ} (hσ : ‖(s : ℂ) + σ‖ * m ≤ 2 * ϑ) := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht
    (htϑ.trans (by linarith only [hq, hϑp])) hZ (by positivity) hq hI
    (hτ₀.trans (by linarith only [hϑp])) hsrc (s := (s : ℂ) + σ) hσ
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
      ⟨_, (G.lieCSubmodule hG).smul_mem (-σ) (G.lie_subset_lieC (hnG x hx)), rfl⟩
  have hVreal : ∀ᶠ σ : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k),
      ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y, V σ i b.1 b.2 ∈ G.carrier := by
    have h₁ : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto 0
      rwa [Complex.ofReal_zero] at this
    filter_upwards [h₁.eventually hnear] with σ hσ i hi b hb
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    have h₂ := hdat' hσ
    rw [← Complex.ofReal_add] at h₂
    rw [hV]
    beta_reduce
    rw [← Complex.ofReal_add]
    exact hcol.gauge_cellGauge_mem G.carrier
      (fun x hx ↦ expU_ofReal_smul_neg_I_smul_mem (hnG x hx) σ) hb₂
      (FlowArgument.dataAt_mem_carrier (h₂.1 i hi b hb₁ hb₂)
        (fun b' hb' ↦ hconfG b' (hcells i hi b hb₁ hb₂ hb'))
        (fun b' hb' ↦ hmoveG b' (hcells i hi b hb₁ hb₂ hb')) (hexpG i hi b hb₁ hb₂)
        (hcplx i b (h₂.2 i hi b hb)))
  -- the averages of the configuration
  have hmem (c : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
      (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
      ((c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
        𝔖.D'.layerBonds c.scale c.2.1 ∩ S.bondsWithin c.scale c.2.1 𝔖.Y :=
    Finset.mem_inter.2 ⟨(𝔖.D'.reblock C.P.size.m₁ he₁).mem_layerBonds_lbondSite c,
      DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc⟩
  have hWA : EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) :=
    fun b hb ↦ hW.eq b (hYX hb)
  obtain ⟨hdefW, hmoveW⟩ := hform (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htϑ.trans p₃) hZ
    hϑp.le p₃ hAlie (fun x hx μ ↦ (hAs x hx μ).trans hτϑ) hWA
  have havG (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
      (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) :
      S.complexAverages W i b.1 b.2 ∈ G.carrier := by
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    refine GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup
      (Subgroup.mem_sup_right (hcplx i b (hmoveW i hi b hb))) ?_
    rw [Scales.complexAverages_of_le _ hi]
    exact (hdefW i hi b hb₁ hb₂).mem_unitaryGroup fun b' hb' ↦
      G.unitary _ (hWG b' (hcells i hi b hb₁ hb₂ hb'))
  -- the datum is in `𝔤`
  obtain ⟨d, hd⟩ : ∃ d : LBond (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ,
    d = 𝔖.stepDatum hG he₁ (U.extend 1).toConfig Z I s g := ⟨_, rfl⟩
  rw [← hd] at hlift
  have hderd : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      HasDerivAt (fun σ ↦ 𝔖.dataConstraint he₁ ((V σ).gauge (𝔖.D'.cellGauge g))
        ((I.dataAt s).gauge (𝔖.D'.cellGauge g)) c) (d c) 0 := fun c hc ↦ by
    rw [hV, hn, hd]
    exact (hdiffc c hc).hasDerivAt
  have hdG : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      d c ∈ G.lie := by
    intro c hc
    refine hreal 𝔖 hfit hsupp he₁ (regularFields_mono (htϑ.trans p₆) hU.mem_regularFields) hZ (W := W)
      (fun i hi ↦ (hmoveW i hi).mono subset_rfl hKFϑ) havG
      (V := fun σ ↦ ((V σ).gauge (𝔖.D'.cellGauge g)).toLayer (𝔖.D'.reblock C.P.size.m₁ he₁))
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) ?_ c hc (d := d c) ?_
    · rw [hV₀]
      exact hVeq c hc
    · have h₁ : (fun σ ↦ (((V σ).gauge (𝔖.D'.cellGauge g)).toLayer (𝔖.D'.reblock C.P.size.m₁ he₁) c :
          Matrix (Fin N) (Fin N) ℂ)) = fun σ ↦
          ((𝔖.D'.cellGauge g ((S.cells c.scale c.2.1).centre
              ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c)) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
                Matrix (Fin N) (Fin N) ℂ) *
            (V σ c.scale c.1.2.2 ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c) :
              Matrix (Fin N) (Fin N) ℂ) *
            ((𝔖.D'.cellGauge g ((S.cells c.scale c.2.1).centre
              ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c + unit _ c.1.2.2)))⁻¹ :
                (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
        funext σ
        rw [← Units.val_mul, ← Units.val_mul]
        refine congrArg Units.val ?_
        exact congrFun (congrFun (ComplexData.gauge_apply_of_le (i := c.scale) (V σ)
          (𝔖.D'.cellGauge g) c.2.1) c.1.2.2) ((𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c)
      rw [h₁]
      exact (continuousAt_const.mul (hdiff c.scale c.2.1 _ (hmem c hc)).continuousAt).mul
        continuousAt_const
    · filter_upwards [hVreal] with σ hσ c hc
      exact hcol.gauge_cellGauge_mem G.carrier hgG (hi := c.2.1)
        (b := (c.1.2.2, (𝔖.D'.reblock C.P.size.m₁ he₁).lbondSite c)) (Finset.mem_inter.1 (hmem c hc)).2
        (hσ c.scale c.2.1 _ (hmem c hc))
    · refine (hderd c hc).congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)
      exact (constraintField_congr_right_of_uses _ fun b hb ↦ hVeq b
        (retained_support_constraint_reads_inside (S := (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
          (S.toTorus 𝔖.Y) hwide hRM₁ c b hc hb)).symm
  -- the form of the step and the function `κ`
  have hgAd : ∀ x ∈ 𝔖.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (g x) X‖ ≤ 3 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 3 * ‖X‖ := fun x hx X ↦ by
    rw [SmallPlaquettes.norm_Ad_unitary G (hgG x hx) X,
      SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem (hgG x hx)) X]
    have := norm_nonneg X
    constructor <;> linarith only [this]
  have hdataG' : ∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y,
      I.dataAt s i b.1 b.2 ∈ G.carrier := fun i hi b hb ↦
    hdataG i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2
  obtain ⟨-, -, -, hliftG, -⟩ := h𝔨.derivative hτ (hτϑ.trans p₇) hmove₀
    (fun x hx ↦ G.carrier_le_complexified (hgG x hx)) hgAd hW hWY hops (V := V) hV₀ hdiff hVcplx
    (d := d) hderd rfl
  have hκG := h𝔨.mem_lie (K := Form1.restrictOn (· ∈ 𝔖.Y)
    (𝔖.stepForm hG he₁ (U.extend 1).toConfig Z I s g)) hmove₀ hdataG' hgG fun b _ ↦ by
      rw [hlift]
      exact hliftG hdataG' hgG hdG b.1 b.2
  intro x hx
  unfold stepGauge
  rw [← hn]
  exact G.carrier.mul_mem (G.carrier.mul_mem (expU_ofReal_smul_neg_I_smul_mem (hκG x) h) (hgG x hx))
    (expU_ofReal_smul_neg_I_smul_mem (hnG _ (hcol.bc_mem hx)) h)

end LocalisedSetting

end CoreLean.WilsonLoop
