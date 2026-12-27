module

public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.Core.ChainAtGaugedBackground
public import CoreLean.WilsonLoop.Core.ThirdLinkBase
public import CoreLean.WilsonLoop.Core.ThirdLinkLayers

/-!
# The bound of the third link at a term

The third link of the chain at the new background (Core `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:third-link-identity`, `prop:chain-real`) compares the data `𝖵^{(0)}` of the label with the
averages of `U_{1,2}`.  Hypothesis (H3) asks that they be within `α₁` of each other.  Here this is
proved at a term where `prop:chain-regular` holds (`Label.RChoice.IsChainRegularTerm`), by the
triangle inequality through the averages of the configuration `U^{(N)}_{n,X}` of the last stage, as
the last sentences of the lemma say.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.exists_isOperationField`: there is a field after the operation.
* `CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm.bondDeviation_chainCutData_le`: the data
  `V''` are within `δ'_n + ϑ` of `𝖵^c` on the bonds of the boxes.
* `CoreLean.WilsonLoop.Label.RChoice.exists_hasThirdLinkBound`: the bound `α₁` of the third link.

## Implementation notes

* **The three kinds of bonds.**  On a bond in the interior of a treated component the bound has two
  parts.  From `𝖵^{(0)}` to the last stage it is that of the fields of the stages
  (`Label.IsSmallOld.exists_bondDeviation_averages_lastStage_le`), and from there to `U_{1,2}` that
  of the last stage and of the boxes
  (`Label.AreSmallOld.exists_bondDeviation_averages_chainCutField_le`).  On all other bonds the two
  sets of data agree.
* **The order of the bound.**  It is
  `A(1 + B₆)(B₃ε₁ + α₀ + ϑ + Σ_{h ≤ j ≤ n} δ'_j)`, so of order `a_⋆` for `ε₁`, `α₀` of that order.
  The Core has `α₁` of order `ε_n` (`eq:chain-constants`).  The hypothesis (H3) asks only that
  `α₁` be small against numbers which are chosen before `a_⋆`.
* **The reference data `W₀`** are known on the boxes at a field after the operation only
  (`IsNewFieldAtBoxes`).  So it is shown first that there is one.

## References

* Core, `lem:third-link-identity`, `prop:chain-real`, `prop:chain-regular`, `eq:chain-constants`,
  `def:box-weight`, `def:box-fluctuation`, `prop:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The weight of the box does not vanish at its background** (Core, `def:box-weight`(i)), where
`U^r_0` is defined: `V' = 1` there. -/
theorem boxWeight_boxBackgroundAt_ne_zero {X : Finset (C.pi n ℓ.ord_le).Idx}
    {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)} (hκ : 0 < 𝔫.κs)
    (h : ℓ.IsBoxDefinedAt P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s (ℓ.boxBackgroundAt P X 𝔫 R s V) ≠ 0 := by
  have he := CubeTestParams.boxBackground_mem_extensions (P := 𝔫.cubeTest) (𝔱 := 𝔫.𝔱) (n := n)
    (hn := ℓ.ord_le) (Z := (C.pi n ℓ.ord_le).unionSites X)
    (Λ := ℓ.treatedBox P.toOperationParams X) (s := s) (h := LatticeSymm.ofSignedPerm R) (V := V)
  have heq := CubeTestParams.boxBackground_eq_of_mem_extensions h.1 he
  refine boxWeight_ne_zero_iff.2 ⟨⟨(CubeTestParams.hasBoxBackground_iff_of_mem_extensions he).2 h.1,
    fun b _ ↦ ?_, h.2⟩, CubeTestParams.boxWeightCutoff_ne_zero_iff.2 fun b _ ↦ ?_⟩
  · rw [boxBackgroundAt, heq, bondDeviation_self]
    exact zero_lt_one
  · rw [boxBackgroundAt, heq, bondLog_self, norm_zero, zero_div,
      softChiReal_eq_one hκ zero_le_one]
    exact one_ne_zero

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}

/-- **There is a field after the operation** (Core, the paragraph before `eq:chain-box-field`) at
data where `Π^Θ_X ≠ 0` for the treated components: `V''` with the background `V^r_Λ` in each box. -/
theorem exists_isOperationField (hκ : 0 < 𝔫.κs)
    (hΘ : ∀ X (hX : X ∈ ρ.treated),
      (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X) ≠ 0) :
    ∃ Vn : GField G (C.cellNum n), ρ.IsOperationField (P := P) 𝔫 R s V Vn := by
  set Vo := ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V n with hVo
  refine ⟨ρ.glueBoxes P (fun X ↦ ℓ.boxBackgroundAt P X 𝔫 (R X) s Vo) Vo,
    fun b _ hb ↦ glueBoxes_of_notMem hb, fun X hX ↦ ?_⟩
  have hdef : ℓ.IsBoxDefinedAt P X 𝔫 (R X) s Vo := by
    refine ((hρ X hX).isFreeLocal 𝔫.cubeTest 𝔫.𝔱).isBoxDefined_congr
      (hρ X hX).treatedBoxBonds_subset_bondsWithin (fun b hb ↦ ?_) |>.1
        (isBoxDefinedAt_of_boxFactor_ne_zero
          (boxFactor_ne_zero_of_operationProduct_ne_zero (hΘ X hX)))
    exact (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))).symm
  rw [boxWeight_congr (hρ X hX) (W' := ℓ.boxBackgroundAt P X 𝔫 (R X) s Vo) fun b hb ↦ ?_]
  · exact boxWeight_boxBackgroundAt_ne_zero hκ hdef
  by_cases hbΛ : b ∈ ℓ.treatedBoxBonds P X
  · exact glueBoxes_of_mem hρ hX hbΛ
  · rw [glueBoxes_of_notMem (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX
      (Scales.mem_outerBonds.2 ⟨Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb, hbΛ⟩))]
    exact (CubeTestParams.boxBackground_mem_extensions b hbΛ).symm

/-! ### The data `V''` near `𝖵^c` on the bonds of the boxes -/

variable [NeZero N] {B₃ ϑ εp εb α a ε₁ α₀ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
  {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {v : Site C.size → G.carrier} {W₀ : Data G C.toScales}

/-- In the gauge of the boxes, `Vt` is the data `V^{(N)}` of a treated component on its bonds with
no end in the box: `v = 1` off the boxes. -/
theorem IsChainRegularTerm.field_eq_stageData
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) :
    Vt b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := by
  rw [H.isInGaugeOfBoxes.field_eq X hX b hb, chainOldData_gauge,
    Data.gauge_apply_of_notMem_bondsMeeting H.isGaugeOfBoxes.eq_one_of_notMem _
      (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)]
  exact AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
    (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)

/-- **The data `V''` are near `𝖵^c` on the bonds `𝐁₀` of a box** (Core, `lem:third-link-identity`,
the bonds of the last stage; `def:box-fluctuation`(i), `prop:box-pair`(iv)), in the gauge of the
boxes at a term: `V'' = e^{iB'}V₀` with `‖B'‖ < δ'_n`.  At the scale `n` the data `𝖵^c` are `V₀`,
and below it they are `1`, from which `V₀` differs by at most `ϑ`. -/
theorem IsChainRegularTerm.bondDeviation_chainCutData_le
    (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀) (hϑ : 0 ≤ ϑ)
    (hκ : 0 < 𝔫.κs) (hΘ : ∀ X (hX : X ∈ ρ.treated),
      (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X) ≠ 0)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hρ X hX).boxBonds hL i hi) :
    bondDeviation
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v i)
      (ℓ.chainCutData P.toOperationParams ρ.treated
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ i) b ≤
        ENNReal.ofReal (P.δ' n + ϑ) := by
  have hbox := H.isInGaugeOfBoxes.isBoxAt X hX
  have hδ := (P.δ'_pos n).le
  -- the reference data have values in `G`
  obtain ⟨u, -, -, hu⟩ := (hρ X hX).exists_boxPairReference_eq_averages hL hbox.isBoxPairCentreAt
    fun x _ ↦ hbox.isMoveGaugeReal x
  set W : Data G C.toScales := Data.averages 𝔫.cubeTest.hr
    (((ℓ.boxMinimiserAt P X 𝔫 (R X) s (z X).outer).extend 1).gauge u)
  have hW : ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig i b.1 b.2 = W i b.1 b.2 :=
    ((hρ X hX).boxPairReferenceAt_apply_congr hL (fun c hc ↦
      (congrArg ((↑) : G.carrier → GLN) (hbox.outer_eq hc)).symm) (.inr hb)).trans
        (hu i hi b (.inr hb))
  have hVt : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vt.toConfig b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦
    congrArg ((↑) : G.carrier → GLN) (H.field_eq_stageData hX hb)
  obtain ⟨hbL, hbΛ, hbW⟩ := ((hρ X hX).mem_boxBonds hL).1 hb
  have hbX := Scales.bondsWithin_subset_bondsMeeting _
    ((hρ X hX).le_and_mem_bondsWithin_of_mem hL (R := R X) (.inr hb)).2
  have hVs : (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v i b.1 b.2 =
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth i b.1 b.2 := by
    rw [← chainOldData_gauge]
    exact AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX hi hbX
  -- the field `B'`
  have h₁ : bondDeviation
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v i) (W i) b ≤
        ENNReal.ofReal (P.δ' n) := by
    have hlt := (H.isGaugeOfBoxes.labelDataHyp X hX _ hVt V fun _ _ _ _ _ ↦ rfl).norm_sub_one_lt
      i hi b hb
    have hlog := H.isGaugeOfBoxes.norm_bondRows_lt X hX _ hVt i hi b hb
    rw [hW] at hlt
    rw [ComplexData.bondRows_toComplex hW] at hlog
    rw [bondDeviation_congr hVs rfl]
    refine (bondDeviation_le_ofReal_norm_bondLog ?_).trans (ENNReal.ofReal_le_ofReal hlog.le)
    rw [bondDeviation_eq_ofReal]
    exact ENNReal.ofReal_lt_one.2 hlt
  have hle := h₁.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hϑ))
  by_cases hbox' : b ∈ ℓ.chainBoxBonds P.toOperationParams ρ.treated i hi
  · -- the scale `n`
    obtain ⟨rfl, hbn⟩ := mem_chainBoxBonds.1 hbox'
    obtain ⟨Vn, hVn⟩ := exists_isOperationField hκ hΘ
    have hW₀ := (H.isNewFieldAtBoxes Vn hVn).reference_eq X hX b
      (Scales.bondsMeeting_mono sdiff_subset hbΛ)
    refine (bondDeviation_congr rfl ?_).trans_le hle
    exact (chainCutData_self_of_mem hbn).trans (Subtype.ext (hW₀.trans hW))
  by_cases hbc : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams ρ.treated i hi
  · -- the scales below `n`
    have hin := (mem_chainCutTrivialBonds.1 hbc).1
    rw [bondDeviation_congr rfl (W' := 1) (chainCutData_of_mem_chainCutTrivialBonds hi hbc)]
    refine (bondDeviation_le_add _ (W i) _ b).trans ?_
    rw [ENNReal.ofReal_add hδ hϑ]
    refine add_le_add h₁ ?_
    have h₂ := hbox.boxPairProperty.norm_reference_sub_one_le_of_lt i hi hin b hb
    rw [bondDeviation_le_ofReal_iff_norm_sub_le hϑ]
    refine (Eq.trans_le ?_ h₂).trans (mul_le_of_le_one_right hϑ ?_)
    · rw [show 𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X) Vt.toConfig i
          b.1 b.2 = _ from hW]
      simp
    · exact div_le_one_of_le₀ (C.spacing_monotone hin.le) (C.spacing_pos n).le
  · rw [bondDeviation_congr rfl (chainCutData_of_notMem_of_notMem hi hbox' hbc),
      bondDeviation_self]
    exact zero_le

/-! ### The bound -/

/-- **The bound `α₁` of the third link at a term** (Core, `lem:third-link-identity`, the last
sentences; (H3)).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`, with the
following property.  Let `K`, `Kd` and `c'` be numbers of `thm:minimiser`, of
`lem:support-moved-minimiser` and of the stages, with `B₃a^v_1 ≤ c`.  Let `prop:chain-regular` hold
at the fields of a term (`IsChainRegularTerm`), with `2a_⋆ ≤ ε₁` and `α₀ ≤ c`, and let `Π^Θ_X ≠ 0`
for the treated components.  Let
`C'_d A (1 + B₆)(B₃ε₁ + ϑ + δ'_j) ≤ a^v_1` for `h ≤ j ≤ n`.  Then, in the gauge of the boxes, the
data of the label are within `A(1 + B₆)(B₃ε₁ + α₀ + ϑ + Σ_{h ≤ j ≤ n} δ'_j)` of the averages of
`U_{1,2}` (`HasThirdLinkBound`). -/
theorem exists_hasThirdLinkBound {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {c' : ℝ}, K.IsStageSetting hr hG eMc c' 𝔫 P n →
      K.IsStageFieldConstant hr hG c' → HasSupportMovedMinimiser K hr hG Kd →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → K.B₃ * K.a₁v ≤ c →
      ∀ {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
      {ϑ ε₁ α₀ : ℝ}, 0 ≤ ϑ → 2 * P.aStar ≤ ε₁ → 0 ≤ α₀ → α₀ ≤ c →
      (∀ j, P.oldOrder n ≤ j → j ≤ n →
        Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * ε₁ + ϑ + P.δ' j))) ≤ K.a₁v) →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ εp εb α a : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {K' : MinimiserConstants G 𝔫.cubeTest.r C.L}
      {Kd' : BackgroundFieldNumbers} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd' ε₁ α₀ Θ v W₀ →
      (∀ X (hX : X ∈ ρ.treated),
        (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X) ≠ 0) →
      HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (A * ((1 + Kd.B₆) * (K.B₃ * ε₁ + α₀ + ϑ + ∑ j ∈ Icc (P.oldOrder n) n, P.δ' j))) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ := exists_bondDeviation_averages_lastStage_le hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ :=
    AreSmallOld.exists_bondDeviation_averages_chainCutField_le hr hG L
  refine ⟨min c₁ c₂, A₁ + A₂, lt_min hc₁ hc₂, by linarith, ?_⟩
  intro K Kd eMc C 𝔫 n ℓ P c' hO hc' hKd hMc hBa ρ hρ hL ϑ ε₁ α₀ hϑ haε hα₀ hαc hε R s B₃ εp εb α
    a z Vt V W₀ K' Kd' v Θ H hΘ i hi b hb hbW
  simp only [le_min_iff] at hBa hαc
  have hS := hO.minimiserSetting
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K.one_le_B₃
  have ha := P.aStar_pos
  have hε₁ : 0 ≤ ε₁ := by linarith
  have hBε : 0 ≤ K.B₃ * ε₁ := mul_nonneg K.B₃_nonneg hε₁
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hδ (j : ℕ) := (P.δ'_pos j).le
  have hsum : 0 ≤ ∑ j ∈ Icc (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ hδ j
  have hα₁ : 0 ≤ (A₁ + A₂) *
      ((1 + Kd.B₆) * (K.B₃ * ε₁ + α₀ + ϑ + ∑ j ∈ Icc (P.oldOrder n) n, P.δ' j)) := by positivity
  refine (bondDeviation_le_ofReal_iff hα₁).1 ?_
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  have hreg := H.chainCutHyp.isRegularData_cut
  by_cases hX : ∃ X ∈ ρ.treated, b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
  · -- a bond in a treated component
    obtain ⟨X, hX, hbX⟩ := hX
    have hhn := (hρ X hX).oldOrder_lt
    have hT {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j ≤ n) {A x : ℝ} (hA : 0 ≤ A)
        (hA' : A ≤ A₁ + A₂) (hx : x ≤ (1 + Kd.B₆) * (K.B₃ * ε₁ + ϑ + P.δ' j)) :
        Kd.Cd' * (A * x) ≤ K.a₁v := by
      have := hδ j
      refine (mul_le_mul_of_nonneg_left ?_ hCd').trans (hε j hj hjn)
      exact (mul_le_mul_of_nonneg_left hx hA).trans
        (mul_le_mul_of_nonneg_right hA' (by positivity))
    have hΘv : (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s (V.gauge v) (Θ X) ≠ 0 :=
      (H.isGaugeOfBoxes.operationGaugeProduct_eq X hX (Θ X) fun _ _ _ ↦ rfl).trans_ne (hΘ X hX)
    have hVt : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), Vt.toConfig b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦
      congrArg ((↑) : G.carrier → GLN) (H.field_eq_stageData hX hb)
    have hstage (j : ℕ) (hj : P.oldOrder n ≤ j) (hjn : j < n) : P.δ' j ≤ c' := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hO.δ'_le hjn
    obtain ⟨W, -, hW⟩ := hc'.exists_labelData_newBackground (hρ X hX) hL hS hO.usesMeanTransports
      hO.κs_pos hO.κs_le hO.two_mul_aStar_le hstage (Vn := Vt.toConfig)
      (fun b hb ↦ (hVt b hb).trans (congrArg ((↑) : G.carrier → GLN) (by
        rw [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting
          H.isGaugeOfBoxes.eq_one_of_notMem _
            (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)])))
      (H.isGaugeOfBoxes.labelDataHyp X hX _ hVt V fun _ _ _ _ _ ↦ rfl)
    let U : GField G C.size := ((hρ X hX).stageMinimiser hL 𝔫 P.depth
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth)).extend 1
    have hU : restrict ((C.pi n ℓ.ord_le).unionSites X) U = (hρ X hX).stageMinimiser hL 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth) :=
      restrict_extend _ _
    have h₁ := H₁ hS hO.usesMeanTransports hO.κs_pos hO.κs_le hKd hMc hBa.1 (fun j hj hjn ↦
      hT hj hjn.le (by linarith) (by linarith) (by
        have := mul_le_mul_of_nonneg_left haε K.B₃_nonneg
        have h1 : 0 ≤ Kd.B₆ * (K.B₃ * ε₁ + ϑ) := by positivity
        linarith [hδ j])) hΘv hW hU hi b hb hbX
    have hcut : AreSmallOld.LastStageCutHyp hρ hX hL 𝔫
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v)
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth) W₀ ε₁
        (P.δ' n + ϑ) :=
      { isRegularData_stage := by
          have h₁ := P.one_le_depth
          have hN := (hρ X hX).isActive.depth_lt
          obtain ⟨m, hm⟩ : ∃ m, P.depth = m + 1 := ⟨P.depth - 1, by omega⟩
          rw [hm]
          exact (isRegularData_stageData_succ_of_stageFactor_ne_zero
            (stageFactor_ne_zero_of_operationProduct_ne_zero hΘv
              (m := m) (by unfold OperationParams.oldOrder; omega))).mono haε
        isRegularData_cut := hreg
        data_eq := fun i hi b hb ↦ by
          rw [← chainOldData_gauge]
          exact (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX hi hb).symm
        bondDeviation_le := fun i hi b hb ↦
          H.bondDeviation_chainCutData_le hϑ hO.κs_pos hΘ hX hi hb }
    have h₂ := H₂ hS hO.usesMeanTransports hKd hMc hBa.2 hε₁ hα₀ hαc.2 (by have := hδ n; positivity)
      (hT hhn.le le_rfl (by linarith) (by linarith) (le_of_eq (by ring))) hcut
      H.chainCutHyp.chainCutMember_mem hU hi b hb hbX hbW
    refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₁ h₂).trans ?_)
    have h₃ : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ hδ j
    have hn := hδ n
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_Ico_add_eq_sum_Icc hhn.le, add_mul A₁]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        (by linarith))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        (by linarith))
  · -- on the other bonds the two agree
    push Not at hX
    have hΩ (y) (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
        (hyZ : (C.cells i hi).centre y ∈ ℓ.treatedRegion ρ.treated) :
        (C.cells i hi).centre y ∈ ℓ.Ω n := by
      obtain ⟨X, hXt, hyX⟩ := mem_treatedRegion.1 hyZ
      exact (hρ X hXt).mem_Ω_of_notMem_bondsWithin_componentInterior hin (hX X hXt) hy hyX
    have HU := (AreSmallOld.minimiserHyp_chainCutSeq_of_minimiserSetting hρ hL
      hS).toMinimiserUniquenessHyp
    have haK : ε₁ ≤ K.a₁v := by
      have hhn := P.oldOrder_le n
      have hδn := hδ n
      refine le_trans ?_ (Kd.le_of_Cd'_mul_le (by positivity) (hε n hhn le_rfl))
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
      linarith [le_mul_of_one_le_left hε₁ hB₃]
    have h := AreSmallOld.averages_chainCutField_eq_of_notMem hρ HU
      (hreg.mono (haK.trans_eq hS.a₁v_eq.symm)) hi
      (hρ.mem_layerBonds_chainOldSeq_of_mem_Ω hL hb hΩ) hbW
      (hρ.notMem_bondsMeeting_treatedBoxRegion_of_mem_Ω hΩ)
    rw [← chainOldData_gauge, chainOldData_of_mem_layerBonds hi hb] at h
    rw [← chainOldData_gauge]
    exact ((bondDeviation_congr rfl h).trans (bondDeviation_self _ _)).trans_le zero_le

end RChoice

end CoreLean.WilsonLoop.Label
