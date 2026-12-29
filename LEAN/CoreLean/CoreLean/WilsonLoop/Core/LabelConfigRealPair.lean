module

public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.PairBoxRealSlice
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsTwoPairs
public import CoreLean.WilsonLoop.Core.WilsonTailAtData
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The box and the label of a component at a real pair

At a pair with values in `G` the objects of a component `X` in `def:label-data` and `def:box-pair`
of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are those with values in `G`: the
configuration `U^r_0[𝐔]` is the background of the box, the data `𝖵^{(0)}_X[𝐔]` are the real data of
the label, and `c^{(0)}_X[𝐔]` is their minimal configuration in the axial gauge.  The remarks after
`def:chain-pair` and `def:box-pair` say this.  The centres are formed at the gauge field `U` of the
base of the pair, so that this is not the statement at the centre: the averages of the pair are
`e^{i𝔠}M^n(U)`, `𝔠` with values in `𝔤`.

The background and the reference field of the box about `V = M^n(U)` are at `V' = e^{i𝔠}V` those
about `V'` (`HasSupportMovedMinimiser.exists_pairBoxConfig_move_eq`), whose plaquettes are at most
`5ε`.  So the data of the last stage are those of `lem:label-data-real` for `V'`, and about the
centre the recursion with these data is the real one
(`HasSupportMovedMinimiser.exists_pairLabelData_eq_of_isMoveOn`).

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsRealLabelAt`: the box and the label of a component are,
  at a configuration, those of a field `V'` of `T^{(n)}` and of data `W` with values in `G`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsRealLabelStagesAt`: the same, with the data of all the
  stages and the reference field of the box.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRealLabelStagesAt`,
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRealLabelAt`: this holds where the averages
  have values in `G` and are close to those of the centre.

## References

* Core, `def:label-data`, `def:box-pair`, the remarks after `def:chain-pair` and `def:box-pair`,
  `lem:label-data-real`(i), `lem:label-data-complex`, `prop:box-general`(i),
  `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo GaugeGroup SupportField

variable {N : ℕ} {G : GaugeGroup N}

/-- **A gauge field near another one on the outer bonds** (Core, `lem:label-data-complex`,
`lem:logarithm`): if `V₁ = e^{iB}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `B` in
`𝔤^c` and `‖B‖ ≤ η < log 2`, and `V` and `V₁` have values in `G`, then `V₁` is there `e^{i𝔠}V` with
coordinates `𝔠` with values in `𝔤`, `‖𝔠‖_∞ ≤ η`. -/
theorem Label.exists_outerCoordinates_of_isMoveOn {hG : G.LieInput} {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < Real.log 2) {V V₁ : GField G (C.cellNum n)}
    (h : G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X))
      V.toConfig η V₁.toConfig) :
    ∃ 𝔠 : ℓ.OuterCoordinates P X hG, ‖𝔠‖ ≤ η ∧ (∀ b, (𝔠 b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) ∧
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        𝔠.move V b.1 b.2 = V₁ b.1 b.2 := by
  choose! B hB using h
  refine ⟨fun b ↦ ⟨B b, (hB b b.2).1⟩, (pi_norm_le_iff_of_nonneg hη₀).2 fun b ↦ (hB b b.2).2.1,
    fun b ↦ ?_, fun b hb ↦ ?_⟩
  · refine mem_lie_of_expU_mem_unitaryGroup (hB b b.2).1 ((hB b b.2).2.1.trans_lt hη) ?_
    rw [eq_mul_inv_of_mul_eq (hB b b.2).2.2.symm]
    exact G.unitary _ (G.carrier.mul_mem (V₁ b.1.1 b.1.2).2 (G.carrier.inv_mem (V b.1.1 b.1.2).2))
  · rw [OuterCoordinates.move, moveC, extendLieC_apply_of_mem _ hb]
    exact (hB b hb).2.2.symm

variable [NeZero N] [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

/-- The data `𝖵^{(N)}_X[𝐔]` of the last stage, with the centres and the fields of the body
(Core, `def:label-data`(i)). -/
abbrev lastStageDataAt (U : Config N C.size) : ComplexData N C.toScales :=
  (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n)
    (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n)) (f X).box
      (f X).old.toComplex

/-- **The two forms of the data of the last stage are the same** (Core, `def:label-data`(i)): the
data with the centre `𝒵` of the body are those of `Label.IsSmallOld.lastStageDataAt` at the averages
of the configuration, if the box of `𝒵` has the centre at `V` and `ε` which that definition
takes. -/
theorem lastStageDataAt_eq_of_box_eq {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} {c₉ B₈ ε : ℝ} {V : GField G (C.cellNum n)}
    (hbox : 𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V)
    (U : Config N C.size) :
    h𝒳.lastStageDataAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f U =
      (h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε (R X) V (C.complexAverages U n) (f X).box
        (f X).old.toComplex := by
  rw [lastStageDataAt, hbox, IsSmallOld.lastStageDataAt_eq]

/-- **The box and the label of a component at a configuration are real** (Core, the remarks after
`def:chain-pair` and `def:box-pair`, `lem:label-data-real`(i), `prop:box-general`(i)): the
configuration `U^r_0[𝐔]` is on the bonds in `X` the background of the box at a field `V'` of
`T^{(n)}`; the data `𝖵^{(N)}_X[𝐔]` are data `W` with values in `G`; the data `𝖵^{(0)}_X[𝐔]` are the
real data of the label for `W` and the coordinates of the centre, and `c^{(0)}_X[𝐔]` is on the bonds
in `X` their minimal configuration.  The plaquettes of the background `V^r_Λ` at `V'` in `X` are at
most `a`, and the data of the label are regular with the constant `a`. -/
structure IsRealLabelAt (U : Config N C.size) (a : ℝ) (V' : GField G (C.cellNum n))
    (W : Data G C.toScales) : Prop where
  /-- `U^r_0[𝐔]` is the background of the box at `V'`. -/
  box_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (𝒵.boxConfig 𝔫 R s X U)
    ((ℓ.boxMinimiserAt P X 𝔫 (R X) s V').extend 1).toConfig
  /-- The plaquettes of `V^r_Λ`. -/
  plaqSmallOn : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) a
    (ℓ.boxBackgroundAt P X 𝔫 (R X) s V')
  /-- The data of the last stage have values in `G`. -/
  data_eq : W.toComplex = h𝒳.lastStageDataAt hL 𝔫 R s hX 𝒵 f U
  /-- `𝖵^{(0)}_X[𝐔]` are the real data of the label. -/
  labelData_eq : (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) (h𝒳.lastStageDataAt hL 𝔫 R s hX 𝒵 f U)
    ((f X).starForms ℓ X) 0 =
      ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0).toComplex
  /-- `c^{(0)}_X[𝐔]` is the minimal configuration for these data. -/
  labelConfig_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
    (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f)
      ((h𝒳 X hX).realLabelField hL 𝔫 W (𝒵.label X).coord 0).toConfig
  /-- The data of the label are regular. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr
    (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X))
      (ℓ.componentSupport X) ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0) a

/-- **The box and the label of a component are real, with all the stages** (Core,
`lem:label-data-real`(i), `prop:box-pair`(iv)): beyond `Label.AreSmallOld.IsRealLabelAt` the data
of every stage are regular with the constant `a`, and the reference field of the box is on the bonds
of `𝐁_0` of the scales `i < n` within `ϑ a_i/a_n` of `1`. -/
structure IsRealLabelStagesAt (U : Config N C.size) (a ϑ : ℝ) (V' : GField G (C.cellNum n))
    (W : Data G C.toScales) : Prop extends h𝒳.IsRealLabelAt hL 𝔫 R s hX 𝒵 f U a V' W where
  /-- The data of the stages are regular. -/
  isRegularData_stage : ∀ m, P.oldOrder n + m ≤ n →
    IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
      ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord m) a
  /-- The reference field of the box is near `1` below the scale `n`. -/
  norm_reference_sub_one_le : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
    ‖(ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n) i b.1 b.2 :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ * (C.spacing i / C.spacing n)

end Label.AreSmallOld

/-- `labelDataSize` for a multiple of `ε`. -/
theorem Label.labelDataSize_mul_le {C : CubeSystem} {P : ROperationParams} {n : ℕ} {δ ε m : ℝ}
    (hm : 1 ≤ m) : labelDataSize C P n δ (m * ε) ≤ m * labelDataSize C P n δ ε := by
  have h : 0 ≤ P.δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
      ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    add_nonneg (add_nonneg (P.δ'_pos n).le (mul_nonneg P.aStar_pos.le (Real.exp_pos _).le))
      (sum_nonneg fun j _ ↦ (P.δ'_pos j).le)
  unfold labelDataSize
  linarith [mul_nonneg (sub_nonneg.2 hm) h]

section Main

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The box and the label at averages with values in `G`, with all the stages** (Core, the remarks
after `def:chain-pair` and `def:box-pair`, with `lem:label-data-real`(i), `lem:label-data-complex`
and `prop:box-general`(i)): there are `K_⋄ ≥ 1`, `c₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ c₀/2`
numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the
fields, with the following property.  Let the centres of the box and of the label in `X` be formed
at a gauge field `V` of `T^{(n)}` and at the fields `f`, which satisfy the hypotheses of
`lem:label-data-real` with `ε`; let `ε`, the fields and `0 < r_⋄ ≤ ε` be small.  Let the averages of
`𝐔` on the bonds in `X` with no end in `Λ_X` be those of a gauge field `V₁ = e^{iB}V` there, `B` in
`𝔤^c` with `‖B‖ ≤ r_⋄`.  Then the box and the label in `X` are real at `𝐔`, with all the stages
(`IsRealLabelStagesAt`), with the constants `2a_⋆` and `ϑ = C₂₄M⁷ε`, for a field `V'` which is `V₁`
on these bonds. -/
theorem HasSupportMovedMinimiser.exists_isRealLabelStagesAt
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc c₀ δ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc : ℝ}, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → Label.labelDataSize C P n δ ε ≤ c →
      labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ c →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {V : GField G (C.cellNum n)},
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε V (f X).old (f X).box (𝒵.label X).coord →
      ∀ {U : Config N C.size} {V₁ : GField G (C.cellNum n)},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n b.1 b.2 = V₁ b.1 b.2) →
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc V₁.toConfig →
      ∃ (V' : GField G (C.cellNum n)) (W : Data G C.toScales),
        (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V₁ b.1 b.2) ∧
        h𝒳.IsRealLabelStagesAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f U (2 * a)
          (C₂₄ * (C.M : ℝ) ^ 7 * ε) V' W := by
  obtain ⟨Kc, Cgm, c₁, hKc, -, hc₁, Hcomplex⟩ :=
    hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨a₂, δ, CX, ha₂, hδ, -, Hreal⟩ := hS.exists_realLabelData hK hMc hc hb hQ
  obtain ⟨c₃, A, hc₃, -, Hrec⟩ := hS.exists_pairLabelData_eq_of_isMoveOn hMc
  obtain ⟨e₄, x₄, he₄, he₄', he₄'', hx₄, Hbox⟩ :=
    hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨e₅, he₅, -, Hz⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  refine ⟨Kc, min c₁ (min (2 * a₂) c₃), δ, hKc, by positivity, hδ, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₁, hac₂, hac₃⟩ := hac
  obtain ⟨x₁, hx₁, Hcomplex⟩ := Hcomplex a ha hac₁
  obtain ⟨e₂, x₂, he₂, he₂', hx₂, Hreal⟩ := Hreal a ha (by linarith)
  obtain ⟨e₆, D, he₆, -, Hplaq⟩ := hb.exists_small hc.one_le (by positivity : 0 < 2 * a)
  refine ⟨min (min (e₂ / 5) (e₄ / 5)) (min (e₅ / 5) (e₆ / 5)),
    min (min (min c₁ x₁) (min c₃ (x₂ / 5))) (min (min x₄ c₁₄) (min a (1 / 2))), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)),
    (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc hrc hrcε h16 h5 hsm hsize hmove R f 𝒵 V h𝒵 hF U V₁ hU
    hV₁
  have hε : 0 < ε := hrc.trans_le hrcε
  obtain ⟨m, hm⟩ : ∃ m, m = min (min (e₂ / 5) (e₄ / 5)) (min (e₅ / 5) (e₆ / 5)) := ⟨_, rfl⟩
  have hm' := hm.le
  rw [← hm] at h16 h5
  simp only [le_min_iff] at hm' hsm hsize hmove
  obtain ⟨⟨hm₂, hm₄⟩, hm₅, hm₆⟩ := hm'
  obtain ⟨⟨⟨hsm₁, -⟩, -⟩, ⟨hsm₄, hsm₅⟩, -, -⟩ := hsm
  obtain ⟨⟨⟨hs₁, -⟩, hs₃, hs₂⟩, -⟩ := hsize
  obtain ⟨⟨⟨-, hb₁⟩, -⟩, -, hba, hb2⟩ := hmove
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hrcb : rc ≤ labelMoveSize C P.toOperationParams Kc C₂₄ rc :=
    (le_mul_of_one_le_left hrc.le (le_add_of_nonneg_right (by positivity))).trans
      (le_labelMoveSize hKc hC₂₄' hrc.le)
  have hcentre := h𝒵.box_eq
  -- the gauge field `V' = e^{i𝔠}V`
  obtain ⟨𝔠, h𝔠, hreal, h𝔠V⟩ := Label.exists_outerCoordinates_of_isMoveOn (hG := hG) hrc.le
    (hrcb.trans_lt (hb2.trans_lt (by linarith [Real.log_two_gt_d9]))) hV₁
  obtain ⟨V', hV', hplaq, hconf, href⟩ := Hbox hL h𝔫 h𝔱 (h𝒳 X hX) hε (h16.trans (by linarith))
    (h5.trans (by linarith)) hsm₄ hF.plaqSmallOn (R X) (h𝔠.trans hrcε) hreal
  have hout : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V₁ b.1 b.2 := fun b hb ↦
    Subtype.ext ((congrFun₂ hV' b.1 b.2).trans (h𝔠V b hb))
  have hUV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
      C.complexAverages U n b.1 b.2 = 𝔠.move V b.1 b.2 := fun b hb ↦
    (hU b hb).trans (h𝔠V b hb).symm
  have hε₅ : 0 < 5 * ε := by positivity
  have h16' : (C.M : ℝ) ^ 16 * (5 * ε) ≤ 25 * m := by linarith
  have h5' : (C.M : ℝ) ^ 5 * C.R n * (5 * ε) ≤ 25 * m := by linarith
  -- the real data of the last stage
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  obtain ⟨W, hW, Hreal⟩ := Hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X (h𝒳 X hX) hPa (5 * ε) hε₅
    (h16'.trans (by linarith)) (h5'.trans (by linarith))
    ((Label.labelDataSize_mul_le (by norm_num)).trans (by linarith)) (R X) V' (f X).old (f X).box _
    { hF with plaqSmallOn := hplaq }
  have hdata : W.toComplex =
      h𝒳.lastStageDataAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f U := by
    rw [hW]
    refine (h𝒳 X hX).lastStageData_congr hL 𝔫 (fun b hb ↦ ?_) (fun i hi b hb ↦ ?_)
      (fun _ _ _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl
    · exact (congrFun₂ hV' b.1 b.2).trans (hUV b hb).symm
    · refine (congrFun₂ (congrFun href i) b.1 b.2).symm.trans ?_
      rw [hcentre]
      exact ((h𝒳 X hX).boxPairReferenceAt_apply_congr hL hUV (hi := hi) (.inr hb)).symm
  -- the recursion about the centre
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  obtain ⟨-, hδn, hδj⟩ := Label.le_of_labelDataSize_le hε.le hs₁
  obtain ⟨-, -, hδj'⟩ := Label.le_of_labelDataSize_le hε.le hs₃
  obtain ⟨hdefined, hstage⟩ := (Hcomplex C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X
    (h𝒳 X hX) ε rc hrc hrcε (h16.trans (by linarith)) (h5.trans (by linarith)) hsm₁ V hF.plaqSmallOn
    (R X) (f X).old.toComplex (f X).box
    (fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans hδn⟩) (𝒵.label X) h𝒵.data_eq
    (hPa ▸ h𝒵.isRegularCentre)
    (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)) hb₁
    (C.complexAverages U n) (f X).box ((f X).starForms ℓ X) {
      isMoveOn := fun b hb ↦ by
        obtain ⟨B, h₁, h₂, h₃⟩ := hV₁ b hb
        exact ⟨B, h₁, h₂, (hU b hb).trans h₃⟩
      box := fun i hi b hb ↦
        ⟨G.lie_subset_lieC (hF.box i hi b hb).1, by simpa using hrc.le⟩
      coord_mem := fun m hm μ y ↦ by
        rw [← h𝒵.coord_eq]
        exact G.lie_subset_lieC (lieForm_apply_mem _ _ _)
      norm_coord_sub_le := fun m hm ↦ by
        rw [h𝒵.coord_eq, sub_self, norm_zero]
        positivity })
  have hlast : (h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε (R X) V (C.complexAverages U n)
      (f X).box (f X).old.toComplex = W.toComplex :=
    (h𝒳.lastStageDataAt_eq_of_box_eq hL 𝔫 R hX 𝒵 f hcentre U).symm.trans hdata.symm
  have key := Hrec h𝔫 h𝔱 (by positivity : 0 ≤ 2 * a) hac₃ (hPa ▸ h𝒵.isRegularCentre) (V := W)
    (B := (𝒵.label X).coord)
    (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj' _ (Nat.le_add_right _ _) hm))
    (η := labelMoveSize C P.toOperationParams Kc C₂₄ rc) (hrc.le.trans hrcb) (by linarith)
    fun m hm i hi ↦ by
      have h := (hstage m (by omega)).isMoveOn i hi
      rw [hlast, ← h𝒵.coord_eq] at h
      exact h.mono subset_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) (by positivity))
  obtain ⟨hkey, hkeyc⟩ := key 0
  rw [h𝒵.coord_eq, hdata] at hkey
  -- the background of the box
  have ht' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hz' := (Hz C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht' n ℓ P X (h𝒳 X hX) (5 * ε)
    hε₅ (h16'.trans (by linarith)) (h5'.trans (by linarith)) V' hplaq (R X)).1
  refine ⟨V', W, hout, {
    box_eq := fun b hb ↦ ?_
    plaqSmallOn := ?_
    data_eq := hdata
    labelData_eq := hkey
    labelConfig_eq := fun b hb ↦ ?_
    isRegularData := ?_
    isRegularData_stage := fun m hm ↦ ?_
    norm_reference_sub_one_le := ?_ }⟩
  · refine Eq.trans ?_ ((hconf b hb).trans ((congrFun₂ hz'.boxPairConfig_eq b.1 b.2).trans ?_))
    · rw [Label.BodyCentre.boxConfig, hcentre]
      exact congrFun₂
        (CubeTestParams.boxPairConfig_congr (Label.isUnion_cells_unionSites ℓ X) hUV) _ _
    · refine Eq.trans ?_ (congrArg Subtype.val (extend_of_mem 1 _ hb).symm)
      exact congrArg Subtype.val (congrFun hz'.restrict_field ⟨b, hb⟩)
  · obtain ⟨εp, εb, α, hprop, hεp, -⟩ := Hplaq C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ
      P.toOperationParams X (h𝒳 X hX) (5 * ε) hε₅ (h16'.trans (by linarith))
      (h5'.trans (by linarith)) V' hplaq
    rw [Label.boxBackgroundAt, h𝔫.cubeTest_eq]
    exact (hprop.plaqSmallOn _ _).mono hεp
  · by_cases hbW : b ∈ bondsIn (ℓ.componentSupport X)
    · have h := (hkeyc (P.oldOrder_le n)).2 b hbW
      rw [h𝒵.coord_eq, hdata] at h
      exact h.trans (congrArg Subtype.val (extend_of_mem _ _ hbW).symm)
    have hM := h𝔫.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL 0
    have hd := hdefined.config 0 (P.oldOrder_le n)
    rw [hlast, hdata] at hd
    refine (hd.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn
      hM.hasCollar hd.layerRows_mem hbW).trans ?_
    have hl := DomainSeq.mem_layerBonds_zero_cast_iff.2
      (hM.hasCollar.notMem_Ω_one_of_notMem_bondsIn hbW)
    have hm : (b.1, b.2.cast C.cellNum_zero.symm) ∈
        C.bondsMeeting 0 (Nat.zero_le _) (ℓ.oldNbhd X (P.oldOrder n) 1) := by
      rw [Scales.mem_bondsMeeting_zero_cast_iff]
      by_contra h
      obtain ⟨h₀, h₁⟩ := not_or.1 h
      exact hbW (mem_bondsIn.2
        ⟨(h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (mem_bondsIn.1 hb).1 h₀,
         (h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (mem_bondsIn.1 hb).2 h₁⟩)
    have hw := Scales.bondsWithin_mono (Label.oldNbhd_mono (by norm_num : 2 ≤ 3))
      (Label.bondsMeeting_oldNbhd_subset_bondsWithin (Nat.zero_le C.k) (by omega) 1 hm)
    rw [h𝒵.isRegularCentre.field_eq 0 (P.oldOrder_le n), Label.IsSmallOld.realLabelField,
      Label.IsSmallOld.realLabelField, GField.toConfig_apply, GField.toConfig_apply,
      extend_of_notMem _ _ hbW, extend_of_notMem _ _ hbW, Data.background_apply, Data.background_apply]
    exact congrArg Subtype.val
      ((Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting h𝒵.data_eq (𝒵.label X).coord hl hw hm).trans
        (Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hW (𝒵.label X).coord hl hw hm).symm)
  · have h := (Hreal 0 (P.oldOrder_le n)).1
    rw [hPa] at h
    exact (h𝒳 X hX).stageLocalSeq_zero hL 𝔫 ▸ h
  · have h := (Hreal m hm).1
    rwa [hPa] at h
  · have h := hbox C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht' n ℓ P X (h𝒳 X hX) ε hε
      (h16.trans (by linarith)) (h5.trans (by linarith)) hsm₅ V hF.plaqSmallOn (R X)
      (C.complexAverages U n) fun b hb ↦ by
        obtain ⟨B, h₁, h₂, h₃⟩ := hV₁ b hb
        exact ⟨B, h₁, h₂.trans hrcε, (hU b hb).trans h₃⟩
    rw [hcentre]
    exact h.norm_reference_sub_one_le_of_lt

/-- **The box and the label of a component at averages with values in `G`** (Core, the remarks after
`def:chain-pair` and `def:box-pair`, with `lem:label-data-real`(i), `lem:label-data-complex` and
`prop:box-general`(i)): there are `K_⋄ ≥ 1`, `c₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ c₀/2`
numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the
fields, with the following property.  Let the centres of the box and of the label in `X` be formed
at a gauge field `V` of `T^{(n)}` and at the fields `f`, which satisfy the hypotheses of
`lem:label-data-real` with `ε`; let `ε`, the fields and `0 < r_⋄ ≤ ε` be small.  Let the averages of
`𝐔` on the bonds in `X` with no end in `Λ_X` be those of a gauge field `V₁ = e^{iB}V` there, `B` in
`𝔤^c` with `‖B‖ ≤ r_⋄`.  Then the box and the label in `X` are real at `𝐔` (`IsRealLabelAt`) with
the constant `2a_⋆`, for a field `V'` which is `V₁` on these bonds. -/
theorem HasSupportMovedMinimiser.exists_isRealLabelAt
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc c₀ δ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc : ℝ}, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → Label.labelDataSize C P n δ ε ≤ c →
      labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ c →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {V : GField G (C.cellNum n)},
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε V (f X).old (f X).box (𝒵.label X).coord →
      ∀ {U : Config N C.size} {V₁ : GField G (C.cellNum n)},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n b.1 b.2 = V₁ b.1 b.2) →
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc V₁.toConfig →
      ∃ (V' : GField G (C.cellNum n)) (W : Data G C.toScales),
        (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V₁ b.1 b.2) ∧
        h𝒳.IsRealLabelAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f U (2 * a) V' W := by
  obtain ⟨Kc, c₀, δ, hKc, hc₀, hδ, H⟩ :=
    hS.exists_isRealLabelStagesAt hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, c₀, δ, hKc, hc₀, hδ, fun a ha hac ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁, h₂, h₃, hc, H⟩ := H a ha hac
  refine ⟨c₁₀'', c, h₁, h₂, h₃, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc hrc hrcε h16 h5 hsm hsize hmove R f 𝒵 V h𝒵 hF U V₁ hU
    hV₁
  obtain ⟨V', W, hV', hW⟩ := H h𝔫 h𝔱 hPa hrc hrcε h16 h5 hsm hsize hmove h𝒵 hF hU hV₁
  exact ⟨V', W, hV', hW.toIsRealLabelAt⟩

end Main

end CoreLean.WilsonLoop
