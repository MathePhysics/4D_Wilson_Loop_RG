module

public import CoreLean.WilsonLoop.Core.LabelDataComplexAnalytic
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.LinkRestriction

/-!
# The stages of the label at zero coordinates — `prop:wilson-local-complex`, Step 1

At the coordinates `B_j = 0` the step `eq:label-data` of `def:label-data` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) from `m + 1` to `m`, `j = h + m`, gives the averages of
the configuration `c^{(m+1)}_X`, and the domains of `𝒮^X_m` lie in those of `𝒮^X_{m+1}`.  So
`c^{(m+1)}_X` is also the minimal configuration in the axial gauge for `𝒮^X_m`, by the restriction
of critical configurations (`prop:comparison`(i)) and the uniqueness of `thm:minimiser`(ii), and
`c^{(m)}_X = c^{(m+1)}_X`.  At complex data near a real centre the same holds by the identity
theorem in the data of the last stage.

## Main statements

* `CoreLean.WilsonLoop.exists_realLabelConfig_eq_succ`: at real data and one vanishing coordinate.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pairLabelConfig_congr`: the recursion reads the data of the
  last stage on the bonds of the layers.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_pairLabelConfig_eq_succ`: at complex data of
  the last stage and real coordinates, one of which vanishes.

## References

* Core `prop:wilson-local-complex` (Step 1), `def:label-data`, `prop:comparison`(i),
  `thm:minimiser`(ii), `lem:label-data-complex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {r : ℝ} {L : ℕ}

/-! ### Real data -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- Data which deviate by `0` agree on the bonds of the layers in `W`. -/
theorem Data.DeviationOnLayersLe.eqOnLayers {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V V₀ : Data G S}
    (h : V.DeviationOnLayersLe D W V₀ 0) : V.EqOnLayers D W V₀ := by
  refine ⟨fun j hj b hb hb₁ hb₂ ↦ ?_⟩
  have h₀ := h j hj b hb hb₁ hb₂
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, bondDeviation, ENNReal.coe_eq_zero,
    nnNorm_eq_zero, sub_eq_zero] at h₀
  exact mul_inv_eq_one.1 (Subtype.ext (Units.ext h₀))

/-- **At `B_j = 0` the configurations of the stages `m` and `m + 1` agree, for data with values in
`G`** (Core, `prop:wilson-local-complex`, Step 1; `j = h + m`): there is `c > 0`, depending on `G`,
`r_G` and `L` only, such that at real data and coordinates with `B_j = 0`, for which the data
`𝖵^{(m+1)}_X` are regular on `X` with a constant `a`, `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`, and the data
`𝖵^{(m)}_X` with the constant `a^v_1`, one has `c^{(m)}_X = c^{(m+1)}_X`. -/
theorem exists_realLabelConfig_eq_succ (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
      {hL : 28 ≤ C.L} {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {m : ℕ}
      (hm : P.oldOrder n + m < n) {a : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X)
        (hX.realLabelData hL 𝔫 V B (m + 1)) a →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
        (hX.realLabelData hL 𝔫 V B m) K.a₁v → B m hm = 0 →
      hX.realLabelConfig hL 𝔫 V B m = hX.realLabelConfig hL 𝔫 V B (m + 1) := by
  obtain ⟨c, A, hc, -, hdev⟩ := exists_deviationOnLayersLe_realStageStep hr hG L
  refine ⟨c, hc, ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL V B m hm a ha haK hac hV₁ hV₀ hB
  have H₁ := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have heq := (hdev hS hX hL hm ha haK hac hc.le hV₁ (B := B m hm) (δ := 0) (by
    rw [hB]
    exact (norm_eq_zero.2 (map_zero (lieForm 𝔫.cubeTest.hG _))).le))
  rw [mul_zero, ← hX.realLabelData_of_lt hL 𝔫 hm] at heq
  replace heq := heq.eqOnLayers
  set V₁ := hX.realLabelData hL 𝔫 V B (m + 1) with hV₁def
  rw [← hS.a₁v_eq] at hV₀ haK
  have hU : hX.localMinimiser hL 𝔫 (m + 1) V₁ =
      axialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) _ 𝔫.cubeTest.hG 𝔫.𝔱
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v V₁ :=
    congrFun (H₁.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq 𝔫.𝔱) V₁
  have hres := SupportField.restrict_extend V₁.background (hX.localMinimiser hL 𝔫 (m + 1) V₁)
  have hmin := H₁.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset H.minimalOrbit.criticalOrbit
    (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m) H₁.two_mul_L_le H.two_mul_L_le H₁.hasCollar H.hasCollar
    subset_rfl H.containsLayerBlocks (H.a₁v_nonneg) le_rfl (hV₁.mono haK) hV₀
    (H₁.isMinimal_axialMinimiser 𝔫.𝔱 (hV₁.mono haK)) (by
      rw [H.containsLayerBlocks.fieldsWithData_congr heq, ← hU]
      exact restrict_mem_fieldsWithData_averages 𝔫.cubeTest.hr _ _ _)
  rw [← hU] at hmin
  have key := H₁.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_restrict_eq
    H.toMinimiserUniquenessHyp (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m) (hV₁.mono haK)
    (hres.trans hU) hV₀ hmin
  rw [hres] at key
  exact ((congrFun (H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq 𝔫.𝔱) _).trans
    key.symm)

/-! ### Complex data -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The moves of real data as a polydisc of rows** (Core, `thm:background-field`(iii),
`lem:label-data-complex`): for data `V₀` with values in `G` and finite sets `T_j` of bonds there is
a holomorphic family `W(b) = e^{ib}V₀` of complex data over the rows `b` of a finite index set,
which is a move of `V₀` by at most `y` for `b` in the polydisc of `𝔤^c` of radius `y`, has values in
`G` at the real rows, and contains, on the bonds of the `T_j`, every move of `V₀` by at most `y`. -/
theorem Data.exists_moveFamily {S : Scales} (hG : G.LieInput) (V₀ : Data G S)
    (T : ∀ j, j ≤ S.k → Finset (Fin 4 × Site (S.cellNum j))) :
    ∃ (ι : Type) (_ : Fintype ι) (W : (ι → Mat) → ComplexData N S),
      (∀ j μ x b, AnalyticAt ℂ (fun b ↦ (W b j μ x : Mat)) b) ∧
      (∀ y, 0 ≤ y → ∀ b ∈ rowPolydiscC G ι y, ∀ j (hj : j ≤ S.k),
        G.IsMoveOn (T j hj) (V₀.toComplex j) y (W b j)) ∧
      (∀ y, ∀ b ∈ rowPolydisc G ι y, ∃ V : Data G S, W b = V.toComplex) ∧
      ∀ y, 0 ≤ y → ∀ W' : ComplexData N S,
        (∀ j (hj : j ≤ S.k), G.IsMoveOn (T j hj) (V₀.toComplex j) y (W' j)) →
        ∃ b ∈ rowPolydiscC G ι y, ∀ j (hj : j ≤ S.k), ∀ c ∈ T j hj,
          W b j c.1 c.2 = W' j c.1 c.2 := by
  classical
  refine ⟨Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i), inferInstance, fun b j μ x ↦
    if h : j < S.k + 1 then expU (Complex.I • b ⟨⟨j, h⟩, (μ, x)⟩) * V₀.toComplex j μ x
    else V₀.toComplex j μ x, fun j μ x b ↦ ?_, fun y hy b hb j hj c _ ↦ ?_, fun y b hb ↦ ?_,
    fun y hy W' hW' ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · simp only [Units.val_mul, expU_val]
      have h₁ : AnalyticAt ℂ (fun b : _ → Mat ↦ Complex.I • b ⟨⟨j, h⟩, (μ, x)⟩) b :=
        (analyticAt_pi_iff.1 analyticAt_id _).fun_const_smul
      exact ((NormedSpace.exp_analytic _).comp_of_eq h₁ rfl).fun_mul analyticAt_const
    · exact analyticAt_const
  · exact ⟨_, hb.1 _, (norm_le_pi_norm b _).trans hb.2, dite_eq_left (Nat.lt_succ_of_le hj)⟩
  · refine ⟨fun j μ x ↦ ⟨if h : j < S.k + 1 then
      expU (Complex.I • b ⟨⟨j, h⟩, (μ, x)⟩) * V₀.toComplex j μ x else V₀.toComplex j μ x, ?_⟩, rfl⟩
    split_ifs with h
    · exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hb.1 _)) (V₀ j μ x).2
    · exact (V₀ j μ x).2
  · have key (c : Σ i : Fin (S.k + 1), Fin 4 × Site (S.cellNum i)) : ∃ B ∈ G.lieC, ‖B‖ ≤ y ∧
        ∀ hj : (c.1 : ℕ) ≤ S.k, c.2 ∈ T c.1 hj →
          W' c.1 c.2.1 c.2.2 = expU (Complex.I • B) * V₀.toComplex c.1 c.2.1 c.2.2 := by
      by_cases h : c.2 ∈ T c.1 (Nat.lt_succ_iff.1 c.1.2)
      · obtain ⟨B, hB, hBy, hBW⟩ := hW' _ _ _ h
        exact ⟨B, hB, hBy, fun _ _ ↦ hBW⟩
      · exact ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero], fun _ h' ↦ absurd h' h⟩
    choose B hB hBy hBW using key
    exact ⟨B, ⟨hB, (pi_norm_le_iff_of_nonneg hy).2 hBy⟩, fun j hj c hc ↦
      (dite_eq_left (Nat.lt_succ_of_le hj)).trans
        (hBW ⟨⟨j, Nat.lt_succ_of_le hj⟩, c⟩ hj hc).symm⟩

/-- **The recursion reads the data of the last stage on the bonds of the layers only** (Core,
`def:label-data`): if `W` and `W'` agree on the bonds of the layers of `𝒮^X_N`, the data of the
stage `m ≤ N` agree on the bonds of the layers of `𝒮^X_m`, and the configurations agree. -/
theorem Label.IsSmallOld.pairLabelData_congr {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    {W W' : ComplexData N C.toScales} (A : Label.StageForms N C n P)
    (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      W i b.1 b.2 = W' i b.1 b.2) {m : ℕ} (hm : m ≤ P.depth) :
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = hX.pairLabelData hL 𝔫 Z W' A m i b.1 b.2) ∧
      hX.pairLabelConfig hL 𝔫 Z W A m = hX.pairLabelConfig hL 𝔫 Z W' A m := by
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hconf {m : ℕ} (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = hX.pairLabelData hL 𝔫 Z W' A m i b.1 b.2) :
      hX.pairLabelConfig hL 𝔫 Z W A m = hX.pairLabelConfig hL 𝔫 Z W' A m := by
    rw [pairLabelConfig, pairLabelConfig, pairMinimiser, pairMinimiser, complexLocalMinimiser,
      complexLocalMinimiser, ComplexData.toLayer_eq_toLayer_iff.2 h]
  suffices hdata : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = hX.pairLabelData hL 𝔫 Z W' A m i b.1 b.2 from
    ⟨hdata, hconf hdata⟩
  induction hm using Nat.decreasingInduction with
  | self =>
    intro i hi b hb
    rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega), hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]
    exact h i hi b hb
  | of_succ m hm ih =>
    intro i hi b hb
    have hm' : P.oldOrder n + m < n := by omega
    by_cases h' : ∃ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
        ℓ.stageFineBonds P X (P.oldOrder n + m) hm'
    · obtain ⟨rfl, hbf⟩ := h'
      replace hbf : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm' := hbf
      rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm' hbf,
        hX.pairLabelData_apply_of_mem hL 𝔫 Z hm' hbf, hconf ih]
    · rw [not_exists] at h'
      obtain ⟨hb', e⟩ := hX.pairLabelData_apply_of_notMem hL Z W A hm' hb h'
      rw [e, (hX.pairLabelData_apply_of_notMem hL Z W' A hm' hb h').2]
      exact ih i hi b hb'

/-- **The field of the centre off the support** (Core, `def:label`): at the bonds of `X` which leave
`W⁺` it is the datum of the layer zero, which the steps of the recursion do not change. -/
theorem Label.IsSmallOld.IsRegularCentre.field_apply_eq_succ
    {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {Kd : BackgroundFieldNumbers} {a : ℝ}
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ} (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn (ℓ.componentSupport X)) :
    Z.field m b.1 b.2 = Z.field (m + 1) b.1 b.2 := by
  have h₁ := hX.isActive.one_le_oldOrder
  rw [hZ.field_eq m hm.le, hZ.field_eq (m + 1) hm, realLabelField, realLabelField,
    SupportField.extend_of_notMem _ _ hb, SupportField.extend_of_notMem _ _ hb,
    Data.background_apply, Data.background_apply, hX.realLabelData_of_lt hL 𝔫 hm,
    realStageStep, stageFieldData, Function.update_of_ne (by omega : 0 ≠ P.oldOrder n + m)]

/-- **At `B_j = 0` the configurations of the stages `m` and `m + 1` agree, for complex data** (Core,
`prop:wilson-local-complex`, Step 1; `j = h + m`): for the mean transports there are `K_⋄ ≥ 1` and
`c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the
label and the fields, with the following property.  Let the data at the real centre `Z` be regular
with the constant `2a` at every stage, and its coordinates at most `c₀`.  Let the data `W` of the
last stage be a move of those of the centre by at most `y > 0`, with `K_⋄^N y ≤ c_⋄`, and let `B` be
coordinates with values in `𝔤` within `y` of those of the centre, with `B_j = 0`.  Then
`c^{(m)}_X = c^{(m+1)}_X` on the bonds in `X`.

At data with values in `G` this is `exists_realLabelConfig_eq_succ`, by
`HasSupportMovedMinimiser.exists_pairLabelData_eq_of_isMoveOn`; both sides are holomorphic in the
rows of `W`. -/
theorem HasSupportMovedMinimiser.exists_pairLabelConfig_eq_succ {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₀) →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG},
      (∀ m hm, ‖B.toForms m hm - Z.coord.toForms m hm‖ ≤ y) →
      ∀ {m : ℕ} (hm : P.oldOrder n + m < n), B m hm = 0 →
      ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W B.toForms m b.1 b.2 =
          hX.pairLabelConfig hL 𝔫 Z W B.toForms (m + 1) b.1 b.2 := by
  obtain ⟨Kc, Cgm, c₁, hKc, -, hc₁, hrec⟩ := hS.exists_isMovedStage
  obtain ⟨c₂, A, hc₂, hA, hreal⟩ := hS.exists_pairLabelData_eq_of_isMoveOn
  obtain ⟨c₃, hc₃, hzero⟩ := exists_realLabelConfig_eq_succ hr hG L
  have hA₀ : 0 < A := by linarith
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  refine ⟨Kc, min c₁ (min (c₂ / 2) (min (K.a₁v / A) (c₃ / (K.B₃ * A)))), hKc, by positivity,
    fun eMc hMc a ha hac ↦ ?_⟩
  replace hrec := @hrec eMc hMc
  replace hreal := @hreal eMc hMc
  simp only [le_min_iff] at hac
  obtain ⟨ha₁', ha₂, ha₃, ha₄⟩ := hac
  rw [le_div_iff₀' hA₀] at ha₃
  rw [le_div_iff₀' (by positivity), mul_assoc] at ha₄
  obtain ⟨c, hc, hrec⟩ := hrec a ha ha₁'
  refine ⟨min c (min a (c₂ / 2)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc y hy hyc W hW B hB m hm hBm b hb
  simp only [le_min_iff] at hyc hZc
  obtain ⟨hyc, hya, hyc₂⟩ := hyc
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hyy : y ≤ Kc ^ P.depth * y := le_mul_of_one_le_left hy.le (one_le_pow₀ hKc)
  have hBl : ∀ m hm μ x, B.toForms m hm μ x ∈ G.lieC := fun m hm μ x ↦
    G.lie_subset_lieC (lieForm_apply_mem _ _ _)
  -- the family of the rows of the data of the last stage
  obtain ⟨ι, _, V, hVan, hVmove, hVreal, hVall⟩ := Data.exists_moveFamily hG Z.data
    fun i hi ↦ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi
  obtain ⟨v, hv, hvW⟩ := hVall y hy.le W hW
  have hstage (v) (hv : v ∈ rowPolydiscC G ι y) :=
    hrec h𝔫 hZ (fun m hm ↦ (hZc m hm).1) hy hyc (hVmove y hy.le v hv) hBl hB
  by_cases hbW : b ∈ bondsIn (ℓ.componentSupport X)
  swap
  · -- off the support both are the field of the centre
    have hoff {k : ℕ} (hk : P.oldOrder n + k ≤ n) :
        hX.pairLabelConfig hL 𝔫 Z (V v) B.toForms k b.1 b.2 = (Z.field k).toConfig b.1 b.2 :=
      have h := (hstage v hv).1.config k hk
      h.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn
        (h𝔫.minimiserHyp_stageLocalSeq hX hL k).hasCollar h.layerRows_mem hbW
    rw [← (hX.pairLabelData_congr hL Z B.toForms hvW (by omega : m ≤ P.depth)).2,
      ← (hX.pairLabelData_congr hL Z B.toForms hvW (by omega : m + 1 ≤ P.depth)).2, hoff hm.le,
      hoff hm]
    exact congrArg Subtype.val (hZ.field_apply_eq_succ hm hbW)
  have hana (m : ℕ) (hm : m ≤ P.depth) : AnalyticOnNhd ℂ
      (fun v ↦ (hX.pairLabelConfig hL 𝔫 Z (V v) B.toForms m b.1 b.2 : Mat))
      (rowPolydiscC G ι y) := fun v hv ↦
    ((hstage v hv).1.analyticAt_of_data (W := V) (A := fun _ ↦ B.toForms)
      (fun i _ b _ ↦ hVan i b.1 b.2 v) (fun _ _ ↦ analyticAt_const) hm).2 b hb
  rw [← (hX.pairLabelData_congr hL Z B.toForms hvW (by omega : m ≤ P.depth)).2,
    ← (hX.pairLabelData_congr hL Z B.toForms hvW (by omega : m + 1 ≤ P.depth)).2]
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (hana m (by omega))
    (hana (m + 1) (by omega)) (fun v hv ↦ ?_) hv)
  -- at real rows the recursion is that with values in `G`
  obtain ⟨V', hV'⟩ := hVreal y v hv
  have hmove := (hstage v (rowPolydisc_subset_rowPolydiscC hv)).2
  rw [hV'] at hmove
  have key := hreal h𝔫 h𝔱 (by positivity : 0 ≤ 2 * a) (by linarith) hZ (V := V') (B := B)
    (fun m hm ↦ ?_) (η := Kc ^ P.depth * y) (by positivity) (by linarith)
    fun m hm i hi ↦ ((hmove m (by omega)).isMoveOn i hi).mono subset_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hy.le)
  · dsimp only
    rw [hV', ((key m).2 hm.le).2 b hbW, ((key (m + 1)).2 hm).2 b hbW,
      hzero h𝔫 hm (by positivity) ha₃ ha₄ ((key (m + 1)).2 hm).1
        (((key m).2 hm.le).1.mono ha₃) hBm]
  · calc ‖B.toForms m hm‖ ≤ ‖B.toForms m hm - Z.coord.toForms m hm‖ + ‖Z.coord.toForms m hm‖ := by
          simpa using norm_add_le (B.toForms m hm - Z.coord.toForms m hm) (Z.coord.toForms m hm)
      _ ≤ c₂ / 2 + c₂ / 2 := add_le_add ((hB m hm).trans (hyy.trans hyc₂)) (hZc m hm).2.1
      _ = c₂ := by ring

/-- **At zero coordinates the configurations of all stages are the minimiser of the last stage**
(Core, `prop:wilson-local-complex`, Step 1: "for `B_j = 0` all `c^{(m)}` are `c^{(N)}`"): the
setting is that of `HasSupportMovedMinimiser.exists_pairLabelConfig_eq_succ`, with the coordinates
of the centre at most `y`, as those at which the data are formed vanish. -/
theorem HasSupportMovedMinimiser.exists_pairLabelConfig_zero_eq {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) →
      ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      ∀ m ≤ P.depth, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W (fun _ _ ↦ 0) m b.1 b.2 =
          hX.pairMinimiser hL 𝔫 Z P.depth W b.1 b.2 := by
  obtain ⟨Kc, c₀, hKc, hc₀, H⟩ := hS.exists_pairLabelConfig_eq_succ
  refine ⟨Kc, c₀, hKc, hc₀, fun eMc hMc a ha hac ↦ ?_⟩
  replace H := @H eMc hMc
  obtain ⟨c, hc, H⟩ := H a ha hac
  refine ⟨min c c₀, lt_min hc hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ y hy hyc hZc W hW m hm b hb
  obtain ⟨hyc, hyc₀⟩ := le_min_iff.1 hyc
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hyy : y ≤ Kc ^ P.depth * y := le_mul_of_one_le_left hy.le (one_le_pow₀ hKc)
  have h0 : Label.StageCoordinates.toForms (ℓ := ℓ) (P := P) (X := X) (hG := 𝔫.cubeTest.hG)
      (fun _ _ ↦ 0) = fun _ _ ↦ 0 := funext₂ fun _ _ ↦ map_zero (lieForm 𝔫.cubeTest.hG _)
  induction hm using Nat.decreasingInduction with
  | self => rw [pairLabelConfig, hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]
  | of_succ m hm ih =>
    rw [← ih, ← h0]
    refine H h𝔫 h𝔱 hZ (fun m hm ↦ (hZc m hm).trans (hyy.trans hyc₀)) hy hyc hW (fun m hm ↦ ?_)
      (by omega) rfl b hb
    rw [h0]
    simpa using hZc m hm

end CoreLean.WilsonLoop
