module

public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.NestedMinimisers

/-!
# The averages of the configurations of the stages of a label

The data `𝖵^{(m)}_X` of the stages of a small and old component `X` are made from the last stage
downwards (`def:label-data` of the Core, `Continuum Limit Drafts/BALABAN_CORE.tex`): those of the
stage `m` are the averages of the configuration `c^{(m+1)}_X` of the stage `m + 1`, changed on
`𝖻(D_j)`, `j = h + m`, by the coordinates `g_jB_j`.  The sequences of the stages grow with `m`
(`def:successive-sequences`), so that the averages of `c^{(m)}_X` and `c^{(m+1)}_X` are near each
other (`DomainSeq.exists_bondDeviation_averages_nested_le`), and the errors of the stages add up.

At the fields of a term, where `Π^Θ_X ≠ 0`, the coordinates are at most `4δ'_j`, and the data of the
stage `0` are the field `V` of the label.  So `V` is within `C ∑_j δ'_j` of the averages of
`U^{(N)}_{n,X}` on the bonds of the layers of the label in `X^{∼-1}`.  This is the part of the bound
`α₁` in `lem:third-link-identity` which comes from the bonds of the stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_bondDeviation_averages_realStageStep_le`: one stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_bondDeviation_averages_realLabelConfig_le`: the
  configurations of two stages.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_bondDeviation_averages_lastStage_le`: the field of
  the label and the averages of `U^{(N)}_{n,X}`.

## References

* Core, `def:label-data`, `eq:label-data`, `def:successive-sequences`, `prop:comparison`(i),
  `lem:support-moved-minimiser`, `lem:label-data-real`, `lem:label-data-background`,
  `lem:third-link-identity`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {C : CubeSystem} {n : ℕ}

/-- **The averages of the configurations of two successive stages** (Core, `def:label-data`,
`prop:comparison`(i), `lem:support-moved-minimiser`).  There are `c > 0` and `A ≥ 1`, depending on
`G`, `r_G` and `L` only, with the following property.  Let `K` and `Kd` be numbers of
`thm:minimiser` and `lem:support-moved-minimiser` with `B₃a^v_1 ≤ c`, let `V` be data which are
regular on `X` for `𝒮^X_{m+1}` with a constant `a ≥ 0`, let the coordinates `B = g_jB_j` of the
stage have `‖B‖_∞ ≤ δ`, and let `C'_d A (B₃a + (1 + B₆)δ) ≤ a^v_1`.  Let `U'` and `U` be
continuations of the minimal configurations for `V` and for the data `eq:label-data` of the stage
`m`.  Then the averages of `U` and `U'` are within `A(1 + B₆)δ` of each other at every bond of
`T^{(i)}` with an end in the `i`-th domain of `𝒮^X_m` whose blocks lie in `X`. -/
theorem exists_bondDeviation_averages_realStageStep_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {m : ℕ}
      (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a δ : ℝ}, 0 ≤ a →
      Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δ)) ≤ K.a₁v →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
        V a →
      ∀ {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG}, ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ δ →
      ∀ {U U' : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U =
        hX.localMinimiser hL 𝔫 m (hX.realStageStep hL 𝔫 m hm B V) →
      restrict ((C.pi n ℓ.ord_le).unionSites X) U' = hX.localMinimiser hL 𝔫 (m + 1) V →
      ∀ {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)},
        C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X →
        b ∈ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 m).Ω i) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr U' i) b ≤
          ENNReal.ofReal (A * ((1 + Kd.B₆) * δ)) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, hdev⟩ := exists_deviationOnLayersLe_realStageStep hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, hreg⟩ := exists_isRegularData_realStageStep hr hG L
  obtain ⟨c₃, A₃, hc₃, hA₃, hnested⟩ := DomainSeq.exists_bondDeviation_averages_nested_le hr hG L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have hs := regAvgSmallConst_pos (G := G) hr.pos hL0
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL0)
  -- the factor is at least `A₂`, `2L²` and `2A₁A₃`
  obtain ⟨A, hA₂A, hLA, hA₁A, hA₃A⟩ : ∃ A : ℝ, A₂ ≤ A ∧ 2 * (L : ℝ) ^ 2 ≤ A ∧ 2 * A₁ ≤ A ∧
      A₃ * A₁ ≤ A :=
    ⟨A₂ + 2 * (L : ℝ) ^ 2 + 2 * A₁ * A₃, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hA : 1 ≤ A := hA₂.trans hA₂A
  refine ⟨min c₁ (min c₂ (min c₃ (regAvgSmallConst G r L / (L : ℝ) ^ 2))), A, by positivity, hA, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P X hX hL m hm V a δ ha hε hV B hB U U' hU hU' i hi b hbX
    hb
  simp only [le_min_iff] at hBa
  obtain ⟨hBc₁, hBc₂, hBc₃, hBs⟩ := hBa
  rw [le_div_iff₀' (by positivity)] at hBs
  have hB₆ := Kd.B₆_nonneg
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  have hBδ : 0 ≤ Kd.B₆ * δ := mul_nonneg hB₆ hδ
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have haB : a ≤ K.B₃ * a := le_mul_of_one_le_left ha K.one_le_B₃
  -- all the numbers are at most `a^v_1`, and this at most `B₃a^v_1`
  obtain ⟨T, hT⟩ : ∃ T, T = K.B₃ * a + (1 + Kd.B₆) * δ := ⟨_, rfl⟩
  have hαT : K.B₃ * a ≤ T := by linarith
  have hδT : (1 + Kd.B₆) * δ ≤ T := by linarith
  have hδT' : δ ≤ T := by linarith
  rw [← hT] at hε
  have hT₀ : 0 ≤ T := hα.trans hαT
  have hAT : A * T ≤ K.a₁v := Kd.le_of_Cd'_mul_le (by positivity) hε
  have hTa : T ≤ K.a₁v := (le_mul_of_one_le_left hT₀ hA).trans hAT
  have haB₁ : K.a₁v ≤ K.B₃ * K.a₁v := le_mul_of_one_le_left K.a₁v_pos.le K.one_le_B₃
  have haK : a ≤ K.a₁v := (haB.trans hαT).trans hTa
  have hαB : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left haK K.B₃_nonneg
  have hδB : δ ≤ K.B₃ * K.a₁v := (hδT'.trans hTa).trans haB₁
  have hdevV := hdev hS hX hL hm ha haK (hαB.trans hBc₁) (hδB.trans hBc₁) hV hB
  have hregV := hreg hS hX hL hm ha haK (hαB.trans hBc₂) (hδB.trans hBc₂) hV hB
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have H' := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hmem := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV
  have hΩ := hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m
  have hfits (m : ℕ) := hS.fits hS.eMc_eq.ge (by norm_num) (hX.stageLocalSeq hL 𝔫 m)
  have he : L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [hS.eMc_eq, hS.L_eq]
  have hW (m : ℕ) (V : Data G C.toScales) : hX.localMinimiser hL 𝔫 m V =
      axialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v
          K.a₁v V := by
    rw [localMinimiser, (hS.minimiserHyp_stageLocalSeq hX hL
      m).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, h𝔱.transport_eq, hS.a₀v_eq,
      hS.a₁v_eq]
  have hLs : (L : ℝ) ^ 2 * (K.B₃ * a) ≤ regAvgSmallConst G r L :=
    (mul_le_mul_of_nonneg_left hαB (by positivity)).trans hBs
  have h₁ : 2 * ((L : ℝ) ^ 2 * (K.B₃ * a)) ≤ K.a₁v := by
    refine le_trans ?_ hAT
    rw [← mul_assoc]
    exact mul_le_mul hLA hαT hα (by linarith)
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have havg := isRegularData_averages_extend_of_mem_regularFields 𝔫.cubeTest.hr
    (hX.stageLocalSeq hL 𝔫 m) H.two_mul_L_le H.hasCollar (hX.stageLocalSeq hL 𝔫 (m + 1))
    hΩ subset_rfl 𝔫.cubeTest.hG hα hLs hmem.1 V.background
  have key := hnested hS.isMinimalOrbit hKd hBc₃ hmT (hfits (m + 1)) (hfits m) he le_rfl hΩ
    (hS.stageSupport hX hL (m + 1)) (hS.stageSupport hX hL m) subset_rfl (hV.mono haK)
    (congrArg (fun F ↦ SupportField.extend V.background F) (hW (m + 1) V)) (by positivity) h₁ havg
    (ε := A * T) (δ := A₁ * δ) (by positivity) ?_ hε (hregV.mono ?_) (hU.trans (hW m _)) hdevV hbX
    hb
  · rw [bondDeviation_congr rfl (Data.averages_apply_congr_of_restrict_eq
      (hU'.trans (restrict_extend V.background _).symm) hi hbX)]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (by ring : _ = A₃ * A₁ * ((1 + Kd.B₆) * δ)).trans_le
      (mul_le_mul_of_nonneg_right hA₃A (by positivity))
  · exact (by ring : _ = 2 * A₁ * ((1 + Kd.B₆) * δ)).trans_le
      (mul_le_mul hA₁A hδT (by positivity) (by linarith))
  · exact mul_le_mul hA₂A (by linarith) (by positivity) (by linarith)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The bonds which meet the `i`-th domain of the sequence of a stage meet the one of every later
stage (Core, `def:successive-sequences`: the domains grow with `m`). -/
theorem bondsMeeting_stageLocalSeq_mono {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k} :
    Monotone fun m ↦ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 m).Ω i) :=
  monotone_nat_of_le_succ fun m ↦
    Scales.bondsMeeting_mono (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i)

/-- **The averages of the configurations of two stages** (Core, `def:label-data`,
`lem:third-link-identity`: "the triangle inequality for unitary matrices sums these errors").  There
are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `K`
and `Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser` with `B₃a^v_1 ≤ c`, and let
`m ≤ m'`, `h + m' ≤ n`.  For every stage `m ≤ i < m'` let the data `𝖵^{(i+1)}_X` be regular on `X`
with the constant `a ≥ 0`, the coordinates of the stage be at most `δ_i`, and
`C'_d A (B₃a + (1 + B₆)δ_i) ≤ a^v_1`.  Then the averages of continuations of `c^{(m)}_X` and
`c^{(m')}_X` are within `A(1 + B₆) ∑_{m ≤ i < m'} δ_i` of each other at every bond with an end in
the domain of its scale of `𝒮^X_m` whose blocks lie in `X`. -/
theorem exists_bondDeviation_averages_realLabelConfig_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
      {W : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {a : ℝ} {δ : ℕ → ℝ},
      0 ≤ a → ∀ {m m' : ℕ}, m ≤ m' → P.oldOrder n + m' ≤ n →
      (∀ i, m ≤ i → i < m' → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (i + 1))
        ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 W B (i + 1)) a) →
      (∀ i hi, m ≤ i → i < m' → ‖B.toForms i hi‖ ≤ δ i) →
      (∀ i, m ≤ i → i < m' →
        Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δ i)) ≤ K.a₁v) →
      ∀ {U U' : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = hX.realLabelConfig hL 𝔫 W B m →
      restrict ((C.pi n ℓ.ord_le).unionSites X) U' = hX.realLabelConfig hL 𝔫 W B m' →
      ∀ {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)},
        C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X →
        b ∈ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 m).Ω i) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr U' i) b ≤
          ENNReal.ofReal (A * ((1 + Kd.B₆) * ∑ j ∈ Ico m m', δ j)) := by
  obtain ⟨c, A, hc, hA, hstep⟩ := exists_bondDeviation_averages_realStageStep_le hr hG L
  refine ⟨c, A, hc, hA, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P X hX hL W B a δ ha m m' hmm
  induction m', hmm using Nat.le_induction with
  | base =>
    intro _ _ _ _ U U' hU hU' i hi b hbX _
    rw [bondDeviation_congr (Data.averages_apply_congr_of_restrict_eq (hU.trans hU'.symm) hi hbX)
      rfl, bondDeviation_self]
    exact zero_le
  | succ m' hmm ih =>
    intro hm' hreg hB hsmall U U' hU hU' i hi b hbX hb
    have hlt : P.oldOrder n + m' < n := by omega
    have hB₀ : ∀ i, m ≤ i → i < m' + 1 → 0 ≤ δ i := fun i h h' ↦
      (norm_nonneg _).trans (hB i (by omega) h h')
    have h₁ := ih hlt.le (fun i h h' ↦ hreg i h (h'.trans m'.lt_succ_self))
      (fun i hi h h' ↦ hB i hi h (h'.trans m'.lt_succ_self))
      (fun i h h' ↦ hsmall i h (h'.trans m'.lt_succ_self)) hU
      (restrict_extend 1 (hX.realLabelConfig hL 𝔫 W B m')) hbX hb (hi := hi)
    have h₂ := hstep hS h𝔱 hKd hMc hBa hX hL hlt ha (hsmall m' hmm m'.lt_succ_self)
      (hreg m' hmm m'.lt_succ_self) (B := B m' hlt) (hB m' hlt hmm m'.lt_succ_self)
      ((restrict_extend 1 (hX.realLabelConfig hL 𝔫 W B m')).trans
        (congrArg _ (hX.realLabelData_of_lt hL 𝔫 hlt))) hU' hbX
      (hX.bondsMeeting_stageLocalSeq_mono hL 𝔫 hmm hb) (hi := hi)
    have hB₆ := Kd.B₆_nonneg
    have hs : 0 ≤ ∑ j ∈ Ico m m', δ j := sum_nonneg fun j hj ↦
      hB₀ j (mem_Ico.1 hj).1 ((mem_Ico.1 hj).2.trans m'.lt_succ_self)
    have hδ := hB₀ m' hmm m'.lt_succ_self
    refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), sum_Ico_succ_top hmm]
    congr 1
    ring

/-- **The data of the stage `0` are the averages of its configuration** (Core, `def:label-data`,
`lem:label-data-real`(i)): on the bonds of the layers of the label with both ends in `X^{∼-1}` the
data `𝖵^{(0)}_X` are the averages of `c^{(0)}_X`, continued by their background, if they are regular
with a constant `a ≤ a^v_1`. -/
theorem realLabelData_zero_eq_averages {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {W : Data G C.toScales} {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {a : ℝ}
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realLabelData hL 𝔫 W B 0) a) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    hX.realLabelData hL 𝔫 W B 0 i b.1 b.2 = Data.averages 𝔫.cubeTest.hr
      ((hX.realLabelConfig hL 𝔫 W B 0).extend (hX.realLabelData hL 𝔫 W B 0).background) i b.1
        b.2 := by
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1
    (Scales.bondsWithin_mono (componentInterior_subset X) hbX)
  rw [Data.averages_apply_of_le _ _ hi]
  exact ((localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hreg).2 i hi b
    (hX.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbX) hb₁ hb₂).symm

/-- **The field of the label and the averages of the configuration of the last stage** (Core,
`lem:third-link-identity`, the stage bonds: `𝖵^{(0)}_X` is made from `𝖵^{(N)}_X` through the
stages).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following
property.  Let `K` and `Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser` with
`B₃a^v_1 ≤ c`, and let `C'_d A (B₃ 2a_⋆ + (1 + B₆)δ'_j) ≤ a^v_1` for `h ≤ j < n`.  Let `Π^Θ_X ≠ 0`
at the field `V` of the label, and let the recursion of `def:label-data` from data `W` give the data
of the stages at `V` (`RecoversStages`).  Then on the bonds of the layers of the label with both
ends in `X^{∼-1}` the field `V` is within `A(1 + B₆) ∑_{h ≤ j < n} δ'_j` of the averages of every
continuation of `U^{(N)}_{n,X}`. -/
theorem exists_bondDeviation_averages_lastStage_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 → HasSupportMovedMinimiser K hr hG Kd →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L},
      (∀ j, P.oldOrder n ≤ j → j < n →
        Kd.Cd' * (A * (K.B₃ * (2 * P.aStar) + (1 + Kd.B₆) * P.δ' j)) ≤ K.a₁v) →
      ∀ {R : SignedPerm (Fin 4)} {s : ℝ} {V W : Data G C.toScales}
      {F : (j : ℕ) → Form1 N (C.cellNum j)}, hX.operationGaugeProduct hL 𝔫 R s V F ≠ 0 →
      hX.RecoversStages hL 𝔫 V W → ∀ {U : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = hX.stageMinimiser hL 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
        bondDeviation (V i) (Data.averages 𝔫.cubeTest.hr U i) b ≤
          ENNReal.ofReal (A * ((1 + Kd.B₆) * ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j)) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, hsum⟩ := exists_bondDeviation_averages_realLabelConfig_le hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, hreg⟩ := exists_isRegularData_realLabelData hr hG L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have ha₈ := fluctCoordRadius_pos hr.pos hL0
  refine ⟨min c₁ (min c₂ (fluctCoordRadius r L / (5 * Real.pi))), 4 * (A₁ + A₂), by positivity,
    by linarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hκ hκ' hKd hMc hBa n ℓ P X hX hL hsmall R s V W F hΘ hW U hU i hi b hb
    hbX
  simp only [le_min_iff] at hBa
  obtain ⟨hBc₁, hBc₂, hBr⟩ := hBa
  have hB₆ := Kd.B₆_nonneg
  have ha := P.aStar_pos
  have hα : 0 ≤ K.B₃ * (2 * P.aStar) := mul_nonneg K.B₃_nonneg (by linarith)
  have haB : 2 * P.aStar ≤ K.B₃ * (2 * P.aStar) := le_mul_of_one_le_left (by linarith) K.one_le_B₃
  have hN : P.oldOrder n + P.depth = n := by
    have := hX.isActive.depth_lt; unfold OperationParams.oldOrder; omega
  have h0 : P.oldOrder n + 0 < n := hX.oldOrder_lt
  -- the numbers of a stage are at most `a^v_1`
  have key (j : ℕ) (h : P.oldOrder n ≤ j) (h' : j < n) :
      (A₁ + A₂) * (K.B₃ * (2 * P.aStar) + (1 + Kd.B₆) * (4 * P.δ' j)) ≤ K.a₁v ∧
      Kd.Cd' * (A₁ * (K.B₃ * (2 * P.aStar) + (1 + Kd.B₆) * (4 * P.δ' j))) ≤ K.a₁v := by
    have hδ := (P.δ'_pos j).le
    have hBδ : 0 ≤ (1 + Kd.B₆) * P.δ' j := by positivity
    have hle : (A₁ + A₂) * (K.B₃ * (2 * P.aStar) + (1 + Kd.B₆) * (4 * P.δ' j)) ≤
        4 * (A₁ + A₂) * (K.B₃ * (2 * P.aStar) + (1 + Kd.B₆) * P.δ' j) := by nlinarith
    have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
    refine ⟨hle.trans (Kd.le_of_Cd'_mul_le (by positivity) (hsmall j h h')), ?_⟩
    refine (mul_le_mul_of_nonneg_left (le_trans ?_ hle) hCd').trans (hsmall j h h')
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsub (j : ℕ) (h : P.oldOrder n ≤ j) (h' : j < n) :
      K.B₃ * (2 * P.aStar) + 4 * P.δ' j ≤ K.a₁v := by
    have hδ := (P.δ'_pos j).le
    have hBδ : 0 ≤ Kd.B₆ * P.δ' j := by positivity
    refine le_trans ?_ (key j h h').1
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith
  have haB₁ : K.a₁v ≤ K.B₃ * K.a₁v := le_mul_of_one_le_left K.a₁v_pos.le K.one_le_B₃
  have h₀ := hsub _ le_rfl hX.oldOrder_lt
  have hδ₀ := (P.δ'_pos (P.oldOrder n)).le
  -- the data of the stage `0` are regular, and are the field of the label
  have hreg₀ : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0)
      ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0)
      K.a₁v := by
    refine (hreg hS hκ hκ' (by linarith) (by linarith) (by linarith) hΘ hW h0.le).mono ?_
    refine le_trans ?_ (key _ le_rfl hX.oldOrder_lt).1
    have hBδ : 0 ≤ Kd.B₆ * P.δ' (P.oldOrder n) := by positivity
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hbX' := Scales.bondsWithin_mono (componentInterior_subset X) hbX
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX'
  have hb₀ := hX.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbX
  have hin : i ≤ n := by
    by_contra h
    have h0 : ℓ.toDomainSeq.Ω i = ∅ := ℓ.Ω_of_lt i (not_le.1 h)
    rw [DomainSeq.mem_layerBonds] at hb
    simp [h0] at hb
  have hcells : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
      ((Scales.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le))) hb₁ hb₂
  have hV : V i b.1 b.2 = Data.averages 𝔫.cubeTest.hr
      ((hX.realLabelConfig hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0).extend
        (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0).background) i b.1 b.2 :=
    (hW.data_zero_eq i hi b hb hbX).symm.trans
      (realLabelData_zero_eq_averages hS hX hL K.a₁v_pos.le le_rfl hreg₀ hi hb hbX)
  rw [bondDeviation_congr hV rfl]
  refine (hsum hS h𝔱 hKd hMc hBc₁ hX hL (by linarith) (Nat.zero_le P.depth) hN.le
    (δ := fun m ↦ 4 * P.δ' (P.oldOrder n + m))
    (fun m _ h ↦ hW.isRegularData_realLabelData_succ hS hΘ (by omega))
    (fun m hm _ h ↦ norm_lieForm_labelCoordinates_le hκ hκ' V hm ?_
      (stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero hΘ hm))
    (fun m _ h ↦ (key _ (Nat.le_add_right _ _) (by omega)).2) (restrict_extend _ _)
    (hU.trans (hW.config_eq _ hN.le).symm) hcells ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    have := hsub _ (Nat.le_add_right _ m) hm
    have := (P.δ'_pos (P.oldOrder n + m)).le
    linarith
  · rw [DomainSeq.mem_layerBonds] at hb₀
    exact Scales.mem_bondsMeeting.2 hb₀.1
  · have hs : ∑ j ∈ Ico 0 P.depth, 4 * P.δ' (P.oldOrder n + j) =
        4 * ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := by
      rw [← mul_sum, sum_Ico_eq_sum_range _ (P.oldOrder n), range_eq_Ico]
      congr 3
      omega
    have h₀ : 0 ≤ ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
    rw [hs]
    have : 0 ≤ (1 + Kd.B₆) * ∑ j ∈ Ico (P.oldOrder n) n, P.δ' j := by positivity
    nlinarith

end CoreLean.WilsonLoop.Label.IsSmallOld
