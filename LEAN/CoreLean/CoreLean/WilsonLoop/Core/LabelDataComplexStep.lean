module

public import CoreLean.WilsonLoop.Core.LabelDataCentre
public import CoreLean.WilsonLoop.Core.LinearisedMoveReference
public import CoreLean.WilsonLoop.Core.MovedConfigAverages

/-!
# One step of the data of the label at a complex pair — `lem:label-data-complex`

The step from `m + 1` to `m` of the downward induction in the proof of `lem:label-data-complex` of
the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): if the data `𝖵^{(m+1)}_X` are a move of those
of the real centre by at most `b`, then `eq:label-data` is defined at `c^{(m+1)}_X`, and the data
`𝖵^{(m)}_X` are a move of those of the centre by at most `K₀ b`.

The configuration `c^{(m+1)}_X` is a gauged move of the field of the centre
(`Core/LabelDataCentre.lean`), so its averages of the order `j = h + m` are a move of those of the
centre (`Core/MovedConfigAverages.lean`), and `exp(i[CB - hD̃(CB)]) V` is a move of its value at the
centre (`Core/LinearisedMoveReference.lean`).  A bond of the layers which is not in `𝖻(D_j)` has the
same datum at the stages `m` and `m + 1`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsStageStepDefined`: the step `eq:label-data` is defined at a reference
  field.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_of_lt`: the step.

## References

* Core, `lem:label-data-complex` (its proof), `def:label-data`(iii), `eq:label-data`,
  `prop:unit-linearising`(iv), `lem:average-domain`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The step `eq:label-data` of the stage `j` is defined** (Core, `def:label-data`(iii) and the
text after it), at the configuration `U`, the Core's `c^{(m+1)}_X` with `j = h + m`, and the
coordinates `B`, the Core's `g_jB_j`:

* the averages `M^j(U)` are defined on `𝖻(D_j)` and on the blocks of the bonds of `𝖼(D_j)`, and form
  a setting of the coordinates: the hypothesis of `lem:unit-average-bond` holds at every bond of
  `𝖼(D_j)`, with a strict bound, so that it holds nearby;
* `g_jCB_j` lies in the ball of the radius `a_7`, on which `D̃` is defined. -/
structure IsStageStepDefined (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (G : GaugeGroup N) (r : ℝ) (j : ℕ) (hj : j < n)
    (U : Config N C.size) (B : Form1 N (C.L * C.cellNum (j + 1))) : Prop where
  /-- The reference field is defined on `𝖻(D_j)`. -/
  average : ∀ b ∈ ℓ.stageFineBonds P X j hj, C.IsAverageDefined j (hj.trans_le ℓ.ord_le).le U b
  /-- The reference field is defined on the blocks of the bonds of `𝖼(D_j)`. -/
  average_block : ∀ c ∈ ℓ.stageCoarseBonds P X j hj, ∀ b ∈ Form1.bondsIn (blockPair C.L c.1 c.2),
    C.IsAverageDefined j (hj.trans_le ℓ.ord_le).le U (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hj).symm)
  /-- The reference field forms a setting of the coordinates. -/
  near : ∀ c ∈ ℓ.stageCoarseBonds P X j hj, ∃ ρ < unitNearRadius r C.L, ∃ u Y,
    IsNearTrivialWith C.L G ((C.complexAverage j (hj.trans_le ℓ.ord_le).le U).cast
      (ℓ.cellNum_eq_of_lt hj)) c ρ u Y
  /-- `‖g_jCB_j‖ < a_7`. -/
  norm_unitProj_lt : ‖unitProj r C.L ((C.complexAverage j (hj.trans_le ℓ.ord_le).le U).cast
    (ℓ.cellNum_eq_of_lt hj)) (ℓ.stageCoarseBonds P X j hj) B‖ < unitFixedRadius r C.L

end Label

section Statement

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- A bond of a layer of `𝒮^X_m` which is not in `𝖻(D_j)`, `j = h + m`, is one of the same layer of
`𝒮^X_{m+1}`, and `eq:label-data` leaves the datum there unchanged. -/
theorem Label.IsSmallOld.pairLabelData_apply_of_notMem {C : CubeSystem}
    {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : Label.StageForms N C n P) {m : ℕ} (hm : P.oldOrder n + m < n) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (h : ∀ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi ∧
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 =
        hX.pairLabelData hL 𝔫 Z W A (m + 1) i b.1 b.2 := by
  refine ⟨hX.mem_layerBonds_stageLocalSeq_succ hL 𝔫 hm hi hb fun e hD ↦ ?_, ?_⟩
  · subst e
    by_contra hΩ
    exact h rfl (Label.mem_stageFineBonds.2 ⟨hD, hΩ⟩)
  · rw [hX.pairLabelData_of_lt hL 𝔫 Z hm]
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hne
    · exact Label.complexStageData_of_notMem (h rfl)
    · rw [Label.complexStageData_of_ne hne]

/-- **The step from `m + 1` to `m`** (Core, the proof of `lem:label-data-complex`): there are
`K₀ ≥ 1` and `c > 0`, chosen before the lattice, the label and the fields, with the following
property.  Let `Z` be a real centre whose data are regular with the constant `a ≤ c` at every stage,
and whose coordinates are at most `c`.  Let `𝖵^{(m+1)}_X` be a move of the data of the centre by at
most `b`, where `0 < b`, `b ≤ C_d a` and `b ≤ c`, and let the coordinates `g_jB_j` of the stage
`j = h + m` be in `𝔤^c` and within `b` of those of the centre.  Then the step `eq:label-data` is
defined at `c^{(m+1)}_X`, and `𝖵^{(m)}_X` is a move of the data of the centre by at most `K₀ b`. -/
theorem HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_of_lt
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ}, 0 ≤ a →
      a ≤ c → ∀ {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd a Z →
      (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c) → ∀ {m : ℕ} (hm : P.oldOrder n + m < n),
      ∀ {W : ComplexData N C.toScales} {A : Label.StageForms N C n P} {b : ℝ}, 0 < b →
      b ≤ Kd.Cd * a → b ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord (m + 1)).toComplex i) b
        (hX.pairLabelData hL 𝔫 Z W A (m + 1) i)) →
      (∀ μ y, A m hm μ y ∈ G.lieC) → ‖A m hm - Z.coord.toForms m hm‖ ≤ b →
      ℓ.IsStageStepDefined P X G 𝔫.cubeTest.r (P.oldOrder n + m) hm
        (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) (A m hm) ∧
      ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) (K₀ * b)
        (hX.pairLabelData hL 𝔫 Z W A m i) := by
  by_cases hLo : Odd L
  swap
  · exact ⟨1, 1, le_rfl, one_pos, fun {C 𝔫} h𝔫 ↦ absurd (h𝔫.L_eq ▸ C.odd_L) hLo⟩
  have hρ : 0 < unitNearRadius r L / 2 := by
    have := unitFixedRadius_pos hr.pos hLo.pos
    linarith [three_mul_unitFixedRadius_le_unitNearRadius (r := r) hLo.pos]
  obtain ⟨c₁, Cgm, hc₁, hCgm, hconf⟩ := hS.exists_isMovedConfig_pairMinimiser hMc
  obtain ⟨c₂, hc₂, hcent⟩ := Label.IsSmallOld.exists_pairLabelData_eq K hr hG
  obtain ⟨c₃, hc₃, hnear⟩ := DomainSeq.exists_isNearTrivialWith_complexAverage (N := N) hG L hρ
  obtain ⟨c₄, K₄, hc₄, hK₄, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) hG L
  obtain ⟨c₅, K₅, hc₅, hK₅, hlin⟩ := exists_isMoveOn_linearisedMove hG hr hLo
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + Cgm) * (Kd.B₆ + 1) := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := by rw [hq]; nlinarith
  have hq₆ : Kd.B₆ ≤ q := by rw [hq]; nlinarith
  have hQ : 1 ≤ K₄ * q := one_le_mul_of_one_le_of_one_le hK₄ hq₁
  refine ⟨K₅ * (K₄ * q), min (min (K.a₁v / Kd.Cd') (min c₁ (min c₃ c₄) / K.B₃))
    (min (min c₂ c₅) (min (min c₁ c₄ / q) (c₅ / (K₄ * q)))),
    one_le_mul_of_one_le_of_one_le hK₅ hQ, by have := K.a₁v_pos; positivity, ?_⟩
  intro C 𝔫 h𝔫 n ℓ P X hX hL a ha hac Z hZ hZc m hm W A b hb hbr hbc hV hA hAb
  have hb₀ := hb
  simp only [le_min_iff] at hac hbc hZc
  obtain ⟨⟨haK, haB⟩, ⟨ha₂, -⟩, -⟩ := hac
  rw [le_div_iff₀' hCd'] at haK
  rw [le_div_iff₀' hB₃, le_min_iff, le_min_iff] at haB
  obtain ⟨-, ⟨-, -⟩, hbq, hbQ⟩ := hbc
  rw [le_div_iff₀' (by positivity), le_min_iff] at hbq
  rw [le_div_iff₀' (by positivity)] at hbQ
  have hB₆q : Kd.B₆ * b ≤ q * b := mul_le_mul_of_nonneg_right hq₆ hb.le
  have hbqb : b ≤ q * b := le_mul_of_one_le_left hb.le hq₁
  have hQb : b ≤ K₄ * q * b := le_mul_of_one_le_left hb.le hQ
  -- the centre and the configuration of the stage `m + 1`
  have hbg := hS.isBackgroundCentre hMc h𝔫 ha haK hZ
  have hcen := hcent 𝔫 h𝔫 hX hL hbg
    (fun m hm ↦ (hZ.isRegularData (m + 1) hm).mono ha₂) (fun m hm ↦ (hZc m hm).2.1.1)
  have hmv := (hconf h𝔫 ha haK haB.1 hZ (m := m + 1) hm hb.le hbr (hbqb.trans hbq.1)
    (hB₆q.trans hbq.1) hV).2
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have ha₁ : a ≤ 𝔫.cubeTest.a₁v := by
    rw [h𝔫.a₁v_eq]
    nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hreg := H.axialMinimiser_mem_regularFields 𝔫.𝔱 ha ha₁ (hZ.isRegularData (m + 1) hm)
  rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hreg
  replace hreg : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) (Z.field (m + 1)) ∈
      regularFields (hX.stageLocalSeq hL 𝔫 (m + 1)) _ hG (K.B₃ * a) := by
    rw [hZ.restrict_field (m + 1) hm]
    exact hreg
  -- the averages
  have hj := hm.trans_le ℓ.ord_le
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin 4 × Site (C.cellNum (P.oldOrder n + m))), ∀ b, b ∈ T ↔
      b ∈ C.bondsMeeting (P.oldOrder n + m) hj.le
          ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m)) ∧
        C.bondCells hj.le b ⊆ (C.pi n ℓ.ord_le).unionSites X := by
    classical exact ⟨(C.bondsMeeting (P.oldOrder n + m) hj.le
      ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m))).filter fun b ↦
        C.bondCells hj.le b ⊆ (C.pi n ℓ.ord_le).unionSites X, fun _ ↦ Finset.mem_filter⟩
  have hTf (b) (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) : b ∈ T := by
    have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
        (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
      rw [hX.fine_stageCoordinateSets]
      exact Finset.mem_map_of_mem _ hb
    have h := hpart.bondCells_subset_of_mem_fine H.two_mul_L_le H.hasCollar hb'
    simp only [Site.cast_cast_symm] at h
    exact (hTmem _).2 h
  have hTc (c) (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) (b)
      (hb : b ∈ Form1.bondsIn (blockPair C.L c.1 c.2)) :
      (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm).symm) ∈ T :=
    (hTmem _).2 (hpart.bondCells_subset_of_mem_bondsIn H.two_mul_L_le H.hasCollar hc hb)
  have hα := mul_nonneg K.B₃_nonneg ha
  obtain ⟨hdef, hmove⟩ := havg h𝔫.L_eq (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) _
    H.two_mul_L_le hα haB.2.2 hreg (mul_nonneg hB₆ hb.le)
    (mul_nonneg (zero_le_one.trans hCgm) (mul_nonneg hB₆ hb.le))
    (by rw [hq] at hbq; nlinarith [hbq.2]) hmv hj.le (T := T) fun b hb ↦ (hTmem b).1 hb
  -- the move of the linearised move
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have : NeZero (C.L * C.cellNum (P.oldOrder n + m + 1)) :=
    ⟨by have := C.three_le_cellNum_succ hj; have := C.L_pos; positivity⟩
  obtain ⟨h₁, h₂, h₃⟩ := hlin (C.three_le_cellNum_succ hj)
    (cs := ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm)
    (T := T.map (C.unitBond (P.oldOrder n + m) hj).toEmbedding)
    (V₀ := (C.complexAverage (P.oldOrder n + m) hj.le (Z.field (m + 1)).toConfig).cast
      (ℓ.cellNum_eq_of_lt hm))
    (V := (C.complexAverage (P.oldOrder n + m) hj.le
      (hX.pairLabelConfig hL 𝔫 Z W A (m + 1))).cast (ℓ.cellNum_eq_of_lt hm))
    (B₀ := Z.coord.toForms m hm) (B := A m hm) (ε := K₄ * q * b) (by positivity) hbQ
    (fun c hc ↦ by
      have hc' := hpart.coarse_subset_coarse hc
      obtain ⟨u, Y, h, hY⟩ := hnear rfl _ H.two_mul_L_le hα haB.2.1 hreg hj c hc'
        (H.hasCollar.bondCells_subset H.two_mul_L_le _ (by omega) le_rfl hc')
      exact ⟨u, Y, h, fun σ w hw hw' ↦ G.lie_subset_lieC (hY σ w hw hw')⟩)
    (fun c hc b hb ↦ by
      exact Finset.mem_map.2 ⟨_, hTc c hc b hb, (C.unitBond _ hj).apply_symm_apply b⟩)
    (fun b hb ↦ by
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      obtain ⟨Y, hY, hYn, hYe⟩ := hmove b' hb'
      refine ⟨Y, hY, hYn.trans ?_, ?_⟩
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rw [hq]; nlinarith) (by linarith)
      · simp only [Config.cast_apply_eq, Equiv.toEmbedding_apply, Scales.unitBond_apply,
          Site.cast_cast_symm]
        exact hYe)
    (fun σ w ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) hA (hZc m hm).2.1.2 (hAb.trans hQb)
  refine ⟨⟨fun b hb ↦ hdef b (hTf b hb), fun c hc b hb ↦ hdef _ (hTc c hc b hb), h₁, h₂⟩,
    fun i hi b hb ↦ ?_⟩
  rw [← (hcen m).1]
  by_cases h : ∃ e : i = P.oldOrder n + m, (b.1, b.2.cast (congrArg C.cellNum e)) ∈
      ℓ.stageFineBonds P X (P.oldOrder n + m) hm
  · obtain ⟨rfl, h⟩ := h
    replace h : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := h
    rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm h, hX.pairLabelData_apply_of_mem hL 𝔫 Z hm h,
      (hcen (m + 1)).2 hm]
    obtain ⟨Y, hY, hYn, hYe⟩ := h₃ _ (Finset.mem_map_of_mem _ (hTf b h))
    exact ⟨Y, hY, hYn.trans_eq (by ring), hYe⟩
  · rw [not_exists] at h
    obtain ⟨hb', e⟩ := hX.pairLabelData_apply_of_notMem hL Z W A hm hb h
    rw [e, (hX.pairLabelData_apply_of_notMem hL Z Z.data.toComplex Z.coord.toForms hm hb h).2,
      (hcen (m + 1)).1]
    exact (hV i hi).mono subset_rfl (le_mul_of_one_le_left hb₀.le
      (one_le_mul_of_one_le_of_one_le hK₅ hQ)) b hb'

end Statement

end CoreLean.WilsonLoop
