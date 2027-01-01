module

public import CoreLean.WilsonLoop.Core.StageCoordinateMove

/-!
# The data of a component against the data at the coordinates zero, with a sum over the stages

Core, `lem:label-data-complex`, `prop:wilson-local-complex`, Step 1.  The averages of the minimiser of one stage are functions of its data which are holomorphic on a polydisc whose radius does not depend on the depth of the operation.  So by Schwarz's lemma a move of the data by `κ` moves the averages by at most a fixed multiple of `κ`.

* `HasSupportMovedMinimiser.exists_isMoveOn_complexAverage_pairMinimiser`: **the averages at two data of one stage**;
* `HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_coordZero`: **the data against the data at the coordinates zero**, up to a multiple of `Nδ`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The averages of the minimiser of a stage at two data** (Core, `lem:label-data-complex`, its proof, by `thm:background-field`(iii) and Schwarz's lemma): there is `c₀ > 0`, and for every `a > 0` with `a ≤ c₀` a number `c > 0`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let the data of the
stage `m` at the real centre be regular with the constant `a`, let the data `V₁` be a move of these by at most `c`, and the data `V₂` a move of `V₁` by at most `κ ≤ c`.  Then the averages of the minimiser at `V₂` are a move of those at `V₁` by at most `κ/c`, at every bond which meets the domain of its order and whose blocks lie in the support. -/
theorem HasSupportMovedMinimiser.exists_isMoveOn_complexAverage_pairMinimiser (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ a : ℝ, 0 < a → a ≤ c₀ → ∃ c : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ}, P.oldOrder n + m ≤ n → ∀ {V₁ V₂ : ComplexData N C.toScales} {κ : ℝ}, 0 ≤ κ → κ ≤ c →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) c (V₁ i)) → (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (V₁ i) κ (V₂ i)) →
      ∀ {j : ℕ} (hj : j ≤ C.k) {T : Finset (Fin 4 × Site (C.cellNum j))}, (∀ b ∈ T, b ∈ C.bondsMeeting j hj ((hX.stageLocalSeq hL 𝔫 m).Ω j) ∧ C.bondCells hj b ⊆ ℓ.componentSupport X) →
        G.IsMoveOn T (C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m V₁)) (κ / c) (C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m V₂)) := by
  obtain ⟨c₁, Cgm, hc₁, hCgm, hconf⟩ := hS.exists_isMovedConfig_pairMinimiser
  obtain ⟨c₄, K₄, hc₄, hK₄, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) hG L
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCd'₁ : 1 ≤ Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, hCd]
  have hCd' : 0 < Kd.Cd' := zero_lt_one.trans_le hCd'₁
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have ha₁v : 0 < K.a₁v := K.a₁v_pos
  have hCgm₀ : 0 ≤ Cgm := zero_le_one.trans hCgm
  have hK₄₀ : 0 < K₄ := zero_lt_one.trans_le hK₄
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + Cgm) * Kd.B₆ + 1 := ⟨_, rfl⟩
  have hqB : 0 ≤ (1 + Cgm) * Kd.B₆ := mul_nonneg (by linarith only [hCgm₀]) hB₆
  have hq₁ : 1 ≤ q := by rw [hq]; linarith only [hqB]
  have hq₀ : 0 < q := zero_lt_one.trans_le hq₁
  refine ⟨min (K.a₁v / Kd.Cd') (min c₁ c₄ / K.B₃), by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  have haK : Kd.Cd' * a ≤ K.a₁v := (le_div_iff₀' hCd').1 hac₁
  obtain ⟨haB₁, haB₄⟩ : K.B₃ * a ≤ c₁ ∧ K.B₃ * a ≤ c₄ := le_min_iff.1 ((le_div_iff₀' hB₃).1 hac₂)
  have ha₁ : a ≤ K.a₁v := (le_mul_of_one_le_left ha.le hCd'₁).trans haK
  -- the radius of the polydisc of the data
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (Kd.Cd * a) (min (min c₁ c₄ / q) (1 / (64 * K₄ * q))) := ⟨_, rfl⟩
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hbCd : b ≤ Kd.Cd * a := hb ▸ min_le_left _ _
  have hb₂ : b ≤ min c₁ c₄ / q := hb ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hb₃ : b ≤ 1 / (64 * K₄ * q) := hb ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hqb₁, hqb₄⟩ : q * b ≤ c₁ ∧ q * b ≤ c₄ := le_min_iff.1 ((le_div_iff₀' hq₀).1 hb₂)
  have hKqb : K₄ * (q * b) ≤ 1 / 64 := by
    have h : 64 * K₄ * q * b ≤ 1 := (le_div_iff₀' (by positivity)).1 hb₃
    linarith only [h]
  have hbq : b ≤ q * b := le_mul_of_one_le_left hb₀.le hq₁
  have hb₆₄ : b ≤ 1 / 64 := hbq.trans ((le_mul_of_one_le_left (by positivity) hK₄).trans hKqb)
  have hsum : Kd.B₆ * b + Cgm * (Kd.B₆ * b) ≤ q * b := by
    rw [hq]
    linarith only [hb₀]
  have hs₀ : 0 ≤ Kd.B₆ * b := mul_nonneg hB₆ hb₀.le
  have hs₁ : 0 ≤ Cgm * (Kd.B₆ * b) := mul_nonneg hCgm₀ hs₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = b / 12 := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  refine ⟨c, hc₀, ?_⟩
  intro eMc hMc C hL 𝔫 h𝔫 n ℓ P X hX Z hZ m hm V₁ V₂ κ hκ hκc h₁ h₂ j hj T hT
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hreg : SupportField.restrict (ℓ.componentSupport X) (Z.field m) ∈ regularFields (hX.stageLocalSeq hL 𝔫 m) _ hG (K.B₃ * a) := by
    rw [hZ.restrict_field m hm]
    exact h𝔫.realLabelConfig_mem_regularFields ha.le ha₁ (hZ.isRegularData m hm)
  -- the forms between the two data, and the line of the data
  have hY : ∀ (i : ℕ) (d : Fin 4 × Site (C.cellNum i)), ∃ Y : Matrix (Fin N) (Fin N) ℂ, Y ∈ G.lieC ∧ ‖Y‖ ≤ κ ∧ ∀ hi : i ≤ C.k, d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi → V₂ i d.1 d.2 = expU (Complex.I • Y) * V₁ i d.1 d.2 := fun i d ↦ by
    by_cases h : ∃ hi : i ≤ C.k, d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi
    · obtain ⟨hi, hd⟩ := h
      obtain ⟨Y, hY, hYn, hYe⟩ := h₂ i hi d hd
      exact ⟨Y, hY, hYn, fun _ _ ↦ hYe⟩
    · exact ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hκ, fun hi hd ↦ absurd ⟨hi, hd⟩ h⟩
  choose Y hYmem hYn hYe using hY
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ComplexData N C.toScales, V = fun (z : ℂ) (i : ℕ) (μ : Fin 4) (x : Site (C.cellNum i)) ↦ expU (Complex.I • (z • Y i (μ, x))) * V₁ i μ x := ⟨_, rfl⟩
  have hV₀ : V 0 = V₁ := by
    rw [hV]
    funext i μ x
    simp only [zero_smul, smul_zero, expU_zero, one_mul]
  have hV₁ : hX.pairMinimiser hL 𝔫 Z m (V 1) = hX.pairMinimiser hL 𝔫 Z m V₂ := by
    have h : (V 1).toLayer (hX.stageLocalSeq hL 𝔫 m) = V₂.toLayer (hX.stageLocalSeq hL 𝔫 m) := funext fun d ↦ by
      have e := hYe d.scale (d.1.2.2, (hX.stageLocalSeq hL 𝔫 m).lbondSite d) d.2.1 ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds_lbondSite d)
      rw [hV]
      simp only [ComplexData.toLayer, one_smul]
      exact e.symm
    simp only [Label.IsSmallOld.pairMinimiser, Label.IsSmallOld.complexLocalMinimiser, h]
  have hmove (z : ℂ) (hz : ‖z‖ * κ ≤ 2 * c) (i : ℕ) (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) b (V z i) := by
    have h : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (V₁ i) (2 * c) (V z i) := fun d _ ↦ by
      refine ⟨z • Y i d, (G.lieCSubmodule hG).smul_mem z (hYmem i d), ?_, by rw [hV]⟩
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hYn i d) (norm_nonneg z)).trans hz
    exact ((h₁ i hi).trans hG h (by linarith only [hc, hb₆₄])).mono subset_rfl (by linarith only [hc, hb₀])
  have hcf (z : ℂ) (hz : ‖z‖ * κ ≤ 2 * c) := hconf hMc h𝔫 (hX := hX) (hL := hL) ha.le haK haB₁ hZ hm hb₀.le hbCd (hbq.trans hqb₁) ((le_add_of_nonneg_right hs₁).trans (hsum.trans hqb₁)) (hmove z hz)
  have hav (z : ℂ) (hz : ‖z‖ * κ ≤ 2 * c) := havg h𝔫.L_eq (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) (hX.stageLocalSeq hL 𝔫 m) H.two_mul_L_le (mul_nonneg hB₃.le ha.le) haB₄ hreg hs₀ hs₁ (hsum.trans hqb₄) (hcf z hz).2 hj (T := T) hT
  have ht : K₄ * (Kd.B₆ * b + Cgm * (Kd.B₆ * b)) ≤ 1 / 64 := (mul_le_mul_of_nonneg_left hsum hK₄₀.le).trans hKqb
  have hz₀ : ‖(0 : ℂ)‖ * κ ≤ 2 * c := by rw [norm_zero, zero_mul]; positivity
  have hz₁ : ‖(1 : ℂ)‖ * κ ≤ 2 * c := by rw [norm_one, one_mul]; linarith only [hκc, hc₀]
  have hpair (z : ℂ) (hz : ‖z‖ * κ ≤ 2 * c) : G.IsMoveOn T (C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m (V 0))) (3 / 64) (C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m (V z))) :=
    (GaugeGroup.IsMoveOn.of_common hG ((hav z hz).2.mono subset_rfl ht) ((hav 0 hz₀).2.mono subset_rfl ht) (by norm_num)).mono subset_rfl (by norm_num)
  have h1 := hpair 1 hz₁
  rw [← hV₁, ← hV₀]
  refine (h1.of_norm_le (ε := κ / (2 * c)) (by norm_num) fun d hd ↦ ?_).mono subset_rfl (le_of_eq (by field_simp))
  -- Schwarz's lemma on the disc of the radius `2c/κ`
  rcases hκ.eq_or_lt with hκ₀ | hκ₀
  · have e : V 1 = V 0 := by
      rw [hV]
      funext i μ x
      have h : Y i (μ, x) = 0 := norm_le_zero_iff.1 (hκ₀ ▸ hYn i (μ, x))
      simp only [h, smul_zero]
    rw [e, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    positivity
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) (2 * c / κ)) : ‖z‖ * κ ≤ 2 * c := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hκ₀] at hz
    exact hz.le
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m (V z)) d.1 d.2 : Matrix (Fin N) (Fin N) ℂ) * (((C.complexAverage j hj (hX.pairMinimiser hL 𝔫 Z m (V 0)) d.1 d.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (ball 0 (2 * c / κ)) := fun z hz ↦ by
    have hU : ∀ d' ∈ bondsIn (C.bondCells hj d), AnalyticAt ℂ (fun z : ℂ ↦ (hX.pairMinimiser hL 𝔫 Z m (V z) d'.1 d'.2 : Matrix (Fin N) (Fin N) ℂ)) z := fun d' hd' ↦ by
      refine (hcf z (hball hz)).1.analyticAt (V := fun z : ℂ ↦ (V z).toLayer (hX.stageLocalSeq hL 𝔫 m)) (hX.stageLocalSeq_Ω_one_subset hL 𝔫 m) (fun e ↦ ?_) (bondsIn_mono (hT d hd).2 hd')
      rw [hV]
      simp only [ComplexData.toLayer, Units.val_mul]
      exact (analyticAt_expU (f := fun z : ℂ ↦ z • Y e.scale (e.1.2.2, (hX.stageLocalSeq hL 𝔫 m).lbondSite e)) (e := z) (analyticAt_id.smul analyticAt_const) Complex.I).mul analyticAt_const
    exact ((((hav z (hball hz)).1 d hd).analyticAt (U := fun z : ℂ ↦ hX.pairMinimiser hL 𝔫 Z m (V z)) hU).mul analyticAt_const).differentiableAt.differentiableWithinAt
  have hS₁ := SchwarzCauchy.schwarz_one hdiff (K := 1) (fun z hz ↦ by
    rw [Units.mul_inv]
    have h := (hpair z (hball hz)).norm_mul_inv_sub_one_le (by norm_num) hd
    rw [Units.val_mul] at h
    linarith only [h]) (z := 1) (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hκ₀]; linarith only [hκc, hc₀])
  simp only [sub_zero, norm_one, mul_one] at hS₁
  rw [Units.mul_inv] at hS₁
  rw [Units.val_mul]
  exact hS₁.trans (le_of_eq (by field_simp))

/-- **The bonds `𝖻(D_j)` of a stage for the sequence of a later stage** (Core, `def:label-data`, `prop:chain-sequences`): a bond of `𝖻(D_j)`, `j = h + m`, meets the domain of the order `j` of the sequence of every stage `l > m`, and its blocks lie in the support of the component. -/
theorem HistoryTests.MinimiserSetting.bondCells_subset_of_mem_stageFineBonds_of_lt {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {m l : ℕ}
    (hm : P.oldOrder n + m < n) (hl : m + 1 ≤ l) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    b ∈ C.bondsMeeting (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le ((hX.stageLocalSeq hL 𝔫 l).Ω (P.oldOrder n + m)) ∧ C.bondCells (hm.trans_le ℓ.ord_le).le b ⊆ ℓ.componentSupport X := by
  have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈ (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
    rw [hX.fine_stageCoordinateSets]
    exact Finset.mem_map_of_mem _ hb
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have h := (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm).bondCells_subset_of_mem_fine H.two_mul_L_le H.hasCollar hb'
  simp only [Site.cast_cast_symm] at h
  have hΩ : (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m) ⊆ (hX.stageLocalSeq hL 𝔫 l).Ω (P.oldOrder n + m) := by
    induction l, hl using Nat.le_induction with
    | base => exact subset_rfl
    | succ l _ ih => exact ih.trans (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 l _)
  exact ⟨Scales.bondsMeeting_mono hΩ h.1, h.2⟩

/-- **The data of a component against the data at the coordinates zero, with a sum over the stages** (Core, `lem:label-data-complex`, `prop:wilson-local-complex`, Step 1): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` numbers `c_⋄ > 0` and `K₁ ≥ 0`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following
property.  Let the data of the component at the centre be regular with the constant `2a` at every stage and its coordinates at most `y`, let the data `W` of the last stage be a move of those of the centre by at most `y`, `K_⋄^N y ≤ c_⋄`, and let the coordinates `B` be at most `δ ≤ y`.  Then the data of each stage at the coordinates `B` are a move of
those at the coordinates zero by at most `K₁Nδ`.  The coordinates are introduced one stage at a time, from the last one: at coordinates which vanish below the stage `k` the configurations of the stages below `k` are that of the stage `k`. -/
theorem HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_coordZero (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c K₁ : ℝ, 0 < c ∧ 0 ≤ K₁ ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) → ∀ {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {δ : ℝ}, 0 ≤ δ → δ ≤ y → (∀ m hm, ‖B.toForms m hm‖ ≤ δ) →
      ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i) (K₁ * P.depth * δ) (hX.pairLabelData hL 𝔫 Z W B.toForms m i) := by
  obtain ⟨Kc₁, Cgm, c₁, hKc₁, -, hc₁, hmove⟩ := hS.exists_isMovedStage
  obtain ⟨Kc₂, c₂, hKc₂, hc₂, hsucc⟩ := hS.exists_pairLabelConfig_eq_succ
  obtain ⟨c₃, hc₃, hav⟩ := hS.exists_isMoveOn_complexAverage_pairMinimiser
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = max (2 * (1 + 2 * L ^ 3 * unitConst r L)) 1 := ⟨_, rfl⟩
  have hC₃₀ : 0 < C₃ := hC₃ ▸ zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max Kc₁ Kc₂, min c₁ (min c₂ c₃), hKc₁.trans (le_max_left _ _), by positivity, fun eMc hMc a ha hac ↦ ?_⟩
  replace hmove := @hmove eMc hMc
  obtain ⟨hac₁, hac⟩ := le_min_iff.1 hac
  obtain ⟨hac₂, hac₃⟩ := le_min_iff.1 hac
  obtain ⟨c₁', hc₁', hmove⟩ := hmove a ha hac₁
  obtain ⟨c₂', hc₂', hsucc⟩ := @hsucc eMc hMc a ha hac₂
  -- at coordinates which vanish below the stage `m` the configuration of the stage zero is that of the stage `m`
  have hconf : ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₂) → ∀ {y : ℝ}, 0 < y → Kc₂ ^ P.depth * y ≤ c₂' → ∀ {W : ComplexData N C.toScales}, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) →
      ∀ {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG}, (∀ m hm, ‖B.toForms m hm - Z.coord.toForms m hm‖ ≤ y) → ∀ {m : ℕ}, P.oldOrder n + m ≤ n → (∀ k hk, k < m → B k hk = 0) → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
        hX.pairLabelConfig hL 𝔫 Z W B.toForms 0 b.1 b.2 = hX.pairLabelConfig hL 𝔫 Z W B.toForms m b.1 b.2 := by
    intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ hZc y hy hyc W hW B hB m hm hBm b hb
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih (by omega) fun k hk hkm ↦ hBm k hk (by omega)]
      exact hsucc h𝔫 h𝔱 hZ hZc hy hyc hW hB (by omega) (hBm m (by omega) (Nat.lt_succ_self m)) b hb
  obtain ⟨c₃', hc₃', hav⟩ := hav (2 * a) (by positivity) hac₃
  replace hav := @hav eMc hMc
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 4 * C₃ + 4 * C₃ / c₃' := ⟨_, rfl⟩
  have hK₂₀ : 0 < K₂ := by rw [hK₂]; positivity
  have hK₂₁ : 4 * C₃ ≤ K₂ := by rw [hK₂]; exact le_add_of_nonneg_right (by positivity)
  have hK₂₂ : 4 * C₃ / c₃' ≤ K₂ := by rw [hK₂]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨min (min (min c₁' c₁) (min c₂' c₂)) (min (min c₃' (1 / 64)) (min (c₃' / (4 * C₃)) (min (1 / C₃) (1 / K₂)))) / 2, 8 * K₂, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ y hy hyc hZy W hW B δ hδ hδy hB m₀ hm₀ i₀ hi₀
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = max Kc₁ Kc₂ := ⟨_, rfl⟩
  rw [← hKc] at hyc
  have hKc₁' : Kc₁ ≤ Kc := hKc ▸ le_max_left _ _
  have hKc₂' : Kc₂ ≤ Kc := hKc ▸ le_max_right _ _
  have hKc₀ : 1 ≤ Kc := hKc₁.trans hKc₁'
  have hyc' : Kc ^ P.depth * (2 * y) ≤ min (min (min c₁' c₁) (min c₂' c₂)) (min (min c₃' (1 / 64)) (min (c₃' / (4 * C₃)) (min (1 / C₃) (1 / K₂)))) := by
    have h := (le_div_iff₀ (two_pos : (0 : ℝ) < 2)).1 hyc
    linarith only [h]
  obtain ⟨hy₁₂, hy'⟩ := le_min_iff.1 hyc'
  obtain ⟨hy₁, hy₂⟩ := le_min_iff.1 hy₁₂
  obtain ⟨hy₁, hy₁'⟩ := le_min_iff.1 hy₁
  obtain ⟨hy₂, hy₂'⟩ := le_min_iff.1 hy₂
  obtain ⟨hy₃₄, hy'⟩ := le_min_iff.1 hy'
  obtain ⟨hy₃, hy₄⟩ := le_min_iff.1 hy₃₄
  obtain ⟨hy₅, hy'⟩ := le_min_iff.1 hy'
  obtain ⟨hy₆, hy₇⟩ := le_min_iff.1 hy'
  have hy2 : 0 < 2 * y := by positivity
  have hpow₁ (j : ℕ) (hj : j ≤ P.depth) : Kc₁ ^ j * (2 * y) ≤ Kc ^ P.depth * (2 * y) :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans hKc₁) hKc₁' j).trans (pow_le_pow_right₀ hKc₀ hj)) hy2.le
  have hpow₂ : Kc₂ ^ P.depth * (2 * y) ≤ Kc ^ P.depth * (2 * y) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hKc₂) hKc₂' _) hy2.le
  have hyK : y ≤ Kc ^ P.depth * (2 * y) := (by linarith only [hy] : y ≤ 2 * y).trans (le_mul_of_one_le_left hy2.le (one_le_pow₀ hKc₀))
  have hyc₁ : y ≤ c₁ := hyK.trans hy₁'
  have hyc₂ : y ≤ c₂ := hyK.trans hy₂'
  have hδK : δ ≤ Kc ^ P.depth * (2 * y) := by
    have h : 2 * y ≤ Kc ^ P.depth * (2 * y) := le_mul_of_one_le_left hy2.le (one_le_pow₀ hKc₀)
    linarith only [h, hδy, hy]
  have hδ₅ : 4 * C₃ * δ ≤ c₃' := (le_div_iff₀' (by positivity)).1 (hδK.trans hy₅)
  have hδ₆ : C₃ * δ ≤ 1 := (le_div_iff₀' hC₃₀).1 (hδK.trans hy₆)
  have hδ₇ : K₂ * δ ≤ 1 := (le_div_iff₀' hK₂₀).1 (hδK.trans hy₇)
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  -- the coordinates on the stages from `k` on
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℓ.StageCoordinates P X 𝔫.cubeTest.hG, A = fun (k l : ℕ) (hl : P.oldOrder n + l < n) ↦ if k ≤ l then B l hl else 0 := ⟨_, rfl⟩
  have hA₁ (k l : ℕ) (hl : P.oldOrder n + l < n) (hkl : k ≤ l) : (A k).toForms l hl = B.toForms l hl := by
    rw [hA]
    simp only [Label.StageCoordinates.toForms, hkl, ite_true]
  have hA₀ (k l : ℕ) (hl : P.oldOrder n + l < n) (hkl : l < k) : A k l hl = 0 := by
    rw [hA]
    exact ite_eq_right (by omega)
  have hA₀' (k l : ℕ) (hl : P.oldOrder n + l < n) (hkl : l < k) : (A k).toForms l hl = 0 := by
    rw [Label.StageCoordinates.toForms, hA₀ k l hl hkl, map_zero]
  have hAn (k l : ℕ) (hl : P.oldOrder n + l < n) : ‖(A k).toForms l hl‖ ≤ δ := by
    rcases Nat.lt_or_ge l k with h | h
    · rw [hA₀' k l hl h, norm_zero]
      exact hδ
    · rw [hA₁ k l hl h]
      exact hB l hl
  -- the stages at these coordinates are near those of the centre
  have hW2 (i : ℕ) (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) (2 * y) (W i) := (hW i hi).mono subset_rfl (by linarith only [hy])
  have hAZ (k l : ℕ) (hl : P.oldOrder n + l < n) : ‖(A k).toForms l hl - Z.coord.toForms l hl‖ ≤ 2 * y :=
    (norm_sub_le _ _).trans (by linarith only [hAn k l hl, hZy l hl, hδy])
  have hst (k : ℕ) : hX.IsLabelDataDefined hL 𝔫 Z W (A k).toForms ∧ ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z W (A k).toForms Kd.B₆ Cgm m (Kc₁ ^ (P.depth - m) * (2 * y)) :=
    hmove h𝔫 (hX := hX) (hL := hL) hZ (fun l hl ↦ (hZy l hl).trans hyc₁) hy2 ((hpow₁ P.depth le_rfl).trans hy₁) hW2 (A := (A k).toForms) (fun l hl μ x ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) (hAZ k)
  have hmv (k m : ℕ) (hm : m ≤ P.depth) (i : ℕ) (hi : i ≤ C.k) {t : ℝ} (ht : Kc ^ P.depth * (2 * y) ≤ t) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) t (hX.pairLabelData hL 𝔫 Z W (A k).toForms m i) :=
    (((hst k).2 m hm).isMoveOn i hi).mono subset_rfl ((hpow₁ (P.depth - m) (Nat.sub_le _ _)).trans ht)
  have hcommon (k k' m : ℕ) (hm : m ≤ P.depth) (i : ℕ) (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (A k').toForms m i) (3 / 64) (hX.pairLabelData hL 𝔫 Z W (A k).toForms m i) :=
    (GaugeGroup.IsMoveOn.of_common hG (hmv k m hm i hi hy₄) (hmv k' m hm i hi hy₄) (by norm_num)).mono subset_rfl (by norm_num)
  -- the configurations of the stages below `k` at coordinates which vanish there
  have hcf (k' k m : ℕ) (hk : P.oldOrder n + k ≤ n) (hmk : m ≤ k) (hkk : k ≤ k') : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (hX.pairLabelConfig hL 𝔫 Z W (A k').toForms m) (hX.pairLabelConfig hL 𝔫 Z W (A k').toForms k) := fun b hb ↦
    (hconf h𝔫 h𝔱 (hX := hX) (hL := hL) hZ (fun l hl ↦ (hZy l hl).trans hyc₂) hy2 (hpow₂.trans hy₂) hW2 (B := A k') (hAZ k') (m := m) (by omega) (fun l hl h ↦ hA₀ k' l hl (by omega)) b hb).symm.trans
      (hconf h𝔫 h𝔱 (hX := hX) (hL := hL) hZ (fun l hl ↦ (hZy l hl).trans hyc₂) hy2 (hpow₂.trans hy₂) hW2 (B := A k') (hAZ k') (m := k) hk (fun l hl h ↦ hA₀ k' l hl (by omega)) b hb)
  -- the coordinates of the stage `k` on the data of this stage
  have hself (k : ℕ) (hk : P.oldOrder n + k < n) (i : ℕ) (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 k).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (A (k + 1)).toForms k i) (4 * C₃ * δ) (hX.pairLabelData hL 𝔫 Z W (A k).toForms k i) := by
    have hsucc : hX.pairLabelData hL 𝔫 Z W (A k).toForms (k + 1) = hX.pairLabelData hL 𝔫 Z W (A (k + 1)).toForms (k + 1) :=
      hX.pairLabelData_congr_forms hL Z W fun l hl h ↦ (hA₁ k l hl (by omega)).trans (hA₁ (k + 1) l hl h).symm
    refine ((hcommon k (k + 1) k (by omega) i hi).of_norm_le (ε := 2 * (C₃ * δ)) (by norm_num) fun d hd ↦ ?_).mono subset_rfl (le_of_eq (by ring))
    by_cases h : ∃ e : i = P.oldOrder n + k, (d.1, d.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + k) hk
    · obtain ⟨rfl, h⟩ := h
      replace h : d ∈ ℓ.stageFineBonds P X (P.oldOrder n + k) hk := h
      have h3 : 3 ≤ C.cellNum (P.oldOrder n + k + 1) := C.three_le_cellNum_succ (hk.trans_le ℓ.ord_le)
      have hne : NeZero (C.cellNum (P.oldOrder n + k + 1)) := ⟨by omega⟩
      have hne' : NeZero (C.L * C.cellNum (P.oldOrder n + k + 1)) := ⟨by have := C.L_pos; positivity⟩
      have hstep := (hst k).1.step k hk
      obtain ⟨Y, hY, hYe⟩ := exists_linearisedMove_eq 𝔫.cubeTest.hr C.odd_L (by omega) hstep.near hstep.norm_unitProj_lt.le d.1 (d.2.cast (ℓ.cellNum_eq_of_lt hk))
      have hYn : ‖Y‖ ≤ C₃ * δ := by
        refine hY.trans (mul_le_mul ?_ (hAn k k hk) (norm_nonneg _) hC₃₀.le)
        rw [hC₃, h𝔫.L_eq, h𝔫.r_eq]
        exact le_max_left _ _
      have e : hX.pairLabelData hL 𝔫 Z W (A k).toForms k (P.oldOrder n + k) d.1 d.2 = expU (Complex.I • Y) * hX.pairLabelData hL 𝔫 Z W (A (k + 1)).toForms k (P.oldOrder n + k) d.1 d.2 := by
        rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hk h, hX.pairLabelData_apply_of_mem hL 𝔫 Z hk h, hA₀' (k + 1) k hk (Nat.lt_succ_self k), linearisedMove_zero, hYe, Label.IsSmallOld.pairLabelConfig, Label.IsSmallOld.pairLabelConfig, hsucc]
      rw [e, mul_inv_cancel_right]
      exact (norm_expU_I_smul_sub_one_le_two_mul (hYn.trans hδ₆)).trans (by linarith only [hYn])
    · rw [not_exists] at h
      rw [(hX.pairLabelData_apply_of_notMem hL Z W (A k).toForms hk hd h).2, (hX.pairLabelData_apply_of_notMem hL Z W (A (k + 1)).toForms hk hd h).2, hsucc, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      positivity
  -- the coordinates of the stage `k` on the data of the stages below
  have hbelow (k : ℕ) (hk : P.oldOrder n + k < n) (m : ℕ) (hmk : m ≤ k) : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (A (k + 1)).toForms m i) (K₂ * δ) (hX.pairLabelData hL 𝔫 Z W (A k).toForms m i) := by
    induction hmk using Nat.decreasingInduction with
    | self => exact fun i hi ↦ (hself k hk i hi).mono subset_rfl (mul_le_mul_of_nonneg_right hK₂₁ hδ)
    | of_succ m hmk ih =>
      intro i hi d hd
      have hm : P.oldOrder n + m < n := by omega
      by_cases h : ∃ e : i = P.oldOrder n + m, (d.1, d.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm
      · obtain ⟨rfl, h⟩ := h
        replace h : d ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := h
        have hT := fun (b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))) (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) ↦ h𝔫.bondCells_subset_of_mem_stageFineBonds_of_lt hX hL hm (l := k) hmk hb
        have hcells : C.bondCells (hm.trans_le ℓ.ord_le).le d ⊆ (C.pi n ℓ.ord_le).unionSites X := fun x hx ↦ (mem_componentSupport.1 ((hT d h).2 hx)).1
        -- the data on a fine bond are the averages of the configuration of the stage `k`
        have hval (k' : ℕ) (hk' : k ≤ k') : hX.pairLabelData hL 𝔫 Z W (A k').toForms m (P.oldOrder n + m) d.1 d.2 = C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le (hX.pairMinimiser hL 𝔫 Z k (hX.pairLabelData hL 𝔫 Z W (A k').toForms k)) d.1 d.2 := by
          rw [hX.pairLabelData_apply_of_mem hL 𝔫 Z hm h, hA₀' k' m hm (by omega), linearisedMove_zero, Config.cast_apply_eq, Site.cast_cast_symm]
          exact Scales.complexAverage_congr ((hcf k' k (m + 1) hk.le hmk hk').mono hcells)
        rw [hval k le_rfl, hval (k + 1) (Nat.le_succ k)]
        obtain ⟨Y, hY, hYn, hYe⟩ := hav h𝔫 (hX := hX) (hL := hL) hZ (m := k) hk.le (κ := 4 * C₃ * δ) (by positivity) hδ₅ (fun i hi ↦ hmv (k + 1) k (by omega) i hi hy₃) (hself k hk) (hm.trans_le ℓ.ord_le).le hT d h
        refine ⟨Y, hY, hYn.trans ?_, hYe⟩
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hK₂₂ hδ
      · rw [not_exists] at h
        obtain ⟨hd', e⟩ := hX.pairLabelData_apply_of_notMem hL Z W (A k).toForms hm hd h
        rw [e, (hX.pairLabelData_apply_of_notMem hL Z W (A (k + 1)).toForms hm hd h).2]
        exact ih i hi d hd'
  -- the sum over the stages
  have hzero : hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m₀ = hX.pairLabelData hL 𝔫 Z W (A P.depth).toForms m₀ :=
    hX.pairLabelData_congr_forms hL Z W fun l hl _ ↦ (hA₀' P.depth l hl (by omega)).symm
  have hfull : hX.pairLabelData hL 𝔫 Z W B.toForms m₀ = hX.pairLabelData hL 𝔫 Z W (A m₀).toForms m₀ :=
    hX.pairLabelData_congr_forms hL Z W fun l hl h ↦ (hA₁ m₀ l hl h).symm
  rw [hzero, hfull]
  refine ((hcommon m₀ P.depth m₀ hm₀ i₀ hi₀).of_norm_le (ε := 4 * K₂ * P.depth * δ) (by norm_num) fun d hd ↦ ?_).mono subset_rfl (le_of_eq (by ring))
  have hsum (k : ℕ) (hmk : m₀ ≤ k) (hk : k ≤ P.depth) : ‖((hX.pairLabelData hL 𝔫 Z W (A k).toForms m₀ i₀ d.1 d.2 * (hX.pairLabelData hL 𝔫 Z W (A P.depth).toForms m₀ i₀ d.1 d.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * K₂ * ((P.depth : ℝ) - k) * δ := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero, sub_self, mul_zero, zero_mul]
    | of_succ k hk ih =>
      replace ih := ih (by omega)
      have h₁ := (hbelow k (by omega) m₀ hmk i₀ hi₀).norm_mul_inv_sub_one_le hδ₇ hd
      have h₂ := (hcommon (k + 1) P.depth m₀ hm₀ i₀ hi₀).norm_mul_inv_sub_one_le (by norm_num) hd
      obtain ⟨u, hu⟩ : ∃ u : (Matrix (Fin N) (Fin N) ℂ)ˣ, u = hX.pairLabelData hL 𝔫 Z W (A k).toForms m₀ i₀ d.1 d.2 := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : (Matrix (Fin N) (Fin N) ℂ)ˣ, v = hX.pairLabelData hL 𝔫 Z W (A (k + 1)).toForms m₀ i₀ d.1 d.2 := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : (Matrix (Fin N) (Fin N) ℂ)ˣ, w = hX.pairLabelData hL 𝔫 Z W (A P.depth).toForms m₀ i₀ d.1 d.2 := ⟨_, rfl⟩
      rw [← hu, ← hv] at h₁
      rw [← hv, ← hw] at h₂ ih
      rw [← hu, ← hw]
      have e : ((u * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = (((u * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * ((v * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) + (((v * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [sub_mul, one_mul, ← Units.val_mul, mul_assoc u, inv_mul_cancel_left]
        abel
      have h₃ : ‖((v * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
        have h := norm_le_norm_add_norm_sub' ((v * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) 1
        rw [norm_one] at h
        linarith only [h, h₂]
      have h₄ := norm_mul_le_of_le h₁ h₃
      rw [e]
      refine (norm_add_le_of_le h₄ ih).trans (le_of_eq ?_)
      push_cast
      ring
  refine (hsum m₀ le_rfl hm₀).trans ?_
  have h : (0 : ℝ) ≤ 4 * K₂ * δ * m₀ := by positivity
  linarith only [h]

end CoreLean.WilsonLoop

end
