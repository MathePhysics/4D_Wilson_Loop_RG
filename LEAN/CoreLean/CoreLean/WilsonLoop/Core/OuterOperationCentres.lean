module

public import CoreLean.WilsonLoop.Core.BaseStepData
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.OperationThirdAverages
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.OuterOperationMinimiser
public import CoreLean.WilsonLoop.Core.OuterOperationRows

/-!
# The averages of the fields of the real centre outside the old region

Core, `lem:third-exists`, `def:chain-pair`: the averages of the second and the third field of the centre on the common sequence of the two links.

* `forSmall_thirdCentreMoved`: the third configuration along the family is a small move of the third field of the centre.
* `forSmall_centreAverages`: the averages of both fields are moves of the averages of the base in the gauge of the boxes.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- The cells of a bond of the layer `i` lie in `Ω_{i-1}` (Core, `lem:layer-bonds`(i)). -/
theorem DomainSeq.bondCells_subset_Ω_pred_of_mem_layerBonds {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) : S.bondCells hi b ⊆ D.Ω (i - 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [Nat.zero_sub, D.Ω_zero]
    exact Finset.subset_univ _
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting (D := D) hRM hi le_rfl (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds D).1 hb).1)

omit [NeZero N] in
/-- **The chart of a configuration which is a move of a gauge field** (Core, `def:chain-pair`): a move of `U` of the size `t` in the unit of every layer, in a gauge which is close to `q` at the centres of the cells of a bond, has a chart of the size `Lt` over `U` in the gauge `q`. The plaquettes of `U` are at most `L²t` on the cells. -/
theorem isBaseStepChart_of_forall_isComplexMoveOn {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} {T : Finset (Site S.size)} {U : GField G S.size} {A H : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N S.size}
    {q : Site S.size → G.carrier} {t : ℝ} (ht : 0 ≤ t) (hb : S.bondCells hi b ⊆ T ∩ D.Ω (i - 1)) (hW : ∀ j ≤ S.k, IsComplexMoveOn (S := S) G t t (S.spacing j) (T ∩ D.Ω j) U A H k W)
    (hk : ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 → ∃ l ∈ G.lieC, ‖l‖ ≤ t ∧ k ((S.cells i hi).centre y) = expU (Complex.I • l) * (q ((S.cells i hi).centre y) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    S.PlaqLeOnBlocks hi b U (t * (S.L : ℝ) ^ 2) ∧ IsBaseStepChart hi b U q W (S.L * t) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := one_pos.trans_le hL
  have h : IsComplexMoveOn (S := S) G t t (S.spacing (i - 1)) (T ∩ D.Ω (i - 1)) U A H k W := hW (i - 1) ((Nat.sub_le i 1).trans hi)
  have hs₀ : 0 < S.spacing (i - 1) := S.spacing_pos _
  have hs : S.spacing i ≤ S.L * S.spacing (i - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | h'
    · exact le_mul_of_one_le_left (S.spacing_pos 0).le hL
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      exact (S.spacing_succ l).le
  constructor
  · refine (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn (mul_nonneg ht (sq_nonneg _))).2 fun p hp ↦ (h.plaq_le p (plaquettesIn_mono hb hp)).trans ?_
    have h₁ : S.spacing 0 / S.spacing (i - 1) ≤ S.L * (S.spacing 0 / S.spacing i) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hs₀ (S.spacing_pos i)]
      calc S.spacing 0 * S.spacing i ≤ S.spacing 0 * (S.L * S.spacing (i - 1)) := mul_le_mul_of_nonneg_left hs (S.spacing_pos 0).le
        _ = S.L * S.spacing 0 * S.spacing (i - 1) := by ring
    have h₂ : (S.spacing 0 / S.spacing (i - 1)) ^ 2 ≤ (S.L * (S.spacing 0 / S.spacing i)) ^ 2 := pow_le_pow_left₀ (div_pos (S.spacing_pos 0) hs₀).le h₁ 2
    calc t * (S.spacing 0 / S.spacing (i - 1)) ^ 2 ≤ t * (S.L * (S.spacing 0 / S.spacing i)) ^ 2 := mul_le_mul_of_nonneg_left h₂ ht
      _ = t * (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by ring
  · refine ⟨A, k, fun d hd ↦ ?_, fun d hd ↦ ⟨(h.base_le d (bondsIn_mono hb hd)).1, ?_⟩, fun y hy ↦ ?_⟩
    · rw [h.eqOn d (bondsIn_mono hb hd)]
      simp only [Config.gauge, moveC, expMul, Pi.smul_apply, smul_smul]
    · calc S.spacing i * ‖A d.1 d.2‖ ≤ S.L * S.spacing (i - 1) * ‖A d.1 d.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        _ = S.L * (S.spacing (i - 1) * ‖A d.1 d.2‖) := by ring
        _ ≤ S.L * t := mul_le_mul_of_nonneg_left (h.base_le d (bondsIn_mono hb hd)).2 hL₀.le
    · obtain ⟨l, hl, hln, e⟩ := hk y hy
      exact ⟨l, hl, hln.trans (le_mul_of_one_le_left ht hL), e⟩

variable [CompactSpace G.carrier]

/-- **The averages of a moved configuration** (Core, `eq:moved-minimiser`, `lem:average-domain`): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only. If a configuration is a move of a gauge field `U` of the size `t ≤ c` for a sequence of domains, and the plaquettes of `U` are small, then its averages on the bonds of a layer with cells in `Ω_{i-1}` are moves of those of `U` of the size `Kt`. -/
theorem exists_isMoveOn_averages_of_isMovedConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) {U : GField G S.size} {W : Config N S.size} {α t : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      S.PlaqLeOnBlocks hi b U α → S.bondCells hi b ⊆ D.Ω (i - 1) → D.IsMovedConfig U t t W → G.IsMoveOn {b} (S.complexAverages W i) (K * t) (S.complexAverages U.toConfig i) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isMoveOn_of_isBaseStepChart hr hG L
  obtain ⟨r₀, hr₀, hexp⟩ := G.exists_lieC_eq_expU_of_near
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL₂ : (0 : ℝ) < L + 2 := by linarith only [hL₀]
  refine ⟨min (c / (L + 2)) (min c r₀), K * (L + 2), lt_min (div_pos hc hL₂) (lt_min hc hr₀), one_le_mul_of_one_le_of_one_le hK (by linarith only [hL₀]), ?_⟩
  intro S hS hmT e he R D i hi b U W α t hα hαc ht htc hp hb hW
  obtain ⟨F, w, hF, h₁, -, h₃⟩ := hW
  have ht₁ : (L + 2) * t ≤ c := (le_div_iff₀' hL₂).1 (htc.trans (min_le_left _ _))
  have hLt : 0 ≤ (L : ℝ) * t := mul_nonneg hL₀ ht
  have ht₂ : 0 ≤ (L + 2) * t := mul_nonneg hL₂.le ht
  -- the chart of the moved configuration
  have hchart : IsBaseStepChart hi b U (fun _ ↦ (1 : G.carrier)) W ((L + 2) * t) := by
    refine ⟨F, w, fun d _ ↦ ?_, fun d hd ↦ ⟨hF.mem_lieC d.1 d.2, ?_⟩, fun y hy ↦ ?_⟩
    · rw [hF.eq_gauge_moveC d (mem_bondsIn.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
      simp only [Config.gauge, moveC, expMul, Pi.smul_apply, smul_smul]
    · have hsc : i - 1 ≤ D.toDomSeq.sc d.2 := (D.toDomSeq.mem_iff d.2 _).1 (D.mem_toDomSeq_Ω.2 (hb (mem_bondsIn.1 hd).1))
      have hs : S.spacing i ≤ L * S.spacing (D.toDomSeq.sc d.2) := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · have hL₁ : (1 : ℝ) ≤ L := by
            rw [← hS]
            exact_mod_cast S.L_pos
          exact (S.spacing_monotone (Nat.zero_le _)).trans (le_mul_of_one_le_left (S.spacing_pos _).le hL₁)
        · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          rw [S.spacing_succ l, hS]
          exact mul_le_mul_of_nonneg_left (S.spacing_monotone hsc) hL₀
      calc S.spacing i * ‖F d.1 d.2‖ ≤ L * S.spacing (D.toDomSeq.sc d.2) * ‖F d.1 d.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        _ = L * (S.spacing (D.toDomSeq.sc d.2) * ‖F d.1 d.2‖) := by ring
        _ ≤ L * t := mul_le_mul_of_nonneg_left (h₁ d.1 d.2) hL₀
        _ ≤ (L + 2) * t := by linarith only [ht, show ((L : ℝ) + 2) * t = L * t + 2 * t by ring]
    · obtain ⟨l, hl, hln, hw⟩ := hexp ht (htc.trans ((min_le_right _ _).trans (min_le_right _ _))) (Subgroup.mem_sup_left (hF.gauge_mem_complexified ((S.cells i hi).centre y))) (h₃ ((S.cells i hi).centre y))
      refine ⟨l, hl, hln.trans (by linarith only [hLt, show ((L : ℝ) + 2) * t = L * t + 2 * t by ring]), ?_⟩
      rw [hw, OneMemClass.coe_one, mul_one]
  -- the chart of the gauge field itself
  have hself : IsBaseStepChart hi b U (fun _ ↦ (1 : G.carrier)) U.toConfig ((L + 2) * t) := by
    refine IsBaseStepChart.of_form (F := 0) hG (fun d _ ↦ ?_) ht₂ fun d _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, ?_⟩
    · simp only [expMul, Pi.zero_apply, smul_zero, expU_zero, one_mul]
    · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      exact ht₂
  have h := H hS hmT hi b hα (hαc.trans ((min_le_right _ _).trans (min_le_left _ _))) ht₂ ht₁ hp hchart hself
  rwa [← mul_assoc] at h

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- The part of the domain of the third link outside the old region contains the collar of the common sequence (Core, `def:support`, `lem:third-sequence`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_hasCollar_commonSeqOn {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {Kₘ : MinimiserConstants G r L} (_ : Kₘ.IsMinimalOrbit hr hG) {eMc : ℕ} (hMc : L * Kₘ.R₂ * Kₘ.M₁ ≤ L ^ eMc) {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting Kₘ hr hG eMc)
    {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y₁ : Finset (Site C.size)} (hY₁ : ∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) :
    ∃ W : Finset (Site C.size), W = Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ∧ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).HasCollar W ∧ 2 * C.toScales.L ≤ 27 * C.toScales.L ^ 𝔫.toBoundaryParams.eMc := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser Kₘ := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨hg, hY⟩ := hY₁
  have hfit : Kₘ.Fits (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) := h𝔫.fits le_rfl (by norm_num) (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁)
  obtain ⟨S, hS⟩ : ∃ S : (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Support Kₘ.eM₁ h𝔟.eM₁_le Kₘ.R₂, S.sites = Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := h𝔟.exists_support_commonSeqOn h𝒳 hL hY
  exact ⟨S.sites, hS, S.hasCollar hfit.two_le_R₂_mul, hfit.two_mul_L_le⟩

/-- **The third configuration is a small move of the third field of the centre** (Core, `prop:chain-membership`(iii), `eq:moved-minimiser`), along the segment, with a constant as small as one likes. The plaquettes of this field are at most `τ`. -/
theorem forSmall_thirdCentreMoved (B : OperationBase G) {τ : ℝ} (hτ : 0 < τ) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.HasThirdField →
    SupportField.restrict S.sites S.link.field ∈ regularFields S.seq S.sites B.hG τ ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.seq.IsMovedConfig S.link.field (ϑ K) (ϑ K) (S.config (y * Complex.I)) := by
  obtain ⟨c, A, hc, hA, H⟩ := B.hKₘ.exists_isMovedConfig_labelSeqOn B.moved
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨Q₁, -⟩ : ∃ Q : OuterConstants, Q.rF = 1 := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩, rfl⟩
  obtain ⟨δ, hδe⟩ : ∃ δ : OperationConstants G B → ℝ, δ = fun K ↦ min K.nb.ε (ϑ K / A) := ⟨_, rfl⟩
  have hδ (K : OperationConstants G B) : 0 < δ K := by
    rw [hδe]
    exact lt_min K.hε.1 (div_pos (hϑ K) hA₀)
  refine ((forSmall_constants B 0 (lt_min hc (div_pos hτ hA₀))).and (forSmall_outerCharts B Q₁ hδ)).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨hMc, _, hε₁⟩, hcha⟩ hthird
  have hε : 0 < K.nb.ε := K.hε.1
  have hAε : A * K.nb.ε ≤ τ := (le_div_iff₀' hA₀).1 (hε₁.trans (min_le_right _ _))
  have hδ₁ : δ K ≤ K.nb.ε := by rw [hδe]; exact min_le_left _ _
  have hδ₂ : A * δ K ≤ ϑ K := (le_div_iff₀' hA₀).1 (by rw [hδe]; exact min_le_right _ _)
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨_, (hg.outerStageCollars S.hY₁ (D := S.D) hpst).2.2⟩
  obtain ⟨L⟩ := HasThirdField.nonempty_thirdLink (S := S) hthird
  have hcent : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  have cZ₁ := hcent.centre₁
  rw [K.hKd] at cZ₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨-, -, fm₁, -⟩ := hcha L Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨hreg, hmov⟩ := H hMc (S.minimiserSetting hMc) (ℓ := S.ℓ) hY₁ (Z := S.link) hε (hε₁.trans (min_le_left _ _)) hcent.regular₁ cZ₁
  refine ⟨regularFields_mono hAε hreg, fun y hy ↦ ?_⟩
  obtain ⟨F, w, hF, h₁, h₂, h₃⟩ := hmov (V := S.data (y * Complex.I)) (η := δ K) (hδ K).le hδ₁ (fm₁ y hy)
  refine ⟨F, w, ?_, fun μ x ↦ (h₁ μ x).trans hδ₂, fun ν μ x ↦ (h₂ ν μ x).trans hδ₂, fun x ↦ (h₃ x).trans hδ₂⟩
  rw [S.config_eq (y * Complex.I)]
  exact hF

/-- **The averages of the fields of the real centre** (Core, `lem:third-exists`, `def:chain-pair`): on the bonds of the common sequence of the second and the third link outside the old region the averages of both fields are moves of the averages of the base in the gauge `q` of the boxes, and the second field has a chart over the base in this gauge. -/
theorem forSmall_centreAverages [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.ThirdLink,
    ∃ q : Site C.size → G.carrier, (∀ x, (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, C.PlaqLeOnBlocks hi b S.centre.base (ϑ K) ∧ IsBaseStepChart (S := C.toScales) hi b S.centre.base q S.centre.field₂.toConfig (ϑ K) ∧
        G.IsMoveOn {b} (((Data.averages B.hr S.centre.base).gauge q).toComplex i) (ϑ K) (C.complexAverages S.centre.field₁.toConfig i) ∧
        G.IsMoveOn {b} (((Data.averages B.hr S.centre.base).gauge q).toComplex i) (ϑ K) (C.complexAverages S.centre.field₂.toConfig i) := by
  have hL : 28 ≤ B.L := B.hL
  have hL₁ : (1 : ℝ) ≤ B.L := by exact_mod_cast (by norm_num : 1 ≤ 28).trans hL
  have hL₀ : (0 : ℝ) < B.L := one_pos.trans_le hL₁
  have hL₂ : (0 : ℝ) < (B.L : ℝ) ^ 2 := by positivity
  obtain ⟨ca, Ka, hca, hKa, Ha⟩ := exists_baseStepAverages B.hr B.hG B.L
  obtain ⟨cb, Kb, hcb, hKb, Hb⟩ := exists_isMoveOn_averages_of_isMovedConfig B.hr B.hG B.L
  have hKa₀ : 0 < Ka := one_pos.trans_le hKa
  have hKb₀ : 0 < Kb := one_pos.trans_le hKb
  -- the size `m` of all moves
  obtain ⟨X, hX⟩ : ∃ X : OperationConstants G B → ℝ, X = fun K ↦ min (ϑ K) (min (min ca cb) (1 / 16)) := ⟨_, rfl⟩
  have hX₀ (K : OperationConstants G B) : 0 < X K := by
    rw [hX]
    exact lt_min (hϑ K) (lt_min (lt_min hca hcb) (by norm_num))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 64 * ((Ka + Kb) * (B.L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hM₀ : 0 < M := by
    rw [hM]
    positivity
  have hm₀ (K : OperationConstants G B) : 0 < X K / M := div_pos (hX₀ K) hM₀
  obtain ⟨Q, hQ⟩ : ∃ Q : OuterConstants, Q.rF = 1 := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩, rfl⟩
  refine ((((forSmall_constants B 0 one_pos).and (forSmall_linkCharts B one_pos (ϑ := fun K ↦ X K / M) hm₀)).and (forSmall_outerRows B Q (ϑ := fun K ↦ X K / M) (κg := fun _ ↦ 1) hm₀ (fun _ ↦ one_pos) fun _ ↦ rfl)).and
    (forSmall_thirdCentreMoved B (τ := cb / (B.L : ℝ) ^ 2) (div_pos hcb hL₂) (ϑ := fun K ↦ X K / M) hm₀)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hMc, _, _⟩, hcha⟩, hrow⟩, hthi⟩ L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = X K / M := ⟨_, rfl⟩
  have hm₁ : 0 < m := hm ▸ hm₀ K
  have hmX : 64 * ((Ka + Kb) * (B.L : ℝ) ^ 2 * m) = X K := by
    have h : M * m = X K := by rw [hm]; exact mul_div_cancel₀ (X K) hM₀.ne'
    rw [← h, hM]
    ring
  dsimp only at hcha hrow hthi
  rw [← hm] at hcha hrow hthi
  have hX₁ : X K ≤ ϑ K := by rw [hX]; exact min_le_left _ _
  have hX₂ : X K ≤ ca := by rw [hX]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hX₃ : X K ≤ cb := by rw [hX]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hX₄ : X K ≤ 1 / 16 := by rw [hX]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the products of `m`
  have hLL : (B.L : ℝ) ≤ (B.L : ℝ) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hL₀.le hL₁
  have hP : (B.L : ℝ) ^ 2 * m ≤ (Ka + Kb) * (B.L : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL₂.le (by linarith only [hKa, hKb])) hm₁.le
  have hLm : B.L * m ≤ (B.L : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_right hLL hm₁.le
  have hmL : m ≤ B.L * m := le_mul_of_one_le_left hm₁.le hL₁
  have hKaL : Ka * (B.L * m) ≤ (Ka + Kb) * (B.L : ℝ) ^ 2 * m := by
    calc Ka * (B.L * m) ≤ (Ka + Kb) * ((B.L : ℝ) ^ 2 * m) := mul_le_mul (by linarith only [hKb₀]) hLm (by positivity) (by positivity)
      _ = (Ka + Kb) * (B.L : ℝ) ^ 2 * m := by ring
  have hKbm : Kb * m ≤ (Ka + Kb) * (B.L : ℝ) ^ 2 * m := by
    calc Kb * m ≤ (Ka + Kb) * ((B.L : ℝ) ^ 2 * m) := mul_le_mul (by linarith only [hKa₀]) (hmL.trans hLm) hm₁.le (by positivity)
      _ = (Ka + Kb) * (B.L : ℝ) ^ 2 * m := by ring
  have hLm₀ : 0 ≤ B.L * m := (mul_pos hL₀ hm₁).le
  -- the domains and the supports
  have hCL : C.toScales.L = B.L := S.hCL
  have h𝔫 : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hst).1
  obtain ⟨W, hW, hcoll, hRM⟩ : ∃ W : Finset (Site C.size), W = S.outerSites ∧ S.common.HasCollar W ∧ 2 * C.toScales.L ≤ 27 * C.toScales.L ^ S.A.𝔫.toBoundaryParams.eMc :=
    B.hKₘ.exists_hasCollar_commonSeqOn hMc h𝔫 S.A.h𝒳 S.A.hL (Y₁ := S.D.Y₁) (by rw [hD₁]; exact ⟨_, (hg.outerStageCollars S.hY₁ (D := S.D) hst).2.2⟩)
  have hcells (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites) : C.bondCells hi b ⊆ S.outerSites ∩ S.common.Ω (i - 1) := by
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hb₂
    refine Finset.subset_inter ?_ ?_
    · rw [← hW]
      rw [← hW] at k₁ k₂
      exact hcoll.containsLayerBlocks hRM i hi b hb₁ k₁ k₂
    · exact DomainSeq.bondCells_subset_Ω_pred_of_mem_layerBonds (D := S.common) hRM hi hb₁
  have hΩ₁ (j : ℕ) : S.common.Ω j ⊆ S.seq.Ω j := S.A.h𝒳.commonSeqOn_Ω_subset_labelSeqOn S.A.𝔫.toBoundaryParams S.A.hL j
  have hΩ₂ (j : ℕ) : S.common.Ω j ⊆ S.ℓ.toDomainSeq.Ω j := (hΩ₁ j).trans (DomainSeq.localisedSeq_Ω_subset j)
  have hTs : S.outerSites ⊆ S.sites := Finset.inter_subset_inter_left Finset.inter_subset_right
  -- the charts at the real member `0`, and the rows
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨-, -, -, -, h₁, -, -, -, q, Fc, hq, hFc, hkc, hk⟩ := hcha L.toSecondLink Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  have hform := (L.third.form S.D S.hD S.s S.hs_mem).1 0 hI₀
  obtain ⟨-, -, F, hF⟩ := h₁ 0 hI₀ hform.2.self_of_nhds
  obtain ⟨κ₀, -, -, -, -, ηg, hηg, -, -, hκ₀, hrows, -⟩ := hrow L
  obtain ⟨g, hgl, hgr⟩ := hrows 0 hI₀
  obtain ⟨hreg, hmov⟩ := hthi L.third
  refine ⟨q, hq, fun i hi b hb ↦ ?_⟩
  have hbT := hcells i hi b hb
  have hbℓ : C.bondCells hi b ⊆ S.outerSites ∩ S.ℓ.toDomainSeq.Ω (i - 1) := hbT.trans (Finset.inter_subset_inter_left (hΩ₂ (i - 1)))
  have hy (y : Site (C.cellNum i)) (h : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∈ S.outerSites := by
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 (Finset.mem_inter.1 hb).2
    rcases h with rfl | rfl
    · exact k₁
    · exact k₂
  obtain ⟨p₁, p₂⟩ := isBaseStepChart_of_forall_isComplexMoveOn (D := S.ℓ.toDomainSeq) (hi := hi) (b := b) (T := S.outerSites) (U := S.centre.base) (A := Fc) (k := L.kc₂) (q := q) (t := m) hm₁.le hbℓ hFc fun y h ↦ hkc _ (hy y h)
  have p₃ := (isBaseStepChart_of_forall_isComplexMoveOn (D := S.ℓ.toDomainSeq) (hi := hi) (b := b) (T := S.outerSites) (U := S.centre.base) (A := F) (k := L.k₂ (((0 : ℝ) : ℂ) * Complex.I)) (q := q) (t := m) hm₁.le hbℓ hF fun y h ↦ hk 0 hI₀ _ (hy y h)).2
  rw [hCL] at p₁ p₂ p₃
  have hmc : m * (B.L : ℝ) ^ 2 ≤ ca := by linarith only [hP, hmX, hX₂, hX₀ K, mul_comm m ((B.L : ℝ) ^ 2)]
  have hm₂ : 0 ≤ m * (B.L : ℝ) ^ 2 := (mul_pos hm₁ hL₂).le
  -- the second configuration in the gauge of the rows
  have p₄ : IsBaseStepChart (S := C.toScales) hi b S.centre.base q ((S.config₂ (((0 : ℝ) : ℂ) * Complex.I)).gauge (S.common.cellGauge g)) (3 * (B.L * m)) := by
    refine p₃.gauge (s := m) B.hG (fun y _ ↦ ?_) (by linarith only [hLm, hP, hmX, hX₄, hmL, hX₀ K]) (by linarith only [hLm₀]) (by linarith only [hmL, hLm₀])
    obtain ⟨l, hl, hln, e⟩ := hgl (bc S.common.toDomSeq ((C.cells i hi).centre y))
    refine ⟨l, hl, hln.trans ((hηg _).2.trans (min_le_left _ _)), ?_⟩
    rw [mul_inv_cancel, OneMemClass.coe_one, mul_one]
    exact e
  have m₂ : G.IsMoveOn {b} (((Data.averages B.hr S.centre.base).gauge q).toComplex i) (Ka * (B.L * m)) (C.complexAverages S.centre.field₂.toConfig i) :=
    Ha (S := C.toScales) hCL C.two_le_mT hi b hm₂ hmc hLm₀ (by linarith only [hLm, hP, hmX, hX₂, hX₀ K]) p₁ p₂
  have m₃ : G.IsMoveOn {b} (((Data.averages B.hr S.centre.base).gauge q).toComplex i) (Ka * (3 * (B.L * m))) (C.complexAverages ((S.config₂ (((0 : ℝ) : ℂ) * Complex.I)).gauge (S.common.cellGauge g)) i) :=
    Ha (S := C.toScales) hCL C.two_le_mT hi b hm₂ hmc (by linarith only [hLm₀]) (by linarith only [hLm, hP, hmX, hX₂, hX₀ K]) p₁ p₄
  have m₄ : G.IsMoveOn {b} (C.complexAverages ((S.config₂ (((0 : ℝ) : ℂ) * Complex.I)).gauge (S.common.cellGauge g)) i) m (C.complexAverages (S.config (((0 : ℝ) : ℂ) * Complex.I)) i) := by
    intro d hd
    obtain rfl := Finset.mem_singleton.1 hd
    obtain ⟨Y, hY, hYn, e⟩ := hgr i hi d hb
    refine ⟨Y, hY, hYn.trans (hκ₀ i hi d hb).2, ?_⟩
    rw [S.config₁_eq, ComplexData.gauge_apply_of_le _ _ hi] at e
    rw [e, Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi, Scales.complexAverage_gauge]
  -- the third field of the centre
  have p₅ : C.PlaqLeOnBlocks hi b S.link.field cb := by
    have h : S.seq.HasSmallPlaquettesOn S.sites S.link.field (cb / (B.L : ℝ) ^ 2) := DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields (div_pos hcb hL₂).le hreg
    refine (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hcb.le).2 fun p hp ↦ ?_
    have h' := h.plaqDev_le_of_subset_Ω_pred (div_pos hcb hL₂).le hi (x := p.1) (μ := p.2.1) (ν := p.2.2) ((mem_plaquettesIn.1 hp).2.trans (hbT.trans (Finset.inter_subset_inter hTs (hΩ₁ (i - 1)))))
    rwa [hCL, div_mul_cancel₀ _ hL₂.ne'] at h'
  have m₅ : G.IsMoveOn {b} (C.complexAverages (S.config (((0 : ℝ) : ℂ) * Complex.I)) i) (Kb * m) (C.complexAverages S.centre.field₁.toConfig i) :=
    Hb (S := C.toScales) hCL C.two_le_mT (D := S.seq) hi b (U := S.link.field) hcb.le le_rfl hm₁.le (by linarith only [hmL, hLm, hP, hmX, hX₃, hX₀ K]) p₅ (hbT.trans (Finset.inter_subset_right.trans (hΩ₁ (i - 1)))) (hmov 0 hI₀)
  have q₁ : Ka * (3 * (B.L * m)) = 3 * (Ka * (B.L * m)) := by ring
  have m₆ := (m₃.trans B.hG m₄ (by linarith only [q₁, hKaL, hmL, hLm, hP, hmX, hX₄, hX₀ K])).trans B.hG m₅ (by linarith only [q₁, hKaL, hKbm, hmL, hLm, hP, hmX, hX₄, hX₀ K])
  exact ⟨p₁.mono (by linarith only [hP, hmX, hX₁, hX₀ K, mul_comm m ((B.L : ℝ) ^ 2)]), p₂.mono (by linarith only [hLm, hP, hmX, hX₁, hX₀ K]), m₆.mono subset_rfl (by linarith only [q₁, hKaL, hKbm, hmL, hLm, hP, hmX, hX₁, hX₀ K]), m₂.mono subset_rfl (by linarith only [hKaL, hmX, hX₁, hX₀ K])⟩

end CoreLean.WilsonLoop

end
