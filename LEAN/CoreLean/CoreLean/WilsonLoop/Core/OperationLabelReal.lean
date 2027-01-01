module

public import CoreLean.WilsonLoop.Core.GluedConfigOperation
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.OperationConstraintHolomorphic
public import CoreLean.WilsonLoop.Core.WilsonPartReal

/-!
# The data of the label are real at the real members of a family

Core, `def:label-data`, `lem:label-data-real`, `prop:chain-membership`(iii): at the real members near zero of the family which joins a pair of an argument to real pairs, the data of the label in the treated components have values in `G`.

* `HasSupportMovedMinimiser.exists_pairLabelData_mem_carrier`: **the recursion of the stages about a real centre stays in `G`** for data of the last stage with values in `G` near those of the centre.
* `GaugeGroup.eventually_isMoveOn_singleton`: values in `G` of a continuous family are small moves of the value at a point.
* `forSmall_eventually_pairLabelData_mem_carrier`: **the data of the label are real along the family of an operation**, at small couplings.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **Values in `G` near a value in `G` are small moves of it** (Core, `lem:logarithm`): if a family of matrices is continuous at a point and has there a value in `G`, then near the point every member with a value in `G` is `e^{iB}` times the value at the point, with `B ∈ 𝔤ᶜ` of at most `η`. -/
theorem _root_.CoreLean.GaugeGroup.eventually_isMoveOn_singleton {m : ℕ} {X : Type*} [TopologicalSpace X] {F : X → Config N m} {x₀ : X} {b : Fin 4 × Site m} (hF : ContinuousAt (fun x ↦ (F x b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) x₀) (h₀ : F x₀ b.1 b.2 ∈ G.carrier) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, F x b.1 b.2 ∈ G.carrier → G.IsMoveOn {b} (F x₀) η (F x) := by
  have hc : ContinuousAt (fun x ↦ ((F x b.1 b.2 * (F x₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) x₀ := by
    simp only [Units.val_mul]
    exact hF.mul continuousAt_const
  have hlim : Tendsto (fun x ↦ ((F x b.1 b.2 * (F x₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (𝓝 x₀) (𝓝 1) := by
    have h₁ : ((F x₀ b.1 b.2 * (F x₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [mul_inv_cancel, Units.val_one]
    have h₂ := hc.tendsto
    rwa [h₁] at h₂
  have hball : ∀ᶠ W : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, ‖W - 1‖ < min (1 / 2) (η / 2) := by
    filter_upwards [Metric.ball_mem_nhds (1 : Matrix (Fin N) (Fin N) ℂ) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hη))] with W hW
    exact mem_ball_iff_norm.1 hW
  filter_upwards [hlim.eventually G.eventually_logM_mem_lieC_of_mem_sup, hlim.eventually hball] with x h₁ h₂ hx b' hb'
  obtain rfl : b' = b := mem_singleton.1 hb'
  have h₃ : ‖((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 / 2 := h₂.trans_le (min_le_left _ _)
  have h₄ : ‖((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < η / 2 := h₂.trans_le (min_le_right _ _)
  have h₅ : LogM ((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := h₁ _ (Subgroup.mem_sup_right (G.carrier.mul_mem hx (G.carrier.inv_mem h₀))) rfl
  have h₆ : ‖LogM ((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ‖((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ := RegularAverages.norm_LogM_le h₃.le
  refine ⟨(-Complex.I) • LogM ((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ), (G.lieCSubmodule G.lieInput_of_compactSpace).smul_mem _ h₅, ?_, ?_⟩
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    linarith only [h₆, h₄]
  · have h₇ : expU (Complex.I • (-Complex.I) • LogM ((F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) = F x b'.1 b'.2 * (F x₀ b'.1 b'.2)⁻¹ := by
      refine Units.ext ?_
      rw [expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact exp_LogM (h₃.trans (by norm_num))
    rw [h₇, inv_mul_cancel_right]

/-- **The data of the label are real for real data of the last stage** (Core, `def:label-data`, `lem:label-data-real`, with the remark after `def:chain-pair`). Let the data of the centre be regular with the constant `2a`, and let `W` have values in `G` and be a move of the data of the last stage of the centre by at most `y`, with `K_c^N y` small.
Then the recursion about the centre at `W` and at the coordinates of the centre gives at every stage the data with values in `G`. -/
theorem HasSupportMovedMinimiser.exists_pairLabelData_mem_carrier {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) → ∀ {W : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W.toComplex i)) → ∀ i μ x, hX.pairLabelData hL 𝔫 Z W.toComplex Z.coord.toForms 0 i μ x ∈ G.carrier := by
  obtain ⟨Kc, Cgm, c₁, hKc, -, hc₁, Hmove⟩ := hS.exists_isMovedStage
  obtain ⟨c₂, A, hc₂, -, Hreal⟩ := hS.exists_pairLabelData_eq_of_isMoveOn
  refine ⟨Kc, min c₁ c₂, hKc, lt_min hc₁ hc₂, fun eMc hMc a ha hac ↦ ?_⟩
  obtain ⟨c₃, hc₃, Hmove⟩ := Hmove hMc a ha (hac.trans (min_le_left _ _))
  refine ⟨min (min c₃ a) (min c₁ c₂), lt_min (lt_min hc₃ ha) (lt_min hc₁ hc₂), ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ y hy hyc hZy W hW i μ x
  have hpow : 1 ≤ Kc ^ P.depth := one_le_pow₀ hKc
  have hy' : y ≤ Kc ^ P.depth * y := le_mul_of_one_le_left hy.le hpow
  have h₁ : Kc ^ P.depth * y ≤ c₃ := hyc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : Kc ^ P.depth * y ≤ a := hyc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : y ≤ c₁ := hy'.trans (hyc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ : y ≤ c₂ := hy'.trans (hyc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  obtain ⟨-, hst⟩ := Hmove h𝔫 (hX := hX) (hL := hL) (Z := Z) hZ (fun m hm ↦ (hZy m hm).trans h₃) hy h₁ hW (A := Z.coord.toForms) (fun m hm ν z ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) fun m hm ↦ by
    rw [sub_self, norm_zero]
    exact hy.le
  have key := Hreal hMc h𝔫 h𝔱 (hX := hX) (hL := hL) (a := 2 * a) (by linarith only [ha]) (hac.trans (min_le_right _ _)) (Z := Z) hZ (V := W) (B := Z.coord) (fun m hm ↦ (hZy m hm).trans h₄) (η := Kc ^ P.depth * y) (by positivity) (by linarith only [h₂])
    (fun m hm j hj ↦ ((hst m (by omega)).isMoveOn j hj).mono subset_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hy.le)) 0
  rw [key.1, Data.toComplex_apply]
  exact SetLike.coe_mem _

/-- **The data of the label are real at the real members of the family of an operation** (Core, `def:label-data`, `prop:chain-membership`(iii)), at small couplings, in the treated components in `Y₂`, if near zero the averages of the real members and the reference fields of their boxes have values in `G` (`forSmall_boxReference_mem_carrier`). -/
theorem forSmall_eventually_pairLabelData_mem_carrier (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.SecondLink →
    (∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v 0).F.pairConfig n) ϑ) →
    (∀ᶠ x : ℝ in 𝓝 0, ∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ →
      (∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v x).F.pairConfig b ∧ C.complexAverages (S.v x).F.pairConfig n b.1 b.2 ∈ G.carrier) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi, S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v x).F.pairConfig n) i b.1 b.2 ∈ G.carrier) →
    ∀ᶠ x : ℝ in 𝓝 0, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      S.centre.pairLabelData S.ops S.ξ.treated (S.args x) S.Y₂ i b.1 b.2 ∈ G.carrier := by
  classical
  obtain ⟨Kc, c₀, hKc, hc₀, Hrec⟩ := HasSupportMovedMinimiser.exists_pairLabelData_mem_carrier (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.moved
  have hcex : ∀ K : OperationConstants G B, ∃ c : ℝ, 0 < c ∧ (B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀ → ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 B.Kd (2 * (K.nb.ε / 2)) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) →
      ∀ {W : Data G C.toScales}, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W.toComplex i)) → ∀ i μ x, hX.pairLabelData hL 𝔫 Z W.toComplex Z.coord.toForms 0 i μ x ∈ G.carrier) := by
    intro K
    by_cases h : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc ∧ K.nb.ε ≤ c₀
    · obtain ⟨c, hc, H⟩ := Hrec h.1 (K.nb.ε / 2) (half_pos K.hε.1) (by linarith only [h.2])
      exact ⟨c, hc, fun _ ↦ H⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  choose c hc using hcex
  have hτ (K : OperationConstants G B) : 0 < min (c K / 2) (1 / 32) := lt_min (half_pos (hc K).1) (by norm_num)
  have hmono : ForSmallOperations B fun {_ _ _ _ _ a C _} _ ↦ (∀ i ≤ C.k, 0 < a.ε i) ∧ ∀ i j, i ≤ j → j ≤ C.k → a.ε i ≤ a.ε j :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C h n S _ _ _ ↦ ⟨fun i hi ↦ (h.1 i hi).2.2.1, h.2.2.1⟩⟩⟩
  refine (((OperationFamily.forSmall_constants B 0 hc₀).and hmono).and (forSmall_operationDepthPower B (Kc := fun _ ↦ Kc) (A := fun K ↦ K.Cς + 1) (fun _ ↦ hKc) (fun K ↦ by linarith only [K.hCς]) hτ)).mono ?_
  intro K T f c' ϖ' a C n S ⟨⟨⟨hMc, _, hεc⟩, hεpos, hεm⟩, Hdep⟩ L hprop hreal
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ n := S.hΦ.valid.ρ₀_nonneg n
  have hε₀ : 0 < a.ε n := hεpos n hnk
  have hCςK : 0 ≤ K.Cς := K.hCς
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (K.Cς + 1) * (a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hs₀ : 0 < s := hs ▸ mul_pos (by linarith only [hCςK]) (by linarith only [hε₀, hρ₀])
  have hsε : K.Cς * a.ε n ≤ s := by
    have h₁ : 0 ≤ K.Cς * S.Φ.ρ.ρ₀ n := mul_nonneg hCςK hρ₀
    rw [hs]
    linarith only [h₁, hε₀, hρ₀]
  have hts : S.t₀ ≤ s := by
    obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := L.input_centre.exists_le
    have h₁ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
    have h₄ : 0 ≤ K.Cς * a.ε n := mul_nonneg hCςK hε₀.le
    rw [hs]
    linarith only [h₁, h₄, h₃₀, h₂₀, hle, L.input_centre.base_nonneg, hε₀, hρ₀]
  have hzero : (((0 : ℝ) : ℂ) * Complex.I) = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  refine eventually_all.2 fun X ↦ ?_
  by_cases hXm : X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂
  swap
  · exact Eventually.of_forall fun x h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hXm
  obtain ⟨hX, hXY⟩ := hXm
  have hXs : S.ℓ.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  have hdepn : (S.op n).oldOrder n + (S.op n).depth = n := Nat.sub_add_cancel hXs.isActive.depth_lt.le
  have hf (z : ℂ) : (S.v z).f = (S.v Complex.I).f := (S.hv.fields z).1
  have hcomp := S.hv.component S.D S.hD 0 ⟨by norm_num, by norm_num⟩ X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  rw [hzero, S.hnb, K.hKd, hf 0] at hcomp
  have hdep := Hdep ⟨X, hX⟩
  rw [← hs] at hdep
  have hd₁ : Kc ^ (S.op n).depth * (2 * s) ≤ c K := by
    have h₁ : Kc ^ (S.op n).depth * s ≤ c K / 2 := hdep.trans (min_le_left _ _)
    linarith only [h₁]
  have hs₁ : s ≤ 1 / 32 := (le_mul_of_one_le_left hs₀.le (one_le_pow₀ hKc)).trans (hdep.trans (min_le_right _ _))
  -- the coordinates are those of the centre
  have hcoord : ((S.v Complex.I).f X).starForms S.ℓ X = (S.A.centre.label X).coord.toForms := by
    obtain ⟨x, V, w, hpt⟩ : ∃ x V w, S.toOperationSetting.IsComponentPoint hX x V w ((S.v Complex.I).f X) := (S.hcentre S.D S.hD).2 X hX (CubeGrid.unionSites_subset_unionSites.1 hXY)
    rw [hpt.fields_eq, IsSmallOld.starForms_newBackgroundFields, hpt.label.coord_eq]
  -- the data of the last stage along the family
  obtain ⟨Wz, hWz⟩ : ∃ Wz : ℂ → ComplexData N C.toScales, ∀ z, Wz z = hXs.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex := ⟨_, fun _ ↦ rfl⟩
  have hreal' : ∀ᶠ x : ℝ in 𝓝 0, ∃ W : Data G C.toScales, W.toComplex = Wz x := by
    filter_upwards [hreal] with x hx
    obtain ⟨hav, href⟩ := hx X hX hXY
    obtain ⟨V, hV⟩ : ∃ V : GField G (C.cellNum n), ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.complexAverages (S.v x).F.pairConfig n b.1 b.2 = V.toConfig b.1 b.2 :=
      ⟨fun μ y ↦ if h : C.complexAverages (S.v x).F.pairConfig n μ y ∈ G.carrier then ⟨_, h⟩ else 1, fun b hb ↦ by rw [GField.toConfig, dite_eq_left (hav b hb).2]⟩
    obtain ⟨W, hW⟩ := hXs.exists_toComplex_eq_lastStageData S.A.hL S.A.𝔫 V (V₀ := S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v x).F.pairConfig n)) (B' := ((S.v Complex.I).f X).box) href (fun i hi b hb ↦ (hcomp.box_le i hi b hb).1) ((S.v Complex.I).f X).old
    refine ⟨W, ?_⟩
    rw [hW, hWz]
    exact hXs.lastStageData_congr S.A.hL S.A.𝔫 (fun b hb ↦ (hV b (mem_sdiff.1 hb).1).symm) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl
  have hpair (d : Fin 4 × Site C.size) : AnalyticAt ℂ (fun z ↦ ((S.v z).F.pairConfig d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    have h₁ : AnalyticAt ℂ (fun z ↦ ((S.Pz z).Ub d.1 (d.2.cast S.Φ.D₀.size_eq_N0) : Matrix (Fin N) (Fin N) ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := (S.hv.analytic 0 ⟨by norm_num, by norm_num⟩).1 d.1 (d.2.cast S.Φ.D₀.size_eq_N0)
    rw [hzero] at h₁
    refine h₁.congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [(S.hv.pair z).1, Config.cast_apply_cast]
  have hav₀ : ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v 0).F.pairConfig b := fun b hb ↦ by
    have h₁ := ((hreal.self_of_nhds X hX hXY).1 b hb).1
    rwa [Complex.ofReal_zero] at h₁
  have hVn (d : Fin 4 × Site (C.cellNum n)) (hd : d ∈ C.outerBonds n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X) (S.ℓ.treatedBox S.ops X)) : AnalyticAt ℂ (fun z ↦ (C.complexAverages (S.v z).F.pairConfig n d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    have h₁ : AnalyticAt ℂ (fun z ↦ (C.complexAverage n S.ℓ.ord_le (S.v z).F.pairConfig d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := Scales.IsAverageDefined.analyticAt (U := fun z ↦ (S.v z).F.pairConfig) (hav₀ d (mem_sdiff.1 hd).1) fun d' _ ↦ hpair d'
    refine h₁.congr (.of_forall fun z ↦ ?_)
    exact congrArg (fun W : Config N (C.cellNum n) ↦ (W d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) (Scales.complexAverages_of_le (S := C.toScales) (S.v z).F.pairConfig (i := n) S.ℓ.ord_le).symm
  obtain ⟨ϑ, hϑ⟩ := hprop X hX hXY
  have hWan (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (hXs.stageLocalSeq S.A.hL S.A.𝔫 (S.op n).depth).layerBonds i hi) : AnalyticAt ℂ (fun z ↦ (Wz z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    have key := (IsSmallOld.IsLabelDataDefined.analyticAt (hX := hXs) (hL := S.A.hL) (𝔫 := S.A.𝔫) (R := S.A.R X) (s := S.A.size) (z := S.A.centre.box X) (Z := S.A.centre.label X) (F := ((S.v Complex.I).f X).old.toComplex) (Vn := fun z : ℂ ↦ C.complexAverages (S.v z).F.pairConfig n)
      (B := fun _ ↦ ((S.v Complex.I).f X).box) (A := fun _ ↦ ((S.v Complex.I).f X).starForms S.ℓ X) (e₀ := (0 : ℂ)) hϑ hcomp.defined hVn (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const) (m := (S.op n).depth) le_rfl).1 i hi b hb
    refine key.congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [hXs.pairLabelData_of_not_lt S.A.hL S.A.𝔫 _ (show ¬(S.op n).oldOrder n + (S.op n).depth < n by omega), hWz]
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin (C.k + 1), ∀ b ∈ (hXs.stageLocalSeq S.A.hL S.A.𝔫 (S.op n).depth).layerBonds i (Nat.lt_succ_iff.1 i.2), Wz x i b.1 b.2 ∈ G.carrier → G.IsMoveOn {b} (Wz 0 i) (s / 3) (Wz x i) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    have h₁ : ContinuousAt (fun x : ℝ ↦ (Wz x i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 0 := ContinuousAt.comp_of_eq (g := fun z : ℂ ↦ (Wz z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (f := fun x : ℝ ↦ (x : ℂ)) (x := (0 : ℝ)) (hWan i _ b hb).continuousAt Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
    have h₂ : Wz ((0 : ℝ) : ℂ) i b.1 b.2 ∈ G.carrier := by
      obtain ⟨W, hW⟩ := hreal'.self_of_nhds
      rw [← hW, Data.toComplex_apply]
      exact SetLike.coe_mem _
    have h₃ := GaugeGroup.eventually_isMoveOn_singleton (G := G) (F := fun x : ℝ ↦ Wz x i) (x₀ := (0 : ℝ)) (b := b) h₁ h₂ (η := s / 3) (by positivity)
    rwa [Complex.ofReal_zero] at h₃
  filter_upwards [hreal', hnear] with x ⟨W, hW⟩ hx _ _ i hi b hb
  have hmove (j : ℕ) (hj : j ≤ C.k) : G.IsMoveOn ((hXs.stageLocalSeq S.A.hL S.A.𝔫 (S.op n).depth).layerBonds j hj) ((S.A.centre.label X).data.toComplex j) (2 * s) (W.toComplex j) := fun d hd ↦ by
    have h₁ : G.IsMoveOn {d} ((S.A.centre.label X).data.toComplex j) s (Wz 0 j) := by
      rw [hWz]
      exact (hcomp.last_move j hj).mono (singleton_subset_iff.2 hd) hts
    have h₂ : G.IsMoveOn {d} (Wz 0 j) (s / 3) (W.toComplex j) := by
      rw [hW]
      refine hx ⟨j, Nat.lt_succ_iff.2 hj⟩ d hd ?_
      rw [← hW, Data.toComplex_apply]
      exact SetLike.coe_mem _
    exact ((h₁.trans B.hG h₂ (by linarith only [hs₁])).mono subset_rfl (by linarith only)) d (mem_singleton_self d)
  have hcoordle (m : ℕ) (hm : (S.op n).oldOrder n + m < n) : ‖(S.A.centre.label X).coord.toForms m hm‖ ≤ 2 * s :=
    (hcomp.coord_le m hm).trans ((mul_le_mul_of_nonneg_left (hεm (S.old + m) n hm.le hnk) hCςK).trans (hsε.trans (by linarith only [hs₀])))
  have key := (hc K).2 ⟨hMc, hεc⟩ (S.minimiserSetting hMc) h𝔱 (hX := hXs) (hL := S.A.hL) (Z := S.A.centre.label X) (by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]; exact hcomp.regularCentre) (y := 2 * s) (by positivity) hd₁ hcoordle (W := W) hmove i b.1 b.2
  have hlab : (S.args x).labelData X = hXs.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v x).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v x).F.pairConfig n)) ((S.v x).f X).box ((S.v x).f X).old.toComplex)
      (((S.v x).f X).starForms S.ℓ X) 0 := dite_eq_left hX
  rw [S.pairLabelData_eq_labelData x hX hXY hi hb, hlab, hf x, ← hWz, ← hW, hcoord]
  exact key

end CoreLean.WilsonLoop

end
