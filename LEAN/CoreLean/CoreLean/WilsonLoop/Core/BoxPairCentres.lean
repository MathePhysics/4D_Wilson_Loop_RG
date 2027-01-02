module

public import CoreLean.WilsonLoop.Core.BoxCentreChange
public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.InterpolatedGauge
public import CoreLean.WilsonLoop.Core.PairBoxRealSlice

/-!
# The objects of a box at complex averages do not depend on the centre

Core, `def:box-pair`, with the remark after it: the background `V^r_Λ[𝐔]` and the reference field `V_0[𝐔]` of the box of a component are formed about a gauge field near the averages of `𝐔`. Two such gauge fields give the same objects.

* `HasSupportMovedMinimiser.exists_boxPair_eq_of_centres`: two centres near the same complex averages.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The objects of a box at complex averages do not depend on the centre** (Core, `def:box-pair`, the remark after it): there are `a > 0` and `c > 0`, chosen before the lattice, the label, and the fields, with the following property.
Let `V₁` and `V₂` be gauge fields whose plaquettes in the component `X` are at most `ε`, `M^{16}ε ≤ a`, `M⁵R_nε ≤ a`, `C₂₄M⁷ε ≤ c`, and let `W` be a move of both by at most `η`, `6η ≤ ε`, on the bonds of `T^{(n)}` in `X` with no end in the box.
Then the background `V^r_Λ[·]` at `W` is the same about `V₁` and about `V₂` on the bonds with an end in the box, and so is the reference field `V_0[·]` on the bonds of `𝐁_0`.
At a real field near both gauge fields the objects are those about this field (`exists_pairBoxConfig_move_eq`), and they are holomorphic. -/
theorem HasSupportMovedMinimiser.exists_boxPair_eq_of_centres (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ a → (C.M : ℝ) ^ 5 * C.R n * ε ≤ a → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      ∀ {V₁ V₂ : GField G (C.cellNum n)}, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V₁ → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V₂ →
      ∀ (R : SignedPerm (Fin 4)) {η : ℝ}, 0 ≤ η → 6 * η ≤ ε → ∀ {W : Config N (C.cellNum n)},
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V₁.toConfig η W →
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V₂.toConfig η W →
        (∀ b ∈ ℓ.treatedBoxBonds P X, ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V₁) W b.1 b.2 =
          ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V₂) W b.1 b.2) ∧
        ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V₁ W i b.1 b.2 = ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V₂ W i b.1 b.2 := by
  classical
  obtain ⟨a₁, c₁, ha₁, -, ha₁', hc₁, H₁⟩ := hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨a₂, ha₂, -, H₂⟩ := hS.exists_isBoxPairCentreAt_isBoxGaugeAt hL28 hK hMc hc hb
  refine ⟨min a₁ a₂, min (min c₁ c₁₄) (1 / 32), by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 hsm V₁ V₂ hV₁ hV₂ R η hη hηε W hW₁ hW₂
  simp only [le_min_iff] at h16 h5 hsm
  obtain ⟨⟨hs₁, hs₁₄⟩, hs₃₂⟩ := hsm
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hM : (1 : ℝ) ≤ C₂₄ * (C.M : ℝ) ^ 7 := one_le_mul_of_one_le_of_one_le hC₂₄ (one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')))
  have hε32 : ε ≤ 1 / 32 := (le_mul_of_one_le_left hε.le hM).trans hs₃₂
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin 4 × Site (C.cellNum n)), O = C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) := ⟨_, rfl⟩
  have hun : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  -- a centre at a real field near `V`
  have hreal {V : GField G (C.cellNum n)} (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V) {F : GField G (C.cellNum n)} (hF : G.IsMoveOn O V.toConfig ε F.toConfig) :
      ∃ V' : GField G (C.cellNum n), C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) V' ∧ (∀ b ∈ O, V'.toConfig b.1 b.2 = F.toConfig b.1 b.2) ∧
        (∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) F.toConfig b.1 b.2 =
          ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * ε) V') V'.toConfig b.1 b.2) ∧
        ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X), ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V F.toConfig i b.1 b.2 = ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ (5 * ε) V' V'.toConfig i b.1 b.2 := by
    rw [hO] at hF ⊢
    choose! B hB hBε hBF using hF
    have hBr : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), B b ∈ G.lie := fun b hb ↦
      GaugeGroup.mem_lie_of_expU_mem_unitaryGroup (hB b hb) ((hBε b hb).trans_lt (by linarith [Real.log_two_gt_d9])) (by
        have h₁ : expU (Complex.I • B b) = F.toConfig b.1 b.2 * (V.toConfig b.1 b.2)⁻¹ := by rw [hBF b hb, mul_inv_cancel_right]
        rw [h₁]
        exact G.unitary _ (G.carrier.mul_mem (F b.1 b.2).2 (G.carrier.inv_mem (V b.1 b.2).2)))
    obtain ⟨𝔠, h𝔠⟩ : ∃ 𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG, 𝔠 = fun b ↦ ⟨B b.1, hB b.1 b.2⟩ := ⟨_, rfl⟩
    have h𝔠r (b) : (𝔠 b : Mat) ∈ G.lie := by rw [h𝔠]; exact hBr b.1 b.2
    have h𝔠b (b) : ‖(𝔠 b : Mat)‖ ≤ ε := by rw [h𝔠]; exact hBε b.1 b.2
    have h𝔠n : ‖𝔠‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun b ↦ h𝔠b b
    obtain ⟨V', hV'c, hplaq, -, href⟩ := H₁ hL h𝔫 h𝔱 hX hε h16.1 h5.1 hs₁ hV R h𝔠n h𝔠r
    have hVF : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), V'.toConfig b.1 b.2 = F.toConfig b.1 b.2 := fun b hb ↦ by
      rw [hV'c, hBF b hb, Label.OuterCoordinates.move, moveC, extendLieC_apply_of_mem 𝔠 hb, h𝔠]
    obtain ⟨B', hB'⟩ : ∃ B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) → G.lie, B' = fun b ↦ ⟨𝔠 b, h𝔠r b⟩ := ⟨_, rfl⟩
    have hV' : V' = GField.vary _ B' 1 V := GField.toConfig_injective (hV'c.trans (hB' ▸ (𝔠.toConfig_vary h𝔠r V).symm))
    have hB₂ (c) : ‖(B' c : Mat)‖ ≤ 2 * ε := by
      rw [hB']
      exact (h𝔠b c).trans (by linarith)
    have hB₃ (c) : ‖(B' c : Mat)‖ < Real.log 2 := (hB₂ c).trans_lt (by linarith [Real.log_two_gt_d9])
    have hz := (H₂ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε hε (by linarith [h16.2]) (by linarith [h5.2]) V hV R).1
    have hz' := (H₂ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX (5 * ε) (by positivity) (by linarith [h16.2]) (by linarith [h5.2]) V' hplaq R).1
    have hbg := (hz.boxPairBackground_eq_of_vary hz' hB₂ hB₃ hV').trans hz'.boxPairBackground_eq.symm
    refine ⟨V', hplaq, hVF, fun b hb ↦ ?_, fun i hi b hb ↦ ?_⟩
    · exact (CubeTestParams.boxPairBackground_apply_congr (fun c hc ↦ (hVF c hc).symm) hb).trans (congrFun₂ hbg b.1 b.2)
    · refine (CubeTestParams.boxPairReference_apply_congr hun (W' := V'.toConfig) (fun c hc ↦ (hVF c hc).symm) hb).trans ?_
      rw [← hV'c] at href
      exact congrFun₂ (congrFun href i) b.1 b.2
  -- the two centres at one real field
  have hcomp {F : GField G (C.cellNum n)} (hF₁ : G.IsMoveOn O V₁.toConfig ε F.toConfig) (hF₂ : G.IsMoveOn O V₂.toConfig ε F.toConfig) :
      (∀ b ∈ ℓ.treatedBoxBonds P X, ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V₁) F.toConfig b.1 b.2 =
          ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V₂) F.toConfig b.1 b.2) ∧
        ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V₁ F.toConfig i b.1 b.2 = ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V₂ F.toConfig i b.1 b.2 := by
    obtain ⟨F₁, hp₁, hO₁, hb₁, hr₁⟩ := hreal hV₁ hF₁
    obtain ⟨F₂, hp₂, hO₂, hb₂, hr₂⟩ := hreal hV₂ hF₂
    obtain ⟨hz₁, hu₁⟩ := H₂ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX (5 * ε) (by positivity) (by linarith [h16.2]) (by linarith [h5.2]) F₁ hp₁ R
    obtain ⟨hz₂, hu₂⟩ := H₂ C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX (5 * ε) (by positivity) (by linarith [h16.2]) (by linarith [h5.2]) F₂ hp₂ R
    rw [hO] at hO₁ hO₂
    have h₁₂ : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), F₂.toConfig b.1 b.2 = F₁.toConfig b.1 b.2 := fun b hb ↦ (hO₂ b hb).trans (hO₁ b hb).symm
    have H : ℓ.AreBoxCentres P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * ε) F₁) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * ε) F₂) :=
      ⟨⟨_, hz₁⟩, ⟨_, hz₂⟩, hu₁, hu₂, ⟨hz₁.hasFreeCriticalOrbit.hasBoxBackground_of_isFreeDataRegion hz₁.isFreeDataRegion _, hz₁.isFreeDefined⟩, fun b hb ↦ Subtype.ext (h₁₂ b hb)⟩
    refine ⟨fun b hb ↦ ?_, fun i hi b hb ↦ ?_⟩
    · have hbX := hX.treatedBoxBonds_subset_bondsWithin hb
      exact (hb₁ b hbX).trans ((H.boxPairBackgroundAt_eq hX (fun _ _ ↦ rfl) h₁₂ hb).symm.trans (hb₂ b hbX).symm)
    · have hbX := (hX.le_and_mem_bondsWithin_of_mem hL (R := R) (Or.inr hb)).2
      exact (hr₁ i hi b hbX).trans ((H.boxPairReferenceAt_eq_of_mem hX (fun _ _ ↦ rfl) h₁₂ hL (Or.inr hb)).symm.trans (hr₂ i hi b hbX).symm)
  -- the family of the moves of `V₁`
  rw [← hO] at hW₁ hW₂
  obtain ⟨Wf, hWf⟩ : ∃ Wf : (O → Mat) → Config N (C.cellNum n), Wf = fun v μ y ↦ if h : (μ, y) ∈ O then expU (Complex.I • v ⟨(μ, y), h⟩) * V₁.toConfig μ y else V₁.toConfig μ y := ⟨_, rfl⟩
  have hWan (v : O → Mat) (b : Fin 4 × Site (C.cellNum n)) : AnalyticAt ℂ (fun v ↦ (Wf v b.1 b.2 : Mat)) v := by
    by_cases h : (b.1, b.2) ∈ O
    · simp only [hWf, dite_eq_left h, Units.val_mul, expU_val]
      exact ((NormedSpace.exp_analytic _).comp_of_eq ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : O ↦ Mat) ⟨(b.1, b.2), h⟩).analyticAt v).fun_const_smul rfl).fun_mul analyticAt_const
    · simp only [hWf, dite_eq_right h]
      exact analyticAt_const
  have hWmove {v : O → Mat} (hv : v ∈ rowPolydiscC G O η) : G.IsMoveOn O V₁.toConfig η (Wf v) := fun b hb ↦
    ⟨v ⟨b, hb⟩, hv.1 _, (norm_le_pi_norm v _).trans hv.2, by rw [hWf]; exact dite_eq_left hb⟩
  have hback : G.IsMoveOn O W η V₁.toConfig := fun b hb ↦ by
    obtain ⟨B, hB, hBη, e₁⟩ := hW₁ b hb
    refine ⟨-B, (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).neg_mem ((G.mem_lieCSubmodule hG).2 hB)), (norm_neg B).trans_le hBη, ?_⟩
    rw [e₁, expU_I_smul_neg, inv_mul_cancel_left]
  have hm₁ {v : O → Mat} (hv : v ∈ rowPolydiscC G O η) : G.IsMoveOn O V₁.toConfig ε (Wf v) := (hWmove hv).mono subset_rfl (by linarith)
  have hm₂ {v : O → Mat} (hv : v ∈ rowPolydiscC G O η) : G.IsMoveOn O V₂.toConfig ε (Wf v) :=
    (((hW₂.trans hG hback (by linarith)).trans hG (hWmove hv) (by linarith)).mono subset_rfl (by linarith))
  choose! B hB hBη hBW using hW₁
  obtain ⟨v, hv⟩ : ∃ v : O → Mat, v = fun b ↦ B b.1 := ⟨_, rfl⟩
  have hvP : v ∈ rowPolydiscC G O η := ⟨fun b ↦ by rw [hv]; exact hB b.1 b.2, (pi_norm_le_iff_of_nonneg hη).2 fun b ↦ by rw [hv]; exact hBη b.1 b.2⟩
  have hWv : ∀ b ∈ O, W b.1 b.2 = Wf v b.1 b.2 := fun b hb ↦ by
    rw [hBW b hb, hWf, hv]
    simp only [dite_eq_left (show (b.1, b.2) ∈ O from hb)]
  have hp {V : GField G (C.cellNum n)} (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V) {v : O → Mat} (hm : G.IsMoveOn O V.toConfig ε (Wf v)) :
      hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (Wf v) (C₂₄ * (C.M : ℝ) ^ 7 * ε) :=
    hbox C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε hε (by linarith [h16.1]) (by linarith [h5.1]) hs₁₄ V hV R (Wf v) (hO ▸ hm)
  have hvreal {v : O → Mat} (hv : v ∈ rowPolydisc G O η) : ∃ F : GField G (C.cellNum n), F.toConfig = Wf v := by
    refine ⟨fun μ y ↦ ⟨Wf v μ y, ?_⟩, rfl⟩
    by_cases h : (μ, y) ∈ O
    · rw [hWf]
      simp only [dite_eq_left h]
      exact G.carrier.mul_mem (RetainedSmallField.expU_mem_of_lie (hv.1 _)) (V₁ μ y).2
    · rw [hWf]
      simp only [dite_eq_right h]
      exact (V₁ μ y).2
  refine ⟨fun b hb ↦ ?_, fun i hi b hb ↦ ?_⟩
  · have hbX := hX.treatedBoxBonds_subset_bondsWithin hb
    refine (CubeTestParams.boxPairBackground_apply_congr (W := W) (W' := Wf v) (fun c hc ↦ hWv c (hO ▸ hc)) hbX).trans (.trans ?_ (CubeTestParams.boxPairBackground_apply_congr (W := W) (W' := Wf v) (fun c hc ↦ hWv c (hO ▸ hc)) hbX).symm)
    refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun v hv ↦ (hp hV₁ (hm₁ hv)).isBoxPairDefined.toIsBoxFieldDefined.analyticAt_boxPairBackground (fun c _ ↦ hWan v c) hbX)
      (fun v hv ↦ (hp hV₂ (hm₂ hv)).isBoxPairDefined.toIsBoxFieldDefined.analyticAt_boxPairBackground (fun c _ ↦ hWan v c) hbX) (fun v hv ↦ ?_) hvP)
    have hvC := rowPolydisc_subset_rowPolydiscC hv
    obtain ⟨F, hF⟩ := hvreal hv
    have h := (hcomp (F := F) (hF ▸ hm₁ hvC) (hF ▸ hm₂ hvC)).1 b hb
    rw [hF] at h
    exact congrArg Units.val h
  · obtain ⟨hin, hbX⟩ := hX.le_and_mem_bondsWithin_of_mem hL (R := R) (Or.inr hb)
    refine (CubeTestParams.boxPairReference_apply_congr hun (W := W) (W' := Wf v) (fun c hc ↦ hWv c (hO ▸ hc)) hbX).trans (.trans ?_ (CubeTestParams.boxPairReference_apply_congr hun (W := W) (W' := Wf v) (fun c hc ↦ hWv c (hO ▸ hc)) hbX).symm)
    refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun v hv ↦ (hp hV₁ (hm₁ hv)).isBoxPairDefined.analyticAt_boxPairReference (fun c _ ↦ hWan v c) hi hin hbX fun hlt ↦ (hp hV₁ (hm₁ hv)).isAverageDefined i hi hlt b hb)
      (fun v hv ↦ (hp hV₂ (hm₂ hv)).isBoxPairDefined.analyticAt_boxPairReference (fun c _ ↦ hWan v c) hi hin hbX fun hlt ↦ (hp hV₂ (hm₂ hv)).isAverageDefined i hi hlt b hb) (fun v hv ↦ ?_) hvP)
    have hvC := rowPolydisc_subset_rowPolydiscC hv
    obtain ⟨F, hF⟩ := hvreal hv
    have h := (hcomp (F := F) (hF ▸ hm₁ hvC) (hF ▸ hm₂ hvC)).2 i hi b hb
    rw [hF] at h
    exact congrArg Units.val h

end CoreLean.WilsonLoop

end
