module

public import CoreLean.WilsonLoop.Core.BoxActionCriticalLabel
public import CoreLean.WilsonLoop.Core.FarFieldFirstOrder
public import CoreLean.WilsonLoop.Core.LabelDataRealExists

/-!
# The first order of the action of the last stage — `prop:wilson-local-complex`, (B1)(ii)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii), at real data: at the configuration of the last stage with vanishing fields the first order
of the action on all the plaquettes of `X`, in a field `β` on `𝐁_0` far from the old region, is
exponentially small.  At the background `U^♮_0` of the box it vanishes (Claim A in the proof of
`prop:wilson-terms`), and the data of the two configurations agree away from the old region.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionFirstOrder_lastStage_le`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `prop:wilson-terms` (step (5b), Claim A),
  `lem:label-data-real`(i).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks _root_.CoreLean.GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

/-- The rows of a field with values in `𝔤` which vanishes off `𝐁_0` are those of its values on
`𝐁_0`. -/
theorem Label.IsSmallOld.lieRows_eq_boxFieldRows [CompactSpace G.carrier] [NeZero N]
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {hG : G.LieInput}
    {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace hG}
    (hβ : ∀ i (hi : i ≤ C.k) b, LieSpace.val (β i b) ≠ 0 → b ∈ hX.boxBonds hL i hi) :
    (hX.stageLocalSeq hL 𝔫 P.depth).lieRows hG β =
      hX.boxFieldRows hL 𝔫 fun i b ↦ LieSpace.val (β i b) := by
  rw [← hX.lieRows_boxLieField hL 𝔫 (hG := hG) fun _ _ _ _ ↦ LieSpace.val_mem _]
  funext c
  rw [DomainSeq.lieRows_apply, DomainSeq.lieRows_apply]
  obtain ⟨b, hb⟩ : ∃ b, b = (c.1.2.2, (hX.stageLocalSeq hL 𝔫 P.depth).lbondSite c) := ⟨_, rfl⟩
  rw [← hb]
  by_cases h : b ∈ hX.boxBonds hL c.scale c.2.1
  · exact (hX.val_boxLieField hL (B' := fun i b ↦ LieSpace.val (β i b)) h
      (LieSpace.val_mem _)).symm
  · rw [hX.boxLieField_of_notMem hL h, map_zero]
    exact by_contra fun h₀ ↦ h (hβ _ c.2.1 b h₀)

variable [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The first order of the action at the last stage** (Core, `prop:wilson-local-complex`, Step B,
(B1)(ii), at real averages): there are `δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only,
and for `M_c ≥ ϱ` there are `a₀ > 0` and `C₀ ≥ 0`; for the numbers of `prop:free-data` and
`prop:box-general` there is `0 < c₁₀' ≤ c₁₀`, and for `a_⋆ ≤ a₀` a number `c > 0`, all chosen before
the lattice, the label and the fields, with the following property.  Let `ε` satisfy
`eq:box-general-smallness` with `c₁₀'`, let the real fields `V`, `F` have the bounds of
`lem:label-data-real`, and let `M⁷ε ≤ c`, `δ'_n ≤ c`.  Then the data of the last stage at `V`, `F`
and `B' = 0` are data `W` with values in `G`, which are regular on the support `X ∩ W⁺` with the
constant `2a_⋆`; and for a field `β` with values in `𝔤`, `‖β‖ ≤ m`, which is `0` except at bonds of
`𝐁_0` of the distance of at least `½σ` from `W_h^{∼2}`, the first order in `β` of the action on the
plaquettes of `X ∩ W⁺` at the minimal configuration for `W` is at most `C₀T⁴Ne^{-δT} m/a_⋆`,
`T = LMR_{h+1}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionFirstOrder_lastStage_le (hL28 : 28 ≤ L)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ ∀ {c₉ B₈ c₁₀ C₁₄ : ℝ},
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      (C.M : ℝ) ^ 7 * ε ≤ c → P.δ' n ≤ c →
      ∀ (R : SignedPerm (Fin 4)) {V : GField G (C.cellNum n)} {F : Data G C.toScales},
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → ∃ W : Data G C.toScales,
      W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F.toComplex ∧
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W
        (2 * a) ∧
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m : ℝ}, 0 < m →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      (∀ i (hi : i ≤ C.k) b, LieSpace.val (β i b) ≠ 0 → b ∈ hX.boxBonds hL i hi ∧
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ‖(hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
          (ℓ.componentSupport X) W ((hX.localMinimiser hL 𝔫 P.depth W).extend 1)
          (Kd.Cd * (2 * a)) Kd.B₆ 1 ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₀ * (m / a) * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨δ, ϱ, hδ, Hfar⟩ := hS.exists_norm_actionFirstOrder_sub_le_of_far hK
  refine ⟨δ, ϱ, hδ, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨ε₀, C₀, hε₀, hC₀, Hfar⟩ := Hfar hMc hϱ
  have hCd' := Kd.Cd'_pos
  have ha₁ := K.a₁v_pos
  have hreg := regAvgSmallConst_pos G hr.pos K.L_pos
  refine ⟨min (min (ε₀ / 2) (K.a₁v / 2)) (min (K.a₁v / (2 * Kd.Cd')) (regAvgSmallConst G r L)),
    C₀ / 2, by positivity, by positivity, fun {c₉ B₈ c₁₀ C₁₄} hc hb ↦ ?_⟩
  obtain ⟨e₁, he₁, he₁', HA⟩ := hS.exists_fderiv_action_boxFieldRows_eq_zero hMc hc hb
  obtain ⟨e₂, C₂, he₂, -, -, Href⟩ :=
    hS.exists_lastStageReference_of_isRealFields hL28 hK hMc hc hb
  refine ⟨min e₁ e₂, by positivity, (min_le_left _ _).trans he₁', fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haε, haa₁⟩, haa₂, haa₃⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₂
  obtain ⟨c, hc₀, Href⟩ := Href a ha
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  refine ⟨min c (a / ((L : ℝ) ^ 2 * (K.B₃ * B₈) + 1)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsm hδ' R V F hF
  have hle₁ := min_le_left e₁ e₂
  have hle₂ := min_le_right e₁ e₂
  obtain ⟨hsm₁, hsm₂⟩ := le_min_iff.1 hsm
  rw [le_div_iff₀ (by positivity)] at hsm₂
  obtain ⟨W, hW, hWr⟩ := Href C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) hsm₁ (hδ'.trans (min_le_left _ _)) R V F 0 _ hF
  have hWa := hWr.isRegularData
  rw [hPa] at hWa
  refine ⟨W, hW, hWa, fun {β m} hm hβ hfar ↦ ?_⟩
  -- the regularity of the background of the box
  have hα : (C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ≤ a := by
    have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
    have h6 : (C.M : ℝ) ^ 6 * ε ≤ (C.M : ℝ) ^ 7 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
    have h7 : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
    have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (L : ℝ) ^ 2 * (K.B₃ * B₈))
    rw [h𝔫.L_eq]
    calc _ = (L : ℝ) ^ 2 * (K.B₃ * B₈) * ((C.M : ℝ) ^ 6 * ε) := by ring
      _ ≤ _ := by linarith
  have hαr : (C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ≤
      regAvgSmallConst G 𝔫.cubeTest.r C.L := by
    rw [h𝔫.r_eq]
    exact hα.trans (by rw [h𝔫.L_eq]; exact haa₃)
  have H₀ := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  -- the first order vanishes at the background of the box
  have hzero := ((HA C hL 𝔫 h𝔫 n ℓ P X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V
    hF.plaqSmallOn R ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1)
    (SupportField.restrict_extend _ _)
    (ℓ.boxGaugeAt P X 𝔫 ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1))
    fun x hx ↦ ℓ.boxGaugeAt_eq_one_of_notMem hx).2 (2 * a) (by linarith) (by linarith)).2
      (fun i b ↦ LieSpace.val (β i b)) fun _ _ _ _ ↦ LieSpace.val_mem _
  rw [← hX.lieRows_eq_boxFieldRows hL 𝔫 fun i hi b hb ↦ (hfar i hi b hb).1] at hzero
  have key := Hfar h𝔫 h𝔱 (hX := hX) (hL := hL) (ε := 2 * a) (by linarith) (by linarith)
    (V₁ := W) (V₂ := Data.averages 𝔫.cubeTest.hr (ℓ.boxReferenceField P X 𝔫 R _ V))
    (U₁ := (hX.localMinimiser hL 𝔫 P.depth W).extend 1) (U₂ := ℓ.boxReferenceField P X 𝔫 R _ V)
    hWa ((hWr.isRegularData_averages_of_Ω_subset H₀.two_mul_L_le H₀.hasCollar
      (ℓ.componentSupport_subset X)
      (hX.stageLocalSeq_depth_Ω_subset_freeSeq_Ω hL 𝔫) hαr).mono (by linarith))
    (fun i hi b hb hbW ↦ by
      by_cases hbB : b ∈ hX.boxBonds hL i hi
      · refine Subtype.ext ((hWr.eq_expU_mul i hi b hb hbB).trans ?_).symm
        rw [Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul]
      · exact (hWr.eq_averages i hi b hb hbB hbW).symm)
    (by
      rw [SupportField.restrict_extend]
      exact H₀.minimalOrbit.isMinimal_of_isCritical H₀.two_mul_L_le H₀.containsLayerBlocks
        (by linarith) ((by linarith : 2 * a ≤ K.a₁v).trans h𝔫.a₁v_eq.ge) hWa
        (Label.IsSmallOld.isCritical_localMinimiser h𝔫 (by linarith) hWa).1)
    (hWr.isMinimal_averages h𝔫 hαr (by linarith)) hm hβ hfar (w := 1) (fun _ ↦ by simp)
  have hzero' : (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
      (ℓ.componentSupport X)
      (Data.averages 𝔫.cubeTest.hr (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V))
      (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) (Kd.Cd * (2 * a)) Kd.B₆ 1
      ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β) = 0 := hzero
  rw [hzero', sub_zero] at key
  exact key.trans_eq (by ring)

end CoreLean.WilsonLoop
