module

public import CoreLean.WilsonLoop.Core.LabelDataComplexFamily
public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.LabelDataOrdersCentre
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.LumpedActionReal

/-!
# The analytic family at fixed real box and stage coordinates

## Main statements

* `HasSupportMovedMinimiser.exists_isBoundedAnalyticStageFamily` supplies the stage families
  used in `Label.IsSmallOld.norm_sum_pairStage_sub_le` on a common ball of outer exponents.
* `HasSupportMovedMinimiser.exists_norm_sum_pairStage_sub_le` is Core `cor:label-data-orders`(iii)
  at a real pair.

## References

Core `lem:label-data-real`, `lem:label-data-complex` and `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset Metric Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {eMc : ℕ}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The stages of the label at fixed real coordinates** (Core, `cor:label-data-orders`(iii)).
Choose `K_⋄`, the upper bound on `a_⋆` and the decay rate before `a_⋆`. For each sufficiently
small real pair, `lem:label-data-real` gives a regular centre and the plaquette estimate at
stage `m + 1`. It yields both centre bounds at stage `m`. Varying only the outer exponents,
`lem:label-data-complex` then gives holomorphy and the move bound `b_m` on the ball of radius
`r_⋄`, simultaneously for all stages. `lem:two-minimisers`(ii) enters `lem:label-data-real` as the
hypothesis `hQ`. -/
theorem HasSupportMovedMinimiser.exists_isBoundedAnalyticStageFamily
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc a₀ δ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (Ar : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F Br Ar →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br
              F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε →
          Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ m : Fin P.depth, hX.IsBoundedAnalyticStageFamily hL 𝔫 Z Ar
            (fun u : ℓ.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG ↦
              hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (u.move V) Br F.toComplex)
            rc (Kc ^ (P.depth + 1 - m.val) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)) m := by
  obtain ⟨a₀, δ, CX, ha₀, hδ, hCX, hreal⟩ := hS.exists_realLabelData hK hMc hc hb hQ
  obtain ⟨Kc, Cgm, c₀, hKc, -, hc₀, hcomplex⟩ :=
    hS.exists_labelData_complex_analytic hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨d, hd, hcentre⟩ := Label.IsSmallOld.exists_isGaugeFixingCentre_isRealNearTrivial hr hG L
  have hC₀ : 0 < C₂₄ := zero_lt_one.trans_le hC₂₄
  have hCX₀ : 0 < CX := zero_lt_one.trans_le hCX
  have := K.a₁v_pos
  refine ⟨Kc, min a₀ (min c₀ K.a₁v / 2), δ, hKc, by positivity, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, hreal⟩ := hreal a ha (haa.trans (min_le_left _ _))
  have ha' : 2 * a ≤ min c₀ K.a₁v := by linarith [haa.trans (min_le_right _ _)]
  obtain ⟨c, hc', hcomplex⟩ := hcomplex a ha (ha'.trans (min_le_left _ _))
  refine ⟨min c₁ c₁₀', min (min cX (min c₀ (c₀ / C₂₄))) (min d (d / CX)), c, by positivity,
    (min_le_left _ _).trans hc₁le, min_le_right _ _, by positivity, hc', ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F Br Ar hF
  simp only [le_min_iff] at hsize
  obtain ⟨⟨hsX, hs₀, hs₂₄⟩, hsd, hst⟩ := hsize
  obtain ⟨-, hδn, hδj⟩ := Label.le_of_labelDataSize_le hε.le hs₀
  have hM₇ := (Label.le_of_labelDataSize_le hε.le hs₂₄).1
  rw [le_div_iff₀' hC₀, ← mul_assoc] at hM₇
  obtain ⟨W, hW, hreg⟩ := hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_left c₁ c₁₀'])) (h5.trans (by linarith [min_le_left c₁ c₁₀']))
    hsX R V F Br Ar hF
  subst hPa
  obtain ⟨Z, hZW, rfl, hZ⟩ := hX.exists_isRegularCentre hL 𝔫 Kd fun m hm ↦ (hreg m hm).1
  subst hZW
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  refine ⟨Z, hW, rfl, hZ, fun rc hrc hrcε hb₀ m ↦ ?_⟩
  have hm := hX.isActive.oldOrder_add_lt m.2
  have hm' : P.oldOrder n + (m.val + 1) ≤ n := hm
  have ht₀ : 0 ≤ CX * Label.labelDataSize C P n δ ε :=
    mul_nonneg hCX₀.le ((P.δ'_pos n).le.trans
      (Label.le_of_labelDataSize_le hε.le (le_refl (Label.labelDataSize C P n δ ε))).2.1)
  have hpl : ∀ p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X),
      (plaqDev (Z.field (m.val + 1)) p : ℝ) ≤ CX * Label.labelDataSize C P n δ ε *
        (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 (m.val + 1)).plaqMinLayer p)) ^ 2 := by
    intro p hp
    rw [hZ.plaqDev_field_eq hm' (plaquettesIn_mono hX.oldFarSites_subset_componentSupport hp)]
    refine ((hreg _ hm').2 p hp).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Label.labelDataSizeFrom_le _) hCX₀.le) (sq_nonneg _)
  obtain ⟨hg, hn⟩ := hcentre h𝔫 h𝔱 (by positivity) (ha'.trans (min_le_right _ _)) hZ hm ht₀
    ((le_div_iff₀' hCX₀).1 hst) (hF.norm_coord_le _ hm)
    ((Label.le_of_labelDataSize_le hε.le hsd).2.2 _ (Nat.le_add_right _ _) hm) hpl
  have hfun := hcomplex C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε rc
    hrc hrcε (h16.trans (by linarith [min_le_right c₁ c₁₀']))
    (h5.trans (by linarith [min_le_right c₁ c₁₀'])) hM₇ V hF.plaqSmallOn R F.toComplex Br
    (fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans hδn⟩) Z hW hZ
    (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)) hb₀
    (fun u : ℓ.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG ↦ u.move V)
    (fun _ ↦ Br) (fun _ ↦ Z.coord.toForms)
  have hnear (u : ℓ.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (hu : u ∈ ball 0 rc) :
      hX.IsNearRealFields hL V Br Z.coord rc (u.move V) Br Z.coord.toForms := by
    refine ⟨fun b _ ↦ ⟨_, extendLieC_mem_lieC u b, (norm_le_pi_norm _ b).trans
      ((norm_extendLieC_le u).trans (mem_ball_zero_iff.mp hu).le), rfl⟩,
      fun i hi b hb ↦ ⟨G.lie_subset_lieC (hF.box i hi b hb).1, by simpa using hrc.le⟩,
      fun _ _ _ _ ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _), fun _ _ ↦ by simpa using hrc.le⟩
  have hall := fun u hu ↦ hfun u (hnear u hu)
    (fun b _ ↦ Label.OuterCoordinates.analyticAt_move analyticAt_id V b)
    (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const)
  exact ⟨hg, hn, fun u hu ↦ (hall u hu).1,
    fun u hu ↦ ((hall u hu).2 m.val m.2.le).1.isStageDataMove hm,
    fun u hu ↦ ((hall u hu).2 m.val m.2.le).2.1 _ (hm.trans_le ℓ.ord_le).le⟩

/-- **Core `cor:label-data-orders`(iii) at a real pair.** At real fields of the component
(`Label.IsSmallOld.IsRealFields`), the terms of `𝖦_X` other than the constants
(`Label.IsSmallOld.pairStageSum`) change between the data `V` and `e^{i𝔠}V`, `‖𝔠‖_∞ ≤ ρ_c ≤ r_⋄/4`,
by at most a number depending on `L` and `G` times `(L M R_n)⁴ N (g_n⁻² δ'_n² + 1) ρ_c/r_⋄`. The
couplings and the thresholds of the stages are those of an admissible system `s`, and `N` is a depth
of `def:admissible`(iii). The numbers are chosen as in `exists_isBoundedAnalyticStageFamily`, `c_X`
and `c` also small enough for the radii of the gauge fixing and the Jacobian.
`lem:two-minimisers`(ii) is the hypothesis `hQ`. -/
theorem HasSupportMovedMinimiser.exists_norm_sum_pairStage_sub_le
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc a₀ δ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (s : StepNumbers) (T : ThresholdData) (N₀ : ℕ), s.IsAdmissible T C →
      T.stageLogThreshold ≤ logInv T.γ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      s.IsDepth T C n N₀ P.depth →
      (∀ j, P.oldOrder n ≤ j → j < n → 𝔫.g j = s.g j ∧ P.δ' j = s.δ' T j) →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (Ar : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F Br Ar →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        Z.data.toComplex =
          hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε →
          Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ (ρ : ℝ) (u : ℓ.OuterCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
          ‖u‖ ≤ ρ → ρ ≤ rc / 4 →
          ‖hX.pairStageSum hL 𝔫 Z Ar
                (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (u.move V) Br F.toComplex) -
              hX.pairStageSum hL 𝔫 Z Ar
                (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br F.toComplex)‖ ≤
            100 ^ 4 * (8 * (16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) +
              24 * (8 / blockTransportRadius C.L) ^ 2 * (C.L : ℝ) ^ 4) *
              ((C.L : ℝ) * C.M * C.R n) ^ 4 * P.depth *
                ((s.g n ^ 2)⁻¹ * s.δ' T n ^ 2 + 1) * ρ / rc := by
  obtain ⟨Kc, a₀, δ, hKc, ha₀, hδ, H⟩ :=
    hS.exists_isBoundedAnalyticStageFamily hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, a₀, δ, hKc, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, c, hc₁, hc₁le, hc₁le', hcX, hc₀, H⟩ := H a ha haa
  rcases Nat.eq_zero_or_pos L with hL₀ | hL₀
  · exact ⟨c₁, cX, c, hc₁, hc₁le, hc₁le', hcX, hc₀,
      fun C _ _ h𝔫 ↦ absurd (h𝔫.L_eq.trans hL₀) C.L_pos.ne'⟩
  have hbt := blockTransportRadius_pos L
  have hgap := sub_pos.2 (unitNearRadius_lt_jacobianHoloRadius hr.pos hL₀)
  refine ⟨c₁, min cX (blockTransportRadius L / 256), min c (min (blockTransportRadius L / 16)
    ((jacobianHoloRadius r L - unitNearRadius r L) / 2)), hc₁, hc₁le, hc₁le', by positivity,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 s T N₀ hs hγ n ℓ P X hX hPa hk hnum ε hε h16 h5 hsize R V F Br Ar hF
  obtain ⟨hsX, hsδ⟩ := le_min_iff.1 hsize
  obtain ⟨Z, hZ, hZc, hreg, hfam⟩ :=
    H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsX R V F Br Ar hF
  refine ⟨Z, hZ, hZc, hreg, fun rc hrc hrcε hsm ρ u hu hρ ↦ ?_⟩
  obtain ⟨hsm₀, hsm₁, hsm₂⟩ := by simpa only [le_min_iff] using hsm
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hC₀ : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hx : 0 ≤ (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc :=
    mul_nonneg (add_nonneg zero_le_one (by positivity)) hrc.le
  have hle (m : ℕ) : Kc ^ (P.depth + 1 - m) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hx
  have key := Label.IsSmallOld.norm_sum_pairStage_sub_le hs hγ hk (fun j hj hjn ↦ (hnum j hj hjn).1)
    hrc (fun m _ ↦ (hle m).trans hsm₁) (fun m _ ↦ by linarith [hle m])
    (fun m hm ↦ (hF.norm_coord_le m hm).trans_eq (hnum _ (Nat.le_add_right _ _) hm).2)
    (fun j hj hjn ↦ (hnum j hj hjn).2 ▸ (Label.le_of_labelDataSize_le hε.le hsδ).2.2 j hj hjn)
    (hfam rc hrc hrcε hsm₀) hu hρ
  simpa only [Label.OuterCoordinates.move_zero] using key

end CoreLean.WilsonLoop
