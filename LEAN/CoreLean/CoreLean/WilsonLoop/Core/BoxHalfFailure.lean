module

public import CoreLean.WilsonLoop.Core.BoxHalfRegular
public import CoreLean.WilsonLoop.Core.LastTestsExists
public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction

/-!
# A failed test `χ_{h,1/2}` of the box

Core (`BALABAN_CORE.tex`), `prop:operation-failures`, step (h) of the proof: where the tests of the box before `χ_{h,1/2}` do not vanish and `χ_{h,1/2} < 1`, the configuration `U_{h,1/2}` has a plaquette larger than `½ε_h(a₀/a_h)²` near the old region, and so the
configuration of the last stage has one of at least `¼ε_h(a₀/a_h)²`, by the comparison near the old region in the proof of `prop:last-tests`.

* `Label.IsSmallOld.LastStageFields.isRegularData_boxHalfData`: the data `D_h` are regular.
* `HasSupportMovedMinimiser.exists_plaqDev_of_boxHalfFactor_lt_one`: the large plaquette.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}

/-- **The data `D_h` are regular where `χ' = 1`** (Core, `prop:operation-failures`, step (h) of the proof): with `ε₁ + 4(δ + ϑ)`, if the data of the last stage are regular with `ε₁`, for the data `W` in the gauge of the box and the numbers `δ`, `ϑ` of a reference field. -/
theorem LastStageFields.isRegularData_boxHalfData {α δ ϑ ε₁ : ℝ} {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {U₀ : GField G C.size}
    (h : hX.LastStageFields hL 𝔫 α δ ϑ B' (hX.stageLocalData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W)) U₀) (htest : hX.boxFluctuationTest hL R W₀ W = 1) (hε₁ : 0 ≤ ε₁)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 P.depth W) ε₁) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X (ℓ.boxGaugedData P.toOperationParams X R W₀ W)) (ε₁ + 4 * (δ + ϑ)) := by
  have hδϑ := add_nonneg h.δ_nonneg h.ϑ_nonneg
  refine hX.isRegularData_boxHalfData_of_norm_le hL 𝔫 hε₁ hδϑ ((hX.isRegularData_stageLocalData_boxGaugedData_iff hL W₀ W 𝔫.two_mul_L_le_mul_pow_eMc P.depth _).2 hreg) fun hh b hb hbQ ↦ ?_
  obtain ⟨g₁, g₂⟩ := Scales.mem_bondsWithin.1 hb
  have g₃ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbQ)
  have hbA := Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨Label.oldNbhd_mono (by norm_num : 2 ≤ 3) g₁, g₃.1⟩, mem_sdiff.2 ⟨Label.oldNbhd_mono (by norm_num : 2 ≤ 3) g₂, g₃.2⟩⟩
  obtain ⟨hl, hbB⟩ := hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 (hh := hh) hbA
  have hbX : b ∈ hX.stageDataBonds hL 𝔫 P.depth _ hh := mem_inter.2 ⟨hl, Scales.bondsWithin_mono (sdiff_subset.trans hX.oldNbhd_oldOrder_three_subset_unionSites) hbA⟩
  -- the data of the last stage are the data in the gauge of the box
  have e : (hX.stageLocalData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W) (P.oldOrder n) b.1 b.2 : GLN) = ℓ.boxGaugedData P.toOperationParams X R W₀ W (P.oldOrder n) b.1 b.2 := by
    rw [(hX.stageLocalData_boxGaugedData_eq hL htest (V := W n) (fun _ _ ↦ rfl) hh hbX).1 hbB]
    have e₁ : expU (Complex.I • ℓ.boxFluctuation P.toOperationParams X R W₀ W (P.oldOrder n) b) = ((ℓ.boxGaugedData P.toOperationParams X R W₀ W (P.oldOrder n) b.1 b.2 * (W₀ (P.oldOrder n) b.1 b.2)⁻¹ : G.carrier) : GLN) := Units.ext (by
      rw [expU_val]
      exact exp_I_smul_bondLog ((hX.boxFluctuationTest_eq_one_iff hL).1 htest _ hh b hbB).1)
    rw [e₁, ← Subgroup.coe_mul, inv_mul_cancel_right]
  have hu := (isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P.toOperationParams 3).sdiff (isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P.toOperationParams 1)
  have key := h.norm_data_sub_one_le (hh := hh) (C.bondCells_subset hh hu (Scales.mem_bondsWithin.1 hbA).1 (Scales.mem_bondsWithin.1 hbA).2)
  rw [e] at key
  exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hδϑ).2 key

end Label.IsSmallOld

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **A failed test `χ_{h,1/2}` gives a large plaquette of the last stage** (Core, `prop:operation-failures`, step (h) of the proof): let the data of the last stage be regular with `4L²δ̄_n`, let the background of the box be defined, `χ_{n,Λ} ≠ 0`, `χ' = 1`, and `χ_{h,1/2} < 1`. Then for small
couplings a plaquette `p` of the region of the test `f_{h,1/2}` has `(a_h/a₀)²|U^{(N)}_{n,X}(∂p) − 1| ≥ ¼ε_h`. -/
theorem HasSupportMovedMinimiser.exists_plaqDev_of_boxHalfFactor_lt_one (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd') (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ (a : AdmissibleConstants) (M : ℕ), 0 ≤ a.p₀ → ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), 𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
      ∀ (R : SignedPerm (Fin 4)) (W : Data G S.toScales),
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 P.depth W) (4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n) →
        ℓ.IsBoxTested P X 𝔫 (W n) → ℓ.IsBoxDefinedAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n) → hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W = 1 →
        ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W < 1 →
        ∃ p ∈ plaquettesIn (ℓ.boxHalfRegion P X), 1 / 4 * S.ε (P.oldOrder n) ≤ (S.spacing (P.oldOrder n) / S.spacing 0) ^ 2 * plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants (G := G) hr hG
  obtain ⟨a₀, s, ha₀, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd Q eMc
  have hB₃ := K.B₃_pos
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hCc := Q.Cc_nonneg
  have hδ₂ := Q.δ₂_pos
  obtain ⟨C₀, hC₀, hstage⟩ := hS.exists_lastStage_of_boxFluctuationTest_eq_one hL28 hK hMc hc hb
  refine ⟨a₀, ha₀, fun aStar haS haa a M hp₀ ↦ ?_⟩
  obtain ⟨c₁, hc₁, -, hstage⟩ := hstage aStar haS
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (1920 * (Q.Cc * (1 + C₀)) + 1280 * (Q.Cc * Cs * K.B₃)) := ⟨_, rfl⟩
  have hA' : 1920 * (Q.Cc * (1 + C₀)) + 1280 * (Q.Cc * Cs * K.B₃) ≤ A := by rw [hA]; linarith only
  have hA1 : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_right (by positivity)
  -- the number `c`
  obtain ⟨c, hc₀, h₁, h₂, h₃⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <| (eventually_const_mul_le_nhdsGT_zero 1 hc₁).and <| (eventually_const_mul_le_nhdsGT_zero (2 * (1 + C₀)) hs₀).and
    (eventually_const_mul_le_nhdsGT_zero (8 * (1 + C₀)) haS)).exists
  rw [one_mul] at h₁
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isLastTestsCouplings hp₀ (L := L) (M := M) (by omega) (zero_le_one.trans hA1) (by positivity : 0 < Q.δ₂ / 4) hc₀ haS
  obtain ⟨γ₂, hγ₂, G₂⟩ := (Filter.Eventually.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) (a.eventually_forall_ref (((tendsto_couplingThreshold (4 * (L : ℝ) ^ 2 * (a.cascadeCoeff L * a.A₀)) (a.p₀ + a.cascadeExponent L)).eventually (ge_mem_nhds (half_pos haS))).and
    (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hadm hSM hγ hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa hdep hδ' R W hreg hbox hdef htest hfail
  obtain ⟨g₁, g₂⟩ := le_min_iff.1 hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hhn := hX.oldOrder_lt
  have hεn := S.ε_pos n hn
  have hεh := S.ε_pos (P.oldOrder n) (hhn.le.trans hn)
  have hδ0 := P.δ'_pos n
  have hsm := G₁ hadm hSL hSM g₁ P hPa n hn hX.isActive hdep hδ'
  obtain ⟨hε₁a, hg0, hg1⟩ := G₂ hadm g₂ n hn
  subst hSL hSM hPa
  have hκ₀ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hLN : ((S.L : ℝ) ^ P.depth)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.L_pos))
  -- (K1)
  have hK1 : (S.M : ℝ) ^ 7 * S.ε n + P.δ' n ≤ c := (le_mul_of_one_le_left (by positivity) hA1).trans (hsm.K1.trans (min_le_right _ _))
  have hM7 : 0 ≤ (S.M : ℝ) ^ 7 * S.ε n := by positivity
  obtain ⟨hF, hlast⟩ := hstage S.toCubeSystem hL 𝔫 h𝔫 h𝔱 hκ₀ (hnum.κs_eq ▸ hκ) n ℓ P X hX rfl hsm.isBoxSmall.seven_le_R (S.ε n) hεn (hnum.ε_eq n le_rfl) (hsm.isBoxSmall.pow_sixteen_mul_ε_le.trans h₁)
    (hsm.isBoxSmall.pow_five_mul_R_mul_ε_le.trans h₁) (by linarith only [hK1, hM7, h₁]) R W _ hdef htest hbox rfl
  obtain ⟨ϖ, hϖ⟩ : ∃ x, x = P.δ' n + C₀ * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n) := ⟨_, rfl⟩
  have hϖ0 : 0 ≤ ϖ := hϖ ▸ by positivity
  have hϖc : ϖ ≤ (1 + C₀) * c := by
    have e₁ : (S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n ≤ (S.M : ℝ) ^ 7 * S.ε n := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hLN) hεn.le
    have e₂ := mul_le_mul_of_nonneg_left (e₁.trans (by linarith only [hK1, hδ0] : _ ≤ c)) hC₀
    rw [hϖ]
    linarith only [e₂, hK1, hM7]
  -- the data `D_h` are regular
  have hε₁ : 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n ≤ P.aStar / 2 := by
    rwa [a.cascadeThreshold_eq_couplingThreshold hg0 hg1, mul_couplingThreshold]
  have hε₁0 : 0 ≤ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n := mul_nonneg (by positivity) (a.cascadeThreshold_pos S.L_pos hg0 hg1).le
  have hDh := (hF.isRegularData_boxHalfData htest hε₁0 hreg).mono (ε₁' := P.aStar) (by rw [← hϖ]; linarith only [hε₁, hϖc, h₃])
  obtain ⟨-, hnear⟩ := hlast hDh
  rw [← hϖ] at hnear
  have hsm' := hsmall haS.le haa (α := K.B₃ * P.aStar) (δ := 2 * ϖ) (ϑ := 0) (by linarith only [mul_pos hB₃ haS]) (by linarith only [hϖc, h₂]) hs₀.le
  have ha₁ : P.aStar ≤ K.a₁v := by linarith only [hsm'.a_le, haS]
  -- a large plaquette of `U_{h,1/2}`
  obtain ⟨p, hp, hlt⟩ : ∃ p ∈ plaquettesIn (ℓ.boxHalfRegion P X), 1 / 2 * S.ε (P.oldOrder n) * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2 <
      plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W)).extend 1) p := by
    by_contra! hcon
    refine hfail.ne ((softChi_eq_one_iff hκ₀).2 ?_)
    have h1 := S.toCubeSystem.plaqTestValue_le_of_forall_plaqDev_le (P.oldOrder n) (α := 1 / 2 * S.ε (P.oldOrder n)) (by positivity) hcon
    rw [← Label.boxHalfTest_of_isBoxHalfRegular ((Label.isBoxHalfRegular_iff_of_aStar_le (ha₁.trans h𝔫.a₁v_eq.ge)).2 hDh)] at h1
    rw [hnum.ε_eq _ hhn.le]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    refine (mul_le_mul_right h1 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  refine ⟨p, hp, ?_⟩
  -- the comparison near the old region
  have key := (abs_le.1 (hnear.abs_plaqDev_sub_le h𝔫 h𝔱 hQ hs ha₁ hsm' (F := (hX.stageMinimiser hL 𝔫 P.depth _).extend 1) (SupportField.restrict_extend _ _) hp 1)).1
  have herr := mul_le_mul_of_nonneg_right (hsm.comparison_le hn hCc hC₀ hCs hB₃.le (by positivity : 0 ≤ Q.δ₂ / 4) hA' le_rfl hϖ le_rfl hhn.le) (sq_nonneg (S.spacing 0 / S.spacing (P.oldOrder n)))
  -- the gauge of the box
  have hregW : hX.IsStageRegular hL 𝔫 P.depth W := hreg.mono ((hε₁.trans (by linarith only [haS])).trans (ha₁.trans h𝔫.a₁v_eq.ge))
  have hgauge : plaqDev ((hX.stageMinimiser hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W)).extend 1) p = plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p := by
    rw [Label.boxGaugedData_def, Label.IsSmallOld.stageMinimiser_gauge (h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth).toMinimiserUniquenessHyp (fun _ ↦ hX.boxTreeGauge_centre hL _ W) hregW]
    exact plaqDev_extend_gauge_of_subset _ ((mem_plaquettesIn.1 hp).2.trans (hX.boxHalfRegion_subset_boxHalfSites.trans (inter_subset_inter hX.oldNbhd_oldOrder_three_subset_unionSites subset_rfl)))
  rw [hgauge] at key
  have h00 := S.spacing_pos 0
  have hh0 := S.spacing_pos (P.oldOrder n)
  have h4 : 1 / 4 * S.ε (P.oldOrder n) * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2 ≤ plaqDev ((hX.stageMinimiser hL 𝔫 P.depth W).extend 1) p := by
    have : 0 ≤ S.ε (P.oldOrder n) * (S.spacing 0 / S.spacing (P.oldOrder n)) ^ 2 := by positivity
    linarith only [key, herr, hlt, this]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  field_simp

end CoreLean.WilsonLoop
