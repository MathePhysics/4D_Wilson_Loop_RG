module

public import CoreLean.WilsonLoop.Core.ChainHaarBlock
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.StageComponentIntegralMass

/-!
# The integral of a small and old component over the outer variables, the stages, and the old region

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (4), with `def:component-measure` and `lem:component-cost`: the measure of a small and old component `X` in the coordinates of the stages is the product of the measure of these
coordinates, of the measures of the outer variables `A'_j`, `h ≤ j < n`, and of that of the old region, the field `V_h` on its Haar distributed bonds and the fields of `Z_h ∩ X`. So the integral of the Gaussian weight of the outer variables times a
function `q` of the old region is at most the mass of the coordinates of the stages times the Gaussian integrals times the integral of `q`.

* `Label.outerGauss_congr_component`: the weight reads the outer variables of the component only.
* `StepFrame.UntreatedChain.exists_stageHaarBlock`: the block of the data of the stages, and the integral over its other variables.
* `MinimiserConstants.IsStageNumbers.lintegral_dens_mul_le`: the integral over the coordinates of the stages of a function of the other variables of the block.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace Label

variable {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {γ : ℝ}

omit [NeZero N] in
/-- The weight of the outer variables reads the fluctuation fields on the bonds `𝖡^out_X` of the steps only. -/
theorem outerGauss_congr_component {h j : ℕ} {F F' : ScaleForms N C.size}
    (hF : ∀ m (hm : m < n), h ≤ m → m < j → ∀ e ∈ ℓ.componentOuterBonds X m hm, F (m + 1) e.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre e.2) = F' (m + 1) e.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre e.2)) :
    ℓ.outerGauss X γ h j F = ℓ.outerGauss X γ h j F' := by
  refine prod_congr rfl fun m _ ↦ ?_
  split_ifs with h1
  · rw [outerSquareSum, outerSquareSum, sum_congr rfl fun e he ↦ congrArg hs2 (hF m m.2 h1.1 h1.2 e he)]
  · rfl

end Label

/-! ### The block of the data of the stages -/

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {n : ℕ} {P : OperationParams} {t₀ : FormedTerm C G (P.oldOrder n)} {t : FormedTerm C G n} {b : t.1.Field → t₀.1.Field}

/-- **The variables of a small and old component other than the data of the stages** (Core, `def:component-measure`, the proof of `lem:second-class-factor`, step (4)): the component has a block on the data of the stages, in local form on the layers. For a
nonnegative function `q` of the field `V_h` on the Haar distributed bonds of the old region and of the fields of `Z_h ∩ X`, the Gaussian weight of the outer variables times `q` has a majorant which is a function of the other variables of the block, whose
integral is at most the least constant of `q` times the numbers `κ_m` which bound the Gaussian integrals. -/
theorem exists_stageHaarBlock {X : t.1.label.largeComponents} (hc : Φ.UntreatedChain hL K ((C.pi n t.1.label.ord_le).unionSites X.1) t₀ t b) (hX : t.1.label.IsSmallOld P X.1) (hℓ : t.1.label.IsolatedRelics)
    (hf₀ : t₀.2.StateLocal) (hA : t.1.label.ExtendsIn t₀.1.label ((C.pi n t.1.label.ord_le).unionSites X.1)) {γ : ℝ} (hγ : 0 < γ) {κ : ℕ → ℝ≥0∞}
    (hκ : ∀ m, P.oldOrder n ≤ m → m < n → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = t.1.label.Z (P.oldOrder n) ∩ (C.pi n t.1.label.ord_le).unionSites X.1) (Q₀ : ROperationParams) (x₀ : t.1.Field) :
    ∃ B : t.2.HaarBlock X (t.1.label.stageHaarIndex P X.1) (t.1.label.stageHaarBond P X.1), B.IsLocalOn (t.1.label.componentLayerBonds X.1) ∧
      ∀ q : (t.1.label.oldHaarBonds P X.1 → G.carrier) → t₀.2.Φ Y₀ → ℝ≥0∞, ∃ H : B.factor.Rest → ℝ≥0∞, Measurable H ∧
        (∀ x, t.1.label.outerGauss X.1 γ (P.oldOrder n) n (t.1.fluct x) * q (fun e ↦ (t₀.2.split (b x)).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ((t₀.2.split (b x)).2 Y₀) ≤
          H (B.factor.equiv ((t.2.split x).2 X)).2) ∧
        ∫⁻ r, H r ∂B.factor.restMeasure ≤
          (∏ m ∈ Ico (P.oldOrder n) n, κ m) * leastMass t₀.2 Q₀ Y₀ fun x ψ ↦ q (fun e ↦ (t₀.2.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ψ := by
  have hhn := hX.oldOrder_lt
  have hXZ : (C.pi n t.1.label.ord_le).unionSites X.1 = t.1.label.Z n ∩ (C.pi n t.1.label.ord_le).unionSites X.1 := (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents X.2)).symm
  obtain ⟨κ', _, bond, B, hb, hcov, hl, hrest⟩ := hc.exists_haarBlock hX rfl le_rfl le_rfl (.refl _ _) X hXZ Y₀ hY₀
  have hrange : ∀ k : t.1.label.stageHaarIndex P X.1, ∃ k', bond k' = t.1.label.stageHaarBond P X.1 k := fun k ↦ hcov _ (hX.stageHaarComponentBond hℓ k).2 (mem_Ico.1 k.1.2).1
  choose e he using hrange
  have hinj : Function.Injective e := fun k k' h ↦ Label.stageHaarBond_injective ((he k).symm.trans ((congrArg bond h).trans (he k')))
  refine ⟨B.comap e hinj he, hl.comap e hinj he, fun q ↦ ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = B.comap e hinj he := ⟨_, rfl⟩
  rw [← hB']
  -- the function under the integral
  obtain ⟨q', hq'⟩ : ∃ q' : t₀.1.Field → ℝ≥0∞, q' = fun z ↦ q (fun e ↦ (t₀.2.split z).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ((t₀.2.split z).2 Y₀) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : t.1.Field → ℝ≥0∞, D = fun x ↦ t.1.label.outerGauss X.1 γ (P.oldOrder n) n (t.1.fluct x) * q' (b x) := ⟨_, rfl⟩
  -- it reads the other variables of the block
  have hkey : ∀ x y, (B'.factor.equiv ((t.2.split x).2 X)).2 = (B'.factor.equiv ((t.2.split y).2 X)).2 → D x = D y := fun x y hxy ↦ by
    rw [hB'] at hxy
    have h4 := congrArg Prod.snd hxy
    have h5 := congrArg Prod.fst hxy
    obtain ⟨h6, h7⟩ := hrest x y h4
    have h8 : ∀ d : t.1.label.oldHaarBonds P X.1, (t₀.2.split (b x)).1 ⟨d.1, hX.oldHaarBonds_subset_haarBonds hA d.2⟩ = (t₀.2.split (b y)).1 ⟨d.1, hX.oldHaarBonds_subset_haarBonds hA d.2⟩ := fun d ↦ by
      have hd1 : d.1 ∈ C.bondsMeeting (P.oldOrder n) (t.1.label.oldOrder_le_k P) (t.1.label.oldNbhd X.1 (P.oldOrder n) 1) := Scales.bondsMeeting_mono inter_subset_right (mem_sdiff.1 d.2).1
      have hd2 := Label.bondsMeeting_oldNbhd_subset_bondsWithin (t.1.label.oldOrder_le_k P) (Nat.le_succ _) 1 hd1
      have hd3 := Scales.mem_bondsWithin.1 hd2
      have hW : t.1.label.oldNbhd X.1 (P.oldOrder n) 2 ⊆ (C.pi n t.1.label.ord_le).unionSites X.1 := hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num)
      rcases hc.split_fst_eq hf₀ hX rfl le_rfl le_rfl (.refl _ _) X hXZ ⟨d.1, hX.oldHaarBonds_subset_haarBonds hA d.2⟩ (Scales.mem_bondsWithin.2 ⟨hW hd3.1, hW hd3.2⟩) with ⟨h9, h10, -⟩ | h9
      swap
      · exact h9 x y
      obtain ⟨k, hk⟩ := hcov _ (h10 hhn) le_rfl
      rw [h9 x, h9 y, ← hk, B.data_eq, B.data_eq]
      refine congrFun h5 ⟨k, ?_⟩
      rintro ⟨k', rfl⟩
      -- the bonds of the stages do not meet `W_h^{∼1}`
      rw [he k'] at hk
      obtain ⟨⟨i, hi⟩, d', hd'⟩ := k'
      obtain ⟨h11, h12⟩ := Sigma.mk.inj_iff.1 hk
      dsimp only at h11
      subst h11
      obtain rfl := eq_of_heq h12
      have h13 := (mem_sdiff.1 (mem_inter.1 hd').1).1
      have h14 : ∀ x ∈ t.1.label.oldNbhd X.1 (P.oldOrder n) 2, x ∉ t.1.label.stageDomain P X.1 (P.oldOrder n) := fun x hx hxD ↦ by
        have h15 := (Label.mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) (mem_inter.1 hxD).1).1 (mem_sdiff.1 (mem_inter.1 hxD).2).1
        rw [hX.reducedRegion_oldOrder_add_one] at h15
        exact h15 (Label.oldNbhd_mono (by norm_num) hx)
      exact (Scales.mem_bondsMeeting.1 h13).elim (h14 _ hd3.1) (h14 _ hd3.2)
    rw [hD]
    dsimp only
    rw [Label.outerGauss_congr_component (F' := t.1.fluct y) fun m hm h1 h2 ↦ h7 m hm h1 h2, hq']
    dsimp only
    rw [h6, funext h8]
  -- the bound of the integral along the steps
  have hmass := hc.leastMass_outerGauss_le hX rfl le_rfl le_rfl (.refl _ _) hγ hκ X hXZ Y₀ hY₀ (Q := Q₀) (Q₀ := Q₀) (.inl rfl) q'
  have hq₀ : (fun (x : t₀.1.Field) (ψ : t₀.2.Φ Y₀) ↦ q' (t₀.2.replace Y₀ x ψ)) = fun x ψ ↦ q (fun e ↦ (t₀.2.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ψ := by
    funext x ψ
    rw [hq']
    dsimp only
    rw [split_replace]
    dsimp only
    rw [Function.update_self]
  rw [hq₀] at hmass
  have hDq : ∀ x, D x = t.1.label.outerGauss X.1 γ (P.oldOrder n) n (t.1.fluct x) * q (fun e ↦ (t₀.2.split (b x)).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ((t₀.2.split (b x)).2 Y₀) := fun x ↦ by rw [hD, hq']
  have hDm : (fun x ψ ↦ t.1.label.outerGauss X.1 γ (P.oldOrder n) n (t.1.fluct (t.2.replace X x ψ)) * q' (b (t.2.replace X x ψ))) = fun x ψ ↦ D (t.2.replace X x ψ) := by rw [hD]
  rw [hDm] at hmass
  simp only [← hDq]
  by_cases hfin : leastMass t.2 Q₀ X (fun x ψ ↦ D (t.2.replace X x ψ)) = ∞
  · rw [hfin, top_le_iff] at hmass
    exact ⟨fun _ ↦ ∞, measurable_const, fun _ ↦ le_top, by rw [hmass]; exact le_top⟩
  obtain ⟨F, hFm, hle, hint⟩ := exists_majorant_leastMass t.2 Q₀ X _ (Or.inl hfin)
  have hFx : Measurable (F x₀) := hFm.comp measurable_prodMk_left
  have h1 : ∫⁻ ψ, F x₀ ψ ∂t.2.τ X ≤ leastMass t.2 Q₀ X fun x ψ ↦ D (t.2.replace X x ψ) := by
    simpa using hint x₀ (fun _ ↦ 1) measurable_const
  -- a value of the data of the stages at which the integral over the other variables is at most the mean
  have hFs : Measurable fun p ↦ F x₀ (B'.factor.equiv.symm p) := hFx.comp B'.factor.equiv.symm.measurable
  have h2 : ∫⁻ v, ∫⁻ r, F x₀ (B'.factor.equiv.symm (v, r)) ∂B'.factor.restMeasure ∂(Measure.pi fun _ ↦ haar G) = ∫⁻ ψ, F x₀ ψ ∂t.2.τ X :=
    (lintegral_prod _ hFs.aemeasurable).symm.trans (B'.factor.measurePreserving_equiv.symm.lintegral_comp hFx)
  obtain ⟨v₀, hv₀⟩ := exists_le_lintegral (μ := Measure.pi fun _ : t.1.label.stageHaarIndex P X.1 ↦ haar G) (f := fun v ↦ ∫⁻ r, F x₀ (B'.factor.equiv.symm (v, r)) ∂B'.factor.restMeasure)
    hFs.lintegral_prod_right'.aemeasurable
  refine ⟨fun r ↦ F x₀ (B'.factor.equiv.symm (v₀, r)), hFs.comp measurable_prodMk_left, fun x ↦ ?_, (hv₀.trans (h2.trans_le h1)).trans hmass⟩
  refine (le_of_eq (hkey x _ ?_)).trans (hle x₀ (B'.factor.equiv.symm (v₀, (B'.factor.equiv ((t.2.split x).2 X)).2)))
  rw [split_replace]
  dsimp only
  rw [Function.update_self, MeasurableEquiv.apply_symm_apply]

end StepFrame.UntreatedChain

/-! ### The coordinates of the stages -/

namespace MinimiserConstants

open Label DensityTerm.ComponentForm.HaarBlock

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents} (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
  (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X) (t.label.stageHaarBond P.toOperationParams X)) (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)

/-- **The integral over the coordinates of the stages of a function of the other variables of the block** (Core, `eq:stage-jacobian`, the mass `m_X` of `lem:component-cost`): at every field `W` off the box it is at most the bound `M` of the density of the
composite of the stages, times the measure of the box of these coordinates, times the integral of the function. -/
theorem IsStageNumbers.lintegral_dens_mul_le {R : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest)} (hR : MeasurableSet R) {M : ℝ≥0∞} (hM : ∀ V₀ x, hX.stageChainWeight hL 𝔫 V₀ x ≤ M)
    {H : B.factor.Rest → ℝ≥0∞} (hH : Measurable H) (W : t.label.offBoxBonds P X → G.carrier) :
    ∫⁻ β, (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).dens (W, β) * H (B.factor.equiv ((hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).oldFields (W, β)).2).2 ∂(hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).ν ≤
      M * t.label.stageOtherMeasure P X 𝔫.cubeTest.hG (t.label.stageOtherBox P X 𝔫) * ∫⁻ r, H r ∂B.factor.restMeasure := by
  have hrest : ∀ β : t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest, (B.factor.equiv ((hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).oldFields (W, β)).2).2 = β.2 := fun β ↦
    congrArg Prod.snd ((B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG).apply_symm_apply (hX.stageChain hL 𝔫 (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1) 0
      (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).2, (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1.2))
  have hJ : ∀ β : t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest, B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R (W, β) ≤ (t.label.stageOtherBox P X 𝔫).indicator (fun _ ↦ M) β.1 := by
    rintro ⟨o, r⟩
    refine Set.indicator_apply_le' (fun _ ↦ Set.indicator_apply_le' (fun hy ↦ ?_) fun _ ↦ zero_le) fun _ ↦ zero_le
    have hmem : o ∈ t.label.stageOtherBox P X 𝔫 := hN.mem_stageOtherBox_of_mem_stageChainDomain hX hℓ hL hy
    dsimp only
    rw [Set.indicator_of_mem hmem]
    exact hM _ _
  calc _ ≤ ∫⁻ β, (t.label.stageOtherBox P X 𝔫).indicator (fun _ ↦ M) β.1 * H β.2 ∂((t.label.stageOtherMeasure P X 𝔫.cubeTest.hG).prod B.factor.restMeasure) :=
        lintegral_mono fun β ↦ by
          rw [hrest β]
          exact mul_le_mul' (ENNReal.coe_toNNReal_le_self.trans (hJ β)) le_rfl
    _ = (∫⁻ o, (t.label.stageOtherBox P X 𝔫).indicator (fun _ ↦ M) o ∂t.label.stageOtherMeasure P X 𝔫.cubeTest.hG) * ∫⁻ r, H r ∂B.factor.restMeasure :=
        lintegral_prod_mul (measurable_const.indicator measurableSet_stageOtherBox).aemeasurable hH.aemeasurable
    _ = _ := by rw [lintegral_indicator_const measurableSet_stageOtherBox]

end MinimiserConstants

end CoreLean.WilsonLoop

end
