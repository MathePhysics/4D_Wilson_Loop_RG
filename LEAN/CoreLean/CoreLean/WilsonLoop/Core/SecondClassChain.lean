module

public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.ChainComponentIntegral
public import CoreLean.WilsonLoop.Core.SecondClassIntegral
public import CoreLean.WilsonLoop.Core.StageChainImage
public import CoreLean.WilsonLoop.Core.StageComponentIntegralSlab
public import CoreLean.WilsonLoop.Core.StageVolume

/-!
# The mass of a component of the second class from a pointwise bound

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, steps (4), (5): let a term of the order `n` be formed from a term of the order `h` by steps and by operations which do not act on the small and old component `X`, and let the operation of
the order `n` treat `X`. If the density of `X` in the new term vanishes where the tests `Π_X` of the operation do, and is at most a number times the Gaussian weight of the outer variables of the steps times a function `q` of the old region, then its
least constant is at most this number times `e^{C N ℓ^{4r}}` times the integral of `q` over the old region. The number `N` of the steps and the bonds of the stages enter through the product over the scales.

* `ROperationData.nearFields_basePoint`: the old fields near a component of the second class.
* `MinimiserConstants.IsStageNumbers.exists_componentIntegral_lintegral_le`: the integral in the coordinates of the stages.
* `StepFrame.UntreatedChain.leastMass_rNewForm_treated_le`: the bound of the mass.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace DensityTerm.ComponentForm.ROperationData

attribute [local irreducible] Label.rLabel

variable {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ C.L) {ρ : t.label.RChoice}

/-- **The old fields near a component of the second class** under a field of the new term are given by its new fields. -/
theorem nearFields_basePoint (y : f.RSpace P hL ρ) {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.treated) (hX1 : X ∉ ρ.first) :
    f.nearFields P ⟨X, ρ.treated_subset hX⟩ (D.basePoint y) = newNearFields hX (y.2 ⟨X, Label.mem_largeComponents_rLabel.2 ⟨ρ.treated_subset hX, hX1⟩⟩) := by
  refine Prod.ext (funext fun b ↦ ?_) (D.split_basePoint_snd_of_notMem hL y (ρ.treated_subset hX) hX1)
  have hreg : b.1 ∈ t.label.regionBonds X := Label.offBoxBonds_subset_regionBonds (Label.mem_nearHaarBonds.1 b.2).1
  have h1 : (f.nearFields P ⟨X, ρ.treated_subset hX⟩ (D.basePoint y)).1 b = D.rBlock y b.1.1 b.1.2 := by
    simp only [nearFields, basePoint, split_fibrePoint]
    rfl
  rw [h1, rBlock, GField.glue_of_notMem (Label.notMem_haarBonds_rLabel (mem_sdiff.2 ⟨hX, hX1⟩) hreg)]
  exact rRest_of_mem y.2 ⟨X, Label.mem_largeComponents_rLabel.2 ⟨ρ.treated_subset hX, hX1⟩⟩ (mem_fieldBonds_of_mem_nearHaarBonds hX b.2)

end DensityTerm.ComponentForm.ROperationData

namespace MinimiserConstants

open Label DensityTerm.ComponentForm.HaarBlock

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents}

/-- **The integral of a component in the coordinates of the stages** (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), and the mass of the stages in `lem:component-cost`): the change of variables covers the fields at which the tests `Π_X` of the
operation do not vanish, and the integral of a function `H` of the variables of the block other than the data of the stages is at most the integral of `H` times a constant per bond of the stages. -/
theorem IsStageNumbers.exists_componentIntegral_lintegral_le (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hcK : K.IsStageConstant hr hG c)
    (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X) (t.label.stageHaarBond P.toOperationParams X)) (hB : B.IsLocalOn (t.label.componentLayerBonds X)) (hX : t.label.IsSmallOld P.toOperationParams X)
    (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L) (hf : f.StateLocal) (hcl : f.ComponentLocal) (havg : t.HasAveragedData 𝔫.cubeTest.hr) (x₀ : t.Field) {H : B.factor.Rest → ℝ≥0∞} (hH : Measurable H) :
    ∃ (A : Set (f.NearFields P X)) (I : f.ComponentIntegral P X), I.IsChangeOfVariables A ∧ I.IsOverSlab ∧
      (∀ (R : SignedPerm (Fin 4)) (s : ℝ) (x : t.Field), t.operationTestFactor P hL 𝔫 X R s x ≠ 0 → f.nearFields P X x ∈ A) ∧
      ∀ W, ∫⁻ β, I.dens (W, β) * H (B.factor.equiv (I.oldFields (W, β)).2).2 ∂I.ν ≤
        (∏ i ∈ Ico (P.oldOrder (j + 1)) (j + 1), ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^ (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4))) * ∫⁻ r, H r ∂B.factor.restMeasure := by
  obtain ⟨M, hM, hMv⟩ := hN.exists_stageChainWeight_mul_volume_le hcK hX hL
  refine ⟨_, hN.componentIntegral hcK B hX hℓ hL x₀ (fun _ ↦ 1) MeasurableSet.univ, hN.isChangeOfVariables_componentIntegral hcK B hX hℓ hL x₀ (fun _ ↦ 1) MeasurableSet.univ,
    hN.isOverSlab_componentIntegral hcK hX hℓ hL x₀ (fun _ ↦ 1) MeasurableSet.univ hf hcl hB havg, fun R s x h1 ↦ ?_, fun W ↦ (hN.lintegral_dens_mul_le hcK B hX hℓ hL x₀ (fun _ ↦ 1) MeasurableSet.univ hM hH W).trans (mul_le_mul' hMv le_rfl)⟩
  have hprod := operationProduct_ne_zero_of_operationFactor_ne_zero hX h1
  exact hB.nearFields_mem_stageCarrier (hL := hL) (𝔫 := 𝔫) hX x₀ (fun _ ↦ 1) (R := Set.univ) hf hcl (Set.mem_univ _) (hN.mem_image_stageChain hcK hX hL (t.data x) fun m hm ↦
    ⟨Label.IsSmallOld.stageFactor_ne_zero_of_operationProduct_ne_zero hprod hm, left_ne_zero_of_mul (left_ne_zero_of_mul (Label.IsSmallOld.stageFunction_ne_zero_of_operationProduct_ne_zero hprod hm))⟩)

end MinimiserConstants

namespace StepFrame.UntreatedChain

attribute [local irreducible] Label.rLabel

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {Kc : StepConsts G} {j : ℕ} {P : ROperationParams} {t₀ : FormedTerm C G (P.oldOrder (j + 1))} {t : FormedTerm C G (j + 1)} {b : t.1.Field → t₀.1.Field}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G} {D : t.2.ROperationData P}
  {R : Finset (C.pi (j + 1) t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice} {w : t.2.RWeights P ρ} {F : t.2.RSpace P hL ρ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C (ROperationData.RPending t.2 P ρ)}
  {Q : Set (t.2.RSpace P hL ρ)} {hQ : MeasurableSet Q}

/-- **The mass of a component of the second class** (Core, the proof of `lem:second-class-factor`, steps (4), (5)): if its density `d` vanishes where the tests `Π_X` of the operation do and is at most `C₀` times the Gaussian weight of the outer variables of
`X` times a function `q` of the field `V_h` and of the fields of `Z_h ∩ X`, then its least constant is at most `C₀` times the constants of the stages and of the Gaussian integrals times the least constant of `q`. -/
theorem leastMass_rNewForm_treated_le (X : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).label.largeComponents) (hXt : X.1 ∈ ρ.treated) (hX1 : X.1 ∉ ρ.first)
    (hc : Φ.UntreatedChain hL Kc ((C.pi (j + 1) t.1.label.ord_le).unionSites X.1) t₀ t b) (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hcK : K.IsStageConstant hr hG c)
    (hX : t.1.label.IsSmallOld P.toOperationParams X.1) (hℓ : t.1.label.IsolatedRelics) (hf : t.2.StateLocal) (hcl : t.2.ComponentLocal) (havg : t.1.HasAveragedData 𝔫.cubeTest.hr) (hf₀ : t₀.2.StateLocal)
    (hA : t.1.label.ExtendsIn t₀.1.label ((C.pi (j + 1) t.1.label.ord_le).unionSites X.1)) {γ : ℝ} (hγ : 0 < γ) {κ : ℕ → ℝ≥0∞}
    (hκ : ∀ m, P.oldOrder (j + 1) ≤ m → m < j + 1 → ∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (m + 1))) ^ 4) →
      ENNReal.ofReal (Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * q)) ≤ κ m)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi _ t₀.1.label.ord_le).unionSites Y₀.1 = t.1.label.Z (P.oldOrder (j + 1)) ∩ (C.pi (j + 1) t.1.label.ord_le).unionSites X.1) (Q₀ : ROperationParams)
    (q : (t.1.label.oldHaarBonds P.toOperationParams X.1 → G.carrier) → t₀.2.Φ Y₀ → ℝ≥0∞) {s : ℝ} {C₀ : ℝ≥0∞} {d : t.2.RSpace P hL ρ → t.2.RField P ρ X.1 → ℝ≥0∞}
    (hd : ∀ x y ψ, (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace X x ψ = y → d x ψ ≠ 0 → t.1.operationTestFactor P hL 𝔫 X.1 (R X.1) s (D.basePoint y) ≠ 0 ∧
      d x ψ ≤ C₀ * (t.1.label.outerGauss X.1 γ (P.oldOrder (j + 1)) (j + 1) (t.1.fluct (D.basePoint y)) *
        q (fun e ↦ (t₀.2.split (b (D.basePoint y))).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ((t₀.2.split (b (D.basePoint y))).2 Y₀))) :
    leastMass (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) P X d ≤
      C₀ * ((∏ i ∈ Ico (P.oldOrder (j + 1)) (j + 1), ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^ (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4))) *
        ((∏ m ∈ Ico (P.oldOrder (j + 1)) (j + 1), κ m) * leastMass t₀.2 Q₀ Y₀ fun x ψ ↦ q (fun e ↦ (t₀.2.split x).1 ⟨e.1, hX.oldHaarBonds_subset_haarBonds hA e.2⟩) ψ)) := by
  have hXm := ρ.treated_subset hXt
  obtain ⟨x₀, -⟩ : ∃ x₀ : t.1.Field, x₀ = t.2.fibrePoint D.base 1 := ⟨_, rfl⟩
  obtain ⟨B, hBl, hBq⟩ := hc.exists_stageHaarBlock (X := ⟨X.1, hXm⟩) hX hℓ hf₀ hA hγ hκ Y₀ hY₀ Q₀ x₀
  obtain ⟨H, hHm, hHle, hHint⟩ := hBq q
  obtain ⟨A, I, hI1, hI2, hcar, hI3⟩ := hN.exists_componentIntegral_lintegral_le hcK B hBl hX hℓ hL hf hcl havg x₀ hHm
  have hBm : Measurable fun p : t.2.NearFields P X.1 ↦ C₀ * H (B.factor.equiv p.2).2 := (hHm.comp (measurable_snd.comp (B.factor.equiv.measurable.comp measurable_snd))).const_mul _
  refine (ROperationData.leastMass_rNewForm_le X hXt hX1 hI1 hI2 hBm
    (d := d) (fun x ψ ↦ ?_) (M := C₀ * ((∏ i ∈ Ico (P.oldOrder (j + 1)) (j + 1), ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^ (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4))) * ∫⁻ r, H r ∂B.factor.restMeasure)) fun W ↦ ?_).trans ?_
  · -- the pointwise bound
    by_cases hd0 : d x ψ = 0
    · rw [hd0]
      exact zero_le
    obtain ⟨y, hy⟩ : ∃ y : t.2.RSpace P hL ρ, y = (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace X x ψ := ⟨_, rfl⟩
    have hyX : y.2 X = ψ := by rw [hy]; exact Function.update_self ..
    obtain ⟨h1, h2⟩ := hd x y ψ hy.symm hd0
    have hnear : t.2.nearFields P ⟨X.1, hXm⟩ (D.basePoint y) = ROperationData.newNearFields hXt ψ :=
      (D.nearFields_basePoint hL y hXt hX1).trans (congrArg (ROperationData.newNearFields hXt) hyX)
    have hmem := hcar _ _ _ h1
    rw [hnear] at hmem
    rw [Set.indicator_of_mem hmem]
    refine h2.trans (mul_le_mul' le_rfl ((hHle _).trans_eq ?_))
    exact congrArg (fun p : t.2.NearFields P X.1 ↦ H (B.factor.equiv p.2).2) hnear
  · -- the integral over the coordinates
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (hI3 W))
    have hm : Measurable fun β ↦ (I.dens (W, β) : ℝ≥0∞) * H (B.factor.equiv (I.oldFields (W, β)).2).2 :=
      (I.measurable_dens.comp measurable_prodMk_left).coe_nnreal_ennreal.mul (hHm.comp (measurable_snd.comp (B.factor.equiv.measurable.comp (measurable_snd.comp (I.measurable_oldFields.comp measurable_prodMk_left)))))
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun β ↦ mul_left_comm _ _ _
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hHint)

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
