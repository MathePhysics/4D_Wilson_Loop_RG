module

public import CoreLean.WilsonLoop.Core.StepHistory
public import CoreLean.WilsonLoop.Core.StepInnerHistory
public import CoreLean.WilsonLoop.Core.OuterBound

@[expose] public section

/-!
# A field of the old term over a field with non-zero weights

Core, the proof of `thm:step-density`, "The history". The old data have a history for almost every inner variable. At a field of the support of the new term at which the outer tests and the weights
do not vanish, the tests of the step pass at every inner variable below the threshold `ϑ_n`, an open set which contains zero; a set of full measure meets it.

* `HistoryTests.BoundaryChangeStep.regionChangeWeight_innerOuterFluct`: the weight of a region is the product of its outer factor and of the inner tests.
* `CoreTerm.hasOldField_of_ae`: the field of the old term.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The weight of a region at `A^in + A'^out`** is its weight on the outer cubes at `A'^out` times the tests of the cubes of `Λ`. -/
theorem HistoryTests.BoundaryChangeStep.regionChangeWeight_innerOuterFluct {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (t t' : ℝ≥0∞)
    {X : Finset (C.s (n + 1) hk).Idx} (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X) (Ain : σ.innerBonds Λ → LieSpace S.P.hG) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionChangeWeight t t' X σ.R Λ (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)) =
      S.regionChangeWeight t t' (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) σ.R Λ (C.fluctOnBonds n hk _ Aout) *
        fluctPassProduct hk t (fluctMagnitude S.g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ Ain Aout))) (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) := by
  rw [regionChangeWeight, regionChangeWeight, S.fluct_innerOuterFluct, CubeSystem.regionIndicator_innerOuterFluct,
    CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul _ _ _ _ hX, CubeSystem.fluctFailProduct_innerOuterFluct _ _ _ _ hΛ,
    show localDeviationProduct hk H.κs (H.ϑ n) S.g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ Ain Aout)) S.localisedField S.referenceField
      S.testCubes = _ from σ.localDeviationProduct_innerOuterFluct hΛ Ain Aout ..]
  ring

namespace CoreTerm

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

/-- **There is a field of the old term over every field of the support at which the weights do not vanish**, if the old data have a history at almost every inner variable. -/
theorem hasOldField_of_ae {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) (hϑ0 : 0 < c.historyTests.ϑ n) (ht' : t' ≤ c.historyTests.ϑ n) (hΛR : Λ ⊆ C.cascadeStart hk Ω R)
    {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermSupport c f T hT Ω R Λ)
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0)
    (ha : f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0)
    (ho : ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R
      (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0)
    (hz : (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0)
    (hH : ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ) : HasOldField hT y := by
  obtain ⟨hw, hP, hAo⟩ := hy
  have hσR : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R = R := Label.StepChoice.ofCascade_R_of_subset hR
  have hS := (T.componentFibre hT f (stepTermFibre y)).hyp_toBoundaryChangeStep (.ofCascade Ω R Λ)
      ((T.componentFibre hT f (stepTermFibre y)).boundaryChangeParams hN _
    (((T.componentFibre hT f (stepTermFibre y)).containsBoundaryHull_iff_stepOuter_subset _).2 hΛn))
        hw hP
  have hΛσ : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R := hσR.symm ▸ hΛR
  obtain ⟨ho1, ho2⟩ := mul_ne_zero_iff.1 ho
  have hAd := Set.mem_of_indicator_ne_zero ho2
  -- the outer variable is below the threshold at the boundary of `Λ`
  have h2 : ∀ b ∈ C.bondsAtBoundary hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region Λ, fluctMagnitude T.g (C.fluctOnBonds n hk _ (stepTermAout y)) b < c.historyTests.ϑ n := fun b hb => by
    have h1 := ho1
    rw [BoundaryChangeStep.regionChangeWeight] at h1
    have h3 := CubeSystem.regionIndicator_ne_zero_iff.1 (left_ne_zero_of_mul h1)
    exact (CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion (hk := hk) (Ω := Ω.1) (R := R) (a := fluctMagnitude T.g (C.fluctOnBonds n hk _ (stepTermAout y))) (t := t')
      ((congrArg (b ∈ C.bondsAtBoundary hk Ω.1 ·) h3).mpr hb)).trans_le ht'
  -- an inner variable below the threshold at which the old data have a history
  have hU : IsOpen {Ain : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG | ∀ b, fluctMagnitude T.g Ain b < c.historyTests.ϑ n} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_lt (continuous_fluctMagnitude_apply T.g b) continuous_const
  obtain ⟨Ain, hgood, hAin⟩ := (Measure.dense_of_ae hH).exists_mem_open hU ⟨0, fun b => by
    unfold fluctMagnitude
    simpa using hϑ0⟩
  have hpass := (CubeSystem.fluctPassProduct_inner_eq Ain (stepTermAout y) hϑ0 h2).trans (prod_eq_one fun b _ => ite_eq_left (hAin b))
  have hin := CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero hϑ (ne_of_eq_of_ne hpass one_ne_zero)
  have hmem := (Set.ext_iff.1 (((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).innerOuterEquiv_preimage_preDomain hΛσ)
    (stepTermAout y, Ain)).2 ⟨hAo, hS.fluctDomain_subset_boundaryDomain hin⟩
  have hA' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ Ain (stepTermAout y) ∈
      ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).preDomain :=
    (congrArg (· ∈ ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).preDomain)
      (Label.StepChoice.innerOuterEquiv_apply _ (stepTermAout y, Ain))).mp hmem
  have hch := ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).change_innerOuterFluct hΛσ Ain (stepTermAout y)
  have hAdom : stepInnerFluct hT y Ain ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) :=
    (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2 ⟨hin, hAd⟩
  have hz' : (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y Ain) ≠ 0 :=
    ne_of_eq_of_ne ((T.componentFibre hT f (stepTermFibre y)).zetaTestWeight_innerOuterFluct (σ := .ofCascade Ω R Λ) hw
      ((hΛσ.trans CubeSystem.cascadeStart_subset_shrink_two).trans (shrink_anti_left (by omega) _)) Ain _) hz
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ t.label.stepInnerCubes (.ofCascade Ω R Λ) \ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R :=
    CubeSystem.refine_subset_innerCubes_sdiff hΛσ
  have hrcw := ne_of_eq_of_ne (((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).regionChangeWeight_innerOuterFluct hΛσ
    (c.historyTests.ϑ n) t' hX Ain (stepTermAout y)) (mul_ne_zero (by rw [hσR]; exact ho1) (ne_of_eq_of_ne hpass one_ne_zero))
  have hTP := (T.componentFibre hT f (stepTermFibre y)).stepTestsPass_stepField_change (σ := .ofCascade Ω R Λ) hB hw hS hχ hA' (by rw [hch]; exact hAdom) hrcw (by rw [hch]; exact hz')
  rw [hch, (T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep (σ := .ofCascade Ω R Λ) hw] at hTP
  have hext := (T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep_mem_extensions (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y Ain)
  rw [(T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep (σ := .ofCascade Ω R Λ) hw] at hext
  have htest : t.testFunction c (stepOldPoint y (stepInnerFluct hT y Ain)) ≠ 0 := by
    unfold stepOldPoint
    rw [CoreTerm.testFunction, toBlock_fibrePoint]
    exact fun h0 => hTP.2 ((congrArg (c.historyTests.labelTest t.label) (GField.glue_restrict_of_mem_extensions hext)).symm.trans h0)
  exact ⟨hw, hχ, _, hAdom, _, rfl, hext, hTP.1, not_not.1 fun h3 => hgood ⟨⟨hw, hP, hAo⟩, hAdom, ha, htest, h3⟩, htest⟩

end CoreTerm

end WilsonLoop

end CoreLean

end
