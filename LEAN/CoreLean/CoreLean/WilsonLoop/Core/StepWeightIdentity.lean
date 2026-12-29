module

public import CoreLean.WilsonLoop.Core.ZetaVanishing
public import CoreLean.WilsonLoop.Core.StepFactorProducts
public import CoreLean.WilsonLoop.Core.StepFieldsAgree
public import CoreLean.WilsonLoop.Core.ComponentWalkQuad

@[expose] public section

/-!
# The measure of the operation of a step as a product over the components

The factors of the operation of the step (Core, `eq:step-operation`) without the central factors and the exponentials, at a fibre `(φ, V^{out}_n, W)` and an
outer variable `A'^{out}`, are the product over the components of `Z_{n+1}` of local factors (Core, the proof of `thm:step-density`, "The operation and the
history"), wherever `χ_{n+1}(Ω_{n+1})` does not vanish.

* `CoreTerm.LocalWeights.step`: the local factors of the step without the Gaussian weights.
* `CoreTerm.LocalWeights.prod_step_eq`: their product.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The local factors of the operation of the step** without the Gaussian weights: the densities of the old components, the old tests, the indicator of the
region, the tests of the fluctuation, the local tests of the deviation, the bound `g_n ‖A'(b)‖ ≤ ½ a_8`, the factors of `ζ(Ω^c_{n+1})`, and `𝟏_reg`. -/
def LocalWeights.step (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hf : f.StateLocal) (t' : ℝ≥0∞) :
    LocalWeights f T Ω R Λ :=
  old.mul (oldTests.mul ((region hΛ t').mul ((fluctTests hΛ ((t.label.regionInnerCubes Ω \ R) \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)).mul
    ((localTests hM hΛ).mul ((bound (T.a₈ / 2)).mul ((zeta hM hΛ).mul (regular hf)))))))

/-- **The product of the local factors is the weight of the operation of the step** (Core, `eq:step-operation`, the proof of `thm:step-density`; `FINDINGS.md`,
F632, F633), at a fibre at which `χ_{n+1}(Ω_{n+1})` does not vanish: the densities of the old components at `V^{out}_n`, and for `W ∈ 𝒲` and
`A'^{out} ∈ 𝒜'_out` the tests of the outer variable times `ζ(Ω^c_{n+1}) χ_n(Ω_n ∖ Ω^∼_{n+1})` at `V_n(A^{out})`. -/
theorem LocalWeights.prod_step_eq (hT : T.HasReferenceFamilies) {B : BoundaryChangeConstants} (hBc : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hBl : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hr' : B.c_bc ≤ c.historyTests.cubeTest.r)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R)
    (hf : f.StateLocal) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier} {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (newFieldAt T φ v w) ≠ 0)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    ((∏ X, (step hN.M_le hΛ hf t' : LocalWeights f T Ω R Λ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) =
      f.totalWeight φ (outAt f Ω φ v) * ((T.componentFibre hT f φ).regularSet Ω v).indicator (fun w =>
        ((fibreStepAt R Λ hT φ v w).outerPreDomain Λ).indicator (fun A => (fibreStepAt R Λ hT φ v w).outerTests Λ (c.historyTests.ϑ n) t'
          (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) A *
            (T.componentFibre hT f φ).zetaTestWeight (.ofCascade Ω R Λ) w v ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct
              c.historyTests.cubeTest.hG Λ 0 ((fibreStepAt R Λ hT φ v w).outerField Λ A))) A) w := by
  have hRc : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R = R := Label.StepChoice.ofCascade_R_of_subset hR
  simp only [step, prod_mul, NNReal.coe_mul]
  by_cases hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v
  swap
  · -- the data are not regular
    rw [Set.indicator_of_notMem hw, mul_zero, prod_regular hf, ite_eq_right fun h => hw ((mem_regularSet_iff_isLowerRegular hT hχ).2 h)]
    simp only [mul_zero]
  rw [Set.indicator_of_mem hw]
  have hav : stepAverage C.toScales c.historyTests.cubeTest.hr n hk (fibreStepAt R Λ hT φ v w).Vn = newFieldAt T φ v w := stepAverage_fibreStepAt hT hw
  by_cases hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω) (fibreStepAt R Λ hT φ v w).Vn = 0
  · -- a plaquette test near the region fails
    rw [prod_zeta_eq_zero (T := T) (f := f) hN.M_le hΛ hχ hav hP, NNReal.coe_zero]
    simp only [zero_mul, mul_zero]
    refine (mul_eq_zero_of_right _ ?_).symm
    by_cases hA : (fibreStepAt R Λ hT φ v w).outerField Λ A ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)
    · have h1 : (T.componentFibre hT f φ).zetaTestWeight (.ofCascade Ω R Λ) w v ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct
          c.historyTests.cubeTest.hG Λ 0 ((fibreStepAt R Λ hT φ v w).outerField Λ A)) = 0 :=
        (T.componentFibre hT f φ).zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero (σ := .ofCascade Ω R Λ) hw hP hχ
          ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2
            ⟨zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n), hA⟩)
      refine Set.indicator_apply_eq_zero.2 fun _ => ?_
      rw [h1, mul_zero]
    · refine Set.indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact Set.indicator_of_notMem hA _
  have hS : (fibreStepAt R Λ hT φ v w).Hyp B O :=
    (T.componentFibre hT f φ).hyp_toBoundaryChangeStep (.ofCascade Ω R Λ)
        ((T.componentFibre hT f φ).boundaryChangeParams hN _
      (((T.componentFibre hT f φ).containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)) hw hP
  have key := StepIdentitySetting.indicator_outerTests_mul_eq (T := T.componentFibre hT f φ) (σ := .ofCascade Ω R Λ) hBc hS hϑ hw hχ ht' (hRc.symm ▸ hΛR) A
  rw [hRc] at key
  refine Eq.trans ?_ (congrArg (((f.totalWeight φ (outAt f Ω φ v) : ℝ≥0) : ℝ) * ·) key.symm)
  have hold : ∏ X, (old : LocalWeights f T Ω R Λ).val X (newFieldAt T φ v w) φ v A = f.totalWeight φ (outAt f Ω φ v) := prod_old hΛ
  rw [hold]
  refine congrArg (((f.totalWeight φ (outAt f Ω φ v) : ℝ≥0) : ℝ) * ·) ?_
  by_cases hA : A ∈ fluctDomain c.historyTests.cubeTest.hG T.g (T.a₈ / 2)
  swap
  · have h1 : (fluctDomain c.historyTests.cubeTest.hG T.g (T.a₈ / 2)).indicator
        (1 : ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) → ℝ) A = 0 := Set.indicator_of_notMem hA _
    have h2 : ((∏ X, (bound (T.a₈ / 2) : LocalWeights f T Ω R Λ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) = 0 :=
      (prod_bound hΛ _).trans (ite_eq_right hA)
    rw [h2]
    refine Eq.trans (by simp only [zero_mul, mul_zero]) (mul_eq_zero_of_left (mul_eq_zero_of_right _ h1) _).symm
  have h1 : (fluctDomain c.historyTests.cubeTest.hG T.g (T.a₈ / 2)).indicator
      (1 : ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) → ℝ) A = 1 := Set.indicator_of_mem hA _
  have h2 : ((∏ X, (bound (T.a₈ / 2) : LocalWeights f T Ω R Λ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) = 1 :=
    (prod_bound hΛ _).trans (ite_eq_left hA)
  -- the field `V_n(A)` at `A = Ψ_{n+1}(A'^{out})`
  have ha₀ : 0 < T.a₈ := (T.componentFibre hT f φ).a₈_pos hϑ
  have hA' : (fibreStepAt R Λ hT φ v w).outerVariable Λ A ∈ fluctDomain c.historyTests.cubeTest.hG T.g (T.a₈ / 2) := by
    have h3 := (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2
      ⟨zero_mem_fluctDomain (hG := c.historyTests.cubeTest.hG) (g := T.g) (half_pos ha₀).le, hA⟩
    rwa [Label.StepChoice.innerOuterFluct_zero_left] at h3
  obtain ⟨hpre, hAa⟩ := StepIdentitySetting.mem_preDomain_of_norm_le (T := T.componentFibre hT f φ) (σ := .ofCascade Ω R Λ) hBc hS hϑ hA'
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, (fibreStepAt R Λ hT φ v w).change ((fibreStepAt R Λ hT φ v w).outerVariable Λ A) = A₁ := ⟨_, rfl⟩
  have hp : c.historyTests.IsStepCoordinatePoint t.label T.hLR Ω (T.W Ω).sites (f.fibreData φ) T.ε T.a₈ w (outAt f Ω φ v) :=
    ⟨(T.componentFibre hT f φ).isStepReferenceFamily Ω v, hw, T.hyp.a₈_le⟩
  have hAn : ‖lieForm c.historyTests.cubeTest.hG _ (c.historyTests.stepScaledFluct t.label T.hLR Ω T.g A₁)‖ ≤ T.a₈ :=
    c.historyTests.norm_lieForm_stepScaledFluct_le t.label T.hLR Ω T.hyp.g_pos.le ha₀.le (hA₁ ▸ hAa)
  have hV' : (fibreStepAt R Λ hT φ v w).IsStepField ((fibreStepAt R Λ hT φ v w).fluct A₁)
      (c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData φ) T.g A₁ w (outAt f Ω φ v)) :=
    c.historyTests.stepField_isStepField (.ofCascade Ω R Λ) (T.W Ω) K.R₂_pos hp
      (c.historyTests.norm_lieForm_stepScaledFluct_le t.label T.hLR Ω T.hyp.g_pos.le ha₀.le (zero_mem_fluctDomain ha₀.le)) hAn
  -- the factors
  have h3 : ((∏ X, (zeta (T := T) (f := f) (Λ := Λ) hN.M_le hΛ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) =
      c.historyTests.stepZeta t.label hk T.g Ω (c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData φ) T.g A₁ w (outAt f Ω φ v))
        (newFieldAt T φ v w) :=
    prod_zeta hN.M_le hΛ hΛR (fun b hb => c.historyTests.stepField_apply_of_notMem hb) fun X hX d hd hdΩ =>
      compDeviation_eq_deviation hT hw hBl hS hX hN.M_le hr' hpre (hA₁.symm ▸ hV') hd hdΩ
  have h4 : ((∏ X, (localTests (T := T) (f := f) (Λ := Λ) hN.M_le hΛ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) =
      localDeviationProduct hk c.historyTests.κs (c.historyTests.ϑ n) T.g (C.fluctOnBonds n hk _ A) (fibreStepAt R Λ hT φ v w).localisedField
        (cubeRef c hk (newFieldAt T φ v w)) (stepTestCubes Ω R Λ) :=
    prod_localTests hN.M_le hΛ hΛR fun X hX d hdS hd b hb => compField_eq_of_mem_stepTestCubes hT hw hBl hS hX hN.M_le hdS hd hb
  have h5 := prod_oldTests (T := T) (f := f) (V := newFieldAt T φ v w) (φ := φ) (v := v) (A := A) hΛ hΛR
  have h6 := prod_region (T := T) (f := f) (V := newFieldAt T φ v w) (φ := φ) (v := v) (A := A) hΛ hΛR t'
  have h7 := prod_fluctTests (T := T) (f := f) (V := newFieldAt T φ v w) (φ := φ) (v := v) (A := A) hΛ
    (s := (t.label.regionInnerCubes Ω \ R) \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) (fun d hd h => (mem_sdiff.1 hd).2 (mem_refine.2 h))
    fun d hd => sCube_notMem_of_mem_R hΛR hd
  have h8 : ((∏ X, (regular hf : LocalWeights f T Ω R Λ).val X (newFieldAt T φ v w) φ v A : ℝ≥0) : ℝ) = 1 :=
    (prod_regular hf).trans (ite_eq_left ((mem_regularSet_iff_isLowerRegular hT hχ).1 hw))
  have h9 : (T.componentFibre hT f φ).zetaTestWeight (.ofCascade Ω R Λ) w v ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct
      c.historyTests.cubeTest.hG Λ 0 ((fibreStepAt R Λ hT φ v w).outerField Λ A)) =
        c.historyTests.stepZeta t.label hk T.g Ω (c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData φ) T.g A₁ w (outAt f Ω φ v))
          (newFieldAt T φ v w) *
        c.historyTests.regionTest n hk.le (t.label.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _))) (outAt f Ω φ v) := by
    have h10 : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ 0
        ((fibreStepAt R Λ hT φ v w).outerField Λ A) = A₁ := by
      refine ((fibreStepAt R Λ hT φ v w).change_innerOuterFluct (hRc.symm ▸ hΛR) 0 A).symm.trans (Eq.trans (congrArg _ ?_) hA₁)
      exact Label.StepChoice.innerOuterFluct_zero_left _ A
    rw [h10]
    unfold StepIdentitySetting.zetaTestWeight
    rw [(T.componentFibre hT f φ).stepField_fibreStep (σ := .ofCascade Ω R Λ) hw A₁]
    exact congrArg (_ * ·) (c.historyTests.regionTest_sdiff_unionSites_enlarge_stepField t.label.densityTestRegion A₁)
  have h11 : (fibreStepAt R Λ hT φ v w).regionChangeWeight (c.historyTests.ϑ n) t' ((t.label.regionInnerCubes Ω \ R) \
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ (C.fluctOnBonds n hk _ A) =
        C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) *
          (fluctPassProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) ((t.label.regionInnerCubes Ω \ R) \
              refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) *
            fluctFailProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) R *
            localDeviationProduct hk c.historyTests.κs (c.historyTests.ϑ n) T.g (C.fluctOnBonds n hk _ A) (fibreStepAt R Λ hT φ v w).localisedField
              (cubeRef c hk (newFieldAt T φ v w)) (stepTestCubes Ω R Λ)) := by
    have h12 : (fibreStepAt R Λ hT φ v w).referenceField = cubeRef c hk (newFieldAt T φ v w) :=
      funext fun d => congrArg (c.historyTests.cubeTest.cubeReferenceField c.historyTests.𝔱 n hk d) hav
    rw [← h12]
    rfl
  rw [h2, h3, h4, h5, h6, h7, h8]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·) h11 h1) h9).symm
  ring

end CoreTerm

end WilsonLoop

end CoreLean

end
