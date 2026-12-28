module

public import CoreLean.WilsonLoop.Core.StepFactors

@[expose] public section

/-!
# The products of the local factors over the components

The product over the components of `Z_{n+1}` of each family of local factors of `CoreLean.WilsonLoop.Core.StepFactors` is the factor of the operation of
the step from which it is formed (Core, `eq:step-operation`, the proof of `thm:step-density`).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {V : GField G (C.cellNum (n + 1))} {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
  {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}

namespace LocalWeights

/-- The product of two families of factors is the product of the products. -/
theorem prod_mul (D D' : LocalWeights f T Ω R Λ) : ∏ X, (D.mul D').val X V φ v A = (∏ X, D.val X V φ v A) * ∏ X, D'.val X V φ v A :=
  prod_mul_distrib

/-- **The densities of the components of `Z_n`.** -/
theorem prod_old (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) :
    ∏ X, (old : LocalWeights f T Ω R Λ).val X V φ v A = ∏ Y : t.label.largeComponents, f.weight Y (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) (φ Y) := by
  classical
  refine Eq.trans (prod_congr rfl fun X _ => ?_) (prod_fiberwise univ
    (fun Y : t.label.largeComponents => (⟨stepComp T Ω R Λ (.inl Y), stepComp_mem T hΛ (.inl Y)⟩ : (stepLabel T Ω R Λ).largeComponents))
    fun Y : t.label.largeComponents => f.weight Y (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) (φ Y))
  refine prod_congr ?_ fun _ _ => rfl
  ext Y
  simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff]

/-- The product over the components of `Z_{n+1}` of the products over the elements of a set whose cubes lie in the component. -/
theorem prod_components {ι : Type*} {I : Finset ι} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (κ : ι → (C.r (n + 1) hk).Idx)
    (h : ∀ i ∈ I, κ i ∉ Λ) (g : ι → ℝ) :
    ∏ X : (stepLabel T Ω R Λ).largeComponents, ∏ i ∈ I.filter (κ · ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X.1), g i = ∏ i ∈ I, g i := by
  have h1 := Label.prod_touchComponents_eq (σ := .ofCascade Ω R Λ) (hLR := T.hLR) fun X => ∏ i ∈ I.filter (κ · ∈ X), g i
  rw [hΛ] at h1
  exact h1.symm.trans (prod_eq_prod_components κ h g).symm

/-- **The factors of `χ_n(Ω_n ∖ Ω^∼_{n+1})`.** -/
theorem prod_oldTests (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R) :
    ((∏ X, (oldTests : LocalWeights f T Ω R Λ).val X V φ v A : ℝ≥0) : ℝ) =
      c.historyTests.regionTest n hk.le (t.label.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)))
        (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) := by
  rw [NNReal.coe_prod]
  by_cases hn : n = 0
  · subst hn
    rw [HistoryTests.regionTest_zero]
    refine prod_eq_one fun X _ => ?_
    simp only [oldTests, ofReal, ite_eq_left, Real.toNNReal_one, NNReal.coe_one]
  · rw [HistoryTests.regionTest_of_ne_zero _ hn]
    refine Eq.trans (prod_congr rfl fun X _ => ?_) (prod_components (T := T) hΛ (fun d => (C.r (n + 1) hk).cubeOf ((C.s n hk.le).centre d)) (fun d hd h => ?_)
      fun d => softChi c.historyTests.κs (c.historyTests.cubeTest.test n hk.le d (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) / c.historyTests.ε n))
    · simp only [oldTests, ofReal, ite_eq_right hn]
      exact Real.coe_toNNReal _ (prod_nonneg fun _ _ => softChi_nonneg _ _)
    · exact (mem_sdiff.1 (mem_inner.1 hd (centre_mem_sites d))).2 (mem_unionSites.2 (subset_enlarge _ (shrink_subset _ _ (mem_sdiff.1 (hΛR h)).1)))

/-- **The factors of the indicator of the region.** -/
theorem prod_region (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R) (s : ℝ≥0∞) :
    ((∏ X, (region (T := T) (f := f) hΛ s).val X V φ v A : ℝ≥0) : ℝ) = C.regionIndicator hk Ω R s Λ (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) := by
  have h1 := Label.prod_touchComponents_eq (σ := .ofCascade Ω R Λ) (hLR := T.hLR) fun X =>
    CubeSystem.componentIndicator hk Ω R s X (fluctMagnitude T.g (C.fluctOnBonds n hk _ A))
  rw [hΛ] at h1
  rw [NNReal.coe_prod, CubeSystem.regionIndicator_eq_prod hΛR, h1]
  exact prod_congr rfl fun X _ => Real.coe_toNNReal _ CubeSystem.componentIndicator_nonneg

/-- **The factors of the tests of the fluctuation.** -/
theorem prod_fluctTests (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {s : Finset (C.s (n + 1) hk).Idx}
    (hs : ∀ d ∈ s, Label.sCube hk d ∉ Λ) (hR : ∀ d ∈ R, Label.sCube hk d ∉ Λ) :
    ((∏ X, (fluctTests (T := T) (f := f) hΛ s).val X V φ v A : ℝ≥0) : ℝ) =
      fluctPassProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) s *
        fluctFailProduct hk (c.historyTests.ϑ n) (fluctMagnitude T.g (C.fluctOnBonds n hk _ A)) R := by
  rw [NNReal.coe_prod]
  refine Eq.trans (prod_congr rfl fun X _ => Real.coe_toNNReal _ (mul_nonneg (sharpProduct_mem_Icc ..).1 (sharpFailProduct_mem_Icc ..).1)) ?_
  rw [prod_mul_distrib]
  exact congrArg₂ (· * ·) (prod_components (T := T) hΛ (Label.sCube hk) hs _) (prod_components (T := T) hΛ (Label.sCube hk) hR _)

omit [CompactSpace G.carrier] [NeZero N] in
/-- The cubes of `𝖱` do not lie in the region `Λ_{n+1}`. -/
theorem sCube_notMem_of_mem_R (hΛR : Λ ⊆ C.cascadeStart hk Ω R) {d : (C.s (n + 1) hk).Idx} (hd : d ∈ R) : Label.sCube hk d ∉ Λ := fun h =>
  (mem_sdiff.1 (hΛR h)).2 (subset_enlarge _ (cover_subset_meet _ (mem_cover.2 ⟨d, hd, rfl⟩)))

open Classical in
/-- **The bound of the outer variable.** -/
theorem prod_bound (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (a : ℝ) :
    ((∏ X, (bound a : LocalWeights f T Ω R Λ).val X V φ v A : ℝ≥0) : ℝ) = if ∀ u, T.g * ‖LieSpace.val (A u)‖ ≤ a then 1 else 0 := by
  rw [NNReal.coe_prod]
  by_cases h : ∀ u, T.g * ‖LieSpace.val (A u)‖ ≤ a
  · rw [ite_eq_left h]
    refine prod_eq_one fun X _ => ?_
    simp only [bound, ofReal, ite_eq_left (fun u (_ : stepComp T Ω R Λ (.inr (.inr u)) = X.1) => h u), Real.toNNReal_one, NNReal.coe_one]
  · rw [ite_eq_right h]
    obtain ⟨u, hu⟩ := not_forall.1 h
    refine prod_eq_zero (mem_univ ⟨stepComp T Ω R Λ (.inr (.inr u)), stepComp_mem T hΛ (.inr (.inr u))⟩) ?_
    simp only [bound, ofReal, ite_eq_right (fun h1 : ∀ u', stepComp T Ω R Λ (.inr (.inr u')) = stepComp T Ω R Λ (.inr (.inr u)) →
      T.g * ‖LieSpace.val (A u')‖ ≤ a => hu (h1 u rfl)), Real.toNNReal_zero, NNReal.coe_zero]

end LocalWeights

end CoreTerm

end WilsonLoop

end CoreLean

end
