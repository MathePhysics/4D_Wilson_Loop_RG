module

public import CoreLean.WilsonLoop.Core.StepFluctBound

@[expose] public section

/-!
# The outer field at the boundary of the inner region

The tests of the region give the same answer for the outer variable `A'^out` and for the outer field `A^out = Ψ_{n+1}(A'^out)` (`prop:boundary-change`(iii)). So the outer field is below the threshold at
the bonds of `𝖻^∂(Λ_{n+1})`, as `prop:inner-exponent` and `eq:inner-integral` use it.

* `HistoryTests.StepIdentitySetting.outerField_lt_of_mem_bondsAtBoundary`.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- **The outer field is below the threshold at the bonds of `𝖻^∂(Λ)`**, at a field of the support at which the outer tests do not vanish. -/
theorem outerField_lt_of_mem_bondsAtBoundary {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) (hw : w ∈ T.regularSet Ω Vout) (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) (T.fibreField Ω w (T.outField Ω Vout)) ≠ 0)
    (hAo : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) (hΛ : Λ ⊆ C.cascadeStart hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R)
    (ht' : t' ≤ H.ϑ n) (h0 : (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerTests Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout ≠ 0) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsAtBoundary hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region Λ) :
    fluctMagnitude T.g (C.fluctOnBonds n hk _ ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) b < H.ϑ n := by
  have hS := T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _
      ((T.containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)) hw hP
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout with hSdef
  have hst := T.minimiserSetting
  have hHolds : B.Holds O H K.eM₁ K.R₂ := hB C H hst
  have h1 : C.regionIndicator hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region R t' Λ (fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout)) ≠ 0 := fun h2 => by
    refine h0 ?_
    unfold BoundaryChangeStep.outerTests BoundaryChangeStep.regionChangeWeight
    rw [h2, zero_mul, zero_mul]
  -- the variable with the inner part `0`
  have hin : (0 : (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerBonds Λ → LieSpace S.P.hG) ∈ boundaryDomain S.g := by
    intro b
    simp
  have hA' : (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerOuterFluct S.P.hG Λ 0 Aout ∈ S.preDomain := by
    have hp : (Aout, (0 : (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerBonds Λ → LieSpace S.P.hG)) ∈ (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerOuterEquiv S.P.hG Λ ⁻¹' S.preDomain := by
      rw [S.innerOuterEquiv_preimage_preDomain hΛ]
      exact ⟨hAo, hin⟩
    rwa [Set.mem_preimage, Label.StepChoice.innerOuterEquiv_apply] at hp
  have h2 := hHolds.regionIndicator_stepChange hS hA' ht' R Λ
  rw [S.change_innerOuterFluct hΛ, S.fluct_innerOuterFluct, S.fluct_innerOuterFluct, CubeSystem.regionIndicator_innerOuterFluct, CubeSystem.regionIndicator_innerOuterFluct] at h2
  have h3 := CubeSystem.regionIndicator_ne_zero_iff.1 (h2.trans_ne h1)
  exact (CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion (hk := hk) (Ω := (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region) (R := R)
    (a := fluctMagnitude S.g (C.fluctOnBonds n hk _ (S.outerField Λ Aout))) (t := t') (by rw [h3]; exact hb)).trans_le ht'

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean

end
