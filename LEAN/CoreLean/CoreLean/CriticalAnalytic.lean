import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Analytic curves tangent to the kernel of a constraint. -/

namespace CoreLean.Critical

open Filter Topology

/-- A tangent direction in the kernel of a surjective analytic constraint is
the velocity of a real analytic curve in the zero fibre. -/
theorem critical_analytic_curve {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : E → F} {Q : E →L[ℝ] F} (hX : AnalyticAt ℝ X 0) (hX₀ : X 0 = 0)
    (hD : HasFDerivAt X Q 0) (hQ : Function.Surjective Q) (δ : E) (hδ : Q δ = 0) :
    ∃ γ : ℝ → E, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ δ 0 ∧
      ∀ᶠ t in 𝓝 0, X (γ t) = 0 := by
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨H, hH⟩ := Q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hQ)
  let Hc : F →L[ℝ] E := H.toContinuousLinearMap
  let T : ℝ × F →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ F).smulRight δ + Hc.comp (ContinuousLinearMap.snd ℝ ℝ F)
  let P (p : ℝ × F) := (p.1, X (T p))
  have hT (p : ℝ × F) : T p = p.1 • δ + Hc p.2 := rfl
  have hQt : Q.comp T = ContinuousLinearMap.snd ℝ ℝ F := by
    apply ContinuousLinearMap.ext
    intro p
    change Q (T p) = p.2
    rw [hT, map_add, map_smul, hδ, smul_zero, zero_add]
    exact DFunLike.congr_fun hH p.2
  have hA : AnalyticAt ℝ P 0 := by
    exact ((ContinuousLinearMap.fst ℝ ℝ F).analyticAt 0).prod
      (hX.comp_of_eq (T.analyticAt 0) (T.map_zero))
  have hP₀ : P 0 = 0 := by simp [P, hX₀]
  let idE := ContinuousLinearEquiv.refl ℝ (ℝ × F)
  have hF : HasFDerivAt P (idE : ℝ × F →L[ℝ] ℝ × F) 0 := by
    have hD' : HasFDerivAt X Q (T 0) := by simpa only [map_zero] using hD
    have hF₀ := (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.prodMk
      (hD'.comp 0 T.hasFDerivAt)
    have hid : (ContinuousLinearMap.fst ℝ ℝ F).prod (ContinuousLinearMap.snd ℝ ℝ F) =
        (idE : ℝ × F →L[ℝ] ℝ × F) := by
      apply ContinuousLinearMap.ext
      intro p
      exact Prod.eta p
    rw [hQt, hid] at hF₀
    exact hF₀
  have hStrict : HasStrictFDerivAt P (idE : ℝ × F →L[ℝ] ℝ × F) 0 := by
    rw [← hF.fderiv]
    exact hA.hasStrictFDerivAt
  let I := hStrict.localInverse P idE 0
  have hI₀ : I 0 = 0 := by
    simpa only [hP₀] using hStrict.localInverse_apply_image
  have hIAnalytic : AnalyticAt ℝ I 0 := by
    have e := (hStrict.toOpenPartialHomeomorph P).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hA hF.fderiv
    change AnalyticAt ℝ I (P 0) at e
    rwa [hP₀] at e
  have hIDeriv : HasFDerivAt I (idE.symm : ℝ × F →L[ℝ] ℝ × F) 0 := by
    simpa only [hP₀] using hStrict.to_localInverse.hasFDerivAt
  have hPI : ∀ᶠ y in 𝓝 0, P (I y) = y := by
    simpa only [hP₀] using hStrict.eventually_right_inverse
  let line (t : ℝ) : ℝ × F := (t, 0)
  have hLineAnalytic : AnalyticAt ℝ line 0 := analyticAt_id.prod analyticAt_const
  have hLineDeriv : HasDerivAt line (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : F))
  have hBase : line 0 = 0 := rfl
  have hComp := hIAnalytic.comp_of_eq hLineAnalytic hBase
  refine ⟨fun t => T (I (line t)), ?_,
    (T.analyticAt _).comp hComp, ?_, ?_⟩
  · change T (I 0) = 0
    rw [hI₀, map_zero]
  · have ht := T.hasFDerivAt.comp_hasDerivAt 0 (hIDeriv.comp_hasDerivAt_of_eq 0 hLineDeriv rfl)
    have he : T (idE.symm ((1 : ℝ), (0 : F))) = δ := by
      change T (1, 0) = δ
      simp [hT]
    rw [ContinuousLinearEquiv.coe_coe, he] at ht
    exact ht
  · filter_upwards [hLineAnalytic.continuousAt.tendsto.eventually hPI] with t ht
    exact congrArg Prod.snd ht

end CoreLean.Critical
