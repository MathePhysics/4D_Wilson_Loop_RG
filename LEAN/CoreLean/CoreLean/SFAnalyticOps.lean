/-
`thm:small-field`(ii), the operators: an operator on a finite-dimensional space whose values on every vector are analytic
is analytic as a continuous linear map, and the compressed inverse `cinv P T = PΠ(ΠTΠ + 1 - Π)^{-1}` of an analytic
family `T` is analytic where its kernel is invertible.

* `eclm`, `eclm_analyticAt`, `eclm_mul`, `eclm_one`, `eclm_inverse`;
* `apply_analyticAt`: the values of an analytic family of continuous linear maps;
* `cinv_analyticAt`.
-/
module

public import CoreLean.SFAnalyticTorus

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFAnalytic

open CompressedInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- An operator on a finite-dimensional space as a continuous linear map. -/
def eclm (T : Module.End ℂ V) : V →L[ℂ] V := LinearMap.toContinuousLinearMap T

@[simp] lemma eclm_apply (T : Module.End ℂ V) (v : V) : eclm T v = T v := rfl

lemma eclm_mul (S T : Module.End ℂ V) : eclm (S * T) = eclm S * eclm T := by ext v; rfl

lemma eclm_one : eclm (1 : Module.End ℂ V) = 1 := by ext v; rfl

lemma eclm_inverse (T : Module.End ℂ V) : eclm (Ring.inverse T) = Ring.inverse (eclm T) := by
  by_cases hT : IsUnit T
  · obtain ⟨u, rfl⟩ := hT
    have h1 : eclm (u : Module.End ℂ V) * eclm ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1 := by
      rw [← eclm_mul, Units.mul_inv, eclm_one]
    have h2 : eclm ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) * eclm (u : Module.End ℂ V) = 1 := by
      rw [← eclm_mul, Units.inv_mul, eclm_one]
    let w : (V →L[ℂ] V)ˣ := ⟨eclm (u : Module.End ℂ V), eclm ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V), h1, h2⟩
    rw [Ring.inverse_unit, show eclm (u : Module.End ℂ V) = (w : V →L[ℂ] V) from rfl, Ring.inverse_unit]
    rfl
  · rw [Ring.inverse_non_unit _ hT]
    have hT' : ¬ IsUnit (eclm T) := by
      intro hu
      obtain ⟨w, hw⟩ := hu
      apply hT
      refine ⟨⟨T, ((w⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V).toLinearMap, ?_, ?_⟩, rfl⟩
      · ext v
        have := congrArg (fun L : V →L[ℂ] V => L v) (Units.mul_inv w)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
        rw [hw] at this
        exact this
      · ext v
        have := congrArg (fun L : V →L[ℂ] V => L v) (Units.inv_mul w)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
        rw [hw] at this
        exact this
    rw [Ring.inverse_non_unit _ hT']
    ext v; rfl

/-- **An operator family whose values are analytic is analytic as a continuous linear map** (finite dimension). -/
lemma eclm_analyticAt {T : E → Module.End ℂ V} {p₀ : E} (hT : ∀ v, AnalyticAt ℂ (fun p => T p v) p₀) :
    AnalyticAt ℂ (fun p => eclm (T p)) p₀ := by
  let b := Module.finBasis ℂ V
  have e : ∀ p, eclm (T p) = ∑ i, ContinuousLinearMap.smulRightL ℂ V V
      (LinearMap.toContinuousLinearMap (b.coord i)) (T p (b i)) := by
    intro p
    ext w
    simp only [eclm_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    have hi : ∀ i, (ContinuousLinearMap.smulRightL ℂ V V (LinearMap.toContinuousLinearMap (b.coord i)) (T p (b i))) w =
        b.repr w i • T p (b i) := fun i => rfl
    simp only [hi]
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  simp only [e]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℂ V V (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _ |>.comp_of_eq
      (hT (b i)) rfl

/-- The values of an analytic family of operators are analytic. -/
lemma apply_analyticAt {T : E → Module.End ℂ V} {p₀ : E} (hT : AnalyticAt ℂ (fun p => eclm (T p)) p₀) (v : V) :
    AnalyticAt ℂ (fun p => T p v) p₀ :=
  clm_apply_analyticAt hT analyticAt_const

/-- **The compressed inverse of an analytic family is analytic** where its kernel is invertible. -/
lemma cinv_analyticAt (P : Module.End ℂ V) {T : E → Module.End ℂ V} {p₀ : E}
    (hT : ∀ v, AnalyticAt ℂ (fun p => T p v) p₀) (hK : IsUnit (ckern P (T p₀))) :
    ∀ v, AnalyticAt ℂ (fun p => cinv P (T p) v) p₀ := by
  have hk : AnalyticAt ℂ (fun p => eclm (ckern P (T p))) p₀ := eclm_analyticAt fun v => by
    simp only [ckern_apply]
    exact (((eclm P).analyticAt _).comp_of_eq (hT (P v)) rfl).add analyticAt_const
  have hku : IsUnit (eclm (ckern P (T p₀))) := by
    obtain ⟨u, hu⟩ := hK
    refine ⟨⟨eclm (u : Module.End ℂ V), eclm ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V), ?_, ?_⟩, by rw [← hu]⟩
    · rw [← eclm_mul, Units.mul_inv, eclm_one]
    · rw [← eclm_mul, Units.inv_mul, eclm_one]
  obtain ⟨w, hw⟩ := hku
  have hinv : AnalyticAt ℂ (fun p => Ring.inverse (eclm (ckern P (T p)))) p₀ := by
    have := (analyticAt_inverse (𝕜 := ℂ) w).comp_of_eq hk (by rw [hw])
    exact this
  have hc : AnalyticAt ℂ (fun p => eclm (cinv P (T p))) p₀ := by
    have e : ∀ p, eclm (cinv P (T p)) = eclm P * Ring.inverse (eclm (ckern P (T p))) := fun p => by
      rw [cinv, eclm_mul, eclm_inverse]
    simp only [e]
    exact analyticAt_const.mul hinv
  exact apply_analyticAt hc

end SFAnalytic
end CoreLean

end
