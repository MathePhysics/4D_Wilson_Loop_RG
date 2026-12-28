module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.OperatorProducts
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The regularised pseudo-inverse and its derivative

The pseudo-inverse `T⁺` of a linear map `T : E → F` of finite-dimensional inner product spaces jumps
where the rank of `T` changes.  For a self-adjoint `S` with `T S = 0` and `T^*T + S` invertible, a
regulariser on the kernel of `T`, the map `T' ↦ (T'^*T' + S)⁻¹ T'^*` is smooth near `T`, and at `T`
it is `T⁺`.  Its derivative is that of the pseudo-inverse of an injective map, `pinvDeriv T`, and
the additional term `A ↦ P A^* (1 - T T⁺)`, where `P = (T^*T + S)⁻¹ (1 - T⁺T)` has values in the
kernel of `T`.  So the derivative of `T' (T'^*T' + S)⁻¹ T'^*` at `T` has no additional term.

## Main definitions

* `ContinuousLinearMap.regPinv S T`: `(T^*T + S)⁻¹ T^*`.
* `ContinuousLinearMap.regKerInverse S T`: `P = (T^*T + S)⁻¹ (1 - T⁺T)`.

## Main statements

* `ContinuousLinearMap.regPinv_eq_pinv`.
* `ContinuousLinearMap.hasFDerivAt_regPinv`, `ContinuousLinearMap.hasFDerivAt_comp_regPinv`.

## Implementation notes

A Mathlib candidate, with `Analysis/Calculus/FDeriv/PseudoInverse.lean`, for
`Mathlib/Analysis/InnerProductSpace/Calculus.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms` (c), (d), `S-sec:symbols`
  ("Cosets"): the gauge parameter `(DᵀD)⁻¹Dᵀ` of the covariant derivative off the constants.
-/

@[expose] public section

noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (S : E →L[ℝ] E)
  (T : E →L[ℝ] F)

/-- **The regularised pseudo-inverse** `(T^*T + S)⁻¹ T^*`. -/
def regPinv : F →L[ℝ] E := Ring.inverse (adjoint T ∘L T + S) ∘L adjoint T

/-- The inverse of `T^*T + S` on the kernel of `T`. -/
def regKerInverse : E →L[ℝ] E := Ring.inverse (adjoint T ∘L T + S) ∘L (.id ℝ E - T.pinv ∘L T)

/-- The regularised pseudo-inverse of linear maps. -/
theorem toContinuousLinearMap_ringInverse_comp_adjoint (S : Module.End ℝ E) (T : E →ₗ[ℝ] F) :
    LinearMap.toContinuousLinearMap (Ring.inverse (T.adjoint ∘ₗ T + S) ∘ₗ T.adjoint) =
      regPinv (LinearMap.toContinuousLinearMap S) (LinearMap.toContinuousLinearMap T) := by
  have h : adjoint (LinearMap.toContinuousLinearMap T) =
      LinearMap.toContinuousLinearMap T.adjoint :=
    (LinearMap.adjoint_toContinuousLinearMap T).symm
  rw [regPinv, h]
  exact congrArg (· ∘L LinearMap.toContinuousLinearMap T.adjoint)
    (LinearMap.toContinuousLinearMap_ringInverse _)

/-- The rescaling of the regularised pseudo-inverse:
`(c²(T^*T + S))⁻¹ (c T)^* = c⁻¹ (T^*T + S)⁻¹ T^*`. -/
theorem regPinv_smul {c : ℝ} (hc : c ≠ 0) : regPinv (c ^ 2 • S) (c • T) = c⁻¹ • regPinv S T := by
  have h : adjoint (c • T) ∘L (c • T) + c ^ 2 • S = c ^ 2 • (adjoint T ∘L T + S) := by
    rw [map_smulₛₗ, smul_comp, comp_smul, smul_smul, smul_add, sq]
    rfl
  rw [regPinv, h, Ring.inverse_smul (pow_ne_zero 2 hc), map_smulₛₗ, smul_comp, comp_smul,
    smul_smul, regPinv]
  congr 1
  simp only [conj_trivial]
  field_simp

variable {S T}

variable (hS : adjoint S = S) (hTS : T ∘L S = 0)

include hS hTS in
/-- The regulariser vanishes on the range of `T⁺`. -/
theorem comp_pinv_eq_zero_of_comp_eq_zero : S ∘L T.pinv = 0 := by
  have h₁ : S ∘L adjoint T = 0 := by
    have h := congrArg adjoint hTS
    rwa [adjoint_comp, hS, map_zero] at h
  -- `T⁺ = (T⁺T) T⁺ = T^* (T⁺)^* T⁺`
  have h₂ : T.pinv = adjoint T ∘L adjoint T.pinv ∘L T.pinv := by
    rw [← comp_assoc, ← adjoint_comp, adjoint_pinv_comp_self, comp_assoc, pinv_comp_comp_pinv]
  rw [h₂, ← comp_assoc, h₁, zero_comp]

variable (hu : IsUnit (adjoint T ∘L T + S))

include hS hTS hu in
/-- **At `T` the regularised pseudo-inverse is `T⁺`.** -/
theorem regPinv_eq_pinv : regPinv S T = T.pinv := by
  have h : (adjoint T ∘L T + S) ∘L T.pinv = adjoint T := by
    rw [add_comp, comp_pinv_eq_zero_of_comp_eq_zero hS hTS, add_zero, comp_assoc]
    exact ContinuousLinearMap.coe_injective (LinearMap.adjoint_comp_comp_pinv (T : E →ₗ[ℝ] F))
  rw [regPinv]
  nth_rewrite 2 [← h]
  rw [← comp_assoc]
  exact (congrArg (· ∘L T.pinv) (Ring.inverse_mul_cancel _ hu)).trans (id_comp _)

include hS hTS hu in
/-- `(T^*T + S)⁻¹ = T⁺(T⁺)^* + P`. -/
theorem ringInverse_eq_add_regKerInverse : Ring.inverse (adjoint T ∘L T + S) =
    T.pinv ∘L adjoint T.pinv + regKerInverse S T := by
  have h := regPinv_eq_pinv hS hTS hu
  have h' : T.pinv ∘L adjoint T.pinv = Ring.inverse (adjoint T ∘L T + S) ∘L (T.pinv ∘L T) := by
    rw [← adjoint_pinv_comp_self, adjoint_comp, ← comp_assoc]
    exact congrArg (· ∘L adjoint T.pinv) h.symm
  rw [h', regKerInverse, ← comp_add, add_sub_cancel, comp_id]

include hS hTS hu in
/-- `P` has values in the kernel of `T`. -/
theorem comp_regKerInverse : T ∘L regKerInverse S T = 0 := by
  set Z : E →L[ℝ] E := adjoint T ∘L T + S
  set Q : E →L[ℝ] E := .id ℝ E - T.pinv ∘L T
  have hTQ : T ∘L Q = 0 := by rw [comp_sub, comp_id, comp_pinv_comp_self, sub_self]
  have hQT : Q ∘L adjoint T = 0 := by
    have h := congrArg adjoint hTQ
    rwa [adjoint_comp, map_zero, map_sub, adjoint_pinv_comp_self, adjoint_id] at h
  have hSQ : S ∘L Q = S := by
    rw [comp_sub, comp_id, ← comp_assoc, comp_pinv_eq_zero_of_comp_eq_zero hS hTS, zero_comp,
      sub_zero]
  have hQS : Q ∘L S = S := by
    rw [sub_comp, id_comp, comp_assoc, hTS, comp_zero, sub_zero]
  have hc : Z * Q = Q * Z := by
    change Z ∘L Q = Q ∘L Z
    rw [add_comp, comp_assoc, hTQ, comp_zero, hSQ, comp_add, ← comp_assoc, hQT, zero_comp, hQS]
  have hc' : Ring.inverse Z * Q = Q * Ring.inverse Z := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, hc, ← hu, mul_assoc,
      Units.mul_inv, mul_one]
  change T ∘L (Ring.inverse Z * Q) = 0
  rw [hc']
  change T ∘L (Q ∘L Ring.inverse Z) = 0
  rw [← comp_assoc, hTQ, zero_comp]

include hS hTS hu in
/-- **The derivative of the regularised pseudo-inverse** at `T`, along a family `B`:
`-T⁺ B' T⁺ + T⁺(T⁺)^* B'^* (1 - T T⁺) + P B'^* (1 - T T⁺)`. -/
theorem hasFDerivAt_regPinv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V → E →L[ℝ] F} {B' : V →L[ℝ] E →L[ℝ] F} {t : V} (hB : HasFDerivAt B B' t)
    (ht : B t = T) : ∃ F' : V →L[ℝ] F →L[ℝ] E, HasFDerivAt (fun s ↦ regPinv S (B s)) F' t ∧
      ∀ v, F' v = pinvDeriv T (B' v) +
        regKerInverse S T ∘L adjoint (B' v) ∘L (.id ℝ F - T ∘L T.pinv) := by
  subst ht
  have hJ := hB.adjoint
  refine ⟨_, (((hJ.clm_comp hB).add_const S).ringInverse hu).clm_comp hJ, fun v ↦ ?_⟩
  have h₁ (y) : Ring.inverse (adjoint (B t) ∘L B t + S) (adjoint (B t) y) = (B t).pinv y :=
    congr($(regPinv_eq_pinv hS hTS hu) y)
  have h₂ (y) : Ring.inverse (adjoint (B t) ∘L B t + S) y =
      (B t).pinv (adjoint (B t).pinv y) + regKerInverse S (B t) y :=
    congr($(ringInverse_eq_add_regKerInverse hS hTS hu) y)
  ext x
  have e := h₂ (adjoint (B' v) x - adjoint (B' v) (B t ((B t).pinv x)))
  simp only [add_apply, coe_comp, Function.comp_apply, compL_apply, flip_apply, neg_apply,
    mulLeftRight_apply, mul_def, ContinuousLinearEquiv.coe_coe, realAdjoint_apply, map_add, map_neg,
    pinvDeriv_apply, sub_apply, id_apply, map_sub, h₁] at e ⊢
  linear_combination (norm := module) e

include hS hTS hu in
/-- **The derivative of `T' (T'^*T' + S)⁻¹ T'^*`** at `T`, along a family `B`: that of the
projection onto the range of an injective map, since `T P = 0`. -/
theorem hasFDerivAt_comp_regPinv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V → E →L[ℝ] F} {B' : V →L[ℝ] E →L[ℝ] F} {t : V} (hB : HasFDerivAt B B' t)
    (ht : B t = T) :
    HasFDerivAt (fun s ↦ B s ∘L regPinv S (B s)) (compPinvDeriv T ∘L B') t := by
  obtain ⟨F', hF, hF'⟩ := hasFDerivAt_regPinv hS hTS hu hB ht
  refine (hB.clm_comp hF).congr_fderiv (ext fun v ↦ ?_)
  have h := comp_pinv_comp_adjoint_pinv T
  subst ht
  have h' : B t ∘L F' v = -(B t ∘L (B t).pinv ∘L B' v ∘L (B t).pinv) +
      adjoint (B t).pinv ∘L adjoint (B' v) ∘L (.id ℝ F - B t ∘L (B t).pinv) := by
    rw [hF', comp_add, ← comp_assoc _ (regKerInverse S (B t)), comp_regKerInverse hS hTS hu,
      zero_comp, add_zero, pinvDeriv_apply, comp_add, comp_neg]
    conv_rhs => rw [← h]
    simp only [comp_assoc]
  change B t ∘L F' v + B' v ∘L regPinv S (B t) = _
  rw [h', regPinv_eq_pinv hS hTS hu, comp_apply, compPinvDeriv_apply, adjoint_comp, adjoint_comp,
    adjoint_id_sub_comp_pinv, sub_comp, id_comp, comp_assoc, comp_assoc]
  abel

end ContinuousLinearMap
