module

public import CoreLean.WilsonLoop.Core.StepArgRotation
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# The conjugate of a rotation

Core, the proof of `thm:step-density` ("The rotations and the boundary fields"): a rotation `r` with `‖Ad_r^{±1}‖ ≤ 1 + θ` turns a field with values in `𝔤` into one whose
part in `i𝔤` is of the order `θ`. The core takes `r` positive by the polar decomposition in `G^c`. Here the bound is read off from `r` and its conjugate `r̄ = (r^*)^{-1}`:
`Ad_r X - (Ad_r X)^* = Ad_r X - Ad_{r̄} X = Ad_{r̄}(Ad_H X - X)` with the positive matrix `H = r^*r`, so that no decomposition in the group is needed.

* `norm_mul_norm_inv_le`: `‖H‖‖H⁻¹‖ ≤ K` if `‖Ad_H‖ ≤ K`.
* `norm_sub_algebraMap_le`: `‖H - c‖ ≤ ‖H‖ - c` with `c = ‖H⁻¹‖⁻¹`, for a positive invertible element.
* `norm_Ad_sub_le_of_pos`: `‖Ad_H Z - Z‖ ≤ 2(K - 1)‖Z‖` for a positive matrix `H` with `‖Ad_H‖ ≤ K`.
* `AdBound.norm_sub_conj_le`: `‖Ad_r X - Ad_{r̄} X‖ ≤ 12θ‖X‖` for `‖Ad_r^{±1}‖ ≤ 1 + θ`, `θ ≤ 1`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The condition number of a matrix is at most the norm of its adjoint action**, which is tested at the matrices of rank one. -/
theorem norm_mul_norm_inv_le {H : GLN} {K : ℝ} (hK : 0 ≤ K) (h : ∀ Z : Mat, ‖Ad H Z‖ ≤ K * ‖Z‖) : ‖(H : Mat)‖ * ‖((H⁻¹ : GLN) : Mat)‖ ≤ K := by
  obtain ⟨T, hT⟩ : ∃ T, T = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (H : Mat) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) ((H⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have key : ∀ x y : EuclideanSpace ℂ (Fin N), ‖T x‖ * ‖ContinuousLinearMap.adjoint T' y‖ ≤ K * (‖x‖ * ‖y‖) := fun x y => by
    have h1 := h ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ x y))
    have e1 : ‖Ad H ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ x y))‖ = ‖T * InnerProductSpace.rankOne ℂ x y * T'‖ := by
      change ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (_ * _ * _)‖ = _
      rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hT, hT']
    have e2 : ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ x y)‖ = ‖x‖ * ‖y‖ := by
      change ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) _‖ = _
      rw [StarAlgEquiv.apply_symm_apply, InnerProductSpace.norm_rankOne]
    have e3 : T * InnerProductSpace.rankOne ℂ x y * T' = InnerProductSpace.rankOne ℂ (T x) (ContinuousLinearMap.adjoint T' y) := by
      rw [← InnerProductSpace.rankOne_comp, ← InnerProductSpace.comp_rankOne]
      rfl
    rw [e1, e2, e3, InnerProductSpace.norm_rankOne] at h1
    exact h1
  have e4 : ‖((H⁻¹ : GLN) : Mat)‖ = ‖ContinuousLinearMap.adjoint T'‖ := by
    rw [LinearIsometryEquiv.norm_map, hT']
    rfl
  have e5 : ‖(H : Mat)‖ = ‖T‖ := by rw [hT]; rfl
  rw [e4, e5]
  -- the supremum over `x`, then over `y`
  have k1 : ∀ y, ‖T‖ * ‖ContinuousLinearMap.adjoint T' y‖ ≤ K * ‖y‖ := fun y => by
    have k2 : ‖‖ContinuousLinearMap.adjoint T' y‖ • T‖ ≤ K * ‖y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [ContinuousLinearMap.smul_apply, norm_smul, norm_norm, mul_comm]
      exact (key x y).trans (le_of_eq (by ring))
    rwa [norm_smul, norm_norm, mul_comm] at k2
  have k3 : ‖‖T‖ • ContinuousLinearMap.adjoint T'‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun y => ?_
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_norm]
    exact k1 y
  rwa [norm_smul, norm_norm] at k3

/-- **A positive invertible element lies between `c = ‖H⁻¹‖⁻¹` and `‖H‖`**, so that `‖H - c‖ ≤ ‖H‖ - c`. -/
theorem norm_sub_algebraMap_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {H : Aˣ} (hH : 0 ≤ (H : A)) {c d : ℝ}
    (hc : c = ‖((H⁻¹ : Aˣ) : A)‖⁻¹) (hd : ‖(H : A)‖ ≤ d) : ‖(H : A) - algebraMap ℝ A c‖ ≤ d - c := by
  have h2 : 0 < ‖((H⁻¹ : Aˣ) : A)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have k1 : 0 ≤ ((H⁻¹ : Aˣ) : A) := CFC.inv_nonneg_of_nonneg H hH
  obtain ⟨b, hb⟩ : ∃ b : Aˣ, b = Units.map (algebraMap ℝ A).toMonoidHom (Units.mk0 _ h2.ne') := ⟨_, rfl⟩
  have k2 : ((H⁻¹ : Aˣ) : A) ≤ (b : A) := by
    rw [hb]
    exact IsSelfAdjoint.le_algebraMap_norm_self _ (IsSelfAdjoint.of_nonneg k1)
  have k3 := CStarAlgebra.inv_le_inv k1 k2
  rw [inv_inv] at k3
  have h4 : algebraMap ℝ A c ≤ (H : A) := by
    refine le_trans (le_of_eq ?_) k3
    rw [hb, ← map_inv, hc]
    rfl
  have h5 : (H : A) - algebraMap ℝ A c ≤ algebraMap ℝ A (d - c) := by
    rw [map_sub]
    exact sub_le_sub_right ((IsSelfAdjoint.le_algebraMap_norm_self _ (IsSelfAdjoint.of_nonneg hH)).trans (algebraMap_mono A hd)) _
  have h6 : c ≤ ‖(H : A)‖ := by
    have k4 : 1 ≤ ‖(H : A)‖ * ‖((H⁻¹ : Aˣ) : A)‖ := by
      have k5 := norm_mul_le (H : A) ((H⁻¹ : Aˣ) : A)
      rwa [Units.mul_inv, CStarRing.norm_one] at k5
    rw [hc]
    exact (inv_le_iff_one_le_mul₀ h2).2 k4
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h5 (sub_nonneg.2 h4)).trans (le_of_eq ?_)
  rw [norm_algebraMap', Real.norm_of_nonneg (sub_nonneg.2 (h6.trans hd))]

/-- **The adjoint action of a positive matrix** `H` with `‖Ad_H‖ ≤ K` is within `2(K - 1)` of the identity. -/
theorem norm_Ad_sub_le_of_pos {H : GLN} (hH : 0 ≤ (H : Mat)) {K : ℝ} (hK : 1 ≤ K) (h : ∀ Z : Mat, ‖Ad H Z‖ ≤ K * ‖Z‖) (Z : Mat) :
    ‖Ad H Z - Z‖ ≤ 2 * (K - 1) * ‖Z‖ := by
  rcases subsingleton_or_nontrivial Mat with hs | hs
  · rw [Subsingleton.elim (Ad H Z - Z) 0, norm_zero]
    exact mul_nonneg (by linarith only [hK]) (norm_nonneg Z)
  have h1 := norm_mul_norm_inv_le (zero_le_one.trans hK) h
  have h2 : 0 < ‖((H⁻¹ : GLN) : Mat)‖ := norm_pos_iff.2 (Units.ne_zero _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖((H⁻¹ : GLN) : Mat)‖⁻¹ := ⟨_, rfl⟩
  have h3 : ‖(H : Mat)‖ ≤ K * c := by rw [hc, ← div_eq_mul_inv]; exact (le_div_iff₀ h2).2 h1
  obtain ⟨D, hD⟩ : ∃ D : Mat, D = (H : Mat) - algebraMap ℝ Mat c := ⟨_, rfl⟩
  have h5 : ‖D‖ ≤ (K - 1) * c := by
    rw [hD]
    exact (norm_sub_algebraMap_le hH hc h3).trans (le_of_eq (by ring))
  -- the two factors
  have e : Ad H Z - Z = D * Z * ((H⁻¹ : GLN) : Mat) - Z * D * ((H⁻¹ : GLN) : Mat) := by
    have k1 : algebraMap ℝ Mat c * Z = Z * algebraMap ℝ Mat c := Algebra.commutes c Z
    have k2 : Z * (H : Mat) * ((H⁻¹ : GLN) : Mat) = Z := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [hD, sub_mul, mul_sub, sub_mul, sub_mul, k2, k1]
    change (H : Mat) * Z * ((H⁻¹ : GLN) : Mat) - Z = _
    abel
  have h6 : ‖((H⁻¹ : GLN) : Mat)‖ * c = 1 := by rw [hc]; exact mul_inv_cancel₀ h2.ne'
  have h7 : ‖D * Z * ((H⁻¹ : GLN) : Mat)‖ ≤ (K - 1) * ‖Z‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))) h2.le).trans (le_of_eq ?_))
    linear_combination (K - 1) * ‖Z‖ * h6
  have h8 : ‖Z * D * ((H⁻¹ : GLN) : Mat)‖ ≤ (K - 1) * ‖Z‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))) h2.le).trans (le_of_eq ?_))
    linear_combination (K - 1) * ‖Z‖ * h6
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h7, h8]

/-- **The adjoint actions of a rotation and of its conjugate** differ by at most `12θ`, if `‖Ad_r^{±1}‖ ≤ 1 + θ`. -/
theorem AdBound.norm_sub_conj_le {r : GLN} {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : AdBound r (1 + θ)) (X : Mat) : ‖Ad r X - Ad (conjU r) X‖ ≤ 12 * θ * ‖X‖ := by
  obtain ⟨H, hH⟩ : ∃ H : GLN, H = (conjU r)⁻¹ * r := ⟨_, rfl⟩
  have e1 : (H : Mat) = star (r : Mat) * (r : Mat) := by
    rw [hH]
    unfold conjU
    rw [inv_inv, Units.val_mul]
    rfl
  have hp : 0 ≤ (H : Mat) := by rw [e1]; exact star_mul_self_nonneg _
  have h0 : 0 ≤ 1 + θ := by linarith only [hθ]
  have h1 : ∀ Z : Mat, ‖Ad H Z‖ ≤ (1 + θ) * (1 + θ) * ‖Z‖ := fun Z => by
    rw [hH, Ad_mul, mul_assoc]
    exact ((hr.conj _).2).trans (mul_le_mul_of_nonneg_left (hr Z).1 h0)
  have h2 := norm_Ad_sub_le_of_pos hp (K := (1 + θ) * (1 + θ)) (by linarith only [hθ, mul_nonneg hθ hθ]) h1 X
  have e2 : Ad r X - Ad (conjU r) X = Ad (conjU r) (Ad H X - X) := by
    rw [Ad_sub, ← Ad_mul, hH, mul_inv_cancel_left]
  rw [e2]
  refine ((hr.conj _).1).trans ((mul_le_mul_of_nonneg_left h2 h0).trans ?_)
  have h3 : (1 + θ) * (2 * ((1 + θ) * (1 + θ) - 1)) ≤ 12 * θ := by
    have k1 := mul_le_mul_of_nonneg_left hθ1 hθ
    have k2 := mul_le_mul_of_nonneg_left hθ1 (mul_nonneg hθ hθ)
    linarith only [k1, k2, hθ]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg X))

end CoreLean.WilsonLoop

end
