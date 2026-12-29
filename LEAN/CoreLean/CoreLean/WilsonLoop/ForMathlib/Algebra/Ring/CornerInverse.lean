module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Tactic.Abel

/-!
# Inverses in a corner of a ring, and their perturbation

For an idempotent `R` of a ring, `Y` is an *inverse of `A` in the corner of `R`* if `AY = YA = R`
and `RY = Y = YR`.  The last two conditions say that `Y` lies in the corner `R α R` of `R`
(Mathlib's `Subsemigroup.corner`, whose ring structure with unit `R` is `IsIdempotentElem.Corner`;
`IsCornerInverse.mem_corner`): on the range of `R`, `Y` inverts `A`, and `Y` vanishes off it.  For
`R = 1_S`, the restriction to the functions on a set `S` of bonds, this is the inverse of an
operator on the functions on `S`, extended by `0` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-second-entry`(iii), `thm:unit-lattice`(v), and the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`"); for continuous linear maps it is
`ContinuousLinearMap.IsInverseOn R Set.univ A Y`
(`ContinuousLinearMap.IsInverseOn.of_isCornerInverse`).

The Core inverts `x + Γ^0 + Γ^J` by two Neumann series: `x^{-1}1_S` inverts `x1_S`, and an
inverse `Y` of `A` is perturbed to an inverse of `A + Γ` by
`(A + Γ)^{-1} = Y(I + ΓY)^{-1} = Y + Y((I + ΓY)^{-1} - I)`, where `Γ = 1_SΓ1_S`.

## Main definitions

* `IsCornerInverse R A Y`: `AY = YA = R` and `RY = Y = YR`.

## Main statements

* `IsCornerInverse.isIdempotentElem`, `IsCornerInverse.mem_corner`, `IsCornerInverse.unique`:
  `R` is idempotent, `Y` lies in the corner of `R`, and `Y` is determined by `R` and `A`.
* `IsCornerInverse.smul_self`: `x^{-1}R` is an inverse of `xR` in the corner of `R`.
* `IsCornerInverse.add`: if `Y` is an inverse of `A` in the corner of `R`, `RΓ = Γ = ΓR` and `J` is
  an inverse of `1 + ΓY`, then `Y + Y(J - 1)` is an inverse of `A + Γ` in the corner of `R`.
* `IsCornerInverse.mul_sub_one_eq_sub_one_of_mul_eq`: there `R(J - 1) = J - 1`, so that for
  `Y = x^{-1}R` the inverse is `x^{-1}R + x^{-1}(J - 1)`.
-/

@[expose] public section

variable {α : Type*} [Ring α] {R A Y Y' Γ J : α}

/-- **`Y` is an inverse of `A` in the corner of `R`**: `AY = YA = R` and `RY = Y = YR`. -/
structure IsCornerInverse (R A Y : α) : Prop where
  /-- `AY = R`. -/
  right_inv : A * Y = R
  /-- `YA = R`. -/
  left_inv : Y * A = R
  /-- `RY = Y`: the outputs of `Y` lie in the range of `R`. -/
  idem_mul : R * Y = Y
  /-- `YR = Y`: `Y` reads its inputs through `R`. -/
  mul_idem : Y * R = Y

namespace IsCornerInverse

/-- **`R` is idempotent**: `RR = AYR = AY = R`. -/
theorem isIdempotentElem (h : IsCornerInverse R A Y) : IsIdempotentElem R :=
  calc R * R = A * Y * R := by rw [h.right_inv]
    _ = R := by rw [mul_assoc, h.mul_idem, h.right_inv]

/-- **`Y` lies in the corner of `R`** (Mathlib's `Subsemigroup.corner`). -/
theorem mem_corner (h : IsCornerInverse R A Y) : Y ∈ Subsemigroup.corner R :=
  (Subsemigroup.mem_corner_iff h.isIdempotentElem).2 ⟨h.idem_mul, h.mul_idem⟩

/-- **The inverse in a corner is unique**: `Y = YR = YAY' = RY' = Y'`. -/
theorem unique (h : IsCornerInverse R A Y) (h' : IsCornerInverse R A Y') : Y = Y' := by
  rw [← h.mul_idem, ← h'.right_inv, ← mul_assoc, h.left_inv, h'.idem_mul]

/-- **`x^{-1}R` is an inverse of `xR` in the corner of an idempotent `R`.** -/
theorem smul_self {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 α] [IsScalarTower 𝕜 α α]
    [SMulCommClass 𝕜 α α] (hR : IsIdempotentElem R) {x : 𝕜} (hx : x ≠ 0) :
    IsCornerInverse R (x • R) (x⁻¹ • R) where
  right_inv := by rw [smul_mul_smul, mul_inv_cancel₀ hx, one_smul, hR.eq]
  left_inv := by rw [smul_mul_smul, inv_mul_cancel₀ hx, one_smul, hR.eq]
  idem_mul := by rw [mul_smul_comm, hR.eq]
  mul_idem := by rw [smul_mul_assoc, hR.eq]

/-- `J - 1 = -ΓYJ` for a right inverse `J` of `1 + ΓY`. -/
theorem sub_one_eq_neg_mul_of_one_add_mul_mul_eq_one (hJ : (1 + Γ * Y) * J = 1) :
    J - 1 = -(Γ * Y * J) := by
  rw [add_mul, one_mul] at hJ
  rw [← hJ]
  abel

/-- `J - 1 = -JΓY` for a left inverse `J` of `1 + ΓY`. -/
theorem sub_one_eq_neg_mul_of_mul_one_add_mul_eq_one (hJ : J * (1 + Γ * Y) = 1) :
    J - 1 = -(J * (Γ * Y)) := by
  rw [mul_add, mul_one] at hJ
  rw [← hJ]
  abel

/-- **`J - 1` is compressed by `R` on the left**, for a right inverse `J` of `1 + ΓY` with
`RΓ = Γ`: `R(J - 1) = J - 1`. -/
theorem mul_sub_one_eq_sub_one_of_mul_eq (hΓ : R * Γ = Γ) (hJ : (1 + Γ * Y) * J = 1) :
    R * (J - 1) = J - 1 := by
  rw [sub_one_eq_neg_mul_of_one_add_mul_mul_eq_one hJ, mul_neg, ← mul_assoc, ← mul_assoc, hΓ]

/-- **`J - 1` is compressed by `R` on the right**, for a left inverse `J` of `1 + ΓY`, `Y` an
inverse in the corner of `R`: `(J - 1)R = J - 1`. -/
theorem sub_one_mul_eq_sub_one (h : IsCornerInverse R A Y) (hJ : J * (1 + Γ * Y) = 1) :
    (J - 1) * R = J - 1 := by
  rw [sub_one_eq_neg_mul_of_mul_one_add_mul_eq_one hJ, neg_mul, mul_assoc, mul_assoc, h.mul_idem]

/-- **The perturbation of an inverse in a corner** (Core, the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "Large `x`": `(x + Γ_S(𝐔, 𝐉))^{-1} = (x + Γ^0)^{-1} +
(x + Γ^0)^{-1}((I + Γ^J(x + Γ^0)^{-1})^{-1} - I)`): if `Y` is an inverse of `A` in the corner of
`R`, `RΓ = Γ = ΓR` and `J` is an inverse of `1 + ΓY`, then `Y + Y(J - 1)` is an inverse of `A + Γ`
in the corner of `R`. -/
theorem add (h : IsCornerInverse R A Y) (hΓ : R * Γ = Γ) (hΓ' : Γ * R = Γ)
    (hJ : (1 + Γ * Y) * J = 1) (hJ' : J * (1 + Γ * Y) = 1) :
    IsCornerInverse R (A + Γ) (Y + Y * (J - 1)) := by
  have hX : Y + Y * (J - 1) = Y * J := by
    rw [mul_sub, mul_one]
    abel
  rw [hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(A + Γ)YJ = (R + ΓY)J = R(1 + ΓY)J = R`
    rw [← mul_assoc, add_mul, h.right_inv, ← mul_one R, ← hΓ, mul_assoc, ← mul_add, mul_assoc, hJ,
      mul_one]
  · -- `YJ(A + Γ) = YJ(1 + ΓY)A = YA = R`
    have hA : A + Γ = (1 + Γ * Y) * A := by
      rw [add_mul, one_mul, mul_assoc, h.left_inv, hΓ']
    rw [hA, mul_assoc, ← mul_assoc J, hJ', one_mul, h.left_inv]
  · rw [← mul_assoc, h.idem_mul]
  · -- `JR = R + (J - 1)R = R + (J - 1)`
    have hJR : J * R = R + (J - 1) := by
      rw [← h.sub_one_mul_eq_sub_one hJ', sub_mul, one_mul]
      abel
    rw [mul_assoc, hJR, mul_add, h.mul_idem, ← hX]

end IsCornerInverse
