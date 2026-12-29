module

public import CoreLean.WilsonLoop.Core.BondCurvatureStokes
public import CoreLean.WilsonLoop.Core.Circulation
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Proof.LatticeInvariance

/-!
# Circulations under a lattice symmetry

## Main statements

* `LatticeSymm.circG_fieldEquiv` transports the oriented circulation, including its sign.
* `LatticeSymm.curvatureEnergy_fieldEquiv`: the curvature energy is invariant.

## Implementation notes

Use the existing additive action `h.fieldEquiv E`, the pullback along `h⁻¹`. On positive
bonds it reads the form at `h.preBond` and negates it if the orientation is reversed.
On plaquettes the two signs multiply and `squareBase` gives the new base point.

## References

Core, `def:grid-maps`(iii), `prop:polarisation`(ii), `lem:axial-poincare`.
[WL], `lem:lattice-invariance`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.LatticeSymm

open RetainedUnit (circG circG_swap)

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (h : LatticeSymm m) (B : Fin 4 × Site m → E)

/-- The signed pullback of an additive form along `h⁻¹` (Core, `def:grid-maps`(iii)). -/
theorem fieldEquiv_apply_signed (b : Fin 4 × Site m) :
    h.fieldEquiv E B b =
      if h.sign (h.preBond b).1 then B (h.preBond b) else -B (h.preBond b) := by
  rw [fieldEquiv_apply, bondSign, preBond_fst]
  cases hs : h.sign (h.perm.symm b.1) <;> simp [hs]

@[simp]
theorem norm_fieldEquiv_apply (b : Fin 4 × Site m) :
    ‖h.fieldEquiv E B b‖ = ‖B (h.preBond b)‖ := by
  rw [fieldEquiv_apply_signed]
  split <;> simp

variable [NeZero m]

/-- The squared ℓ² norm on positive bonds is invariant (Core, `lem:axial-poincare`). -/
theorem sum_norm_sq_fieldEquiv :
    ∑ b, ‖h.fieldEquiv E B b‖ ^ 2 = ∑ b, ‖B b‖ ^ 2 := by
  simp only [norm_fieldEquiv_apply]
  exact Equiv.sum_comp h.bondPerm.symm (fun b ↦ ‖B b‖ ^ 2)

/-- Under the signed pullback the circulation changes sign exactly when one of the
two directions is reversed (Core, `def:grid-maps`(iii)). -/
theorem circG_fieldEquiv (μ ν : Fin 4) (x : Site m) :
    circG (Function.curry (h.fieldEquiv E B)) (h.perm μ) (h.perm ν)
        (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) =
      if h.sign μ = h.sign ν then circG (Function.curry B) μ ν x
      else -circG (Function.curry B) μ ν x := by
  have hc (b) : B b = if h.sign b.1 then h.fieldEquiv E B (h.imageBond b)
      else -h.fieldEquiv E B (h.imageBond b) := by
    rw [fieldEquiv_apply_signed, preBond_imageBond]
    split <;> simp
  cases ha : h.sign μ <;> cases hb : h.sign ν <;>
    simp only [circG, Function.curry_apply, hc, imageBond, h.site_add_unit,
      eps_eq, squareBase, ha, hb, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      one_smul, neg_smul, sub_eq_add_neg] <;> abel_nf

/-- The curvature energy is invariant under a lattice symmetry. Reindex the
base point and then the unordered direction pair as in [WL] `lem:lattice-invariance`
(Core, `prop:box-denominator`). -/
theorem curvatureEnergy_fieldEquiv :
    curvatureEnergy (h.fieldEquiv E B) = curvatureEnergy B := by
  let C := h.fieldEquiv E B
  simp only [curvatureEnergy_eq_sum_lt, bondCurvature_eq_circG]
  rw [← sum_lt_comp_perm (fun μ ν ↦ ∑ x, ‖circG (Function.curry C) μ ν x‖ ^ 2) _ h.perm]
  · refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · have he (x : Site m) : ‖circG (Function.curry B) μ ν x‖ =
          ‖circG (Function.curry C) (h.perm μ) (h.perm ν)
            (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν))‖ := by
        unfold C
        rw [h.circG_fieldEquiv]
        split <;> simp
      simp only [he]
      exact (Equiv.sum_comp (h.siteEquiv.trans (Equiv.subRight _))
        (fun y ↦ ‖circG (Function.curry C) (h.perm μ) (h.perm ν) y‖ ^ 2)).symm
    · rfl
  · intro μ ν
    exact sum_congr rfl fun x _ ↦ by rw [circG_swap _ μ ν, norm_neg]

end CoreLean.WilsonLoop.LatticeSymm
