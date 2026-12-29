module

public import CoreLean.ActionTorus
public import CoreLean.WilsonLoop.Core.BondCurvatureStokes
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The curvature energy on a set of plaquettes

## Main definitions

* `curvatureEnergyOn A P` sums the squared norms of the curvature of `A` on the plaquettes
  of `P`.

## Main statements

* `curvatureEnergyOn_univ`: on all positive plaquettes of the torus it is `curvatureEnergy A`.
* `curvatureEnergy_eq_sum_lt` writes the energy in the order of the pairing in Core `eq:pairing`.
* `curvatureEnergyOn_filter_of_support` restricts the sum to plaquettes incident to a set of sites.

## Implementation notes

The definition uses `bondCurvature`. `curvatureEnergyOn_eq_sum_circG` gives the same sum in terms
of upstream's `RetainedUnit.circG` of the curried form.

## References

Core, `lem:axial-poincare`, `lem:box-gauges`(iii), `eq:pairing`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The squared `ℓ²` norm of the curvature on a set of plaquettes (Core `lem:axial-poincare`). -/
noncomputable def curvatureEnergyOn (A : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4)) : ℝ :=
  ∑ p ∈ P, ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2

/-- The curvature energy on a set of plaquettes is nonnegative. -/
theorem curvatureEnergyOn_nonneg (A : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4)) : 0 ≤ curvatureEnergyOn A P :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The curvature energy grows with the set of plaquettes. -/
theorem curvatureEnergyOn_mono (A : Fin 4 × Site m → E) {P P' : Finset (Site m × Fin 4 × Fin 4)}
    (h : P ⊆ P') : curvatureEnergyOn A P ≤ curvatureEnergyOn A P' :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _

variable [NeZero m]

/-- The curvature energy on a set of plaquettes in terms of upstream's circulations. -/
theorem curvatureEnergyOn_eq_sum_circG (A : Fin 4 × Site m → E)
    (P : Finset (Site m × Fin 4 × Fin 4)) : curvatureEnergyOn A P =
      ∑ p ∈ P, ‖RetainedUnit.circG (Function.curry A) p.2.1 p.2.2 p.1‖ ^ 2 := by
  simp only [curvatureEnergyOn, bondCurvature_eq_circG]

/-- The half sum in `curvatureEnergy` counts each plane once, as in Core `eq:pairing`. -/
theorem curvatureEnergy_eq_sum_lt (A : Fin 4 × Site m → E) :
    curvatureEnergy A = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
      ∑ x, ‖bondCurvature A μ ν x‖ ^ 2 else 0 := by
  rw [RetainedSmallField.sum_lt_half _ (fun μ ν ↦ by
    simp only [bondCurvature_swap _ ν μ, norm_neg]) (fun μ ↦ by simp),
    curvatureEnergy, ← mul_sum, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- On all positive plaquettes of the torus, the sum is the energy, which counts all ordered
pairs of directions with weight `1/2` (Core `eq:pairing`). -/
@[simp]
theorem curvatureEnergyOn_univ (A : Fin 4 × Site m → E) :
    curvatureEnergyOn A (plaquettesIn univ) = curvatureEnergy A := by
  simp only [curvatureEnergy_eq_sum_lt, curvatureEnergyOn, plaquettesIn, sum_filter,
    subset_univ, and_true, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun ν _ ↦ by split_ifs <;> simp

omit [NeZero m] in
/-- Only plaquettes incident to `Q` contribute when every nonzero bond has an end in `Q`
(Core, second assertion of `lem:axial-poincare`). -/
theorem curvatureEnergyOn_filter_of_support {A : Fin 4 × Site m → E} {Q : Finset (Site m)}
    (hsupp : ∀ b, A b ≠ 0 → b.2 ∈ Q ∨ b.2 + unit m b.1 ∈ Q)
    (P : Finset (Site m × Fin 4 × Fin 4)) :
    curvatureEnergyOn A (P.filter fun p ↦ ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) Q) =
      curvatureEnergyOn A P := by
  refine sum_filter_of_ne ?_
  rintro ⟨x, μ, ν⟩ _ hn hd
  have hz (i : Fin 4) (y : Site m) (hy : y ∈ plaqCorners x μ ν)
      (hy' : y + unit m i ∈ plaqCorners x μ ν) : A (i, y) = 0 := by
    by_contra h
    exact (hsupp _ h).elim (disjoint_left.mp hd hy) (disjoint_left.mp hd hy')
  apply hn
  rw [bondCurvature_apply, ← unit, ← unit]
  rw [hz μ x (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz ν x (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz ν (x + unit m μ) (by simp [plaqCorners]) (by simp [plaqCorners]),
    hz μ (x + unit m ν) (by simp [plaqCorners]) (by rw [add_right_comm]; simp [plaqCorners])]
  simp

end CoreLean.WilsonLoop
