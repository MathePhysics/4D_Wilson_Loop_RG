module

public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The weighted action as a function of the weight

`plaquetteActionOn W ζ U` and `plaquetteAction ζ U` are linear in the weight `ζ`.

## Main statements

* `CoreLean.WilsonLoop.plaquetteActionOn_add_weight`, `plaquetteActionOn_sub_weight`,
  `plaquetteActionOn_smul_weight`, `plaquetteAction_sum`.
* `CoreLean.WilsonLoop.plaquetteActionOn_eq_ite_of_subset`: the action of the plaquettes in
  a subset.
* `CoreLean.WilsonLoop.plaquetteActionOn_single`: the weight `1` at one plaquette.
* `CoreLean.WilsonLoop.plaquetteAction_eq_sum_fiber`: the splitting by the layers.

## References

* Core, `def:support`(iii), `def:box-weight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m : ℕ} [NeZero m] (W : Finset (Site m)) (ζ ζ' : Site m × Fin 4 × Fin 4 → ℝ)
  (U : Config N m)

/-- The weighted action for a sum of two weights. -/
theorem plaquetteActionOn_add_weight :
    plaquetteActionOn W (ζ + ζ') U = plaquetteActionOn W ζ U + plaquetteActionOn W ζ' U := by
  simp only [plaquetteActionOn, Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]

/-- The weighted action for a difference of two weights. -/
theorem plaquetteActionOn_sub_weight :
    plaquetteActionOn W (ζ - ζ') U = plaquetteActionOn W ζ U - plaquetteActionOn W ζ' U := by
  simp only [plaquetteActionOn, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

/-- The weighted action for a multiple of a weight. -/
theorem plaquetteActionOn_smul_weight (g : ℝ) :
    plaquetteActionOn W (g • ζ) U = g * plaquetteActionOn W ζ U := by
  simp only [plaquetteActionOn, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_sum]

omit W ζ' in
/-- **The weighted action of the plaquettes in a subset** `Y ⊆ W` is the action on `W` with the
weight cut off to them. -/
theorem plaquetteActionOn_eq_ite_of_subset {Y W : Finset (Site m)} (h : Y ⊆ W) :
    plaquetteActionOn Y ζ U =
      plaquetteActionOn W (fun p ↦ if p ∈ plaquettesIn Y then ζ p else 0) U := by
  have hYW : plaquettesIn Y ⊆ plaquettesIn W := fun p hp ↦
    mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, (mem_plaquettesIn.1 hp).2.trans h⟩
  rw [plaquetteActionOn, plaquetteActionOn, ← sum_subset hYW fun p _ hp ↦ by
    rw [ite_eq_right hp, Complex.ofReal_zero, zero_mul]]
  exact sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]

omit W ζ ζ' U in
/-- The action on a support with the weight `1` of one of its plaquettes is the term of this
plaquette. -/
theorem plaquetteActionOn_single {W : Finset (Site m)} {p : Site m × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn W) (U : Config N m) :
    plaquetteActionOn W (Pi.single p 1) U = actionTerm U p.2.1 p.2.2 p.1 := by
  rw [plaquetteActionOn, sum_eq_single_of_mem p hp fun q _ hq ↦ by
    rw [Pi.single_eq_of_ne hq, Complex.ofReal_zero, zero_mul], Pi.single_eq_same,
    Complex.ofReal_one, one_mul]

omit W ζ ζ' in
/-- The weighted action of the lattice for a sum of weights. -/
theorem plaquetteAction_sum {ι : Type*} (s : Finset ι) (w : ι → Site m × Fin 4 × Fin 4 → ℝ) :
    plaquetteAction (∑ i ∈ s, w i) U = ∑ i ∈ s, plaquetteAction (w i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using plaquetteAction_smul 0 (0 : Site m × Fin 4 × Fin 4 → ℝ) U
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, plaquetteAction_add, ih]

omit W ζ ζ' in
/-- **The weighted action as the sum over the values of a function of the plaquettes**, as the layer
of the base. -/
theorem plaquetteAction_eq_sum_fiber (ζ : Site m × Fin 4 × Fin 4 → ℝ)
    {s : Site m × Fin 4 × Fin 4 → ℕ} {n : ℕ} (hs : ∀ p, s p ≤ n) :
    plaquetteAction ζ U =
      ∑ l ∈ range (n + 1), plaquetteAction (fun p ↦ if s p = l then ζ p else 0) U := by
  rw [← plaquetteAction_sum]
  congr 1
  funext p
  rw [Finset.sum_apply, sum_ite_eq, ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (hs p)))]

end CoreLean.WilsonLoop
