module

public import CoreLean.WilsonLoop.Core.OneLoopFibreSymbol

/-!
# The two orders of the internal lines in a one-loop trace

## Main definitions

* `OneLoopFibreSymbol.add`: the sum of two one-loop symbols of the same degree.
* `OneLoopFibreSymbol.mono`, `OneLoopFibreSymbol.constSMul`: a one-loop symbol with a larger
  constant, and its multiples.

## Main statements

* `OneLoopFibreSymbol.sum_add_eq_of_shift` puts the two orders of the internal
  momenta in a trace into the common order `p', p' + p`.

## Implementation notes

The translation `χ ↦ χ - ψ` preserves the complement of the subgroup `ℤψ`, whatever the order of
`ψ`.  The two symbols stay separate up to this point, since that of the shifted order is singular
at `ψ`, not at `-ψ`.

## References

Supplement `S-sec:symbols`, `S-eq:theta-trace`, `S-prop:current-terms` (d).
-/

@[expose] public section

open Filter Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace OneLoopFibreSymbol

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D M M' : ℝ}
  (u : OneLoopFibreSymbol l K d E D M) (v : OneLoopFibreSymbol l K d E D M')

/-- Addition preserves the degree and adds the constants (`S-lem:one-loop-lipschitz`). -/
@[simps]
def add : OneLoopFibreSymbol l K d E D (M + M') where
  fibre a q χ := u.fibre a q χ + v.fibre a q χ
  symbol := u.symbol + v.symbol
  isSymbol := u.isSymbol.add v.isSymbol
  bound := u.bound.add v.bound

/-- The same summands with a larger constant. -/
@[simps]
def mono (hM : M ≤ M') : OneLoopFibreSymbol l K d E D M' where
  fibre := u.fibre
  symbol := u.symbol
  isSymbol := u.isSymbol
  bound := u.bound.mono hM

/-- A constant multiple of the summands, with the constant `‖r‖ M`. -/
@[simps]
def constSMul (r : ℝ) : OneLoopFibreSymbol l K d E D (‖r‖ * M) where
  fibre a q χ := r • u.fibre a q χ
  symbol := r • u.symbol
  isSymbol := u.isSymbol.const_smul r
  bound := u.bound.const_smul r

/-- If a trace at `χ` consists of terms with internal characters `χ, χ + ψ` and
`χ - ψ, χ`, the sum off `ℤψ` has the single symbol `u + v` with both terms read at
`χ, χ + ψ`. This uses no restriction on the order of `ψ` (`S-eq:theta-trace`). -/
theorem sum_add_eq_of_shift {a : α} {q : Fin d → ZMod (K a)}
    {f : AddChar (Fin d → ZMod (K a)) ℂ → E}
    (h : ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
      f χ = u.fibre a q χ + v.fibre a q (χ - planeWave q)) :
    (∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), (u.add v).fibre a q χ) =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), f χ := by
  have hv : ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), v.fibre a q (χ - planeWave q) =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), v.fibre a q χ :=
    sum_equiv (Equiv.subRight (planeWave q)) (fun χ ↦ by
      simp [sub_eq_add_neg, add_mem_cancel_right (AddSubgroup.neg_mem _
        (AddSubgroup.mem_zmultiples (planeWave q)))]) fun _ _ ↦ rfl
  rw [sum_congr rfl fun χ hχ ↦ h χ (mem_filter.1 hχ).2, sum_add_distrib, hv, ← sum_add_distrib]
  rfl

end OneLoopFibreSymbol

end CoreLean.WilsonLoop
