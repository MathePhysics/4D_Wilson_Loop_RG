module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Closed families of commuting operators: a Poincaré lemma

For a family `D : ι → Module.End R M` of commuting endomorphisms, a family `w : ι → M` is
*closed* if `D μ (w ν) = D ν (w μ)` for all `μ`, `ν`, and *exact* if `w μ = D μ ω` for one `ω`.
Exact families are closed (`Module.End.apply_apply_comm_of_forall_eq`).  If one of the operators,
`D μ₀`, is invertible, closed families are exact, with the unique potential
`ω = (D μ₀)⁻¹ (w μ₀)` (`Module.End.exists_forall_apply_eq_of_isUnit`): the Koszul complex of the
family has no cohomology in degree one.  On the lattice, with the twisted differences of a cell as
`D`, this is the Poincaré lemma off the periods (`Core/BoxCurvatureSymbol.lean`).

## Main statements

* `Module.End.apply_apply_comm_of_forall_eq`: exact families are closed.
* `Module.End.exists_forall_apply_eq_of_isUnit`: if `D μ₀` is invertible, families closed with
  respect to `μ₀` are exact.

## Implementation notes

A Mathlib candidate, for `Mathlib/Algebra/Module/LinearMap/End.lean`.
-/

@[expose] public section

namespace Module.End

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {D : ι → Module.End R M}

/-- **Exact families are closed**: if `w μ = D μ ω` and the `D μ` commute, then
`D μ (w ν) = D ν (w μ)`. -/
theorem apply_apply_comm_of_forall_eq (hD : ∀ μ ν, Commute (D μ) (D ν)) {ω : M} {w : ι → M}
    (hw : ∀ μ, D μ ω = w μ) (μ ν : ι) : D μ (w ν) = D ν (w μ) := by
  rw [← hw, ← hw, ← mul_apply_eq_comp, (hD μ ν).eq, mul_apply_eq_comp]

/-- **A Poincaré lemma for commuting operators**: if `D μ₀` is invertible and commutes with every
`D μ`, a family `w` with `D μ (w μ₀) = D μ₀ (w μ)` for all `μ` is exact, `w μ = D μ ω` with
`ω = (D μ₀)⁻¹ (w μ₀)`: `D μ₀ (D μ ω) = D μ (D μ₀ ω) = D μ (w μ₀) = D μ₀ (w μ)`, and `D μ₀` is
injective. -/
theorem exists_forall_apply_eq_of_isUnit {μ₀ : ι} (hD : ∀ μ, Commute (D μ) (D μ₀))
    (h : IsUnit (D μ₀)) {w : ι → M} (hw : ∀ μ, D μ (w μ₀) = D μ₀ (w μ)) :
    ∃ ω, ∀ μ, D μ ω = w μ := by
  obtain ⟨u, hu⟩ := h
  have hω : D μ₀ ((↑u⁻¹ : Module.End R M) (w μ₀)) = w μ₀ := by
    rw [← hu, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  refine ⟨(↑u⁻¹ : Module.End R M) (w μ₀), fun μ ↦ ?_⟩
  refine ((Module.End.isUnit_iff _).1 (hu ▸ u.isUnit)).injective ?_
  rw [← mul_apply_eq_comp, ← (hD μ).eq, mul_apply_eq_comp, hω, hw]

end Module.End
