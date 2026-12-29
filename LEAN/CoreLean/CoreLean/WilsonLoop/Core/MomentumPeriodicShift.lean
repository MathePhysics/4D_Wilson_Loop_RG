module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.MomentumShift

/-!
# Periodicity of symbols in lattice angles

## Main statements

* `MomentumPeriodic.of_shift` turns invariance under integer shifts of the lattice angles
  into periodicity on Euclidean momentum space; `momentumPeriodic_d1sym` is the case of `∂¹`
  (`MomentumSymbols.d1sym_shift`).

## Implementation notes

`exists_ofLp_add_eq_shift` chooses a single integer vector for the period, valid for every
momentum.

## References

Core `def:symbols`, Supplement `S-sec:symbols`.
-/

@[expose] public section

open scoped Real

open CoreLean.MomentumSymbols

namespace CoreLean.WilsonLoop

/-- A period in the Euclidean momentum variables acts by a shift of the coordinates
(Core `def:symbols`, Supplement `S-sec:symbols`). -/
theorem exists_ofLp_add_eq_shift {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π) :
    ∃ l : Fin 4 → ℤ, ∀ p : EuclideanSpace ℝ (Fin 4), (p + ℓ).ofLp = shift p.ofLp l := by
  choose l hl using EuclideanSpace.mem_cubicLattice.1 hℓ
  exact ⟨l, fun p ↦ funext fun μ ↦ congrArg (p μ + ·) ((hl μ).symm.trans (mul_comm ..))⟩

/-- A symbol invariant under shifts by `2πl` in lattice angles is periodic as a function of
the Euclidean momentum (Core `def:symbols`, Supplement `S-sec:symbols`). -/
theorem MomentumPeriodic.of_shift {E : Type*} {f : (Fin 4 → ℝ) → E}
    (hf : ∀ p l, f (shift p l) = f p) :
    MomentumPeriodic fun p : EuclideanSpace ℝ (Fin 4) ↦ f p.ofLp := by
  intro ℓ hℓ p
  obtain ⟨l, hl⟩ := exists_ofLp_add_eq_shift hℓ
  exact (congrArg f (hl p)).trans (hf _ l)

/-- The gradient symbol is periodic in lattice angles (Core `def:symbols`). -/
theorem momentumPeriodic_d1sym :
    MomentumPeriodic fun p : EuclideanSpace ℝ (Fin 4) ↦ d1sym p.ofLp :=
  MomentumPeriodic.of_shift d1sym_shift

end CoreLean.WilsonLoop
