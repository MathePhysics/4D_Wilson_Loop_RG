module

public import CoreLean.ClusterGrid

/-!
# Incompatible unions of cubes

Two unions of cubes of the torus `(ℤ / N ℤ)⁴` are *incompatible* (`CoreLean.PolymerGrid.NotSim`,
Balaban Core `def:polymers`; [WL] `sec:groups-of-step`: their intersection has dimension at
least `d - 1`) if they share a cube or a wall of a cube.  This file gives the order and lattice
API of the relation: it grows with the sets, it is symmetric, and a union is incompatible with a
set iff one of its parts is.

## Main statements

* `CoreLean.PolymerGrid.NotSim.mono`: incompatibility grows with the sets.
* `CoreLean.PolymerGrid.notSim_comm`: it is symmetric (upstream's `notSim_symm` as an iff, for
  every `N`).
* `CoreLean.PolymerGrid.notSim_union_left`, `CoreLean.PolymerGrid.notSim_union_right`,
  `CoreLean.PolymerGrid.notSim_sup_left`, `CoreLean.PolymerGrid.notSim_sup_right`: a union, or
  the union of a family, is incompatible with a set iff one of its parts is.
* `CoreLean.WilsonLoop.Cubes.ClusterNotSim 𝒞 X`: a cluster (a multiset of unions of cubes) is
  incompatible with a set, `𝒞 ≁ X` ([WL] before `prop:marked-polymers`).

## References

* Balaban Core `def:polymers`.
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `def:groups-of-step`
  (the domains of the constituents of a term).
-/

@[expose] public section

open Finset

namespace CoreLean.PolymerGrid

variable {N : ℕ} {X X' Y Y' : Finset (Cube N)}

/-- **Incompatibility grows with the sets.** -/
theorem NotSim.mono (h : NotSim X X') (hX : X ⊆ Y) (hX' : X' ⊆ Y') : NotSim Y Y' :=
  let ⟨c, hc, c', hc', h⟩ := h
  ⟨c, hX hc, c', hX' hc', h⟩

/-- **Incompatibility is symmetric.**  Upstream's `notSim_symm` is the same implication, but it
carries the `[NeZero N]` of its section, which the relation does not need. -/
theorem notSim_comm : NotSim X X' ↔ NotSim X' X :=
  have h {X X' : Finset (Cube N)} : NotSim X X' → NotSim X' X := fun ⟨c, hc, c', hc', h⟩ ↦
    ⟨c', hc', c, hc, h.imp Eq.symm SimpleGraph.Adj.symm⟩
  ⟨h, h⟩

/-- **A union is incompatible with a set iff one of its parts is.** -/
theorem notSim_union_left : NotSim (X ∪ Y) X' ↔ NotSim X X' ∨ NotSim Y X' := by
  simp only [NotSim, mem_union, or_and_right, exists_or]

/-- **A set is incompatible with a union iff it is incompatible with one of its parts.** -/
theorem notSim_union_right : NotSim X (Y ∪ Y') ↔ NotSim X Y ∨ NotSim X Y' := by
  rw [notSim_comm, notSim_union_left, notSim_comm, notSim_comm (X := Y')]

/-- **A union of a family is incompatible with a set iff one of its members is.** -/
theorem notSim_sup_left {ι : Type*} {s : Finset ι} {f : ι → Finset (Cube N)} :
    NotSim (s.sup f) X' ↔ ∃ i ∈ s, NotSim (f i) X' := by
  simp only [NotSim, mem_sup]
  constructor
  · rintro ⟨c, ⟨i, hi, hc⟩, h⟩
    exact ⟨i, hi, c, hc, h⟩
  · rintro ⟨i, hi, c, hc, h⟩
    exact ⟨c, ⟨i, hi, hc⟩, h⟩

/-- **A set is incompatible with the union of a family iff it is incompatible with one of its
members.** -/
theorem notSim_sup_right {ι : Type*} {s : Finset ι} {f : ι → Finset (Cube N)} :
    NotSim X (s.sup f) ↔ ∃ i ∈ s, NotSim X (f i) := by
  rw [notSim_comm, notSim_sup_left]
  simp only [notSim_comm (X' := X)]

end CoreLean.PolymerGrid

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ}

/-- **A cluster incompatible with a union of cubes** ([WL] before `prop:marked-polymers`,
`𝒞 ≁ X`): one of the polymers of the cluster `𝒞` is incompatible with `X` (`NotSim`). -/
def ClusterNotSim (𝒞 : Multiset (Finset (Fin 4 → ZMod m))) (X : Finset (Fin 4 → ZMod m)) :
    Prop :=
  ∃ Z ∈ 𝒞, PolymerGrid.NotSim Z X

theorem clusterNotSim_iff {𝒞 : Multiset (Finset (Fin 4 → ZMod m))} {X : Finset (Fin 4 → ZMod m)} :
    ClusterNotSim 𝒞 X ↔ ∃ Z ∈ 𝒞, PolymerGrid.NotSim Z X :=
  Iff.rfl

end CoreLean.WilsonLoop.Cubes
