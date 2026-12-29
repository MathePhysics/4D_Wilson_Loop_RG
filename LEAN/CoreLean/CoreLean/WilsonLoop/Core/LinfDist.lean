module

public import CoreLean.BlockPartition
public import CoreLean.Lattice
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The `ℓ^∞`-distance of the discrete torus and its balls

The distances of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`: `eq:separation`; the
cubes of `def:grids`; the enlargements of `def:localisation`(ii)) are
`ℓ^∞`-distances `|x - y|_∞` on the discrete torus `(ℤ / N ℤ)⁴`, coordinate by coordinate the
distance `cd` of `ℤ / N ℤ` to the nearest representative of `0`.  Upstream's
`CoreLean.Blocks.dinf` (`CoreLean/BlockPartition.lean`) is this distance, with
`CoreLean.Blocks.cd_le_dinf`, `CoreLean.Blocks.dinf_comm`, `CoreLean.Blocks.dinf_triangle` and
`CoreLean.Blocks.dinf_lt_iff`.  This file completes its API, and defines the closed balls,
which are the cubes of the grids of the Core and their enlargements.

## Main definitions

* `CoreLean.Blocks.infDinf x S`: the `ℓ^∞`-distance from a point to a finite set, `⊤` for the
  empty set.
* `CoreLean.WilsonLoop.siteBox c ρ`: the closed `ℓ^∞`-ball of radius `ρ` about the site `c`,
  as a `Finset` of sites.
* `CoreLean.WilsonLoop.FitsHalfTorus S`: `S` lies in a box of the lattice of a side of less than
  half the period (Core, `def:regular-terms`(v), `def:other-terms`(i)).

## Main results

* `CoreLean.Blocks.dinf_le_iff`: `|x - y|_∞ ≤ d` iff `cd (x μ - y μ) ≤ d` for every `μ`.
* `CoreLean.Blocks.dinf_eq_zero`: `dinf` separates points; with `dinf_comm` and `dinf_triangle`
  this makes `dinf` a metric (with values in `ℕ`).
* `CoreLean.Blocks.dinf_add_right`, `CoreLean.Blocks.dinf_add_left`: translation invariance;
  `CoreLean.Blocks.dinf_cast`: invariance under the transport along an equality of sizes.
* `CoreLean.Blocks.dinf_le_half`: the diameter of the torus is at most `N / 2`.
* `CoreLean.Blocks.exists_infDinf_eq`: the distance to a nonempty finite set is attained.

## Implementation notes

The lemmas on `dinf` are in upstream's namespace `CoreLean.Blocks`, next to `dinf`, so that they
can be moved to `CoreLean/BlockPartition.lean` unchanged.  `Blocks.Pt N` and `CoreLean.Site N`
are both `Fin 4 → ZMod N`.  The balls are `Finset`s of the finite torus, so `siteBox` and its
lemmas assume `[NeZero n]` (for `n = 0`, `ZMod 0 = ℤ` is infinite).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace Blocks

variable {N : ℕ}

/-- `|x - y|_∞ ≤ d` iff the coordinates are within `d`. -/
theorem dinf_le_iff {x y : Pt N} {d : ℕ} : dinf x y ≤ d ↔ ∀ μ, cd (x μ - y μ) ≤ d := by
  simp [dinf, Finset.sup_le_iff]

/-- `dinf` is invariant under translations. -/
@[simp]
theorem dinf_add_right (x y z : Pt N) : dinf (x + z) (y + z) = dinf x y := by
  simp [dinf]

/-- `dinf` is invariant under translations. -/
@[simp]
theorem dinf_add_left (x y z : Pt N) : dinf (z + x) (z + y) = dinf x y := by
  simp [dinf]

/-- The distance is invariant under the transport of the sites along an equality of sizes. -/
@[simp]
theorem dinf_cast {n n' : ℕ} (h : n = n') (x y : Site n) :
    dinf (x.cast h) (y.cast h) = dinf x y := by
  subst h
  rfl

/-- The distance of a point to itself vanishes. -/
@[simp]
theorem dinf_self (x : Pt N) : dinf x x = 0 := by
  simp [dinf, cd]

variable [NeZero N]

/-- `dinf` separates the points of the torus. -/
@[simp]
theorem dinf_eq_zero {x y : Pt N} : dinf x y = 0 ↔ x = y := by
  refine ⟨fun h => funext fun μ => sub_eq_zero.1 (cd_eq_zero ?_), fun h => h ▸ dinf_self x⟩
  exact Nat.le_zero.1 (h ▸ cd_le_dinf x y μ)

/-- Distinct points are at a positive distance. -/
theorem dinf_pos {x y : Pt N} : 0 < dinf x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, Ne, dinf_eq_zero]

/-- No two points of the torus are further apart than `N / 2`. -/
theorem dinf_le_half (x y : Pt N) : dinf x y ≤ N / 2 :=
  dinf_le_iff.2 fun _ => cd_le_half _

/-! ### The distance from a point to a set -/

/-- **The `ℓ^∞`-distance from a point to a finite set** `min_{y ∈ S} |x - y|_∞`, in `ℕ∞`, with
the value `⊤` for the empty set. -/
noncomputable def infDinf (x : Pt N) (S : Finset (Pt N)) : ℕ∞ :=
  S.inf fun y ↦ (dinf x y : ℕ∞)

omit [NeZero N] in
theorem le_infDinf_iff {x : Pt N} {S : Finset (Pt N)} {d : ℕ∞} :
    d ≤ infDinf x S ↔ ∀ y ∈ S, d ≤ dinf x y :=
  Finset.le_inf_iff

omit [NeZero N] in
theorem infDinf_le {x y : Pt N} {S : Finset (Pt N)} (hy : y ∈ S) : infDinf x S ≤ dinf x y :=
  Finset.inf_le (f := fun y ↦ (dinf x y : ℕ∞)) hy

omit [NeZero N] in
@[simp]
theorem infDinf_empty (x : Pt N) : infDinf x ∅ = ⊤ := Finset.inf_empty

omit [NeZero N] in
/-- **The distance to a nonempty finite set is attained.** -/
theorem exists_infDinf_eq (x : Pt N) {S : Finset (Pt N)} (hS : S.Nonempty) :
    ∃ y ∈ S, infDinf x S = dinf x y :=
  Finset.exists_mem_eq_inf S hS _

/-- The distance to a set is `0` exactly at its points. -/
@[simp]
theorem infDinf_eq_zero {x : Pt N} {S : Finset (Pt N)} : infDinf x S = 0 ↔ x ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.1 ((infDinf_le h).trans (by
    rw [dinf_self, Nat.cast_zero]))⟩
  by_contra hx
  have : (1 : ℕ∞) ≤ infDinf x S := le_infDinf_iff.2 fun y hy ↦ by
    have hxy : x ≠ y := fun hxy ↦ hx (hxy ▸ hy)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 ↦ hxy (dinf_eq_zero.1 h0)
  simp [h] at this

omit [NeZero N] in
/-- The distance to a set is finite exactly for a nonempty set. -/
@[simp]
theorem infDinf_eq_top {x : Pt N} {S : Finset (Pt N)} : infDinf x S = ⊤ ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_, fun h ↦ h ▸ infDinf_empty x⟩
  simpa [h] using infDinf_le (x := x) hy

end Blocks

namespace WilsonLoop

open Blocks

section SiteBox

variable {n : ℕ} [NeZero n]

/-- The closed `ℓ^∞`-ball `{x | |x - c|_∞ ≤ ρ}` of the torus `(ℤ / n ℤ)⁴`: the cube of side
`2 ρ + 1` centred at `c` if `2 ρ < n`.  The cubes of the grids of the Core (`def:grids`) and their
enlargements (`def:localisation`(ii)) are such balls. -/
def siteBox (c : Site n) (ρ : ℕ) : Finset (Site n) := univ.filter fun x ↦ dinf x c ≤ ρ

variable {c x : Site n} {ρ ρ' : ℕ}

/-- The ball of radius `ρ` about `c` is the set of the sites within `ρ` of `c`. -/
@[simp]
theorem mem_siteBox : x ∈ siteBox c ρ ↔ dinf x c ≤ ρ := by
  simp [siteBox]

/-- `x` lies in the ball about `c` iff `c` lies in the ball of the same radius about `x`. -/
theorem mem_siteBox_comm : x ∈ siteBox c ρ ↔ c ∈ siteBox x ρ := by
  rw [mem_siteBox, mem_siteBox, dinf_comm]

/-- Balls increase with the radius. -/
theorem siteBox_mono (c : Site n) (h : ρ ≤ ρ') : siteBox c ρ ⊆ siteBox c ρ' :=
  fun _ hx ↦ mem_siteBox.2 ((mem_siteBox.1 hx).trans h)

/-- The centre of a ball lies in it. -/
theorem self_mem_siteBox (c : Site n) (ρ : ℕ) : c ∈ siteBox c ρ := by simp

/-- The ball of radius `0` is the centre. -/
@[simp]
theorem siteBox_zero (c : Site n) : siteBox c 0 = {c} := by
  ext x
  simp

/-- A ball of radius at least `n / 2` is the whole torus. -/
theorem siteBox_eq_univ (c : Site n) (h : n / 2 ≤ ρ) : siteBox c ρ = univ :=
  eq_univ_of_forall fun x ↦ mem_siteBox.2 ((dinf_le_half x c).trans h)

/-- The translate of a ball is the ball about the translated centre. -/
theorem mem_siteBox_add_right {z : Site n} : x + z ∈ siteBox (c + z) ρ ↔ x ∈ siteBox c ρ := by
  simp

end SiteBox

/-! ### Sets which fit in half the torus -/

section HalfTorus

variable {n : ℕ}

/-- **The set is the image, under the projection onto the torus, of a set which lies in a cube of
a side of less than half the period** (Core, `def:regular-terms`(v), `def:other-terms`(i)): its
sites lie in a box `x + [0, d]⁴` of the lattice with `2(d + 1) < n`; the closed union of the cells
of these sites lies in a cube of the side `d + 1` in units of the spacing. -/
def FitsHalfTorus (S : Finset (Site n)) : Prop :=
  ∃ (x : Site n) (d : ℕ), 2 * (d + 1) < n ∧ ∀ y ∈ S, ∀ μ, ((y - x) μ).val ≤ d

/-- A subset of a set which fits in half the torus fits in half the torus. -/
theorem FitsHalfTorus.mono {S S' : Finset (Site n)} (h : FitsHalfTorus S') (hS : S ⊆ S') :
    FitsHalfTorus S := by
  obtain ⟨x, d, hd, hS'⟩ := h
  exact ⟨x, d, hd, fun y hy ↦ hS' y (hS hy)⟩

end HalfTorus

end WilsonLoop

end CoreLean
