module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Loops of the lattice `ℤ⁴` and families of plaquettes which fill them

The lemma on the loops of the tree of two boxes (Core, `lem:tree-loops`) says that the holonomy of a closed path is, for every gauge field, a product of
conjugates of the holonomies of the members of a family `F` of plaquettes, one for each member, and that the sum of a function `B` with values in `𝔤` along
the path is a sum of the values `±(dB)(p)`, `p ∈ F`. Both follow from one identity in the free group on the bonds: a path is an element of this group, a
gauge field is a homomorphism from it to `G`, and a function `B` is a homomorphism to the additive group `𝔤`.

* `LatticePath.IsFilling g F`: `g` is a product of conjugates of the boundaries, or their inverses, of the members of `F`.
* `LatticePath.walk x l`: the path from `x` with the steps `l`; `LatticePath.isFilling_prism`: the closed path along a path `l`, a bond of the direction `ν`, back along
  the translate of `l`, and back along a bond, is filled by the plaquettes between `l` and its translate, one for each step.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

/-- The points of the lattice `ℤ⁴`. -/
abbrev Pt : Type := Fin 4 → ℤ

/-- The unit vectors. -/
def e (μ : Fin 4) : Pt := Pi.single μ 1

theorem e_self (μ : Fin 4) : e μ μ = 1 := Pi.single_eq_same μ 1

theorem e_of_ne {μ ν : Fin 4} (h : ν ≠ μ) : e μ ν = 0 := Pi.single_eq_of_ne h 1

/-- The free group on the bonds `(μ, x)`, `x ∈ ℤ⁴`: the bond from `x` to `x + e_μ`. -/
abbrev Path : Type := FreeGroup (Fin 4 × Pt)

/-- The path which consists of the bond from `x` to `x + e_μ`. -/
def bd (μ : Fin 4) (x : Pt) : Path := FreeGroup.of (μ, x)

/-- The plaquettes `((μ, ν), x)`, with the directions `μ`, `ν` and the least corner `x`. -/
abbrev Plq : Type := (Fin 4 × Fin 4) × Pt

/-- The boundary of the plaquette with the directions `μ`, `ν` at `x`. -/
def bdry (μ ν : Fin 4) (x : Pt) : Path := bd μ x * bd ν (x + e μ) * (bd μ (x + e ν))⁻¹ * (bd ν x)⁻¹

theorem bdry_swap (μ ν : Fin 4) (x : Pt) : bdry ν μ x = (bdry μ ν x)⁻¹ := by
  simp only [bdry]; group

/-- The plaquette with the directions `μ`, `ν` at `x`, with its directions in increasing order. -/
def plq (μ ν : Fin 4) (x : Pt) : Plq := ((min μ ν, max μ ν), x)

theorem plq_comm (μ ν : Fin 4) (x : Pt) : plq μ ν x = plq ν μ x := by
  simp only [plq, min_comm μ ν, max_comm μ ν]

/-- The conjugate of the boundary of a plaquette, or of its inverse, by a path. -/
def conjBdry (q : Path × Bool × Plq) : Path :=
  q.1 * (if q.2.1 then bdry q.2.2.1.1 q.2.2.1.2 q.2.2.2 else (bdry q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹) * q.1⁻¹

/-- **A family of plaquettes fills `g`** if `g` is a product of conjugates of the boundaries, or their inverses, of its members, one for each member. -/
def IsFilling (g : Path) (F : Multiset Plq) : Prop :=
  ∃ l : List (Path × Bool × Plq), ((l.map fun q => q.2.2 : List Plq) : Multiset Plq) = F ∧ (l.map conjBdry).prod = g

namespace IsFilling

variable {g h : Path} {F F' : Multiset Plq}

theorem one : IsFilling 1 0 := ⟨[], rfl, rfl⟩

theorem mul (hg : IsFilling g F) (hh : IsFilling h F') : IsFilling (g * h) (F + F') := by
  obtain ⟨l, rfl, rfl⟩ := hg
  obtain ⟨l', rfl, rfl⟩ := hh
  exact ⟨l ++ l', by simp, by simp⟩

theorem conj (hg : IsFilling g F) (a : Path) : IsFilling (a * g * a⁻¹) F := by
  obtain ⟨l, rfl, rfl⟩ := hg
  refine ⟨l.map fun q => (a * q.1, q.2), by rw [List.map_map]; rfl, ?_⟩
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [conjBdry]; group

theorem inv (hg : IsFilling g F) : IsFilling g⁻¹ F := by
  obtain ⟨l, rfl, rfl⟩ := hg
  refine ⟨(l.map fun q => (q.1, !q.2.1, q.2.2)).reverse, by rw [List.map_reverse, Multiset.coe_reverse, List.map_map]; rfl, ?_⟩
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, List.map_append, List.map_nil, mul_one, mul_inv_rev, ih]
    congr 1
    rcases q with ⟨a, _ | _, p⟩ <;> simp only [conjBdry] <;> simp [mul_assoc]

theorem plq {μ ν : Fin 4} (x : Pt) : IsFilling (bdry μ ν x) {LatticePath.plq μ ν x} := by
  rcases le_total μ ν with h | h
  · exact ⟨[(1, true, ((μ, ν), x))], by simp [LatticePath.plq, h], by simp [conjBdry]⟩
  · exact ⟨[(1, false, ((ν, μ), x))], by simp [LatticePath.plq, h], by simp [conjBdry, ← bdry_swap]⟩

theorem congr (hg : IsFilling g F) (h1 : g = h) (h2 : F = F') : IsFilling h F' := h1 ▸ h2 ▸ hg

/-- **The holonomy of a filled path is a product of conjugates of the holonomies of the plaquettes**, one for each member of the family, for every gauge
field with values in a group. -/
theorem exists_lift_eq {H : Type*} [Group H] (V : Fin 4 × Pt → H) (hg : IsFilling g F) :
    ∃ l : List (H × Bool × Plq), ((l.map fun q => q.2.2 : List Plq) : Multiset Plq) = F ∧ FreeGroup.lift V g =
      (l.map fun q => q.1 * (if q.2.1 then FreeGroup.lift V (bdry q.2.2.1.1 q.2.2.1.2 q.2.2.2)
        else (FreeGroup.lift V (bdry q.2.2.1.1 q.2.2.1.2 q.2.2.2))⁻¹) * q.1⁻¹).prod := by
  obtain ⟨l, rfl, rfl⟩ := hg
  refine ⟨l.map fun q => (FreeGroup.lift V q.1, q.2), by rw [List.map_map]; rfl, ?_⟩
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rcases q with ⟨a, _ | _, p⟩ <;> simp [conjBdry]

end IsFilling

/-! ### Paths given by their steps -/

/-- A step: a direction and a sign, `true` for the increasing one. -/
abbrev Step : Type := Fin 4 × Bool

/-- The end of a step from `x`. -/
def stepTo (x : Pt) (s : Step) : Pt := if s.2 then x + e s.1 else x - e s.1

/-- The least end of the bond of a step from `x`. -/
def stepBase (x : Pt) (s : Step) : Pt := if s.2 then x else x - e s.1

/-- The bond of a step from `x`, or its inverse. -/
def stepBd (x : Pt) (s : Step) : Path := if s.2 then bd s.1 x else (bd s.1 (x - e s.1))⁻¹

/-- The path from `x` with the steps `l`. -/
def walk : Pt → List Step → Path
  | _, [] => 1
  | x, s :: l => stepBd x s * walk (stepTo x s) l

/-- The end of the path from `x` with the steps `l`. -/
def walkEnd : Pt → List Step → Pt
  | x, [] => x
  | x, s :: l => walkEnd (stepTo x s) l

/-- The points of the path from `x` with the steps `l`. -/
def verts : Pt → List Step → List Pt
  | x, [] => [x]
  | x, s :: l => x :: verts (stepTo x s) l

theorem walk_append (x : Pt) (l l' : List Step) : walk x (l ++ l') = walk x l * walk (walkEnd x l) l' := by
  induction l generalizing x with
  | nil => simp [walk, walkEnd]
  | cons s l ih => simp only [List.cons_append, walk, walkEnd, ih, mul_assoc]

theorem walkEnd_append (x : Pt) (l l' : List Step) : walkEnd x (l ++ l') = walkEnd (walkEnd x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih _

theorem mem_verts_append {x z : Pt} {l l' : List Step} : z ∈ verts x (l ++ l') ↔ z ∈ verts x l ∨ z ∈ verts (walkEnd x l) l' := by
  induction l generalizing x with
  | nil => cases l' <;> simp [verts, walkEnd]
  | cons s l ih => simp only [List.cons_append, verts, List.mem_cons, ih, walkEnd, or_assoc]

theorem stepTo_add (x v : Pt) (s : Step) : stepTo (x + v) s = stepTo x s + v := by
  unfold stepTo; split <;> abel

theorem walkEnd_add (x v : Pt) (l : List Step) : walkEnd (x + v) l = walkEnd x l + v := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [walkEnd, stepTo_add, ih]

theorem mem_verts_add {x v z : Pt} {l : List Step} : z ∈ verts (x + v) l ↔ z - v ∈ verts x l := by
  induction l generalizing x with
  | nil => simp [verts, sub_eq_iff_eq_add]
  | cons s l ih => simp only [verts, List.mem_cons, stepTo_add, ih, sub_eq_iff_eq_add]

/-- The plaquettes between the path from `x` with the steps `l` and its translate by `e_ν`. -/
def prism (ν : Fin 4) : Pt → List Step → Multiset Plq
  | _, [] => 0
  | x, s :: l => plq s.1 ν (stepBase x s) ::ₘ prism ν (stepTo x s) l

theorem prism_append (ν : Fin 4) (x : Pt) (l l' : List Step) : prism ν x (l ++ l') = prism ν x l + prism ν (walkEnd x l) l' := by
  induction l generalizing x with
  | nil => simp [prism, walkEnd]
  | cons s l ih => simp only [List.cons_append, prism, walkEnd, ih, Multiset.cons_add]

theorem card_prism (ν : Fin 4) (x : Pt) (l : List Step) : (prism ν x l).card = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [prism, Multiset.card_cons, ih, List.length_cons]

/-- One step of `isFilling_prism`. -/
theorem isFilling_step (ν : Fin 4) (x : Pt) (s : Step) :
    IsFilling (stepBd x s * bd ν (stepTo x s) * (stepBd (x + e ν) s)⁻¹ * (bd ν x)⁻¹) {plq s.1 ν (stepBase x s)} := by
  rcases s with ⟨μ, _ | _⟩
  · have h1 : x + e ν - e μ = x - e μ + e ν := by abel
    have h2 : x = x - e μ + e μ := by abel
    refine ((IsFilling.plq (μ := μ) (ν := ν) (x - e μ)).inv.conj (bd μ (x - e μ))⁻¹).congr ?_ rfl
    simp only [stepBd, stepTo, bdry, Bool.false_eq_true, ite_false, h1, ← h2]
    group
  · exact (IsFilling.plq (μ := μ) (ν := ν) x).congr (by simp [stepBd, stepTo, bdry]) rfl

/-- **The closed path along `l`, a bond of the direction `ν`, the translate of `l` backwards, and a bond** is filled by the plaquettes between `l` and its
translate. -/
theorem isFilling_prism (ν : Fin 4) (x : Pt) (l : List Step) :
    IsFilling (walk x l * bd ν (walkEnd x l) * (walk (x + e ν) l)⁻¹ * (bd ν x)⁻¹) (prism ν x l) := by
  induction l generalizing x with
  | nil => exact IsFilling.one.congr (by simp [walk, walkEnd]) rfl
  | cons s l ih =>
    refine (((ih (stepTo x s)).conj (stepBd x s)).mul (isFilling_step ν x s)).congr ?_ (by rw [prism, add_comm, Multiset.singleton_add])
    simp only [walk, walkEnd, stepTo_add]
    group

end CoreLean.WilsonLoop.LatticePath
