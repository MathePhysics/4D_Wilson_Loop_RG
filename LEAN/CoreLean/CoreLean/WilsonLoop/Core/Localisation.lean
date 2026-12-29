module

public import CoreLean.CubeCount
public import CoreLean.WilsonLoop.Core.Grid

/-!
# Unions of cubes: touching, enlargements, connectedness

This file formalises the combinatorial part of the Core's `def:localisation`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) for the cubes of one grid, indexed by
`(ℤ / m ℤ)⁴`; a union of cubes is the `Finset` of the indices of its cubes.

## The definitions of the Core

* `def:localisation`(i): two cubes *touch* if they have a point in common, and *share a
  wall* if their intersection is a three-dimensional cube; a union `X` of cubes is *connected* if
  any two of its cubes are joined by a chain of cubes of `X` in which consecutive cubes share a
  wall.
* `def:localisation`(ii): `X^∼` is the union of `X` and of the cubes which touch a cube of
  `X`, `X^{∼n}` is the result of `n` such operations, and `X^{∼-n} := ((X^c)^{∼n})^c`, where `X^c`
  is the union of the cubes which are not in `X`.
* `def:localisation`(iv): a localisation domain is a connected union of cubes; their class
  is `𝐃_j`.

## The model

The closed cubes of side `s` centred at `s c` and `s c'` on the torus have a point in common if
and only if `|c' - c|_∞ ≤ 1` in the torus distance of `(ℤ / m ℤ)⁴`
(`CoreLean.Contracted.Grid.touch_inter`, `CoreLean.Contracted.Grid.far_of_not_touch`, and
`CoreLean.WilsonLoop.Cubes.touch_iff_grid_touch` in `CoreLean.WilsonLoop.Core.LinearSize`); they
share a wall if and only if `c' - c = ±e_μ`, which is the adjacency of `CoreLean.wallGraph`.  We
take these index descriptions as the definitions: `CoreLean.WilsonLoop.Cubes.Touch` and
`CoreLean.WilsonLoop.Cubes.IsConn`; the latter is `CoreLean.Contracted.Grid.Conn` and
`CoreLean.PolymerGrid.IsConn` of `CoreLean`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.Near r c c'`: `|c - c'|_∞ ≤ r` on the torus of indices, that is,
  `CoreLean.Blocks.dinf c c' ≤ r`.
* `CoreLean.WilsonLoop.Cubes.Touch`: `Near 1`.
* `CoreLean.WilsonLoop.Cubes.enlarge`, `CoreLean.WilsonLoop.Cubes.enlargeIter`,
  `CoreLean.WilsonLoop.Cubes.shrink`: `X^∼`, `X^{∼n}` and `X^{∼-n}`.
* `CoreLean.WilsonLoop.Cubes.IsConn`, `CoreLean.WilsonLoop.Cubes.domains`: connected unions and
  the class `𝐃` of localisation domains.

## Main results

* `CoreLean.WilsonLoop.Cubes.mem_enlargeIter`: `X^{∼n}` is the set of cubes within `ℓ^∞`-distance
  `n` of a cube of `X`; hence `(X^{∼a})^{∼b} = X^{∼(a + b)}`
  (`CoreLean.WilsonLoop.Cubes.enlargeIter_enlargeIter`).
* `CoreLean.WilsonLoop.Cubes.mem_shrink`: `X^{∼-n}` is the set of cubes all of whose cubes within
  distance `n` lie in `X`.
* `CoreLean.WilsonLoop.Cubes.enlargeIter_subset_iff`: `Y^{∼n} ⊆ X ↔ Y ⊆ X^{∼-n}`; in particular
  `(X^{∼-n})^{∼n} ⊆ X ⊆ (X^{∼n})^{∼-n}`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

/-- A number within `h + l` of `0` on the circle is the sum of one within `h` and one within
`l`. -/
theorem exists_cd_split {N : ℕ} [NeZero N] {v : ZMod N} {h l : ℕ} (hv : cd v ≤ h + l) :
    ∃ w, cd w ≤ h ∧ cd (v - w) ≤ l := by
  set t := v.valMinAbs
  have ht : t.natAbs ≤ h + l := hv
  set u : ℤ := max (-(h : ℤ)) (min h t)
  refine ⟨(u : ZMod N), (cd_intCast_le u).trans (by omega), ?_⟩
  have e : v - (u : ZMod N) = ((t - u : ℤ) : ZMod N) := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs]
  rw [e]
  exact (cd_intCast_le _).trans (by omega)

namespace Cubes

variable {m : ℕ} [NeZero m]

/-! ### Near and touching cubes -/

/-- The cubes of indices `c` and `c'` are within `ℓ^∞`-distance `r` (in units of the side), the
distance `CoreLean.Blocks.dinf` of the torus `(ℤ / m ℤ)⁴`. -/
abbrev Near (r : ℕ) (c c' : Fin 4 → ZMod m) : Prop := dinf c c' ≤ r

/-- Two cubes of a grid touch, that is, have a point in common (Core, `def:localisation`(i)):
their indices differ by at most one in each coordinate. -/
abbrev Touch (c c' : Fin 4 → ZMod m) : Prop := Near 1 c c'

omit [NeZero m] in
/-- `Near r c c'` in coordinates: `cd (c μ - c' μ) ≤ r` for every `μ`. -/
theorem near_iff {r : ℕ} {c c' : Fin 4 → ZMod m} : Near r c c' ↔ ∀ μ, cd (c μ - c' μ) ≤ r :=
  dinf_le_iff

omit [NeZero m] in
/-- Every cube is near itself. -/
theorem near_refl (r : ℕ) (c : Fin 4 → ZMod m) : Near r c c := by simp

/-- `Near r` is symmetric. -/
theorem Near.symm {r : ℕ} {c c' : Fin 4 → ZMod m} (h : Near r c c') : Near r c' c :=
  (dinf_comm c' c).trans_le h

/-- `Near r` is symmetric. -/
theorem near_comm {r : ℕ} {c c' : Fin 4 → ZMod m} : Near r c c' ↔ Near r c' c :=
  ⟨Near.symm, Near.symm⟩

/-- `Near r c c'` in coordinates, in the order `c' - c`. -/
theorem near_iff' {r : ℕ} {c c' : Fin 4 → ZMod m} : Near r c c' ↔ ∀ μ, cd (c' μ - c μ) ≤ r :=
  near_comm.trans near_iff

/-- The triangle inequality for `Near`. -/
theorem Near.trans {r r' : ℕ} {c c' c'' : Fin 4 → ZMod m} (h : Near r c c')
    (h' : Near r' c' c'') : Near (r + r') c c'' :=
  (dinf_triangle c c' c'').trans (add_le_add h h')

omit [NeZero m] in
theorem Near.mono {r r' : ℕ} {c c' : Fin 4 → ZMod m} (h : Near r c c') (hr : r ≤ r') :
    Near r' c c' := le_trans h hr

@[simp]
theorem near_zero {c c' : Fin 4 → ZMod m} : Near 0 c c' ↔ c = c' := by
  simp [Near]

/-- A pair of cubes at distance at most `a + b` is joined through a cube at distance at most `a`
from the first and `b` from the second. -/
theorem Near.exists_mid {a b : ℕ} {c c'' : Fin 4 → ZMod m} (h : Near (a + b) c c'') :
    ∃ c', Near a c c' ∧ Near b c' c'' := by
  have := fun μ => exists_cd_split (near_iff'.1 h μ)
  choose w hw hw' using this
  refine ⟨c + w, near_iff'.2 fun μ => ?_, near_iff'.2 fun μ => ?_⟩
  · simpa using hw μ
  · simpa [sub_add_eq_sub_sub] using hw' μ

/-! ### Enlargements -/

/-- `X^∼` (Core, `def:localisation`(ii)): the union of `X` and of the cubes which touch a cube of
`X`. -/
def enlarge (X : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  univ.filter fun c' => ∃ c ∈ X, Touch c c'

/-- `X^{∼k}`: the result of `k` applications of `enlarge`. -/
def enlargeIter (k : ℕ) (X : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  enlarge^[k] X

/-- `X^{∼-k} = ((X^c)^{∼k})^c` (Core, `def:localisation`(ii)). -/
def shrink (k : ℕ) (X : Finset (Fin 4 → ZMod m)) : Finset (Fin 4 → ZMod m) :=
  (enlargeIter k Xᶜ)ᶜ

variable {X Y : Finset (Fin 4 → ZMod m)} {c c' : Fin 4 → ZMod m} {k l : ℕ}

@[simp]
theorem mem_enlarge : c' ∈ enlarge X ↔ ∃ c ∈ X, Touch c c' := by simp [enlarge]

omit [NeZero m] in
/-- `Near` is invariant under the translations of the torus. -/
@[simp]
theorem near_add_right {r : ℕ} (u : Fin 4 → ZMod m) : Near r (c + u) (c' + u) ↔ Near r c c' := by
  simp [near_iff]

open scoped Pointwise in
/-- **The enlargement commutes with the translations**: `(u + X)^∼ = u + X^∼`. -/
theorem enlarge_vadd (u : Fin 4 → ZMod m) (X : Finset (Fin 4 → ZMod m)) :
    enlarge (u +ᵥ X) = u +ᵥ enlarge X := by
  ext c'
  rw [← Finset.neg_vadd_mem_iff]
  simp only [mem_enlarge, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    exact ⟨c, hc, near_iff.2 fun μ ↦ by
      convert near_iff.1 h μ using 2; simp only [Pi.add_apply, Pi.neg_apply]; ring⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨u + c, ⟨c, hc, rfl⟩, near_iff.2 fun μ ↦ by
      convert near_iff.1 h μ using 2; simp only [Pi.add_apply, Pi.neg_apply]; ring⟩

open scoped Pointwise in
/-- `(u + X)^{∼k} = u + X^{∼k}`. -/
theorem enlargeIter_vadd (k : ℕ) (u : Fin 4 → ZMod m) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter k (u +ᵥ X) = u +ᵥ enlargeIter k X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    simp only [enlargeIter, Function.iterate_succ_apply] at ih ⊢
    rw [enlarge_vadd, ih]

theorem subset_enlarge (X : Finset (Fin 4 → ZMod m)) : X ⊆ enlarge X :=
  fun c hc => mem_enlarge.2 ⟨c, hc, near_refl 1 c⟩

theorem enlarge_mono (h : X ⊆ Y) : enlarge X ⊆ enlarge Y := fun _ hc => by
  obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 hc
  exact mem_enlarge.2 ⟨d, h hd, hdc⟩

@[simp]
theorem enlarge_empty : enlarge (∅ : Finset (Fin 4 → ZMod m)) = ∅ := by ext; simp

theorem enlarge_union (X Y : Finset (Fin 4 → ZMod m)) :
    enlarge (X ∪ Y) = enlarge X ∪ enlarge Y := by
  ext c
  simp only [mem_enlarge, mem_union]
  constructor
  · rintro ⟨d, hd | hd, h⟩
    exacts [Or.inl ⟨d, hd, h⟩, Or.inr ⟨d, hd, h⟩]
  · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
    exacts [⟨d, Or.inl hd, h⟩, ⟨d, Or.inr hd, h⟩]

@[simp]
theorem enlargeIter_zero (X : Finset (Fin 4 → ZMod m)) : enlargeIter 0 X = X := rfl

@[simp]
theorem enlargeIter_one (X : Finset (Fin 4 → ZMod m)) : enlargeIter 1 X = enlarge X := rfl

theorem enlargeIter_succ (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter (k + 1) X = enlarge (enlargeIter k X) :=
  Function.iterate_succ_apply' _ _ _

/-- `X^{∼k}` is the union of the cubes within distance `k` of a cube of `X`. -/
theorem mem_enlargeIter : c' ∈ enlargeIter k X ↔ ∃ c ∈ X, Near k c c' := by
  induction k generalizing c' with
  | zero => simp
  | succ k ih =>
    rw [enlargeIter_succ, mem_enlarge]
    constructor
    · rintro ⟨d, hd, hdc⟩
      obtain ⟨c, hc, hcd⟩ := ih.1 hd
      exact ⟨c, hc, hcd.trans hdc⟩
    · rintro ⟨c, hc, hcc⟩
      obtain ⟨d, hcd, hdc⟩ := hcc.exists_mid
      exact ⟨d, ih.2 ⟨c, hc, hcd⟩, hdc⟩

theorem subset_enlargeIter (k : ℕ) (X : Finset (Fin 4 → ZMod m)) : X ⊆ enlargeIter k X :=
  fun c hc => mem_enlargeIter.2 ⟨c, hc, near_refl k c⟩

theorem enlargeIter_mono (h : X ⊆ Y) (k : ℕ) : enlargeIter k X ⊆ enlargeIter k Y :=
  fun _ hc => by
    obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hc
    exact mem_enlargeIter.2 ⟨d, h hd, hdc⟩

/-- `(X ∪ Y)^{∼k} = X^{∼k} ∪ Y^{∼k}`. -/
theorem enlargeIter_union (k : ℕ) (X Y : Finset (Fin 4 → ZMod m)) :
    enlargeIter k (X ∪ Y) = enlargeIter k X ∪ enlargeIter k Y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [enlargeIter_succ, enlargeIter_succ, enlargeIter_succ, ih, enlarge_union]

theorem enlargeIter_mono_left (hkl : k ≤ l) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter k X ⊆ enlargeIter l X := fun _ hc => by
  obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hc
  exact mem_enlargeIter.2 ⟨d, hd, hdc.mono hkl⟩

/-- `(X^{∼k})^{∼l} = X^{∼(k + l)}`. -/
theorem enlargeIter_enlargeIter (k l : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter l (enlargeIter k X) = enlargeIter (k + l) X := by
  rw [enlargeIter, enlargeIter, enlargeIter, add_comm, Function.iterate_add_apply]

/-! ### Shrinking -/

/-- `X^{∼-k}` is the union of the cubes all of whose cubes within distance `k` lie in `X`. -/
theorem mem_shrink : c ∈ shrink k X ↔ ∀ c', Near k c c' → c' ∈ X := by
  simp only [shrink, mem_compl, mem_enlargeIter, not_exists, not_and]
  exact ⟨fun h c' hcc' => by_contra fun hc' => h c' hc' hcc'.symm,
    fun h c' hc' hcc' => hc' (h c' hcc'.symm)⟩

theorem shrink_subset (k : ℕ) (X : Finset (Fin 4 → ZMod m)) : shrink k X ⊆ X :=
  fun c hc => mem_shrink.1 hc c (near_refl k c)

theorem shrink_mono (h : X ⊆ Y) (k : ℕ) : shrink k X ⊆ shrink k Y :=
  fun _ hc => mem_shrink.2 fun c' hc' => h (mem_shrink.1 hc c' hc')

@[simp]
theorem shrink_zero (X : Finset (Fin 4 → ZMod m)) : shrink 0 X = X := by
  simp [shrink]

theorem compl_shrink (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    (shrink k X)ᶜ = enlargeIter k Xᶜ := by
  simp [shrink]

theorem shrink_compl (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    shrink k Xᶜ = (enlargeIter k X)ᶜ := by
  simp [shrink]

/-- The Galois connection between enlarging and shrinking: `Y^{∼k} ⊆ X ↔ Y ⊆ X^{∼-k}`. -/
theorem enlargeIter_subset_iff : enlargeIter k Y ⊆ X ↔ Y ⊆ shrink k X := by
  constructor
  · intro h c hc
    exact mem_shrink.2 fun c' hcc' => h (mem_enlargeIter.2 ⟨c, hc, hcc'⟩)
  · intro h c' hc'
    obtain ⟨c, hc, hcc'⟩ := mem_enlargeIter.1 hc'
    exact mem_shrink.1 (h hc) c' hcc'

/-- `(X^{∼-k})^{∼k} ⊆ X`. -/
theorem enlargeIter_shrink_subset (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter k (shrink k X) ⊆ X :=
  enlargeIter_subset_iff.2 Subset.rfl

/-- `X ⊆ (X^{∼k})^{∼-k}`. -/
theorem subset_shrink_enlargeIter (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    X ⊆ shrink k (enlargeIter k X) :=
  enlargeIter_subset_iff.1 Subset.rfl

/-- `(X^{∼-k})^{∼-l} = X^{∼-(k + l)}`. -/
theorem shrink_shrink (k l : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    shrink l (shrink k X) = shrink (k + l) X := by
  rw [shrink, shrink, compl_compl, enlargeIter_enlargeIter, shrink]

theorem shrink_anti_left (hkl : k ≤ l) (X : Finset (Fin 4 → ZMod m)) :
    shrink l X ⊆ shrink k X :=
  compl_subset_compl.2 (enlargeIter_mono_left hkl _)

/-! ### Walls and connectedness -/

theorem cd_one_le : cd (1 : ZMod m) ≤ 1 := by
  simpa using cd_intCast_le (N := m) 1

/-- Cubes which share a wall touch. -/
theorem touch_of_adj (h : (wallGraph (ZMod m)).Adj c c') : Touch c c' := by
  obtain ⟨-, ⟨μ, b⟩, rfl⟩ := h
  refine near_iff.2 fun ν => ?_
  by_cases hν : ν = μ
  · subst hν
    cases b <;> simp [wallNbr, cd_neg, cd_one_le]
  · cases b <;> simp [wallNbr, hν, cd_zero]

/-- A union of cubes is connected (Core, `def:localisation`(i)) if its cubes, with the relation of
sharing a wall, form a connected graph; in particular it is nonempty. -/
def IsConn (X : Finset (Fin 4 → ZMod m)) : Prop :=
  ((wallGraph (ZMod m)).induce (X : Set (Fin 4 → ZMod m))).Connected

omit [NeZero m] in
theorem IsConn.nonempty (h : IsConn X) : X.Nonempty := by
  obtain ⟨⟨c, hc⟩⟩ := SimpleGraph.Connected.nonempty h
  exact ⟨c, hc⟩

omit [NeZero m] in
/-- A single cube is connected. -/
theorem isConn_singleton (c : Fin 4 → ZMod m) : IsConn {c} := by
  unfold IsConn
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨c, by simp⟩⟩⟩
  have hu : u = ⟨c, by simp⟩ := Subtype.ext (by simpa using u.2)
  have hv : v = ⟨c, by simp⟩ := Subtype.ext (by simpa using v.2)
  rw [hu, hv]

open Classical in
/-- The class `𝐃` of the localisation domains of a grid (Core, `def:localisation`(iv)): the
connected unions of its cubes. -/
noncomputable def domains (m : ℕ) [NeZero m] : Finset (Finset (Fin 4 → ZMod m)) :=
  univ.filter IsConn

@[simp]
theorem mem_domains : X ∈ domains m ↔ IsConn X := by
  classical
  simp [domains]

end Cubes

end WilsonLoop

end CoreLean
