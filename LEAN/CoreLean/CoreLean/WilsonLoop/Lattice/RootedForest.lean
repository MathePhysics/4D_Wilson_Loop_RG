module

public import Mathlib.Data.Sym.Sym2
public import CoreLean.WilsonLoop.Lattice.GaugeTransform

@[expose] public section

/-!
# Rooted forests of bonds and the gauges which they fix

A gauge field is put into a gauge by asking it to equal `1` on the bonds of a tree: on the tree of
the axial gauge of a box and the bond at its root (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:axial-poincare`, `def:box-background`(ii) and the
remark after it), on the paths of `lem:cube-gauge`, on a maximal tree.  The argument is always
the same: "the bond at the root fixes the transformation at the root, and the tree fixes it at the
other points in turn".  This file states it once, for a set `T` of positive bonds which is a forest
spanning a set `A` of sites and rooted outside `A`.

Such a forest (`RootedForest A T`) gives every point `x ∈ A` a parent bond in `T`, which joins `x`
to its parent; the parent lies outside `A` or lower in the forest (a height decreases), and every
bond of `T` is the parent bond of a point of `A`.  Then every field `V` with values in a group `K`
has exactly one gauge transform, by a transformation which is `1` off `A`, which equals `1` on
the bonds of `T` (`RootedForest.existsUnique_smul_eq_one`).  The transformation is built along
the forest from the roots (`RootedForest.transform`).

## Main definitions

* `CoreLean.WilsonLoop.bondEnds`: the unordered pair `{x, x + e_μ}` of the ends of the positive
  bond `(μ, x)`.
* `CoreLean.WilsonLoop.RootedForest A T`: a forest of the bonds `T` which spans `A` and is
  rooted outside `A`, with its parents, parent bonds and heights.
* `CoreLean.WilsonLoop.RootedForest.transform`: the gauge transformation, `1` off `A`, which puts
  a field into the gauge of the forest.
* `CoreLean.WilsonLoop.RootedForest.comap`: the pull-back of a forest along a permutation of the
  sites and one of the bonds which preserve the ends of the bonds (a symmetry of the lattice).
* `CoreLean.WilsonLoop.RootedForest.copy`: a forest on sets equal to its own.

## Main statements

* `CoreLean.WilsonLoop.RootedForest.smul_transform_apply_eq_one`,
  `CoreLean.WilsonLoop.RootedForest.transform_mem_trivialOff`: `transform` is `1` off `A` and
  its gauge transform equals `1` on `T`.
* `CoreLean.WilsonLoop.RootedForest.eq_transform`: it is the only such transformation.
* `CoreLean.WilsonLoop.RootedForest.existsUnique_smul_eq_one`: exactly one gauge transform by a
  transformation of the points of `A` equals `1` on `T`.
* `CoreLean.WilsonLoop.RootedForest.existsUnique_mem_orbit_eq_one`: exactly one element of an
  orbit of these transformations equals `1` on `T`.

## Implementation notes

* The forest is given by its parent function rather than as a `SimpleGraph` with a tree
  property: the parent function is what the construction of the transformation recurses on, and
  it is explicit for the trees of the Core (`CoreLean.WilsonLoop.axialRootedForest`).  The
  heights make the recursion well founded.
* The positive bond `(μ, x)` joins `x` to `x + e_μ`; the parent bond of `x` may point towards
  `x` or away from it, so that the pull-back along a symmetry of the lattice, which reverses the
  bonds of the directions whose sign it changes, is again a forest.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- **The ends of a positive bond**: the unordered pair `{x, x + e_μ}` of the ends of the bond
`(μ, x)`. -/
def bondEnds (b : Fin 4 × Site n) : Sym2 (Site n) := s(b.2, b.2 + unit n b.1)

@[simp]
theorem bondEnds_mk (μ : Fin 4) (x : Site n) : bondEnds (μ, x) = s(x, x + unit n μ) := rfl

/-- **A forest of bonds which spans a set `A` of sites and is rooted outside `A`**: every point
`x ∈ A` has a parent bond `parentBond x ∈ T`, which joins `x` to its parent `parent x`; the parent
lies outside `A` or has a smaller height; and every bond of `T` is the parent bond of a point of
`A`.  Following the parents from a point of `A` leads in finitely many steps out of `A`, to the
root of its tree.  The tree of `lem:axial-poincare` of a box with the bond at its root (Core,
`def:box-background`(ii)) is one (`CoreLean.WilsonLoop.axialRootedForest`). -/
structure RootedForest (A : Set (Site n)) (T : Set (Fin 4 × Site n)) where
  /-- The parent of a point of `A`. -/
  parent : Site n → Site n
  /-- The bond which joins a point of `A` to its parent. -/
  parentBond : Site n → Fin 4 × Site n
  /-- The height of a point, which decreases from a point of `A` to its parent in `A`. -/
  height : Site n → ℕ
  parentBond_mem : ∀ x ∈ A, parentBond x ∈ T
  bondEnds_parentBond : ∀ x ∈ A, bondEnds (parentBond x) = s(parent x, x)
  height_lt : ∀ x ∈ A, parent x ∈ A → height (parent x) < height x
  exists_parentBond_eq : ∀ b ∈ T, ∃ x ∈ A, parentBond x = b

namespace RootedForest

variable {A : Set (Site n)} {T : Set (Fin 4 × Site n)} (F : RootedForest A T)

/-- A point of `A` is not its own parent. -/
theorem parent_ne {x : Site n} (hx : x ∈ A) : F.parent x ≠ x := fun h ↦
  (F.height_lt x hx (h.symm ▸ hx)).ne (by rw [h])

/-! ### The gauge of a forest -/

section Gauge

variable {K : Type*} [Group K] (V : Fin 4 → Site n → K)

/-- The value `u(parent x)⁻¹ u(x)` which the parent bond `b` of `x` prescribes to a gauge
transformation `u` with `(u • V)(b) = 1`: `V(b)` if `b` points towards `x`, `V(b)⁻¹` if it points
away from `x`. -/
def step (x : Site n) : K :=
  if (F.parentBond x).2 = x then (V (F.parentBond x).1 (F.parentBond x).2)⁻¹
  else V (F.parentBond x).1 (F.parentBond x).2

/-- **A gauge transform equals `1` on the parent bond of `x`** iff the transformation at `x` is
its value at the parent times `step`. -/
theorem smul_apply_parentBond_eq_one_iff {x : Site n} (hx : x ∈ A) (u : GaugeTransform K n) :
    (u • V) (F.parentBond x).1 (F.parentBond x).2 = 1 ↔ u x = u (F.parent x) * F.step V x := by
  have hE := F.bondEnds_parentBond x hx
  rw [bondEnds, Sym2.eq_iff] at hE
  rw [GaugeTransform.smul_apply, step]
  rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (h1.trans_ne (F.parent_ne hx)), h2, h1, mul_inv_eq_one, eq_comm]
  · rw [ite_eq_left h1, h2, h1, mul_inv_eq_one, eq_mul_inv_iff_mul_eq]

open Classical in
/-- The values of `transform`, built along the forest from the roots: `1` off `A`, and its value
at the parent times `step` on `A`. -/
def transformFun (F : RootedForest A T) (V : Fin 4 → Site n → K) (x : Site n) : K :=
  if _ : x ∈ A then
    (if _ : F.parent x ∈ A then transformFun F V (F.parent x) else 1) * F.step V x
  else 1
termination_by F.height x
decreasing_by exact F.height_lt x ‹_› ‹_›

/-- **The gauge transformation of the forest**: the transformation, `1` off `A`, whose gauge
transform of `V` equals `1` on the bonds of the forest (`smul_transform_apply_eq_one`); the only
one (`eq_transform`). -/
def transform : GaugeTransform K n := GaugeTransform.ofFun (F.transformFun V)

theorem transform_apply (x : Site n) : F.transform V x = F.transformFun V x := rfl

/-- The gauge transformation of the forest is `1` off `A`. -/
theorem transform_apply_of_notMem {x : Site n} (hx : x ∉ A) : F.transform V x = 1 := by
  rw [transform_apply, transformFun, dite_eq_right hx]

/-- On `A` the gauge transformation of the forest is its value at the parent times `step`. -/
theorem transform_apply_of_mem {x : Site n} (hx : x ∈ A) :
    F.transform V x = F.transform V (F.parent x) * F.step V x := by
  rw [transform_apply, transformFun, dite_eq_left hx]
  by_cases hp : F.parent x ∈ A
  · rw [dite_eq_left hp, transform_apply]
  · rw [dite_eq_right hp, F.transform_apply_of_notMem V hp]

/-- The gauge transformation of the forest is a transformation of the points of `A`. -/
theorem transform_mem_trivialOff : F.transform V ∈ GaugeTransform.trivialOff A :=
  GaugeTransform.mem_trivialOff.2 fun _ hx ↦ F.transform_apply_of_notMem V hx

/-- **The gauge transform by the transformation of the forest equals `1` on its bonds.** -/
theorem smul_transform_apply_eq_one {b : Fin 4 × Site n} (hb : b ∈ T) :
    (F.transform V • V) b.1 b.2 = 1 := by
  obtain ⟨x, hx, rfl⟩ := F.exists_parentBond_eq b hb
  exact (F.smul_apply_parentBond_eq_one_iff V hx _).2 (F.transform_apply_of_mem V hx)

/-- **The transformation of the forest is the only one**, among the transformations which are `1`
off `A`, whose gauge transform of `V` equals `1` on the bonds of the forest: the bond at the root
fixes the transformation at the root, and the forest fixes it at the other points in turn. -/
theorem eq_transform {u : GaugeTransform K n} (hu : u ∈ GaugeTransform.trivialOff A)
    (h : ∀ b ∈ T, (u • V) b.1 b.2 = 1) : u = F.transform V := by
  suffices ∀ k x, F.height x = k → u x = F.transform V x from
    GaugeTransform.ext fun x ↦ this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hk
    by_cases hx : x ∈ A
    · rw [(F.smul_apply_parentBond_eq_one_iff V hx u).1 (h _ (F.parentBond_mem x hx)),
        F.transform_apply_of_mem V hx]
      congr 1
      by_cases hp : F.parent x ∈ A
      · exact ih _ (hk ▸ F.height_lt x hx hp) _ rfl
      · rw [GaugeTransform.mem_trivialOff.1 hu _ hp, F.transform_apply_of_notMem V hp]
    · rw [GaugeTransform.mem_trivialOff.1 hu x hx, F.transform_apply_of_notMem V hx]

include F in
/-- **A field has exactly one gauge transform, by a transformation of the points of `A`, which
equals `1` on the bonds of a forest spanning `A` and rooted outside `A`.** -/
theorem existsUnique_smul_eq_one :
    ∃! u : GaugeTransform K n, u ∈ GaugeTransform.trivialOff A ∧ ∀ b ∈ T, (u • V) b.1 b.2 = 1 :=
  ⟨F.transform V, ⟨F.transform_mem_trivialOff V, fun _ hb ↦ F.smul_transform_apply_eq_one V hb⟩,
    fun _ hu ↦ F.eq_transform V hu.1 hu.2⟩

include F in
/-- **An orbit of the gauge transformations of the points of `A` has exactly one element which
equals `1` on the bonds of a forest spanning `A` and rooted outside `A`**
(`existsUnique_smul_eq_one` for the elements of the orbit). -/
theorem existsUnique_mem_orbit_eq_one :
    ∃! W : Fin 4 → Site n → K,
      W ∈ MulAction.orbit (GaugeTransform.trivialOff (K := K) A) V ∧ ∀ b ∈ T, W b.1 b.2 = 1 := by
  obtain ⟨u, ⟨hu, hu1⟩, huniq⟩ := F.existsUnique_smul_eq_one V
  refine ⟨u • V, ⟨⟨⟨u, hu⟩, rfl⟩, hu1⟩, ?_⟩
  rintro _ ⟨⟨⟨u', hu'⟩, rfl⟩, h1⟩
  exact congrArg (· • V) (huniq u' ⟨hu', h1⟩)

end Gauge

/-! ### Copies and pull-backs -/

/-- A forest on sets equal to its own, with the same parents and heights. -/
@[simps parent parentBond height]
def copy {A' : Set (Site n)} {T' : Set (Fin 4 × Site n)} (hA : A' = A) (hT : T' = T) :
    RootedForest A' T' where
  parent := F.parent
  parentBond := F.parentBond
  height := F.height
  parentBond_mem := by subst hA hT; exact F.parentBond_mem
  bondEnds_parentBond := by subst hA; exact F.bondEnds_parentBond
  height_lt := by subst hA; exact F.height_lt
  exists_parentBond_eq := by subst hA hT; exact F.exists_parentBond_eq

/-- **The pull-back of a forest along a symmetry of the lattice graph**: for a permutation `e` of
the sites and a permutation `f` of the positive bonds such that `f` maps a bond with the ends
`{x, y}` onto a bond with the ends `{e x, e y}`, the bonds `f⁻¹(T)` form a forest which spans
`e⁻¹(A)` and is rooted outside it.  The symmetries of the lattice are such pairs
(`CoreLean.WilsonLoop.LatticeSymm.bondEnds_imageBond`). -/
@[simps parent parentBond height]
def comap (e : Site n ≃ Site n) (f : Equiv.Perm (Fin 4 × Site n))
    (hf : ∀ b, bondEnds (f b) = (bondEnds b).map e) : RootedForest (e ⁻¹' A) (f ⁻¹' T) where
  parent x := e.symm (F.parent (e x))
  parentBond x := f.symm (F.parentBond (e x))
  height x := F.height (e x)
  parentBond_mem x hx := by simpa using F.parentBond_mem _ hx
  bondEnds_parentBond x hx := by
    apply Sym2.map.injective e.injective
    rw [← hf, Equiv.apply_symm_apply, F.bondEnds_parentBond _ hx, Sym2.map_mk,
      Equiv.apply_symm_apply]
  height_lt x hx hp := by simpa using F.height_lt _ hx (by simpa using hp)
  exists_parentBond_eq b hb := by
    obtain ⟨y, hy, hyb⟩ := F.exists_parentBond_eq _ hb
    exact ⟨e.symm y, by simpa using hy, by simp [hyb]⟩

end RootedForest

end WilsonLoop

end CoreLean
