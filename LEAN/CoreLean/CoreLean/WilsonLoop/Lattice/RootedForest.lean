module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.EdgeForest
public import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# Rooted forests of bonds and the gauges which they fix

A gauge field is put into a gauge by asking it to equal `1` on the bonds of a tree: on the tree of
the axial gauge of a box and the bond at its root (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:axial-poincare`, `def:box-background`(ii) and the
remark after it), on the paths of `lem:cube-gauge`, on a maximal tree.  The argument is always
the same: "the bond at the root fixes the transformation at the root, and the tree fixes it at the
other points in turn".  Here we specialise `EdgeForest` and its transport to positive bonds.
The equation on the bond `(μ, x)` is `u (x + e_μ) = u x * V μ x`.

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
* `CoreLean.WilsonLoop.forestGauge A T`: the same transformation as a function of the sets `A` and
  `T`, with no forest among its arguments; `1` where `T` is not a forest which spans `A`.

## Main statements

* `CoreLean.WilsonLoop.RootedForest.smul_transform_apply_eq_one`,
  `CoreLean.WilsonLoop.RootedForest.transform_mem_trivialOff`: `transform` is `1` off `A` and
  its gauge transform equals `1` on `T`.
* `CoreLean.WilsonLoop.RootedForest.eq_transform`: it is the only such transformation.
* `CoreLean.WilsonLoop.RootedForest.existsUnique_smul_eq_one`: exactly one gauge transform by a
  transformation of the points of `A` equals `1` on `T`.
* `CoreLean.WilsonLoop.RootedForest.existsUnique_mem_orbit_eq_one`: exactly one element of an
  orbit of these transformations equals `1` on `T`.
* `CoreLean.WilsonLoop.RootedForest.transform_congr`,
  `CoreLean.WilsonLoop.RootedForest.transform_smul`,
  `CoreLean.WilsonLoop.RootedForest.measurable_transform`: the transformation reads the field on `T`
  only, is `u_V w⁻¹` at the gauge transform of `V` by a transformation `w` of the points of `A`, and
  is measurable in the field.

## Implementation notes

* The forest is given by its parent function rather than as a `SimpleGraph` with a tree
  property: the parent function is what the construction of the transformation recurses on, and
  it is explicit for the trees of the Core (`CoreLean.WilsonLoop.axialRootedForest`).  The
  heights make the recursion well founded.
* The positive bond `(μ, x)` joins `x` to `x + e_μ`; the parent bond of `x` may point towards
  `x` or away from it, so that the pull-back along a symmetry of the lattice, which reverses the
  bonds of the directions whose sign it changes, is again a forest.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- **The ends of a positive bond**: the unordered pair `{x, x + e_μ}` of the ends of the bond
`(μ, x)`. -/
def bondEnds (b : Fin 4 × Site n) : Sym2 (Site n) := s(b.2, b.2 + unit n b.1)

@[simp]
theorem bondEnds_mk (μ : Fin 4) (x : Site n) : bondEnds (μ, x) = s(x, x + unit n μ) := rfl

/-- The ends of the bond `(μ, x)` are `x` and `x + e_μ`. -/
@[simp]
theorem mem_bondEnds {b : Fin 4 × Site n} {x : Site n} :
    x ∈ bondEnds b ↔ x = b.2 ∨ x = b.2 + unit n b.1 :=
  Sym2.mem_iff

/-- **A forest of bonds which spans a set `A` of sites and is rooted outside `A`**: every point
`x ∈ A` has a parent bond `parentEdge x ∈ T`, which joins `x` to its parent `parent x`; the parent
lies outside `A` or has a smaller height; and every bond of `T` is the parent bond of a point of
`A`.  Following the parents from a point of `A` leads in finitely many steps out of `A`, to the
root of its tree.  The tree of `lem:axial-poincare` of a box with the bond at its root (Core,
`def:box-background`(ii)) is one (`CoreLean.WilsonLoop.axialRootedForest`). -/
abbrev RootedForest (A : Set (Site n)) (T : Set (Fin 4 × Site n)) :=
  EdgeForest bondEnds A T

namespace RootedForest

variable {A : Set (Site n)} {T : Set (Fin 4 × Site n)} (F : RootedForest A T)

/-! ### The gauge of a forest -/

section Gauge

variable {K : Type*} [Group K] (V : Fin 4 → Site n → K)

/-- The parent bond equation for the gauge of `def:box-background`(ii) transports the
transformation from parent to child by right multiplication in the direction of the bond. -/
theorem smul_apply_parentEdge_eq_one_iff {x : Site n} (hx : x ∈ A) (u : GaugeTransform K n) :
    (u • V) (F.parentEdge x).1 (F.parentEdge x).2 = 1 ↔
      u x = F.step (fun b ↦ Equiv.mulRight (V b.1 b.2)) (fun b ↦ b.2 + unit n b.1) x
        (u (F.parent x)) := by
  rw [GaugeTransform.smul_apply, mul_inv_eq_one, eq_comm]
  exact F.apply_tgt_parentEdge_iff (src := Prod.snd) (tgt := fun b ↦ b.2 + unit n b.1)
    (fun _ ↦ rfl) (fun b ↦ Equiv.mulRight (V b.1 b.2)) hx ⇑u

/-- The values of the gauge transformation of `def:box-background`, obtained by transporting
`1` from the roots by right multiplication by the field on each oriented bond. -/
def transformFun (F : RootedForest A T) (V : Fin 4 → Site n → K) (x : Site n) : K :=
  F.transport (fun b ↦ Equiv.mulRight (V b.1 b.2)) 1 (fun b ↦ b.2 + unit n b.1) x

/-- **The gauge transformation of the forest**: the transformation, `1` off `A`, whose gauge
transform of `V` equals `1` on the bonds of the forest (`smul_transform_apply_eq_one`); the only
one (`eq_transform`). -/
def transform : GaugeTransform K n := GaugeTransform.ofFun (F.transformFun V)

theorem transform_apply (x : Site n) : F.transform V x = F.transformFun V x := rfl

/-- The gauge transformation of the forest is `1` off `A`. -/
theorem transform_apply_of_notMem {x : Site n} (hx : x ∉ A) : F.transform V x = 1 :=
  F.transport_of_notMem (tgt := fun b : Fin 4 × Site n ↦ b.2 + unit n b.1)
    (fun b ↦ Equiv.mulRight (V b.1 b.2)) 1 hx

/-- The gauge transformation of the forest is a transformation of the points of `A`. -/
theorem transform_mem_trivialOff : F.transform V ∈ GaugeTransform.trivialOff A :=
  GaugeTransform.mem_trivialOff.2 fun _ hx ↦ F.transform_apply_of_notMem V hx

/-- **The gauge transform by the transformation of the forest equals `1` on its bonds.** -/
theorem smul_transform_apply_eq_one {b : Fin 4 × Site n} (hb : b ∈ T) :
    (F.transform V • V) b.1 b.2 = 1 :=
  mul_inv_eq_one.mpr (F.transport_tgt (src := Prod.snd) (tgt := fun b ↦ b.2 + unit n b.1)
    (fun _ ↦ rfl) (fun b ↦ Equiv.mulRight (V b.1 b.2)) 1 hb).symm

/-- On `A` the gauge transformation is transported from the parent (Core, `def:box-background`). -/
theorem transform_apply_of_mem {x : Site n} (hx : x ∈ A) :
    F.transform V x = F.step (fun b ↦ Equiv.mulRight (V b.1 b.2))
      (fun b ↦ b.2 + unit n b.1) x (F.transform V (F.parent x)) :=
  (F.smul_apply_parentEdge_eq_one_iff V hx _).mp
    (F.smul_transform_apply_eq_one V (F.parentEdge_mem x hx))

/-- **The transformation of the forest is the only one**, among the transformations which are `1`
off `A`, whose gauge transform of `V` equals `1` on the bonds of the forest: the bond at the root
fixes the transformation at the root, and the forest fixes it at the other points in turn. -/
theorem eq_transform {u : GaugeTransform K n} (hu : u ∈ GaugeTransform.trivialOff A)
    (h : ∀ b ∈ T, (u • V) b.1 b.2 = 1) : u = F.transform V :=
  congrArg GaugeTransform.ofFun <| F.eq_transport (src := Prod.snd)
    (tgt := fun b ↦ b.2 + unit n b.1) (fun _ ↦ rfl) (fun b ↦ Equiv.mulRight (V b.1 b.2)) 1
    (u := ⇑u) (GaugeTransform.mem_trivialOff.mp hu) fun b hb ↦ (mul_inv_eq_one.mp (h b hb)).symm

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

/-! ### The transformation as a function of the field -/

variable {V} {V' : Fin 4 → Site n → K}

/-- **The transformation of the forest reads the field on the bonds of the forest only.** -/
theorem transform_congr (h : ∀ b ∈ T, V b.1 b.2 = V' b.1 b.2) : F.transform V = F.transform V' :=
  F.eq_transform V' (F.transform_mem_trivialOff V) fun b hb ↦
    ((GaugeTransform.smul_apply_eq_iff _ V V' b.1 b.2).2 (h b hb)).symm.trans
      (F.smul_transform_apply_eq_one V hb)

/-- The transformation of the forest is `1` at a field which equals `1` on its bonds. -/
theorem transform_eq_one (h : ∀ b ∈ T, V b.1 b.2 = 1) : F.transform V = 1 :=
  (F.eq_transform V (one_mem _) fun b hb ↦ by rw [one_smul, h b hb]).symm

/-- **The transformation of the forest at a gauge transform**: `u_{V^w} = u_V w⁻¹` for a
transformation `w` of the points of `A`. -/
theorem transform_smul {w : GaugeTransform K n} (hw : w ∈ GaugeTransform.trivialOff A) :
    F.transform (w • V) = F.transform V * w⁻¹ :=
  (F.eq_transform (w • V) (mul_mem (F.transform_mem_trivialOff V) (inv_mem hw)) fun b hb ↦ by
    rw [mul_smul, inv_smul_smul, F.smul_transform_apply_eq_one V hb]).symm

/-- **The representative of a field in the gauge of the forest is gauge invariant** under the
transformations of the points of `A`. -/
theorem transform_smul_smul {w : GaugeTransform K n} (hw : w ∈ GaugeTransform.trivialOff A) :
    F.transform (w • V) • w • V = F.transform V • V := by
  rw [F.transform_smul hw, mul_smul, inv_smul_smul]

/-- **The transformation of the forest is a measurable function of the field**: its values are
products along the paths of the forest of values of the field and their inverses. -/
theorem measurable_transform [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K] :
    Measurable fun V : Fin 4 → Site n → K ↦ F.transform V := by
  refine GaugeTransform.measurable_ofFun.comp (Measurable.of_eval fun x ↦ ?_)
  change Measurable fun V : Fin 4 → Site n → K ↦ F.transform V x
  induction x using F.induction with
  | notMem x hx =>
    simp_rw [F.transform_apply_of_notMem _ hx]
    exact measurable_const
  | parent x hx ih =>
    simp_rw [F.transform_apply_of_mem _ hx]
    unfold EdgeForest.step
    split_ifs <;> simp only [Equiv.mulRight_symm_apply, Equiv.coe_mulRight] <;> fun_prop

end Gauge

end RootedForest

/-! ### The transformation as a function of the sets `A` and `T` -/

section ForestGauge

variable {A : Set (Site n)} {T : Set (Fin 4 × Site n)} {K : Type*} [Group K]

open Classical in
/-- **The transformation which puts a field into the gauge of a forest**, as a function of the sets
`A` and `T`: the gauge transformation of the points of `A` whose gauge transform of `V` equals `1`
on `T`, if `T` is a forest which spans `A` and is rooted outside `A`, and `1` otherwise.  It does
not depend on the parents and the heights of the forest (`forestGauge_eq`). -/
def forestGauge (A : Set (Site n)) (T : Set (Fin 4 × Site n)) (V : Fin 4 → Site n → K) :
    GaugeTransform K n :=
  if h : Nonempty (RootedForest A T) then h.some.transform V else 1

/-- `forestGauge` is the transformation of every forest on `A` and `T`. -/
theorem forestGauge_eq (F : RootedForest A T) (V : Fin 4 → Site n → K) :
    forestGauge A T V = F.transform V := by
  have h : Nonempty (RootedForest A T) := ⟨F⟩
  rw [forestGauge, dite_eq_left h]
  exact F.eq_transform V (h.some.transform_mem_trivialOff V)
    fun _ hb ↦ h.some.smul_transform_apply_eq_one V hb

/-- Where `T` is not a forest which spans `A`, `forestGauge` is `1`. -/
theorem forestGauge_of_isEmpty [h : IsEmpty (RootedForest A T)] (V : Fin 4 → Site n → K) :
    forestGauge A T V = 1 := by
  rw [forestGauge, dite_eq_right (not_nonempty_iff.2 h)]

/-- `forestGauge` is a gauge transformation of the points of `A`. -/
theorem forestGauge_mem_trivialOff (V : Fin 4 → Site n → K) :
    forestGauge A T V ∈ GaugeTransform.trivialOff A := by
  unfold forestGauge
  split_ifs with h
  · exact h.some.transform_mem_trivialOff V
  · exact one_mem _

/-- The gauge transform by `forestGauge` equals `1` on the bonds of the forest. -/
theorem forestGauge_smul_apply_eq_one (F : RootedForest A T) (V : Fin 4 → Site n → K)
    {b : Fin 4 × Site n} (hb : b ∈ T) : (forestGauge A T V • V) b.1 b.2 = 1 := by
  rw [forestGauge_eq F]
  exact F.smul_transform_apply_eq_one V hb

/-- `forestGauge` is a measurable function of the field, whether `T` is a forest or not. -/
theorem measurable_forestGauge [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K] :
    Measurable fun V : Fin 4 → Site n → K ↦ forestGauge A T V := by
  unfold forestGauge
  split_ifs with h
  · exact h.some.measurable_transform
  · exact measurable_const

end ForestGauge

end WilsonLoop

end CoreLean
