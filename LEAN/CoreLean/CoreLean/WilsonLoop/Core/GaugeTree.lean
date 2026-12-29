module

public import CoreLean.WilsonLoop.Core.AxialTree
public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic

/-!
# The gauge tree `G_r` of a box and the gauge which it fixes

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-background`(ii)) fixes the gauge in
the box `Λ_X` on a tree `G_r`, one for each of the `384` isometries `r` of `ℝ⁴` which permute the
coordinates and change their signs: the tree of `lem:axial-poincare` for the points of `T^{(n)}`
in `Λ_X`, formed in the coordinates which `r` carries to the standard ones, and the bond which
joins its root `y` to `y - a_n e`, `e` the first vector of these coordinates.  The remark after
the definition: a gauge field has exactly one gauge transform, by a transformation of the points
of `Λ_X`, which equals `1` on `G_r`.

This file defines `G_r` for every symmetry of the lattice and proves the remark, through the
general statement for forests of bonds rooted outside a set (`Lattice/RootedForest.lean`): `G_r`
is the pull-back along `r` of the tree and the root bond of the box `r(Λ_X)`
(`axialRootedForest`), and a symmetry of the lattice maps a box onto a box
(`LatticeSymm.image_site_box`) and the ends of a bond onto the ends of its image
(`LatticeSymm.bondEnds_imageBond`).

## Main definitions

* `CoreLean.WilsonLoop.gaugeTree`: `G_r`, for a symmetry `r` of the lattice.
* `CoreLean.WilsonLoop.gaugeTreeForest`: `G_r` of a box shorter than the torus, as a forest which
  spans the box and is rooted outside it; its `RootedForest.transform` is the transformation which
  puts a field into the gauge of `G_r`; `gaugeTreeForestOfEqBox`: the same for a set equal to such a
  box.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.image_site_box`: a symmetry of the lattice maps a box onto a
  box, with the sides permuted.
* `CoreLean.WilsonLoop.LatticeSymm.bondEnds_imageBond`: a symmetry maps the ends of a bond onto
  the ends of its image; `LatticeSymm.exists_mem_bondEnds_of_mem_image`: so a bond whose image has
  an end in `h(Q)` has an end in `Q`.
* `CoreLean.WilsonLoop.existsUnique_smul_eq_one_on_gaugeTree`: the remark after
  `def:box-background`.

## References

* Core, `def:box-background`, `lem:axial-poincare`, `def:axial-gauge`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {m : ℕ} [NeZero m]

/-! ### Boxes and bonds under the symmetries of the lattice -/

namespace LatticeSymm

variable (h : LatticeSymm m)

omit [NeZero m] in
/-- **A symmetry of the lattice maps the ends of a bond onto the ends of its image**: the positive
bond `h.imageBond (μ, x)` joins `h(x)` and `h(x + e_μ)`. -/
theorem bondEnds_imageBond (b : Fin 4 × Site m) :
    bondEnds (h.imageBond b) = (bondEnds b).map h.site := by
  obtain ⟨μ, x⟩ := b
  by_cases hs : h.sign μ
  · simp [imageBond, hs, site_add_unit, eps]
  · simp only [imageBond, hs, Bool.false_eq_true, ↓reduceIte, bondEnds_mk, Sym2.map_mk]
    rw [Sym2.eq_swap]
    simp [site_add_unit, eps, hs]

omit [NeZero m] in
/-- **A bond whose image under a symmetry `h` of the lattice has an end in `h(Q)` has an end in
`Q`.** -/
theorem exists_mem_bondEnds_of_mem_image {Q : Finset (Site m)} {b : Fin 4 × Site m} {y' : Site m}
    (hy' : y' ∈ bondEnds (h.imageBond b)) (hyQ : y' ∈ Q.image h.site) :
    ∃ y ∈ bondEnds b, y ∈ Q := by
  rw [h.bondEnds_imageBond, Sym2.mem_map] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  exact ⟨y, hy, h.site_mem_image_site.1 hyQ⟩

/-- **A symmetry of the lattice maps a box onto a box**: `h` maps the box
`{x₀ + t | 0 ≤ t_μ < ℓ_μ}` onto the box with the sides `ℓ_{σ⁻¹ ν}` and the corner `h(x₀ + c)`,
`c_μ = 0` for `ε_μ = 1` and `c_μ = ℓ_μ - 1` for `ε_μ = -1`. -/
theorem image_site_box (x₀ : Site m) (ℓv : Fin 4 → ℕ) :
    (Cubes.box x₀ ℓv).image h.site =
      Cubes.box (h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)))
        (ℓv ∘ h.perm.symm) := by
  ext y
  obtain ⟨x, rfl⟩ := h.siteEquiv.surjective y
  rw [siteEquiv_apply, h.site_mem_image_site, Cubes.mem_box, Cubes.mem_box]
  conv_rhs => rw [← h.perm.forall_congr_right]
  refine forall_congr' fun μ ↦ ?_
  rw [Cubes.mem_arc, Cubes.mem_arc, h.site_apply_perm, h.site_apply_perm, Function.comp_apply,
    Equiv.symm_apply_apply, add_sub_add_right_eq_sub, ← mul_sub, eps_eq]
  cases hs : h.sign μ
  · rw [← ZMod.val_natCast_sub_lt_iff (x μ - x₀ μ)]
    simp only [Pi.add_apply, hs, Bool.false_eq_true, ↓reduceIte]
    convert Iff.rfl using 3
    ring
  · simp [hs]

end LatticeSymm

/-! ### The gauge tree `G_r` -/

/-- **The gauge tree `G_r`** (Core, `def:box-background`(ii)) of a set `Q` of sites for a symmetry
`h` of the lattice: the tree of `lem:axial-poincare` and its root bond, formed in the coordinates
which `h` carries to the standard ones, that is, the image under `h⁻¹` of the tree and the root
bond of `h(Q)`, as positive bonds. -/
def gaugeTree (h : LatticeSymm m) (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  h.pullbackBonds (axialTree (Q.image h.site) ∪ axialRoot (Q.image h.site))

theorem mem_gaugeTree {h : LatticeSymm m} {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ gaugeTree h Q ↔
      h.imageBond b ∈ axialTree (Q.image h.site) ∪ axialRoot (Q.image h.site) :=
  LatticeSymm.mem_pullbackBonds h

/-- **The gauge tree `G_r` of a box shorter than the torus is a forest which spans the box and is
rooted outside it** (Core, `def:box-background`(ii) and the remark after it): the pull-back along
`h` of the tree and the root bond of the box `h(Q)` (`axialRootedForest`, `image_site_box`). -/
def gaugeTreeForest (h : LatticeSymm m) (x₀ : Site m) {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) :
    RootedForest (Cubes.box x₀ ℓv : Set (Site m))
      (gaugeTree h (Cubes.box x₀ ℓv) : Set (Fin 4 × Site m)) :=
  ((axialRootedForest
      (x₀ := h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)))
      (ℓv := ℓv ∘ h.perm.symm) fun ν ↦ hℓ _).comap
    h.siteEquiv h.bondPerm h.bondEnds_imageBond).copy
    (by
      ext x
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_coe, ← h.image_site_box,
        LatticeSymm.siteEquiv_apply, h.site_mem_image_site])
    (by ext b; simp [mem_gaugeTree, ← h.image_site_box])

/-- **The gauge tree `G_r` of a set `Q` which is a box shorter than the torus**, as a forest which
spans `Q` and is rooted outside it: `gaugeTreeForest` for a box given up to an equality, as the
points of `T^{(n)}` in the box of a region of `prop:free-data` are. -/
def gaugeTreeForestOfEqBox (h : LatticeSymm m) {Q : Finset (Site m)} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hQ : Q = Cubes.box x₀ ℓv) :
    RootedForest (Q : Set (Site m)) (gaugeTree h Q : Set (Fin 4 × Site m)) :=
  (gaugeTreeForest h x₀ hℓ).copy (by rw [hQ]) (by rw [hQ])

variable {N : ℕ} {G : GaugeGroup N}

/-- **The remark after `def:box-background`** (Core): a gauge field has exactly one gauge transform,
by a transformation of the points of a box `Q` shorter than the torus, which equals `1` on the
bonds of `G_r`: the root bond fixes the transformation at the root, and the tree fixes it at the
other points in turn.  The transformation is `(gaugeTreeForest h x₀ hℓ).transform V`. -/
theorem existsUnique_smul_eq_one_on_gaugeTree (h : LatticeSymm m) (x₀ : Site m)
    (ℓv : Fin 4 → ℕ) (hℓ : ∀ μ, ℓv μ < m) (V : GField G m) :
    ∃! u : GaugeTransform G.carrier m,
      u ∈ GaugeTransform.trivialOff (Cubes.box x₀ ℓv : Set (Site m)) ∧
        ∀ b ∈ gaugeTree h (Cubes.box x₀ ℓv), (u • V) b.1 b.2 = 1 :=
  (gaugeTreeForest h x₀ hℓ).existsUnique_smul_eq_one V

end WilsonLoop

end CoreLean
