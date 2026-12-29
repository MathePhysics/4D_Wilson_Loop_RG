module

public import CoreLean.BlockHolonomies
public import CoreLean.WilsonLoop.Core.CurrentLatticeSymm
public import CoreLean.WilsonLoop.Core.GaugeTree

/-!
# A field in the gauge of the tree `G_r` of a box is close to `1`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:box-general`(i)) bounds
the background `V^r_Λ` of the box, which equals `1` on the tree `G_r` of `def:box-background`(ii),
by its plaquettes: "`‖V^r_Λ(b) - 1‖ ≤ 3√𝗇 · 100M · B₈M⁶ε` by `lem:box-gauges`(i), in the
coordinates of `r`".  This file proves `lem:box-gauges`(i) for the tree `G_r` of every symmetry
`r` of the lattice, by carrying the field to the coordinates of `r`
(`LatticeSymm.pullback`) and using the statement for the tree of `lem:axial-poincare`
(`GField.norm_sub_one_le_of_eq_one_on_axialTree`).

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.pullback_apply`: `(hU)(b) = U(h_* b)^{±1}` on a positive bond,
  the sign being that of the direction; `LatticeSymm.hs_pullback_sub_one`,
  `LatticeSymm.norm_pullback_sub_one`, `LatticeSymm.pullback_apply_eq_one_iff`.
* `CoreLean.WilsonLoop.LatticeSymm.plaqCorners_squareBase`: the corners of the image of a
  plaquette are the images of its corners.
* `CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback_le_of_forall_mem_plaquettesIn`: a bound on the
  plaquettes of `U` in `h(D)` is a bound on the plaquettes of `hU` in `D`.
* `CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_pullbackBonds_axialTree`,
  `CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_pullbackBonds_axialTree`:
  `lem:box-gauges`(i) in the coordinates of a symmetry of the lattice, for a field equal to `1`
  on the tree of `lem:axial-poincare` in these coordinates.
* `CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_gaugeTree`,
  `CoreLean.WilsonLoop.GField.norm_sub_one_le_of_eq_one_on_gaugeTree`: the same for a field equal
  to `1` on the gauge tree `G_r` (`pullbackBonds_axialTree_subset_gaugeTree`), which has the root
  bond in addition.

## References

* Core, `lem:box-gauges`(i), `lem:axial-poincare`, `def:box-background`(ii), `prop:box-general`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N m : ℕ} [NeZero m] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LatticeSymm

variable (h : LatticeSymm m)

/-! ### The field `hU` on the positive bonds -/

omit [NeZero m] in
/-- **`(hU)(b) = U(h_* b)^{±1}` on a positive bond**: `h` maps the bond `b = (μ, x)` onto the
positive bond `h_* b = h.imageBond b` if `ε_μ = 1`, and onto its reverse if `ε_μ = -1`. -/
theorem pullback_apply (V : GField G m) (b : Fin 4 × Site m) :
    h.pullback V b.1 b.2 = if h.sign b.1 then V (h.imageBond b).1 (h.imageBond b).2
      else (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ := by
  obtain ⟨μ, x⟩ := b
  by_cases hs : h.sign μ
  · simp [pullback, bond, imageBond, hs]
  · simp only [pullback, bond, imageBond, hs, beq_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, GField.val_neg, site_add_unit, eps]
    simp [sub_eq_add_neg]

omit [NeZero m] in
/-- `(hU)(b) = 1` on a positive bond if and only if `U(h_* b) = 1`. -/
theorem pullback_apply_eq_one_iff (V : GField G m) (b : Fin 4 × Site m) :
    h.pullback V b.1 b.2 = 1 ↔ V (h.imageBond b).1 (h.imageBond b).2 = 1 := by
  rw [pullback_apply]
  split_ifs
  · rfl
  · exact inv_eq_one

omit [NeZero m] in
/-- `|(hU)(b) - 1| = |U(h_* b) - 1|` on a positive bond, in the Hilbert–Schmidt norm. -/
theorem hs_pullback_sub_one (V : GField G m) (b : Fin 4 × Site m) :
    hs ((((h.pullback V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) =
      hs ((((V (h.imageBond b).1 (h.imageBond b).2 : G.carrier) : GLN) : Mat) - 1) := by
  rw [pullback_apply]
  split_ifs
  · rfl
  · exact BlockHolonomies.hs_inv_sub_one (G.unitary _ (V (h.imageBond b).1 (h.imageBond b).2).2)

omit [NeZero m] in
/-- `‖(hU)(b) - 1‖ = ‖U(h_* b) - 1‖` on a positive bond, in the operator norm. -/
theorem norm_pullback_sub_one (V : GField G m) (b : Fin 4 × Site m) :
    ‖(((h.pullback V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ =
      ‖(((V (h.imageBond b).1 (h.imageBond b).2 : G.carrier) : GLN) : Mat) - 1‖ := by
  rw [pullback_apply]
  split_ifs
  · rfl
  · exact LatticePaths.norm_inv_sub_one' (G.unitary _ (V (h.imageBond b).1 (h.imageBond b).2).2)

/-! ### The plaquettes of `hU` in a set -/

omit [NeZero m] in
/-- **The corners of the image of a plaquette are the images of its corners**: the plaquette with
the directions `σμ`, `σν` and the corner `squareBase` with the least coordinates, onto which `h`
maps `p_{μν}(x)` (`plaqDev_pullback`), has the corners `h(x)`, `h(x + e_μ)`, `h(x + e_ν)`,
`h(x + e_μ + e_ν)`. -/
theorem plaqCorners_squareBase (x : Site m) (μ ν : Fin 4) :
    plaqCorners (squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) (h.perm μ)
      (h.perm ν) = (plaqCorners x μ ν).image h.site := by
  simp only [plaqCorners, image_insert, image_singleton, site_add_unit, squareBase, eps]
  generalize h.site x = y
  generalize unit m (h.perm μ) = a
  generalize unit m (h.perm ν) = b
  cases h.sign μ <;> cases h.sign ν <;>
    simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, add_zero, sub_zero] <;>
    ext z <;> simp only [mem_insert, mem_singleton] <;> constructor <;>
    rintro (rfl | rfl | rfl | rfl) <;>
    first
      | (left; abel1)
      | (right; left; abel1)
      | (right; right; left; abel1)
      | (right; right; right; abel1)

/-- **A bound on the plaquettes in a set is invariant under the symmetries of the lattice**: if
`|U(∂p) - 1| ≤ c` for the positive plaquettes with corners in `h(D)`, with `c ≥ 0`, then
`|(hU)(∂p) - 1| ≤ c` for the positive plaquettes with corners in `D` (`plaqDev_pullback`; the
image of a positive plaquette is a plaquette of either orientation).  For `D` the whole lattice
this is `plaqDev_pullback_le`. -/
theorem plaqDev_pullback_le_of_forall_mem_plaquettesIn {V : GField G m} {D : Finset (Site m)}
    {c : ℝ} (hc : 0 ≤ c) (hV : ∀ p ∈ plaquettesIn (D.image h.site), (plaqDev V p : ℝ) ≤ c)
    {p : Site m × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn D) :
    (plaqDev (h.pullback V) p : ℝ) ≤ c := by
  rw [h.plaqDev_pullback]
  refine plaqDev_le_of_forall_mem_plaquettesIn hc hV ?_
  rw [plaqCorners_squareBase]
  exact image_subset_image (mem_plaquettesIn.1 hp).2

end LatticeSymm

/-! ### `lem:box-gauges`(i) in the coordinates of a symmetry -/

private theorem GField.sub_one_le_of_eq_one_on_pullbackBonds_axialTree (h : LatticeSymm m)
    {V : GField G m} {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m)
    (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ h.pullbackBonds (axialTree ((Cubes.box x₀ ℓv).image h.site)), V b.1 b.2 = 1)
    {b : Fin 4 × Site m} (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε ∧
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε := by
  -- the field in the coordinates of `h`
  set W : GField G m := h⁻¹.pullback V with hW
  have hinv : ∀ c, h⁻¹.imageBond (h.imageBond c) = c := fun c ↦ by
    rw [← LatticeSymm.imageBond_mul, inv_mul_cancel, LatticeSymm.imageBond_one]
  have hinv' : ∀ c, h.imageBond (h⁻¹.imageBond c) = c := fun c ↦ by
    rw [← LatticeSymm.imageBond_mul, mul_inv_cancel, LatticeSymm.imageBond_one]
  have himg : ((Cubes.box x₀ ℓv).image h.site).image h⁻¹.site = Cubes.box x₀ ℓv := by
    rw [image_image, LatticeSymm.site_inv]
    exact (image_congr fun x _ ↦ h.invSite_site x).trans image_id
  have hbox := h.image_site_box x₀ ℓv
  have hplaqW : ∀ p ∈ plaquettesIn ((Cubes.box x₀ ℓv).image h.site), (plaqDev W p : ℝ) ≤ ε :=
    fun p hp ↦ h⁻¹.plaqDev_pullback_le_of_forall_mem_plaquettesIn hε (himg.symm ▸ hplaq) hp
  have htreeW : ∀ c ∈ axialTree ((Cubes.box x₀ ℓv).image h.site), W c.1 c.2 = 1 := fun c hc ↦
    (h⁻¹.pullback_apply_eq_one_iff V c).2 <| htree _ <| h.mem_pullbackBonds.2 <| by
      rwa [hinv']
  have hbW : h.imageBond b ∈ bondsIn ((Cubes.box x₀ ℓv).image h.site) :=
    h.imageBond_mem_bondsIn hb
  rw [hbox] at hplaqW htreeW hbW
  have key := GField.hs_sub_one_le_of_eq_one_on_axialTree (fun ν ↦ hℓm (h.perm.symm ν))
    (fun ν ↦ hℓ (h.perm.symm ν)) hε hplaqW htreeW hbW
  have key' := GField.norm_sub_one_le_of_eq_one_on_axialTree (fun ν ↦ hℓm (h.perm.symm ν))
    (fun ν ↦ hℓ (h.perm.symm ν)) hε hplaqW htreeW hbW
  rw [hW, h⁻¹.hs_pullback_sub_one, hinv] at key
  rw [hW, h⁻¹.norm_pullback_sub_one, hinv] at key'
  exact ⟨key, key'⟩

/-- **`lem:box-gauges`(i) in the coordinates of a symmetry of the lattice** (Core, the proof of
`prop:box-general`(i): "by `lem:box-gauges`(i), in the coordinates of `r`").  On a box
`P = {x₀ + t | 0 ≤ t_μ < ℓ_μ}` with sides shorter than the torus and at most `ℓ` points on a
side, a gauge field which equals `1` on the tree of `lem:axial-poincare` formed in the
coordinates which `h` carries to the standard ones (the pull-back along `h` of the tree of
`h(P)`) and whose plaquettes in `P` are at most `ε` satisfies `|V(b) - 1| ≤ 3ℓε` on the bonds `b`
with both ends in `P`.  As in the lemma, the root bond of `G_r` is not used. -/
theorem GField.hs_sub_one_le_of_eq_one_on_pullbackBonds_axialTree (h : LatticeSymm m)
    {V : GField G m} {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m)
    (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ h.pullbackBonds (axialTree ((Cubes.box x₀ ℓv).image h.site)), V b.1 b.2 = 1)
    {b : Fin 4 × Site m} (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε :=
  (sub_one_le_of_eq_one_on_pullbackBonds_axialTree h hℓm hℓ hε hplaq htree hb).1

/-- **`lem:box-gauges`(i) in the coordinates of a symmetry of the lattice** (Core), in the
operator norm: under the hypotheses of
`GField.hs_sub_one_le_of_eq_one_on_pullbackBonds_axialTree`, `‖V(b) - 1‖ ≤ 3√N ℓε` on the bonds
`b` with both ends in the box. -/
theorem GField.norm_sub_one_le_of_eq_one_on_pullbackBonds_axialTree (h : LatticeSymm m)
    {V : GField G m} {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m)
    (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ h.pullbackBonds (axialTree ((Cubes.box x₀ ℓv).image h.site)), V b.1 b.2 = 1)
    {b : Fin 4 × Site m} (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε :=
  (sub_one_le_of_eq_one_on_pullbackBonds_axialTree h hℓm hℓ hε hplaq htree hb).2

/-! ### The gauge tree `G_r` -/

/-- The tree of `lem:axial-poincare` in the coordinates of `h` is part of the gauge tree `G_r`
(Core, `def:box-background`(ii)), which has the root bond in addition. -/
theorem pullbackBonds_axialTree_subset_gaugeTree (h : LatticeSymm m) (Q : Finset (Site m)) :
    h.pullbackBonds (axialTree (Q.image h.site)) ⊆ gaugeTree h Q := fun _ hb ↦
  mem_gaugeTree.2 (mem_union_left _ (h.mem_pullbackBonds.1 hb))

/-- **A field equal to `1` on the gauge tree `G_r` of a box is close to `1` on the bonds of the
box** (Core, the proof of `prop:box-general`(i)): `|V(b) - 1| ≤ 3ℓε`, by
`GField.hs_sub_one_le_of_eq_one_on_pullbackBonds_axialTree`. -/
theorem GField.hs_sub_one_le_of_eq_one_on_gaugeTree (h : LatticeSymm m) {V : GField G m}
    {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ}
    (hε : 0 ≤ ε) (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ gaugeTree h (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε :=
  hs_sub_one_le_of_eq_one_on_pullbackBonds_axialTree h hℓm hℓ hε hplaq
    (fun c hc ↦ htree c (pullbackBonds_axialTree_subset_gaugeTree h _ hc)) hb

/-- **A field equal to `1` on the gauge tree `G_r` of a box is close to `1` on the bonds of the
box** (Core, the proof of `prop:box-general`(i)), in the operator norm: `‖V(b) - 1‖ ≤ 3√N ℓε`, by
`GField.norm_sub_one_le_of_eq_one_on_pullbackBonds_axialTree`. -/
theorem GField.norm_sub_one_le_of_eq_one_on_gaugeTree (h : LatticeSymm m) {V : GField G m}
    {x₀ : Site m} {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ}
    (hε : 0 ≤ ε) (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ gaugeTree h (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε :=
  norm_sub_one_le_of_eq_one_on_pullbackBonds_axialTree h hℓm hℓ hε hplaq
    (fun c hc ↦ htree c (pullbackBonds_axialTree_subset_gaugeTree h _ hc)) hb

end WilsonLoop

end CoreLean
