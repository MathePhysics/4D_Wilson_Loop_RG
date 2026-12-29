module

public import CoreLean.SFCovDischarge
public import CoreLean.RelativeAverageKernelsCount
public import CoreLean.RelativeAverageReduce

/-!
# The bonds of the two blocks of a bond of a region

Upstream reads the levels of the backward cone of a bond in integer coordinates: a point `x` of
the lattice `T^{(l)}` (`Lat (Lz h) l x`) is the site `img h y l x`, the region of the level `l`
below a bond of the level `j` is `Rg h j κ l`, and its bonds are `RB h j κ l`.  The step of the
cone from the level `l + 1` to the level `l` is this: a bond of the two blocks
`B(L c₋) ∪ B(L c₊)` of a bond `c` of the level `l + 1` with its ends in the region
(`RelativeAverage.BoxBond`) is the image of a bond of the region of the level `l`.  Upstream
reproves it at each use (in `SFLocalityGeom`, `WalkConstrLocal`, `SFQReal`, …) from `rg_box` and
`StraightExtension.rep_succ`; this file states it once.

## Main statements

* `CoreLean.SFBounds.img_add_rep`: a site is the image of its offset from the image of a point.
* `CoreLean.SFBounds.exists_rb_of_boxBond`: a bond of the two blocks of a bond of the region of
  the level `l + 1` is the image of a bond of the region of the level `l`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:lattices`, `def:bonds` (the blocks
  `B^n(c)`).
-/

@[expose] public section

namespace CoreLean

namespace SFBounds

open BoxGeometry AxialReference AxialStraightLattice RelativeAverage

variable {n : ℕ} [NeZero n] {h l : ℕ}

/-- **A site is the image of its offset from the image of a point**: for a point `x'` of the
lattice of the level `l`, every site `w` is `img h y l (x' + Lz h ^ l • v)` with `v` the
representative of `w` relative to `img h y l x'`. -/
theorem img_add_rep (y : Site n) {x' : Fin 4 → ℤ} (hx' : Lat (Lz h) l x') (w : Site n) :
    img h y l (x' + Lz h ^ l • rep (img h y l x') h w) = w := by
  rw [← img_add y hx', StraightExtension.ofs_rep]

/-- **The bonds of the two blocks of a bond of a region are bonds of the region below** (Core,
`def:bonds`, the blocks of the bonds of the backward cone): for a bond `(x', κ)` of the level
`l + 1` with both ends in the region `Rg h j κ₀ (l + 1)`, every bond `(z, ν)` of the two blocks of
its image (`BoxBond`) is the image of a bond `(x, ν)` of the region of the level `l`,
on a lattice of side at least `4h + 4`. -/
theorem exists_rb_of_boxBond (hn : 4 * h + 4 ≤ n) {j : ℕ} {κ₀ κ ν : Fin 4} (y : Site n)
    {x' : Fin 4 → ℤ} (hx' : Lat (Lz h) l x') (h1 : Rg h j κ₀ (l + 1) x')
    (h2 : Rg h j κ₀ (l + 1) (x' + Lz h ^ (l + 1) • Pi.single κ 1)) {z : Site n}
    (hb : BoxBond (img h y l x') h κ ν z) :
    ∃ x, RB h j κ₀ l x ν ∧ z = img h y l x := by
  refine ⟨x' + Lz h ^ l • rep (img h y l x') h z, ⟨fun σ ↦ ?_, rg_box h1 h2 hb.1, ?_⟩,
    (img_add_rep y hx' z).symm⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hx' σ).add (dvd_mul_right _ _)
  · rw [add_assoc, ← smul_add, ← StraightExtension.rep_succ hn hb.1 ν]
    exact rg_box h1 h2 hb.2

end SFBounds

end CoreLean
