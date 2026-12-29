module

public import CoreLean.LatticesTorus

/-!
# The lattice vectors of the continuum torus

For a spacing `s`, the vectors `s r` with `r ∈ ℤ⁴` of upstream's torus `Tor p = (ℝ/pℤ)⁴`
(`CoreLean/LatticesTorus.lean`) form the additive map `CoreLean.Lattices.latVec s`.  The points of
upstream's grid `Lat p s` are exactly these vectors, and the grid is stable under them.  A point
near a grid point lies in the cell of a nearby grid point, and the cells of neighbouring grid
points touch.  These are the steps of the chains of cubes behind the operations `X^{∼n}` and
`X^{∼-n}` of `def:localisation`.

## Main definitions

* `CoreLean.Lattices.latVec s : (Fin 4 → ℤ) →+ Tor p`: the lattice vector `s r` of the torus.

## Main statements

* `CoreLean.Lattices.mem_lat_iff_exists_latVec`: the grid points are the lattice vectors.
* `CoreLean.Lattices.add_latVec_mem_lat`: the grid is stable under the lattice vectors.
* `CoreLean.Lattices.norm_latVec_le`: `‖s r‖ ≤ k s` for `|r|_∞ ≤ k`.
* `CoreLean.Lattices.exists_latVec_mem_cell`: a point within `(2n + 1) s / 2` of a grid point `c`
  lies in the cell of a grid point `c + s r` with `|r|_∞ ≤ n`.
* `CoreLean.Lattices.cell_inter_cell_add_latVec_nonempty`: cells whose centres are one step apart
  touch.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:lattices`, `def:localisation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace Lattices

variable {p : ℝ}

/-- The lattice vector `s r` of the torus, for `r ∈ ℤ⁴`, as an additive map of `r`. -/
def latVec (s : ℝ) : (Fin 4 → ℤ) →+ Tor p where
  toFun r ν := (((r ν : ℝ) * s : ℝ) : AddCircle p)
  map_zero' := by
    funext ν
    simp
  map_add' r r' := by
    funext ν
    simp only [Pi.add_apply, Int.cast_add, add_mul, AddCircle.coe_add]

@[simp]
theorem latVec_apply (s : ℝ) (r : Fin 4 → ℤ) (ν : Fin 4) :
    (latVec s r : Tor p) ν = (((r ν : ℝ) * s : ℝ) : AddCircle p) := rfl

/-- The lattice vector of a unit vector `e_μ` is `s e_μ`. -/
theorem latVec_single (s : ℝ) (μ : Fin 4) :
    (latVec s (Pi.single μ 1) : Tor p) = Pi.single μ ((s : ℝ) : AddCircle p) := by
  funext ν
  rcases eq_or_ne ν μ with rfl | h
  · simp
  · simp [h]

/-- **The grid points of spacing `s` are the lattice vectors `s r`.** -/
theorem mem_lat_iff_exists_latVec {s : ℝ} {z : Tor p} :
    z ∈ Lat p s ↔ ∃ r : Fin 4 → ℤ, z = latVec s r := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · choose r hr using hz
    exact ⟨r, funext hr⟩
  · rintro ⟨r, rfl⟩ ν
    exact latC_mul s (r ν)

/-- The grid points are stable under the lattice vectors. -/
theorem add_latVec_mem_lat {s : ℝ} {c : Tor p} (hc : c ∈ Lat p s) (r : Fin 4 → ℤ) :
    c + latVec s r ∈ Lat p s :=
  fun ν ↦ latC_add (hc ν) (latC_mul s (r ν))

/-- `‖s r‖ ≤ k s` for `|r|_∞ ≤ k`. -/
theorem norm_latVec_le {s : ℝ} (hs : 0 ≤ s) {r : Fin 4 → ℤ} {k : ℝ} (hr : ∀ ν, |(r ν : ℝ)| ≤ k) :
    ‖(latVec s r : Tor p)‖ ≤ k * s := by
  have hk : 0 ≤ k := (abs_nonneg _).trans (hr 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_right (hr ν) hs

/-- **A point within `(2n + 1) s / 2` of a grid point `c` lies in the cell of a grid point
`c + s r` with `|r|_∞ ≤ n`.** -/
theorem exists_latVec_mem_cell {s : ℝ} (hs : 0 < s) {n : ℕ} {c y : Tor p}
    (hy : ‖y - c‖ ≤ (2 * n + 1 : ℕ) * s / 2) :
    ∃ r : Fin 4 → ℤ, (∀ ν, |r ν| ≤ n) ∧ y ∈ cell s (c + latVec s r) := by
  choose r hr hr' using fun ν ↦ exists_fine (p := p) hs (h := n) ((coord_le (y - c) ν).trans hy)
  refine ⟨r, hr, mem_cell.2 <| (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ ?_⟩
  simpa only [Pi.sub_apply, Pi.add_apply, latVec_apply, sub_add_eq_sub_sub] using hr' ν

/-- **Cells whose centres are one step apart touch**: the point `c + s d / 2` is common to the cells
of `c` and of `c + s d` for `|d|_∞ ≤ 1`. -/
theorem cell_inter_cell_add_latVec_nonempty {s : ℝ} (hs : 0 ≤ s) (c : Tor p) {d : Fin 4 → ℤ}
    (hd : ∀ ν, |d ν| ≤ 1) : (cell s c ∩ cell s (c + latVec s d)).Nonempty := by
  have hd' : ∀ ν, |(d ν : ℝ)| ≤ 1 := fun ν ↦ by exact_mod_cast hd ν
  refine ⟨c + latVec (s / 2) d, mem_cell.2 ?_, mem_cell.2 ?_⟩
  · rw [add_sub_cancel_left]
    exact (norm_latVec_le (p := p) (by positivity : 0 ≤ s / 2) hd').trans_eq (one_mul _)
  · have e : c + latVec (s / 2) d - (c + latVec s d) = latVec (s / 2) (-d) := by
      funext ν
      simp only [Pi.sub_apply, Pi.add_apply, latVec_apply, Pi.neg_apply, Int.cast_neg,
        add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
      ring_nf
    rw [e]
    refine (norm_latVec_le (p := p) (by positivity : 0 ≤ s / 2) (r := -d) (k := 1)
      fun ν ↦ ?_).trans_eq (one_mul _)
    simpa using hd' ν

end Lattices

end CoreLean
