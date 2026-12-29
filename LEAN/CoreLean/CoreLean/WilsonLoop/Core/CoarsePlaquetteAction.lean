module

public import CoreLean.WilsonLoop.Core.LargeFieldFactors

/-!
# The action above a coarse plaquette of the lattice `T^{(j)}` in the lattice `T^{(i)}`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:coarse-plaquette-action`) states the lower
bound of the action above a plaquette `p'` of `T^{(j)}` for a gauge field of any lattice `T^{(i)}`,
`i < j`.  `Core/LargeFieldFactors.lean` proves it for the fields of the fine lattice, `i = 0`.  The
lattice `T^{(i)}` is the fine lattice of the scales with `k - i` steps in the place of `k`
(`Scales.above`), with the lattices `T^{(i + l)}`, `l ≤ k - i`, and the ratios of the spacings do not
depend on the unit.  So the general case is the case `i = 0` for these scales.

## Main definitions

* `CoreLean.WilsonLoop.Scales.above`: the scales whose fine lattice is `T^{(i)}`.

## Main statements

* `CoreLean.WilsonLoop.Scales.size_above`, `.cellNum_above`, `.spacing_above_div`: the lattices and
  the ratios of the spacings.
* `CoreLean.WilsonLoop.Scales.half_sq_plaqDev_fieldAverage_above_sub_le_sum_sq`:
  `lem:coarse-plaquette-action` for `0 ≤ i ≤ j ≤ k`.

## References

* Core, `lem:coarse-plaquette-action`, `def:lattices`, `prop:regular-averages`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Scales

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The scales whose fine lattice is `T^{(i)}`**: the lattices `T^{(i)}, T^{(i+1)}, …, T^{(k)}` in
the same units. -/
def above (S : Scales) (i : ℕ) : Scales :=
  { S with k := S.k - i }

variable (S : Scales) {i j : ℕ}

@[simp]
theorem L_above : (S.above i).L = S.L := rfl

@[simp]
theorem k_above : (S.above i).k = S.k - i := rfl

@[simp]
theorem mT_above : (S.above i).mT = S.mT := rfl

/-- The fine lattice of `S.above i` is `T^{(i)}`. -/
theorem size_above (hi : i ≤ S.k) : (S.above i).size = S.cellNum i := by
  rw [size, cellNum, L_above, k_above, mT_above, Nat.add_sub_assoc hi]

/-- The lattice of the order `l` of `S.above i` is `T^{(i + l)}`. -/
theorem cellNum_above (hi : i ≤ S.k) (l : ℕ) : (S.above i).cellNum l = S.cellNum (i + l) := by
  rw [cellNum, cellNum, L_above, k_above, mT_above, ← Nat.add_sub_assoc hi, Nat.sub_sub]

/-- The ratios of the spacings: `a_0/a_{j-i}` for the scales `S.above i` is `a_i/a_j`. -/
theorem spacing_above_div (hij : i ≤ j) :
    (S.above i).spacing 0 / (S.above i).spacing (j - i) = S.spacing i / S.spacing j := by
  rw [Scales.spacing_div_spacing, Scales.spacing_div_spacing, L_above]
  congr 1
  push_cast [hij]
  ring

/-- **The action above a coarse plaquette** (Core, `lem:coarse-plaquette-action`), for
`0 ≤ i ≤ j ≤ k`: let `p'` be a plaquette of `T^{(j)}`, `W` a union of blocks of the order `j - i` of
the lattice `T^{(i)}` which contains the centres of the corners of `p'`, and `U` a gauge field of
`T^{(i)}` whose plaquettes with corners in `W` are at most `α (a_i/a_j)²`, with `α ≤ ½ c₂`.  Then,
with the sum over the positive plaquettes with corners in `W`, `C₀ = 2²⁷ N`, and `C_A = 81 C₀²`,
`Σ_p |U(∂p) - 1|² ≥ ½ |M^{j-i}(U)(∂p') - 1|² - C_A α⁴`.  The Core's set `W` is the union of the
blocks of the corners of `p'`; a larger union strengthens the hypothesis and enlarges the sum. -/
theorem half_sq_plaqDev_fieldAverage_above_sub_le_sum_sq [NeZero N] (hr : G.IsLogRadius r)
    (hij : i ≤ j) (hj : j ≤ S.k) {W : Finset (Site (S.above i).size)}
    (hW : ((S.above i).cells (j - i) (Nat.sub_le_sub_right hj i)).IsUnion W)
    (p' : Site ((S.above i).cellNum (j - i)) × Fin 4 × Fin 4)
    (hp' : DomainSeq.plaqCornerSites (j - i) (Nat.sub_le_sub_right hj i) p' ⊆ W)
    {U : GField G (S.above i).size} {α : ℝ} (hα : α ≤ regAvgSmallConst G r S.L / 2)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing i / S.spacing j) ^ 2) :
    (plaqDev (fieldAverage (S.above i) hr (j - i) (Nat.sub_le_sub_right hj i) U) p' : ℝ) ^ 2 / 2 -
        81 * (2 ^ 27 * N) ^ 2 * α ^ 4 ≤
      ∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2 :=
  (S.above i).half_sq_plaqDev_fieldAverage_sub_le_sum_sq hr _ hW p' hp' hα fun x ν ρ hx ↦ by
    rw [S.spacing_above_div hij]
    exact hU x ν ρ hx

end CoreLean.WilsonLoop.Scales

end

end
