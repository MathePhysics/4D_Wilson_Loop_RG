module

public import CoreLean.RetainedPairGeometry
public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Core.TorusLatticeVectors

@[expose] public section

/-!
# The operation `X^{∼-n}` on the torus: a collar of width `n` cubes

For the grid of side `s` on the torus, `X^{∼-n} = ((X^c)^{∼n})^c` (Core, `def:localisation`(ii);
upstream's `CoreLean.RetainedSmallField.tildeNeg`) keeps a collar of `n` cubes inside `X`: every
point within the distance `n s` of `X^{∼-n}` lies in `X`.  The proof is the chain of touching cubes:
the cubes whose centres are `k` steps from a cube of `Y` lie in `Y^{∼k}`.  No assumption on `X`
(a union of cubes or not) and none on the torus side is needed.

On the fine lattice this says that the plaquettes of `X^{∼-n}`, and the six plaquettes of each of
its bonds, are plaquettes of `X` once `2 a₀ ≤ n s`; this is what the bounds of
`def:pair-space`(iv) on `Z^{∼-2}` use.

## Main statements

* `CoreLean.RetainedSmallField.latVec_single_eq_wallVec`: upstream's wall vector `s e_μ` is the
  lattice vector of `e_μ` (`Core/TorusLatticeVectors.lean`).
* `CoreLean.RetainedSmallField.cell_add_latVec_subset_tildeIter`: the cells `k` steps from a cube
  of `Y` lie in `Y^{∼k}`.
* `CoreLean.RetainedSmallField.mem_of_dist_le_of_mem_tildeNeg`: points within the `ℓ^∞` distance
  `n s` of `X^{∼-n}` lie in `X`; `tildeNeg_subset_of_pos`: `X^{∼-n} ⊆ X`.
* `CoreLean.RetainedSmallField.six_plaqIn_of_mem_tildeNeg`: for `2 a₀ ≤ n s`, the six plaquettes
  of a fine bond starting in `X^{∼-n}` are plaquettes of `X`.

## Implementation notes

The same operations are formalised on the cubes of a discrete torus, as finite sets of grid points
`Fin 4 → ZMod m` (`CoreLean.WilsonLoop.Cubes.enlargeIter`, `Cubes.shrink`, `Core/Localisation.lean`,
with `Y^{∼n} ⊆ X ↔ Y ⊆ X^{∼-n}`).  Upstream's `tilde` and `tildeNeg` used here are sets of points
of the continuum torus; no bridge between the two representations is stated yet.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:localisation`(i),(ii),
  `def:pair-space`(iv).
-/

open Set

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages LatticePaths

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- Upstream's wall vector `s e_μ` is the lattice vector of the unit vector `e_μ`. -/
theorem latVec_single_eq_wallVec (s : ℝ) (μ : Fin 4) :
    (latVec s (Pi.single μ 1) : Torus) = wallVec S s μ :=
  latVec_single s μ

/-- `X ⊆ X^∼`. -/
theorem subset_tilde (s : ℝ) (X : Set Torus) : X ⊆ tilde S s X := subset_union_left

/-- **The cells `k` steps from a cube of `Y` lie in `Y^{∼k}`**: for a grid point `c` whose cube
lies in `Y` and `|r|_∞ ≤ k`, the cube of `c + s r` lies in `Y^{∼k}`. -/
theorem cell_add_latVec_subset_tildeIter {s : ℝ} (hs : 0 ≤ s) {Y : Set Torus} {c : Torus}
    (hc : c ∈ gridCentres S s Y) :
    ∀ (k : ℕ) (r : Fin 4 → ℤ), (∀ ν, |r ν| ≤ k) → cell s (c + latVec s r) ⊆ tildeIter S s k Y
  | 0, r, hr => by
    have : r = 0 := funext fun ν ↦ abs_nonpos_iff.1 (by exact_mod_cast hr ν)
    subst this
    simpa [tildeIter] using hc.2
  | k + 1, r, hr => by
    set r' : Fin 4 → ℤ := fun ν ↦ max (-k) (min k (r ν))
    have hr' : ∀ ν, |r' ν| ≤ k := fun ν ↦
      abs_le.2 ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
    have hd : ∀ ν, |(r - r') ν| ≤ 1 := fun ν ↦ by
      have := abs_le.1 (hr ν)
      simp only [Pi.sub_apply, r']
      rw [abs_le]
      constructor <;> omega
    have e : c + latVec s r = c + latVec s r' + latVec s (r - r') := by
      rw [add_assoc, ← map_add, add_sub_cancel]
    have hmem : c + latVec s r' ∈ gridCentres S s (tildeIter S s k Y) :=
      ⟨add_latVec_mem_lat hc.1 r', cell_add_latVec_subset_tildeIter hs hc k r' hr'⟩
    intro z hz
    rw [tildeIter, Function.iterate_succ_apply']
    refine Or.inr (mem_biUnion ⟨by rw [e]; exact add_latVec_mem_lat hmem.1 _, _, hmem, ?_⟩ hz)
    rw [e]
    exact cell_inter_cell_add_latVec_nonempty hs _ hd

/-- **Points within `n s` of `X^{∼-n}` lie in `X`** (`def:localisation`(ii), for the grid of side
`s`): `X^{∼-n}` keeps a collar of `n` cubes inside `X`.  The distance is that of the torus, the
`ℓ^∞` distance `max_ν ‖y_ν - z_ν‖` of the coordinates in `ℝ/pℤ`. -/
theorem mem_of_dist_le_of_mem_tildeNeg {s : ℝ} (hs : 0 < s) {n : ℕ} {X : Set Torus}
    {z y : Torus} (hz : z ∈ tildeNeg S s n X) (hy : dist y z ≤ n * s) : y ∈ X := by
  obtain ⟨c, ⟨hcL, hcY⟩, hzc⟩ := mem_iUnion₂.1 hz
  have hyc : ‖y - c‖ ≤ (2 * n + 1 : ℕ) * s / 2 := by
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ n * s + s / 2 := add_le_add (by rwa [← dist_eq_norm]) (mem_cell.1 hzc)
      _ = (2 * n + 1 : ℕ) * s / 2 := by push_cast; ring
  obtain ⟨r, hr, hyr⟩ := exists_latVec_mem_cell hs hyc
  by_contra hyX
  have hc' : c + latVec s r ∈ gridCentres S s (cubeCompl S s X) :=
    ⟨add_latVec_mem_lat hcL r, fun w hw ↦ mem_biUnion
      ⟨add_latVec_mem_lat hcL r, fun h ↦ hyX (h.2 hyr)⟩ hw⟩
  refine hcY ⟨hcL, ?_⟩
  have := cell_add_latVec_subset_tildeIter S hs.le hc' n (-r) fun ν ↦ by simpa using hr ν
  rwa [map_neg, add_neg_cancel_right] at this

/-- **`X^{∼-n} ⊆ X`** for every `n` and every grid side `s > 0` (upstream's `tildeNeg_subset` is
the case `n = 1` on a torus whose side is a multiple of `s`). -/
theorem tildeNeg_subset_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) (X : Set Torus) :
    tildeNeg S s n X ⊆ X :=
  fun _ hz ↦ mem_of_dist_le_of_mem_tildeNeg S hs hz (by rw [dist_self]; positivity)

variable {S} in
/-- **The six plaquettes of a fine bond starting in `X^{∼-n}` are plaquettes of `X`** for
`2 a₀ ≤ n s`: their corners lie within `2 a₀` of the initial site. -/
theorem six_plaqIn_of_mem_tildeNeg {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 * a0 S ≤ n * s)
    {X : Set Torus} {x : Fine} (hx : S.ef x ∈ tildeNeg S s n X) (μ : Fin 4) :
    SupportCont.Six (PlaqIn (fineSet S X)) μ x := by
  have near {ν : Fin 4} {y : Fine}
      (h : PlaqIn {z : Fine | dist (S.ef z) (S.ef x) ≤ 2 * a0 S} ν μ y) :
      PlaqIn (fineSet S X) ν μ y := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    exact ⟨mem_of_dist_le_of_mem_tildeNeg S hs hx (h₀.trans hn),
      mem_of_dist_le_of_mem_tildeNeg S hs hx (h₁.trans hn),
      mem_of_dist_le_of_mem_tildeNeg S hs hx (h₂.trans hn),
      mem_of_dist_le_of_mem_tildeNeg S hs hx (h₃.trans hn)⟩
  exact fun ν _ ↦ ⟨near (RetainedGauge.current_stencil_in_ball (y := x) x μ ν (by simp)),
    near (RetainedGauge.current_stencil_in_ball (y := x - unit _ ν) x μ ν (by simp))⟩

end RetainedSmallField

end CoreLean
