module

public import CoreLean.CubeGaugeDef
public import CoreLean.LP4b
public import CoreLean.WilsonLoop.Core.TorusLatticeVectors

@[expose] public section

/-! # `prop:near-pairs`: `□^{∼3} ⊂ □₀^{∼−2}`

The bounds of the derived configuration of the cube's pair, `def:pair-space`(iv) at the order `n + 1` on `□₀`, hold
on `□₀^{∼−2}`; the proof of `prop:near-pairs` uses them on `□^{∼3}`, which lies in `□₀^{∼−2} = (□^{∼5})^{∼−2}`. We
prove `Y^{∼a} ⊂ (Y^{∼(a+b)})^{∼−b}` for a union `Y` of grid cubes, by the chains of touching cubes:
* `cells_steps_subset_tildeIter`: the cubes `k` steps from a cube of `Y` lie in `Y^{∼k}`;
* `lat_eq_of_norm_lt`: two grid points at a distance `< s` coincide;
* `lat_touch`: the centres of two touching cubes differ by `s t` with `|t|_∞ ⩽ 1`;
* `tildeIter_cells`: a point of `Y^{∼a}` lies in the cube of `c₀ + s r` for a cube `c₀` of `Y` and `|r|_∞ ⩽ a`;
* `tildeIter_subset_tildeNeg`: `Y^{∼a} ⊂ (Y^{∼(a+b)})^{∼−b}`;
* `cube3_subset_tildeNeg`: `□^{∼3} ⊂ □₀^{∼−2}`, with the operations of `π_n`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages LatticePaths StepCubes

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The cells `k` steps from a cube of `Y` lie in `Y^{∼k}`** (the statement of
`WilsonLoop/Core/RetainedTildeNeg.lean`, which cannot be imported next to `P3B15`). -/
theorem cells_steps_subset_tildeIter {s : ℝ} (hs : 0 ≤ s) {Y : Set Torus} {c : Torus}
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
      ⟨add_latVec_mem_lat hc.1 r', cells_steps_subset_tildeIter hs hc k r' hr'⟩
    intro z hz
    rw [tildeIter, Function.iterate_succ_apply']
    refine Or.inr (mem_biUnion ⟨by rw [e]; exact add_latVec_mem_lat hmem.1 _, _, hmem, ?_⟩ hz)
    rw [e]
    exact cell_inter_cell_add_latVec_nonempty hs _ hd

/-- **Two grid points at a distance `< s` coincide.** -/
theorem lat_eq_of_norm_lt {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s) {x y : Torus}
    (hx : x ∈ Lat (ellT S.L S.mT) s) (hy : y ∈ Lat (ellT S.L S.mT) s) (h : ‖x - y‖ < s) : x = y := by
  have hd := lat_sub hx hy
  rw [← sub_eq_zero]
  funext ν
  exact latC_eq_zero hs hM hp (hd ν) ((norm_le_pi_norm (x - y) ν).trans_lt h)

/-- **The centres of two touching grid cubes differ by `s t` with `|t|_∞ ⩽ 1`.** -/
theorem lat_touch {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s) {c c' : Torus}
    (hc : c ∈ Lat (ellT S.L S.mT) s) (hc' : c' ∈ Lat (ellT S.L S.mT) s) (hT : Touch S s c c') :
    ∃ t : Fin 4 → ℤ, (∀ ν, |t ν| ≤ 1) ∧ c' = c + latVec s t := by
  obtain ⟨z, hz, hz'⟩ := hT
  have hd : ‖c' - c‖ ≤ (2 * 1 + 1 : ℕ) * s / 2 := by
    have h1 := mem_cell.1 hz
    have h2 := mem_cell.1 hz'
    calc ‖c' - c‖ = ‖(z - c) - (z - c')‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖z - c'‖ := norm_sub_le _ _
      _ ≤ s / 2 + s / 2 := add_le_add h1 h2
      _ ≤ (2 * 1 + 1 : ℕ) * s / 2 := by push_cast; linarith
  obtain ⟨t, ht, hct⟩ := exists_latVec_mem_cell hs hd
  refine ⟨t, ht, lat_eq_of_norm_lt S hs hM hp hc' (add_latVec_mem_lat hc t) ?_⟩
  exact (mem_cell.1 hct).trans_lt (by linarith)

/-- **A point of `Y^{∼a}` lies in the cube of `c₀ + s r`** for a cube `c₀` of `Y` and `|r|_∞ ⩽ a`, `Y` a union of
grid cubes. -/
theorem tildeIter_cells {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s) {Y : Set Torus}
    (hY : IsCubeUnion S s Y) :
    ∀ (a : ℕ) {z : Torus}, z ∈ tildeIter S s a Y →
      ∃ c₀ ∈ gridCentres S s Y, ∃ r : Fin 4 → ℤ, (∀ ν, |r ν| ≤ a) ∧ z ∈ cell s (c₀ + latVec s r)
  | 0, z, hz => by
    obtain ⟨C, hC, rfl⟩ := hY
    simp only [tildeIter, Function.iterate_zero, id_eq] at hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    refine ⟨c, ⟨hC hc, subset_biUnion_of_mem (u := fun c => cell s c) hc⟩, 0, fun ν => by simp, ?_⟩
    rw [map_zero, add_zero]
    exact hzc
  | a + 1, z, hz => by
    rw [tildeIter, Function.iterate_succ_apply'] at hz
    rcases hz with hz | hz
    · obtain ⟨c₀, hc₀, r, hr, hzc⟩ := tildeIter_cells hs hM hp hY a hz
      exact ⟨c₀, hc₀, r, fun ν => (hr ν).trans (by push_cast; omega), hzc⟩
    · obtain ⟨c', ⟨hc'L, c, hcX, hT⟩, hzc'⟩ := mem_iUnion₂.1 hz
      have hcc : c ∈ cell s c := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
      obtain ⟨c₀, hc₀, r, hr, hcr⟩ := tildeIter_cells hs hM hp hY a (hcX.2 hcc)
      have hceq : c = c₀ + latVec s r :=
        lat_eq_of_norm_lt S hs hM hp hcX.1 (add_latVec_mem_lat hc₀.1 r) ((mem_cell.1 hcr).trans_lt (by linarith))
      obtain ⟨t, ht, hc't⟩ := lat_touch S hs hM hp hcX.1 hc'L hT
      refine ⟨c₀, hc₀, r + t, fun ν => ?_, ?_⟩
      · have h1 := hr ν
        have h2 := ht ν
        rw [Pi.add_apply]
        calc |r ν + t ν| ≤ |r ν| + |t ν| := abs_add_le _ _
          _ ≤ (a : ℤ) + 1 := add_le_add h1 h2
          _ = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
      · rw [map_add, ← add_assoc, ← hceq, ← hc't]
        exact hzc'

/-- **`Y^{∼a} ⊂ (Y^{∼(a+b)})^{∼−b}`** for a union `Y` of grid cubes: a cube of `Y^{∼a}` in
`((Y^{∼(a+b)})^c)^{∼b}` would be `b` steps from a cube outside `Y^{∼(a+b)}`, which is `a + b` steps from a cube of `Y`
(`tildeIter_cells`, `cells_steps_subset_tildeIter`). -/
theorem tildeIter_subset_tildeNeg {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y : Set Torus} (hY : IsCubeUnion S s Y) (a b : ℕ) :
    tildeIter S s a Y ⊆ tildeNeg S s b (tildeIter S s (a + b) Y) := by
  intro z hz
  obtain ⟨c₀, hc₀, r, hr, hzc⟩ := tildeIter_cells S hs hM hp hY a hz
  set W := tildeIter S s (a + b) Y with hW
  have hcL : c₀ + latVec s r ∈ Lat (ellT S.L S.mT) s := add_latVec_mem_lat hc₀.1 r
  refine mem_biUnion ⟨hcL, fun hcG => ?_⟩ hzc
  have hcc : c₀ + latVec s r ∈ cell s (c₀ + latVec s r) := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  have hcU : IsCubeUnion S s (cubeCompl S s W) := ⟨_, sdiff_subset, rfl⟩
  obtain ⟨c₁, hc₁, r', hr', hcc₁⟩ := tildeIter_cells S hs hM hp hcU b (hcG.2 hcc)
  have heq : c₀ + latVec s r = c₁ + latVec s r' :=
    lat_eq_of_norm_lt S hs hM hp hcL (add_latVec_mem_lat hc₁.1 r') ((mem_cell.1 hcc₁).trans_lt (by linarith))
  have hc₁eq : c₁ = c₀ + latVec s (r - r') := by
    rw [map_sub, ← add_sub_assoc, heq, add_sub_cancel_right]
  -- `c₁` is a cube of `Y^{∼(a+b)}`
  have hc₁W : c₁ ∈ gridCentres S s W := by
    refine ⟨hc₁.1, ?_⟩
    rw [hc₁eq]
    refine cells_steps_subset_tildeIter S hs.le hc₀ (a + b) (r - r') fun ν => ?_
    have h1 := hr ν
    have h2 := hr' ν
    rw [Pi.sub_apply]
    calc |r ν - r' ν| ≤ |r ν| + |r' ν| := abs_sub _ _
      _ ≤ (a : ℤ) + b := add_le_add h1 h2
      _ = ((a + b : ℕ) : ℤ) := by push_cast; ring
  -- and a cube of its complement
  have hc₁c : c₁ ∈ cell s c₁ := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  obtain ⟨c'', ⟨hc''L, hc''W⟩, hc₁c''⟩ := mem_iUnion₂.1 (hc₁.2 hc₁c)
  have : c₁ = c'' :=
    lat_eq_of_norm_lt S hs hM hp hc₁.1 hc''L ((mem_cell.1 hc₁c'').trans_lt (by linarith))
  exact hc''W (this ▸ hc₁W)

/-- **`□^{∼3} ⊂ □₀^{∼−2}`**, with the operations of `π_n`. -/
theorem cube3_subset_tildeNeg {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    tildeIter S (gridSide S (S.L ^ S.mM) n) 3 (stepCube S n k) ⊆
      tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (cube0 S n k) := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (stepCube S n k) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube S n k
    rw [e]
    exact isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y hy
  exact tildeIter_subset_tildeNeg S hsM hM0 hp hY 3 2

end RetainedSmallField
end CoreLean

end
