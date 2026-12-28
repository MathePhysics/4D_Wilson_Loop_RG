module

public import CoreLean.NearZoneReal
public import CoreLean.LABoxGeom
public import CoreLean.BGA5
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `prop:localised-action`(v): a bond of `𝖻(𝒪)` with its initial point in a union of cubes

BALABAN_CORE.tex, proof of `prop:localised-action`, the argument after `eq:constituent-expansion`, with `Λ = 𝒪` as in the
proof of (v): "otherwise the points of `Y₀` are at a distance of at least `Ma_n > 2La_n` from `Λ`, two cubes of `π_n`
which do not touch having this distance". Two unions of cubes of one grid of side `s` which have points at a distance
less than `s` meet (`cubeUnion_meet_of_near`: the centres of the two cubes are lattice points at a distance less than
`2s`, hence at most `s`, and the cubes touch, `cells_touch_iff`). The region `𝒪 = Ω_{n+1}` is a union of cubes of
`π_{n+1}`, hence of `π_n` (`stepO_isCubeUnion`), and the ends of a bond of `T^{(n)}` are at the distance `a_n < Ma_n`;
so a union of cubes of `π_n` which contains the initial point of a bond of `𝖻(𝒪)` meets `𝒪` (`meet_of_bO`).
* `cubeUnion_meet_of_near`, `stepO_isCubeUnion`, `meet_of_bO`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational MultiscaleAverages RetainedGauge

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **Two unions of cubes of one grid with points at a distance less than the side meet.** -/
theorem cubeUnion_meet_of_near {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y W : Set Torus} (hY : IsCubeUnion S s Y) (hW : IsCubeUnion S s W) {y w : Torus} (hy : y ∈ Y) (hw : w ∈ W)
    (hyw : dist y w < s) : (Y ∩ W).Nonempty := by
  obtain ⟨C, hCL, rfl⟩ := hY
  obtain ⟨C', hC'L, rfl⟩ := hW
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  obtain ⟨c', hc', hwc'⟩ := mem_iUnion₂.1 hw
  have hnorm : ‖c' - c‖ < 2 * s := by
    have h1 : ‖w - c'‖ ≤ s / 2 := mem_cell.1 hwc'
    have h2 : ‖y - c‖ ≤ s / 2 := mem_cell.1 hyc
    have h3 : ‖w - y‖ < s := by rw [norm_sub_rev, ← dist_eq_norm]; exact hyw
    calc ‖c' - c‖ = ‖-(w - c') + (w - y) + (y - c)‖ := by congr 1; abel
      _ ≤ ‖-(w - c')‖ + ‖w - y‖ + ‖y - c‖ := norm_add₃_le
      _ < 2 * s := by rw [norm_neg]; linarith only [h1, h2, h3]
  have hle := lat_norm_le_of_lt hs hM hp (lat_sub (hC'L hc') (hCL hc)) hnorm
  obtain ⟨z, hz, hz'⟩ := CubeGeometry.cells_touch_iff.2 hle
  exact ⟨z, mem_iUnion₂.2 ⟨c, hc, hz⟩, mem_iUnion₂.2 ⟨c', hc', hz'⟩⟩

/-- **`𝒪 = Ω_{n+1}` is a union of cubes of `π_n`.** -/
theorem stepO_isCubeUnion {n : ℕ} (hn : n + 1 ≤ S.k) : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (S.Ω (n + 1)) := by
  obtain ⟨C, hC, hΩ⟩ := S.cubes (n + 1) (Nat.le_add_left 1 n) hn
  exact isCubeUnion_lower S hn (Nat.le_succ n) ⟨C, hC, hΩ⟩

/-- **A union of cubes of `π_n` which contains the initial point of a bond with an end in a union `Λ` of cubes of `π_n`
meets `Λ`.** -/
theorem meet_of_bL {n : ℕ} (hn : n ≤ S.k) (hM2 : 2 ≤ S.L ^ S.mM) {Λs : Set Torus}
    (hΛ : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Λs) {Y : Set Torus}
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : levelPoint S n b.2 ∈ Λs ∨ levelPoint S n (b.2 + unit _ b.1) ∈ Λs) (hbY : levelPoint S n b.2 ∈ Y) :
    (Y ∩ Λs).Nonempty := by
  rcases hb with h | h
  · exact ⟨_, hbY, h⟩
  · have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
    have hs : sp S.L S.k n < gridSide S (S.L ^ S.mM) n := by
      unfold gridSide
      have h2 : (2 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM2
      calc sp S.L S.k n < 2 * sp S.L S.k n := by linarith only [hsp]
        _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := mul_le_mul_of_nonneg_right h2 hsp.le
    have hmk : S.mM + n ≤ S.mT + S.k := by have := S.mM_le; omega
    exact cubeUnion_meet_of_near S (lt_trans hsp hs) (by have := S.Lpos; positivity) (ellT_eq_gridSide S hmk) hY
      hΛ hbY h (lt_of_le_of_lt (CoreLean.RetainedUnit.dist_levelPoint_succ S hn b.2 b.1) hs)

/-- **A union of cubes of `π_n` which contains the initial point of a bond of `𝖻(𝒪)` meets `𝒪`.** -/
theorem meet_of_bO {n : ℕ} (hn : n + 1 ≤ S.k) (hM2 : 2 ≤ S.L ^ S.mM) {Y : Set Torus}
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : b ∈ RetainedUnit.bO S n) (hbY : levelPoint S n b.2 ∈ Y) : (Y ∩ S.Ω (n + 1)).Nonempty :=
  meet_of_bL S (by omega) hM2 (stepO_isCubeUnion S hn) hY hb hbY

end RetainedSmallField
end CoreLean
