module

public import CoreLean.LPV1a
public import CoreLean.NearCubeGeom
public import CoreLean.GridCellBase
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12b: the cubes of `Z^{∼-n}` by a ball of fine sites

For a set `Z` of the torus and a point `c` of the grid of side `s`:

* `cell_sub_tildeNeg_iff`: for every set `Z`, the cube of `c` lies in `Z^{∼-n}` iff the cubes of the grid points `c + sr`, `|r|_∞ ≤ n`,
  lie in `Z` — a cube outside `Z` among them reaches `c` in `n` steps of touching cubes
  (`cells_steps_subset_tildeIter`), and conversely a cube of `(Z^c)^{∼n}` is `n` steps from a cube outside `Z`
  (`tildeIter_cells`);
* `cells_sub_iff_ball`: for `s = (2h_Z + 1)a₀` this holds iff the fine sites within the `ℓ^∞`-distance
  `(2h_Z + 1)n + h_Z` of the fine site of `c` lie in `Z` (`exists_latVec_mem_cell`, `cell_sub_iff`).
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The cube of `c` lies in `Z^{∼-n}` iff the cubes `n` steps from it lie in `Z`.** -/
theorem cell_sub_tildeNeg_iff {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Z : Set Torus} {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s) (n : ℕ) :
    cell s c ⊆ tildeNeg S s n Z ↔ ∀ r : Fin 4 → ℤ, (∀ ν, |r ν| ≤ n) → cell s (c + latVec s r) ⊆ Z := by
  have hcc : ∀ d : Torus, d ∈ cell s d := fun d => mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  constructor
  · intro h r hr
    by_contra hn
    set d := c + latVec s r with hd_def
    have hdL : d ∈ Lat (ellT S.L S.mT) s := add_latVec_mem_lat hc r
    -- the cube of `d` lies in `Z^c`, so `c` is a centre of `(Z^c)^{∼n}`
    have hdY : d ∈ gridCentres S s (cubeCompl S s Z) :=
      ⟨hdL, subset_biUnion_of_mem (u := fun c => cell s c) ⟨hdL, fun h' => hn h'.2⟩⟩
    have hneg : ∀ ν, |(-r) ν| ≤ n := fun ν => by rw [Pi.neg_apply, abs_neg]; exact hr ν
    have hcI := cells_steps_subset_tildeIter S hs.le hdY n (-r) hneg
    have e : d + latVec s (-r) = c := by rw [hd_def, map_neg, add_neg_cancel_right]
    rw [e] at hcI
    -- but the centre `c` lies in the cube of a centre outside `(Z^c)^{∼n}`
    obtain ⟨e', ⟨he'L, he'n⟩, hce'⟩ := mem_iUnion₂.1 (h (hcc c))
    have := centre_not_mem_other S hs hM hp hc he'L hce'
    subst this
    exact he'n ⟨hc, hcI⟩
  · intro h z hz
    have hcn : c ∉ gridCentres S s (tildeIter S s n (cubeCompl S s Z)) := by
      intro hcY
      -- `c` is `n` steps from a centre of `Z^c`
      have hY : IsCubeUnion S s (cubeCompl S s Z) := ⟨_, sdiff_subset, rfl⟩
      obtain ⟨c₀, hc₀, r, hr, hcr⟩ := tildeIter_cells S hs hM hp hY n (hcY.2 (hcc c))
      have hceq : c = c₀ + latVec s r :=
        lat_eq_of_norm_lt S hs hM hp hc (add_latVec_mem_lat hc₀.1 r) ((mem_cell.1 hcr).trans_lt (by linarith))
      have e : c + latVec s (-r) = c₀ := by rw [hceq, map_neg, add_neg_cancel_right]
      have hneg : ∀ ν, |(-r) ν| ≤ n := fun ν => by rw [Pi.neg_apply, abs_neg]; exact hr ν
      have hZc₀ := h (-r) hneg
      rw [e] at hZc₀
      -- the cube of `c₀` lies in `Z` and in `Z^c`
      obtain ⟨e', ⟨he'L, he'n⟩, hc₀e'⟩ := mem_iUnion₂.1 (hc₀.2 (hcc c₀))
      have := centre_not_mem_other S hs hM hp hc₀.1 he'L hc₀e'
      subst this
      exact he'n ⟨hc₀.1, hZc₀⟩
    exact mem_biUnion (show c ∈ Lat (ellT S.L S.mT) s \ gridCentres S s (tildeIter S s n (cubeCompl S s Z)) from
      ⟨hc, hcn⟩) hz

/-- **The cubes `n` steps from `c` lie in `Z` iff a ball of fine sites about `c` does.** -/
theorem cells_sub_iff_ball {hZ : ℕ} {C : Set Torus}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) {c : Torus}
    (hc : c ∈ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) (n : ℕ) :
    (∀ r : Fin 4 → ℤ, (∀ ν, |r ν| ≤ n) →
      cell (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)
        (c + latVec (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) r) ⊆
        cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ (2 * hZ + 1) * n + hZ →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  set s : ℝ := ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S with hs_def
  have hs : 0 < s := by positivity
  constructor
  · intro h y hy
    have hd : ‖S.ef y - c‖ ≤ (2 * n + 1 : ℕ) * s / 2 := by
      rw [norm_ef_sub_lat hc]
      have : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ ((2 * hZ + 1) * n + hZ : ℕ) := by exact_mod_cast hy
      rw [hs_def]
      push_cast at this ⊢
      nlinarith
    obtain ⟨r, hr, hyr⟩ := exists_latVec_mem_cell hs hd
    exact h r hr hyr
  · intro h r hr
    have hcr : c + latVec s r ∈ Lat (ellT S.L S.mT) s := add_latVec_mem_lat hc r
    refine (cell_sub_iff hC hcr).2 fun y hy => h y ?_
    have hn : ‖(latVec s r : Torus)‖ ≤ n * s :=
      norm_latVec_le hs.le fun ν => by exact_mod_cast hr ν
    have h1 : ‖S.ef y - (c + latVec s r)‖ ≤ hZ * SequenceAverages.a0 S := by
      rw [norm_ef_sub_lat hcr]
      have : (Blocks.dinf y (crd S 0 (c + latVec s r)) : ℝ) ≤ hZ := by exact_mod_cast hy
      nlinarith
    have h2 : ‖S.ef y - c‖ ≤ hZ * SequenceAverages.a0 S + n * s := by
      calc ‖S.ef y - c‖ = ‖(S.ef y - (c + latVec s r)) + latVec s r‖ := by congr 1; abel
        _ ≤ ‖S.ef y - (c + latVec s r)‖ + ‖(latVec s r : Torus)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h1 hn
    rw [norm_ef_sub_lat hc] at h2
    have h3 : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ ((2 * hZ + 1) * n + hZ : ℕ) := by
      rw [hs_def] at h2
      push_cast at h2 ⊢
      have : (Blocks.dinf y (crd S 0 c) : ℝ) * SequenceAverages.a0 S ≤
          ((2 * hZ + 1) * n + hZ : ℝ) * SequenceAverages.a0 S := by nlinarith
      exact le_of_mul_le_mul_right this ha
    exact_mod_cast h3

end GridMaps
end CoreLean
