module

public import CoreLean.CubeCountTorus
public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4b: `□₀` is a union of cubes of the grid

* `isCubeUnion_tilde`, `isCubeUnion_tildeIter`: the operation `∼` preserves unions of cubes of the grid.
* `isCubeUnion_scaleCube`: a cube at scale `m` (`def:scale-cubes`(i), the closed cube of half-side `s = Ma_m` about a
  corner `y` of the grid `π_m`) is the union of the `2⁴` cubes of `π_m` with the centres `y ± s/2`: a point `z` with
  `|z − y|_∞ ≤ s` lies in the cube with the centre `y + (±s/2)_ν`, the signs those of the coordinates of `z − y`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

theorem isCubeUnion_tilde {s : ℝ} {X : Set Torus} (hX : IsCubeUnion S s X) : IsCubeUnion S s (tilde S s X) := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨C ∪ {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ ∃ c ∈ gridCentres S s (cubesOf S s C), Touch S s c c'},
    union_subset hC fun c hc => hc.1, ?_⟩
  simp only [tilde, cubesOf, biUnion_union]

theorem isCubeUnion_tildeIter {s : ℝ} {X : Set Torus} (hX : IsCubeUnion S s X) :
    ∀ n, IsCubeUnion S s (tildeIter S s n X) := by
  intro n
  induction n with
  | zero => exact hX
  | succ n ih =>
    simp only [tildeIter, Function.iterate_succ_apply'] at ih ⊢
    exact isCubeUnion_tilde S ih

/-- **A cube at scale `m` is a union of `2⁴` cubes of `π_m`.** -/
theorem isCubeUnion_scaleCube {s : ℝ} (hs : 0 < s) (y : Torus)
    (hy : (y + fun _ => ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT))) ∈ Lat (ellT S.L S.mT) s) :
    IsCubeUnion S s (cell (2 * s) y) := by
  refine ⟨{c | c ∈ Lat (ellT S.L S.mT) s ∧ ‖c - y‖ ≤ s / 2}, fun c hc => hc.1, ?_⟩
  ext z
  constructor
  · intro hz
    rw [mem_cell] at hz
    have hz' : ‖z - y‖ ≤ s := by linarith
    choose t ht htn using fun ν => exists_rep (p := ellT S.L S.mT) ((z - y) ν)
    have htle : ∀ ν, |t ν| ≤ s := fun ν => (htn ν).le.trans ((coord_le _ ν).trans hz')
    let ε : Fin 4 → ℝ := fun ν => if 0 ≤ t ν then s / 2 else -(s / 2)
    let c : Torus := y + fun ν => ((ε ν : ℝ) : AddCircle (ellT S.L S.mT))
    have hεn : ∀ ν, |ε ν| ≤ s / 2 := by
      intro ν; simp only [ε]; split_ifs <;> simp [abs_of_pos (half_pos hs)]
    refine mem_iUnion₂.2 ⟨c, ⟨?_, ?_⟩, ?_⟩
    · intro ν
      have hyν : y ν + ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT)) ∈ LatC (ellT S.L S.mT) s := hy ν
      have e : c ν = (y ν + ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT))) +
          (((ε ν - s / 2 : ℝ)) : AddCircle (ellT S.L S.mT)) := by
        show y ν + ((ε ν : ℝ) : AddCircle (ellT S.L S.mT)) = _
        rw [AddCircle.coe_sub]
        abel
      rw [e]
      refine latC_add hyν ?_
      by_cases h0 : 0 ≤ t ν
      · have : ε ν - s / 2 = ((0 : ℤ) : ℝ) * s := by simp [ε, h0]
        rw [this]; exact latC_mul s 0
      · have : ε ν - s / 2 = ((-1 : ℤ) : ℝ) * s := by simp [ε, h0]; ring
        rw [this]; exact latC_mul s (-1)
    · have e : c - y = fun ν => ((ε ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
        simp only [c, add_sub_cancel_left]
      rw [e]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans (hεn ν)
    · rw [mem_cell]
      have e : z - c = fun ν => ((t ν - ε ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
        funext ν
        have h1 : (z - c) ν = (z - y) ν - ((ε ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
          simp only [c, Pi.sub_apply, Pi.add_apply]; abel
        rw [h1, ht ν, AddCircle.coe_sub]
      rw [e]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
      have := htle ν
      simp only [ε]
      split_ifs with h0
      · rw [abs_le] at this ⊢; constructor <;> linarith
      · push Not at h0
        rw [abs_le] at this ⊢; constructor <;> linarith
  · intro hz
    obtain ⟨c, ⟨-, hcy⟩, hzc⟩ := mem_iUnion₂.1 hz
    rw [mem_cell] at hzc ⊢
    calc ‖z - y‖ = ‖(z - c) + (c - y)‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖c - y‖ := norm_add_le _ _
      _ ≤ 2 * s / 2 := by linarith

end RetainedSmallField
end CoreLean

end
