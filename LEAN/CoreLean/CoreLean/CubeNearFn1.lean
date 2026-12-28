module

public import CoreLean.NearDerivIIIComplex
public import CoreLean.NearActionV
public import CoreLean.NearPartData
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:cube-terms`(iv): the geometry of the terms of the near function

The terms of the near function `Φ_□` lie in `□^{∼3}`: the sets `X ⊂ □^{∼2}` of its terms (`cube2_sub_cube3`), and the
sets `X' = actSet S j z` of its action terms, `z ∈ zBox` (the points with `h_z` supported in `□^{∼2}`), since `X'` has
the radius `(L^j + 2)a₀ ⩽ 3a_n < Ma_n` about `z ∈ □^{∼2}` (`near_ball_cube3`, `actSet_sub_cube3`). And `liftGc = projL`
on functions with values in `𝔤^c` (`liftGc_eq_projL`).
* `cube2_sub_cube3`, `cube2_isCubeUnion`, `near_ball_cube3`, `actSet_sub_cube3`, `liftGc_eq_projL`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `□^{∼2} ⊂ □^{∼3}`. -/
theorem cube2_sub_cube3 (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : cube2 S n k ⊆ cube3 S n k :=
  tildeIter_mono S _ _ (by norm_num)

/-- `□^{∼2}` is a union of cubes of `π_n`. -/
theorem cube2_isCubeUnion (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (cube2 S n k) := by
  obtain ⟨y, hy, he⟩ := isScaleCube_stepCube S n k
  unfold cube2
  rw [he]
  exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y hy) 2

/-- **A point within `Ma_n` of `□^{∼2}` lies in `□^{∼3}`.** -/
theorem near_ball_cube3 (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {z w : Tor (ellT S.L S.mT)} (hz : z ∈ cube2 S n k) (hd : dist w z < gridSide S (S.L ^ S.mM) n) :
    w ∈ cube3 S n k := by
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hpE := WalkFamilies.ellT_eq_grid S (by omega : n ≤ S.k)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have h3 := mem_tilde_of_near S hs hM0 hpE (cube2_isCubeUnion S n k) hz hd
  have e3 : cube3 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube2 S n k) :=
    Function.iterate_succ_apply' _ _ _
  rw [e3]
  exact h3

/-- **The set of an action term of the near function lies in `□^{∼3}`.** -/
theorem actSet_sub_cube3 {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hjn : j ≤ n) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ zBox S n k j) :
    actSet S j z ⊆ cube3 S n k := by
  classical
  intro p hp
  have hz2 : S.ef z ∈ cube2 S n k := by
    unfold zBox at hz
    rw [Finset.mem_filter] at hz
    exact hz.2.2 z (by rw [hBase_self]; exact one_ne_zero)
  have hn1 : 1 ≤ n ∨ n = 0 := by omega
  have ha := a0_pos S
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  -- `dist p (ef z) ⩽ (L^j + 2)a₀ ⩽ 3a_n`
  have hd : dist p (S.ef z) ≤ ((S.L : ℝ) ^ j + 2) * a0 S := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => hp μ
  have hLj : (S.L : ℝ) ^ j * a0 S ≤ sp S.L S.k n := by
    have : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ n :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)) hjn
    show (S.L : ℝ) ^ j * eta S.L S.k ≤ (S.L : ℝ) ^ n * eta S.L S.k
    exact mul_le_mul_of_nonneg_right this ha.le
  have ha0n : a0 S ≤ sp S.L S.k n := by
    have e : a0 S = sp S.L S.k 0 := by
      show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
      rw [pow_zero, one_mul]
    rw [e]; exact Lattices.SeqDom.sp_mono S (Nat.zero_le n)
  have h3 : dist p (S.ef z) ≤ 3 * sp S.L S.k n := by nlinarith only [hd, hLj, ha0n]
  have hM60 : (60 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have h1 : (2 * (27 + S.L) * S.L ^ Q.mc : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ (by linarith only [hL3])
    nlinarith only [h1, h2, hL3]
  have hgs : 60 * sp S.L S.k n ≤ gridSide S (S.L ^ S.mM) n := by
    rw [show gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n from rfl]; push_cast
    exact mul_le_mul_of_nonneg_right hM60 hspn.le
  exact near_ball_cube3 S hn k hz2 (by linarith only [h3, hgs, hspn])

omit [NeZero N] in
/-- **`liftGc = projL`** on functions with values in `𝔤^c`. -/
theorem liftGc_eq_projL (hG : G.LieInput) {E : Type*} (F : E → Mat) (hF : ∀ c, F c ∈ G.lieC) :
    liftGc hG F = projL hG F := by
  funext c
  apply Subtype.ext
  rw [liftGc_val hG (hF c)]
  exact (lieCProj_coe hG (hF c)).symm

end RetainedSmallField
end CoreLean

end
