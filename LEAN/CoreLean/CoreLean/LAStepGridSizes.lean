module

public import CoreLean.GridSupT
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The sizes of the tori of a step

BALABAN_CORE.tex, §11: inequalities between the sides of the cubes of the scales `m ≤ n < k` and of the torus, for `L ≥ 28`.
* `seven_half_lt_nn`, `ellT_eq_even_stepSide`, `three_stepSide_le_ellT`, `pow_mul_half_le`, `two_sp_lt_gridSide`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField GridMaps GridMaps.WGrid

/-- `2(7h + 2)` is less than the number of sites of the torus of the scale `n < k` in one direction. -/
lemma seven_half_lt_nn (S : SeqDom) {n : ℕ} (h1 : 28 ≤ S.L) (h2 : n < S.k) :
    2 * ((7 * hS S + 2 : ℕ) : ℤ) < (nn (hS S) S.mT S.k n : ℤ) := by
  have h3 : S.L = 2 * hS S + 1 := SequenceAverages.L_eq S
  have h4 : (2 * hS S + 1) ^ 2 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - n)) :=
    Nat.pow_le_pow_right (by omega) (by have := S.one_le_mT; omega)
  have h5 : 28 * (2 * hS S + 1) ≤ (2 * hS S + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  unfold nn
  exact_mod_cast (by omega : 2 * (7 * hS S + 2) < 2 * (2 * hS S + 1) ^ (S.mT + (S.k - n)))

/-- The torus is an even number of cubes of `π_m` in each direction, `m ≤ n < k`. -/
lemma ellT_eq_even_stepSide (S : SeqDom) {n : ℕ} (h1 : n < S.k) :
    ∀ m ≤ n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT S.L S.mT = M * StepCubes.stepSide S m := fun m hm =>
  ⟨2 * S.L ^ (S.mT + S.k - (S.mM + m)), by have := S.Lpos; positivity, even_two_mul _, by
    rw [← gridSide_eq_stepSide]
    exact ellT_eq_gridSide S (by have := S.mM_le; omega)⟩

/-- Three cubes of `π_m` fit into the torus, `m ≤ n < k`. -/
lemma three_stepSide_le_ellT (S : SeqDom) {n : ℕ} (h0 : 28 ≤ S.L) (h1 : n < S.k) :
    ∀ m ≤ n, 3 * StepCubes.stepSide S m ≤ ellT S.L S.mT := fun m hm => by
  have h2 := S.mM_le
  have hs : 0 < StepCubes.stepSide S m := by rw [← gridSide_eq_stepSide]; exact gridSide_pos S S.mM m
  have e : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (S.mM + m)) : ℕ) : ℝ) * StepCubes.stepSide S m := by
    rw [← gridSide_eq_stepSide]; exact ellT_eq_gridSide S (by omega)
  have h3 : S.L ^ 1 ≤ S.L ^ (S.mT + S.k - (S.mM + m)) := Nat.pow_le_pow_right S.Lpos (by omega)
  rw [pow_one] at h3
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 ≤ 2 * S.L ^ (S.mT + S.k - (S.mM + m)))) hs.le

/-- `L^n(28h + 7) ≤ 2ML^n`, `M = L^{m_M} ≥ L²`. -/
lemma pow_mul_half_le (S : SeqDom) (n : ℕ) (hL28 : 28 ≤ S.L) (hM : S.L ^ 2 ≤ S.L ^ S.mM) :
    (((2 * hS S + 1) ^ n : ℕ) : ℤ) * ((28 * hS S + 7 : ℕ) : ℤ) ≤ 2 * ((S.L ^ (S.mM + n) : ℕ) : ℤ) := by
  have hh2 : S.L = 2 * hS S + 1 := SequenceAverages.L_eq S
  have h1 : 28 * hS S + 7 ≤ 2 * S.L ^ S.mM := by
    have h2 : 28 * S.L ≤ S.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hL28
    have := hM
    omega
  have h3 : (2 * hS S + 1) ^ n * (28 * hS S + 7) ≤ 2 * S.L ^ (S.mM + n) := by
    rw [← hh2, pow_add]
    calc S.L ^ n * (28 * hS S + 7) ≤ S.L ^ n * (2 * S.L ^ S.mM) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  exact_mod_cast h3

/-- Two bonds of the scale `1` are shorter than a cube of `π_n`, `M ≥ L²`. -/
lemma two_sp_lt_gridSide (S : SeqDom) {n : ℕ} (hL : 3 ≤ S.L) (hM : S.L ^ 2 ≤ S.L ^ S.mM) :
    2 * sp S.L S.k 1 < gridSide S (S.L ^ S.mM) n := by
  have hη0 : 0 < eta S.L S.k := by have := Lattices.sp_pos (k := S.k) S.Lpos 0; simpa [sp] using this
  have h1 : sp S.L S.k 0 ≤ sp S.L S.k n := by
    unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (Nat.zero_le n)) hη0.le
  have h2 : ((2 * S.L : ℕ) : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) hM
  have h3 : 0 < sp S.L S.k 0 := Lattices.sp_pos S.Lpos 0
  have h4 : 2 * sp S.L S.k 1 = ((2 * S.L : ℕ) : ℝ) * sp S.L S.k 0 := by
    unfold sp; push_cast; ring
  rw [h4]
  exact (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))

end RetainedUnit
end CoreLean
