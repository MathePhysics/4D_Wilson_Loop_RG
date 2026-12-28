module

public import CoreLean.UnitFormLocal
public import CoreLean.NearGraphCoord
public import CoreLean.US15f3
public import CoreLean.BGA5
public import CoreLean.NearGraph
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

/-! # The size conditions of `prop:localised-action`

BALABAN_CORE.tex, `prop:localised-action`: the conditions on `L`, `M_w`, and `M` of its parts (i), (iii), (iv), collected
in one structure. Those on `M = L^{m_M}` are lower bounds, so that they hold for every `M` above one number which depends
on `L`, `M_w`, and the numbers of the parts (`exists_stepSizes`); of `M_w` only `M_w ≥ L³` is asked.
* `StepSizes`, `exists_stepSizes`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages WalkLocal StepCubes
  RetainedSmallField

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The size conditions** (see the module documentation), for the rate `θ`, the numbers `m₁`, `R₁` of the box gauges,
a lower bound `C` of `M`, and a rate `δ₀`. -/
structure StepSizes (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (θ : ℝ) (m₁ R₁ : ℕ) (C δ₀ : ℝ) : Prop where
  lev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l
  RT2 : 2 * S.L ≤ (TT).R
  RTw : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)
  L3w : S.L ^ 3 ≤ S.L ^ mw
  threeL : 3 * S.L ≤ S.L ^ mw
  w22 : 22 * S.L ^ mw < S.L ^ S.mM
  w66 : 66 * S.L ^ mw ≤ S.L ^ S.mM
  RM2 : 2 * S.L ≤ S.R * S.L ^ S.mM
  RMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM
  r14 : (TT).toContSeq.r1 (1 / 4) θ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)
  r12 : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)
  M6 : 6 ≤ S.L ^ S.mM
  mM1 : 1 ≤ S.mM
  LRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  RM1 : 1 ≤ S.R * S.L ^ S.mM
  exp8 : Real.exp (-(θ / 4 * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))) * ((S.L : ℝ) ^ 8) ≤ 1
  exp4 : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2
  R27T : 27 ≤ (TT).R
  c1nn : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)
  N4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S
  L2M : S.L ^ 2 ≤ S.L ^ S.mM
  L3M : S.L ^ 3 ≤ S.L ^ S.mM
  m₁_le : m₁ ≤ S.mM
  R₁_le : S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM
  C_le : C ≤ (S.L : ℝ) ^ S.mM
  rate : 1 ≤ δ₀ / 4 * (S.L : ℝ) ^ S.mM
  ng : ∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 32 * (ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT
  half : ∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 3 * stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2
  cells : S.mM + n ≤ (TT).mT + (TT).k

/-- **The size conditions hold for `M_w ≥ M_w⁰` and `M ≥ X`**, `X` a number which depends on `L`, `M_w`, `θ`, `m₁`, `R₁`,
`C`, `δ₀` only. -/
theorem exists_stepSizes (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) {θ : ℝ} (hθ : 0 < θ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ mw₀ : ℕ, ∀ (m₁ R₁ : ℕ) (C : ℝ) (mw : ℕ), mw₀ ≤ mw → ∃ X : ℝ, 0 < X ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT → X ≤ (S.L : ℝ) ^ S.mM →
      ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), StepSizes S n mw hmw' hC θ m₁ R₁ C δ₀ := by
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by omega)
  refine ⟨3, fun m₁ R₁ C mw hmw3 => ?_⟩
  refine ⟨max ((67 * R₀.L ^ mw * R₀.L + R₀.L ^ (m₁ + 1) + R₀.L * (R₁ * R₀.L ^ m₁) : ℕ) : ℝ)
    (max (R₀.toContSeq.r1 (1 / 4) θ) (max C (4 / δ₀))), ?_, ?_⟩
  · refine lt_max_of_lt_left ?_
    have h1 : 0 < 67 * R₀.L ^ mw * R₀.L := by have := R₀.Lpos; positivity
    exact_mod_cast (show 0 < 67 * R₀.L ^ mw * R₀.L + R₀.L ^ (m₁ + 1) + R₀.L * (R₁ * R₀.L ^ m₁) by omega)
  intro S n hSL hnk h27 h10 htor hX hmw' hC
  obtain ⟨x1, hX⟩ := max_le_iff.1 hX
  obtain ⟨x2, hX⟩ := max_le_iff.1 hX
  obtain ⟨x3, x4⟩ := max_le_iff.1 hX
  rw [← hSL] at x1 h28 hL1
  have hLp := S.Lpos
  have x1 : 67 * S.L ^ mw * S.L + S.L ^ (m₁ + 1) + S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM := by exact_mod_cast x1
  have hmwS : mw ≤ S.mM := hmw'
  have hw0 : 0 < S.L ^ mw := pow_pos hLp _
  have hw1 : 67 * S.L ^ mw ≤ 67 * S.L ^ mw * S.L := Nat.le_mul_of_pos_right _ hLp
  have hwL : 67 * S.L ≤ 67 * S.L ^ mw * S.L := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hw0)
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hR1 : 1 ≤ S.R := S.one_le_R
  -- `R M` is the separation product of the walk sequence
  have hRMe : (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw = S.R * S.L ^ S.mM := by rw [mul_assoc, ← hsplit]
  have hMR : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ hR1
  have hMRr : (S.L : ℝ) ^ S.mM ≤ (((S.R * S.L ^ (S.mM - mw)) * S.L ^ mw : ℕ) : ℝ) := by
    rw [hRMe]; exact_mod_cast hMR
  have hRT : 67 * S.L ≤ S.R * S.L ^ (S.mM - mw) := by
    have h1 : 67 * S.L * S.L ^ mw ≤ S.L ^ (S.mM - mw) * S.L ^ mw := by
      rw [← hsplit, mul_right_comm]; omega
    exact (Nat.le_of_mul_le_mul_right h1 hw0).trans (Nat.le_mul_of_pos_left _ hR1)
  have h3w : S.L ^ 3 ≤ S.L ^ mw := Nat.pow_le_pow_right hLp hmw3
  have hwM : S.L ^ mw ≤ S.L ^ S.mM := Nat.pow_le_pow_right hLp hmwS
  have hL3 : 3 * S.L ≤ S.L ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ ((show 3 ≤ S.L by omega).trans (Nat.le_self_pow (by norm_num) _))
  have hmMT : S.mM < S.mT := by
    by_contra hcon
    have h1 : S.L ^ S.mT ≤ S.L ^ S.mM := Nat.pow_le_pow_right hLp (by omega)
    omega
  have hr : ∀ a b : ℝ, (TT).toContSeq.r1 a b = R₀.toContSeq.r1 a b := fun a b => by
    change max 1 ((16 * Real.log (S.L : ℝ) + 4) / (a * b)) = max 1 ((16 * Real.log (R₀.L : ℝ) + 4) / (a * b))
    rw [hSL]
  have r14 : (TT).toContSeq.r1 (1 / 4) θ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    rw [hr]; exact x2.trans hMRr
  have hlog0 : 0 ≤ Real.log S.L := Real.log_nonneg hL1.le
  have hLr0 : (0 : ℝ) < S.L := zero_lt_one.trans hL1
  have hsp : ∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), ngR S m j * sp S.L S.k j ≤ gridSide S (S.L ^ S.mM) n ∧
      stepSide S m ≤ gridSide S (S.L ^ S.mM) n ∧ sp S.L S.k j ≤ gridSide S (S.L ^ S.mM) n := by
    intro m j hj
    have e1 : stepSide S m ≤ gridSide S (S.L ^ S.mM) n := by
      have h1 : sp S.L S.k m ≤ sp S.L S.k n := sp_mono (S := S) (Nat.lt_succ_iff.1 m.2)
      have h2 : stepSide S m = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k m := by unfold stepSide; push_cast; rfl
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have e2 := stepSide_eq_ngR S hj
    have e3 : sp S.L S.k j ≤ ngR S m j * sp S.L S.k j :=
      le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) hLp j).le (ngR_ge_one S m j)
    exact ⟨e2 ▸ e1, e1, e3.trans (e2 ▸ e1)⟩
  have hell : 0 ≤ ellT S.L S.mT := by unfold ellT; positivity
  refine
    { lev := fun l => ?_, RT2 := by change 2 * S.L ≤ S.R * S.L ^ (S.mM - mw); omega, RTw := ?_, L3w := h3w
      threeL := hL3.trans h3w, w22 := by omega, w66 := by omega, RM2 := by omega
      RMT := ?_, r14 := r14, r12 := ?_, M6 := by omega, mM1 := by omega, LRM := ?_, RM1 := by omega, exp8 := ?_
      exp4 := ?_, R27T := by change 27 ≤ S.R * S.L ^ (S.mM - mw); omega, c1nn := ?_, N4 := ?_
      L2M := (Nat.pow_le_pow_right hLp (by norm_num)).trans (h3w.trans hwM), L3M := h3w.trans hwM
      m₁_le := ?_, R₁_le := by omega, C_le := x3, rate := ?_
      ng := fun m j hj => (mul_le_mul_of_nonneg_left (hsp m j hj).1 (by norm_num)).trans htor
      half := fun m j hj => ?_, cells := by change S.mM + n ≤ S.mT + S.k; omega }
  · -- the levels
    have h1 : S.L ≤ (2 * hS S + 1) ^ (S.mT + (S.k - l)) := by
      rw [← L_eq]; exact Nat.le_self_pow (by omega) _
    have h2 := L_eq S
    unfold nn
    have h3 : S.L ^ 2 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - l)) := by
      rw [← L_eq]; exact Nat.pow_le_pow_right hLp (by omega)
    have h4 : 2 * S.L ≤ S.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have h1 : 2 * S.L ≤ (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw := by rw [hRMe]; omega
    exact_mod_cast h1
  · change S.L ≤ (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw
    rw [hRMe]; omega
  · have e : (TT).toContSeq.r1 (1 / 2) (θ / 2) = (TT).toContSeq.r1 (1 / 4) θ := by
      unfold Summation.ContSeq.r1; congr 2; ring
    rw [e]; exact r14
  · exact_mod_cast (show S.L < S.R * S.L ^ S.mM by omega)
  · -- `e^{-¼θRM}L⁸ ≤ 1` from `RM ≥ r₁(¼, θ)`
    have h1 : (16 * Real.log S.L + 4) / (1 / 4 * θ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans r14
    rw [div_le_iff₀ (by linarith only [hθ])] at h1
    have h2 : (S.L : ℝ) ^ 8 = Real.exp (8 * Real.log S.L) := by
      rw [show (8 : ℝ) * Real.log S.L = ((8 : ℕ) : ℝ) * Real.log S.L by norm_num, Real.exp_nat_mul, Real.exp_log hLr0]
    rw [h2, ← Real.exp_add, Real.exp_le_one_iff]
    linarith only [h1, hlog0]
  · -- `L⁴e^{-¼θRM} ≤ ½` from `RM ≥ r₁(¼, θ)`: a condition on `M`, not on `M_w`
    have h1 : (16 * Real.log S.L + 4) / (1 / 4 * θ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans r14
    rw [div_le_iff₀ (by linarith only [hθ])] at h1
    have h3 : (S.L : ℝ) ^ 4 = Real.exp (4 * Real.log S.L) := by
      rw [show (4 : ℝ) * Real.log S.L = ((4 : ℕ) : ℝ) * Real.log S.L by norm_num, Real.exp_nat_mul, Real.exp_log hLr0]
    have h4 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have h5 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    rw [h3, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans_eq h4
    linarith only [h1, h5, hlog0]
  · unfold Summation.ContSeq.c1; positivity
  · -- the fine lattice
    rw [N0_eq]
    have h1 : S.L ^ (n + 1) ≤ S.L ^ (S.mT + S.k) := Nat.pow_le_pow_right hLp (by omega)
    have h2 : S.L ^ (n + 1) = S.L ^ n * S.L := pow_succ _ _
    have h3 : S.L ^ n * 28 ≤ S.L ^ n * S.L := Nat.mul_le_mul_left _ h28
    have h4 : 0 < S.L ^ n := pow_pos hLp _
    omega
  · have h1 : S.L ^ m₁ ≤ S.L ^ S.mM := by
      have h2 : S.L ^ m₁ ≤ S.L ^ (m₁ + 1) := Nat.pow_le_pow_right hLp (Nat.le_succ _)
      omega
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  · rw [div_le_iff₀ hδ₀] at x4
    linarith only [x4]
  · obtain ⟨-, h1, h2⟩ := hsp m j hj
    linarith only [h1, h2, htor, hell]

end RetainedUnit
end CoreLean
