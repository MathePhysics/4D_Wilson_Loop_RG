module

public import CoreLean.WalkSupportSet
public import CoreLean.RetainedDerivedMinimiser
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import CoreLean.NearGraph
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

/-! # `lem:derived-grid-maps`, DG14a: the deviation of the real part, and the range of `ε₁`

* `derivedDeviation_self`: the deviation of `(U, U)` vanishes.
* `range_of_admissible`: an admissible `ε₁` (`C'_dε₁ ≤ a^v₁'`) lies in the range `C·C_dε₁ ≤ min(a^v₁, r)`,
  `L²B₃·C·C_dε₁ ≤ c` of `derived_grid_maps` when `C·C_d·a^v₁' ≤ C'_d·min(a^v₁, r)` and `L²B₃·C·C_d·a^v₁' ≤ c·C'_d`
  — the Lean form of the core's choice of `C'_d` in `thm:background-field` (the data moved by `B` regular with the
  constant `C'_dε₁ ≤ a^v₁`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational

variable {N : ℕ}

/-- **The deviation of `(U, U)` vanishes.** -/
lemma derivedDeviation_self [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (S : SeqDom)
    (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc)
    (X : Set (Tor (ellT S.L S.mT)))
    (U : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) :
    derivedDeviation S hG P mc n hn hmc hm X U U = 0 := by
  funext c
  unfold derivedDeviation deviationMatrix derivedData
  split_ifs
  · rw [Units.mul_inv, Logarithm.principalLog_one, smul_zero]; rfl
  · rfl

/-- **An admissible `ε₁` lies in the range of `derived_grid_maps`** (see the module documentation). -/
lemma range_of_admissible {Cd Cd' aV1 aV1' B₃ L c C r ε₁ : ℝ} (hCd : 1 ≤ Cd) (hCd' : 0 < Cd') (hC : 1 ≤ C)
    (hadm : Cd' * ε₁ ≤ aV1') (hB₃ : 0 ≤ B₃)
    (h1 : C * Cd * aV1' ≤ Cd' * min aV1 r) (h2 : L ^ 2 * (B₃ * (C * Cd * aV1')) ≤ c * Cd') :
    C * (Cd * ε₁) ≤ min aV1 r ∧ L ^ 2 * (B₃ * (C * (Cd * ε₁))) ≤ c := by
  have hε : ε₁ ≤ aV1' / Cd' := by rw [le_div_iff₀ hCd']; linarith
  have hCCd : 0 ≤ C * Cd := by positivity
  have k1 : C * (Cd * ε₁) ≤ C * Cd * aV1' / Cd' := by
    rw [mul_div_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hε hCCd
  have k2 : C * Cd * aV1' / Cd' ≤ min aV1 r := by rw [div_le_iff₀ hCd']; linarith
  refine ⟨k1.trans k2, ?_⟩
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have k3 : L ^ 2 * (B₃ * (C * (Cd * ε₁))) ≤ L ^ 2 * (B₃ * (C * Cd * aV1')) / Cd' := by
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB₃) hL2
    exact k1
  have k4 : L ^ 2 * (B₃ * (C * Cd * aV1')) / Cd' ≤ c := by rw [div_le_iff₀ hCd']; linarith
  exact k3.trans k4

end GridMaps
end CoreLean
