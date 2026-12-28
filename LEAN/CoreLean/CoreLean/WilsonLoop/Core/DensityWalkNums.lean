module

public import CoreLean.WilsonLoop.Core.DensityPartsNums
public import CoreLean.WilsonLoop.Core.DensityStepTerms
public import CoreLean.LAStepSizes

@[expose] public section

/-!
# The numbers of the walks of the old terms in a step

Core (`BALABAN_CORE.tex`), the order of the constants before `def:label`: the numbers of the walks depend on `L`, `G`, and the radius `r_M` of the logarithm of the averages; the block size `M_w` of the
walks is large against them. The potentials `V₀` of a step are formed with walks of their own, whose operators exist for every large `M_w` (`exists_stepObjs`).

* `StepObjsExist`: the operators of the walks exist for the block size `M_w`.
* `IsWalkSize`: the conditions on `M_w`.
* `exists_walkSize`: **for each `r_M` the numbers `F` of the walks, and a lower bound for `M_w` for which all conditions hold.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks
open HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N]

/-- **The operators of the walks of `V₀` exist** for the numbers `F` and the block size `M_w = L^{mw}` (the conclusion of `exists_stepObjs`). -/
def StepObjsExist {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (rM : ℝ) (RW : ℕ) (β : ℝ) (F : WalkNums) (C₁₇ : ℝ) (mw : ℕ) : Prop :=
  ∃ (M₀ B γ₀ c₁₂ C₁₉ cα : ℝ) (R3 R5 : ℝ → ℝ), 0 < B ∧ 0 < γ₀ ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧ 0 < cα ∧
      (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n < S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R →
      (∀ j, n + 1 < j → S.Ω j = ∅) → M₀ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD) → ∀ (Q : PairSetting hG S), Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd = β →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
      (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (αb : ℝ), 0 < αb → (S.L : ℝ) ^ S.mM * αb ≤ cα * min 1 γ →
      (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds (S := S) hG W U αb → CriticalField S hG U →
      retainedSecondProjectedGreen (S := walkSeq S n mw hmw' hC) hG ΩD U (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U)
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U) = 0 →
    ∀ κp : ℝ, 0 ≤ κp → 2 ^ 14 * κp ≤ F.δ * (S.L : ℝ) ^ S.mM → γ * Real.exp (112 * κp) ≤ c₁₂ →
      Nonempty (StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ (R3 κp) (R5 κp) αb C₁₇)

/-- **The conditions on the block size `M_w = L^{mw}`**: it is large against a given exponent `m`, the operators of the walks of `V₀` exist, and
the sizes of the walks fit into the blocks of a step. -/
structure IsWalkSize {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (rM : ℝ) (RW : ℕ) (β : ℝ) (F : WalkNums) (C₁₇ : ℝ) (m : ℕ) (mw : ℕ) : Prop where
  three_le : 3 ≤ mw
  exp_le : 6 * R₀.L * (21 * R₀.L) * R₀.L ^ m ≤ R₀.L ^ mw
  objs : StepObjsExist hG R₀ P₀ rM RW β F C₁₇ mw
  sizes : ∃ X : ℝ, 0 < X ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
    10 * S.L ^ S.mM < S.L ^ S.mT → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT → X ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), StepSizes S n mw hmw' hC (F.δ / 4) 0 1 1 1

/-- **The numbers of the walks of `V₀` for a given `r_M`**: the radius `c_cube` lies below a given number `c_u` and the block size of the walks above a given exponent `m_l`; with one lower bound for the block size `M_w`. -/
theorem exists_walkSize (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (h33 : 33 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {rM : ℝ} (hrM : 0 < rM) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβb : β ≤ P₀.βb) {cu : ℝ} (hcu : 0 < cu) (ml m : ℕ) :
    ∃ (F : WalkNums) (C₁₇ : ℝ) (mw₀ : ℕ), F.RW = 33 * R₀.L ∧ F.RX = 32 * R₀.L ∧ F.β = β ∧ F.ccube ≤ cu ∧ ml ≤ F.m' ∧ F.e = F.m' + 2 ∧ 0 < C₁₇ ∧
      ∀ mw : ℕ, mw₀ ≤ mw → IsWalkSize hG R₀ P₀ rM (33 * R₀.L) β F C₁₇ m mw := by
  have h28 : 28 ≤ R₀.L := by omega
  obtain ⟨F, C₁₇, mw₁, k1, k2, k3, k4, k6, k7, k5, H₁⟩ := exists_stepObjs G hG hGc hconn (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) R₀ h28 P₀ hP₀ hrM β hβ0 hβ1 hβb (33 * R₀.L) (32 * R₀.L) (by omega)
    le_rfl (by omega) cu hcu ml
  obtain ⟨mw₂, H₂⟩ := exists_stepSizes R₀ h28 (θ := F.δ / 4) (div_pos F.δ_pos four_pos) (δ₀ := 1) one_pos
  refine ⟨F, C₁₇, max (max mw₁ mw₂) (m + 4), k1, k2, k3, k4, k6, k7, k5, fun mw hmw => ?_⟩
  have g1 : mw₁ ≤ mw := (le_max_left _ _).trans ((le_max_left _ _).trans hmw)
  have g2 : mw₂ ≤ mw := (le_max_right _ _).trans ((le_max_left _ _).trans hmw)
  have g4 : m + 4 ≤ mw := (le_max_right _ _).trans hmw
  refine ⟨by omega, ?_, H₁ mw g1, H₂ 0 1 1 mw g2⟩
  · have h2 : 6 * R₀.L * (21 * R₀.L) ≤ R₀.L ^ 4 := by
      calc 6 * R₀.L * (21 * R₀.L) = 126 * (R₀.L * R₀.L) := by ring
        _ ≤ (R₀.L * R₀.L) * (R₀.L * R₀.L) := Nat.mul_le_mul_right _ ((by norm_num : 126 ≤ 33 * 33).trans (Nat.mul_le_mul h33 h33))
        _ = R₀.L ^ 4 := by ring
    calc 6 * R₀.L * (21 * R₀.L) * R₀.L ^ m ≤ R₀.L ^ 4 * R₀.L ^ m := Nat.mul_le_mul_right _ h2
      _ = R₀.L ^ (m + 4) := by rw [pow_add, mul_comm]
      _ ≤ R₀.L ^ mw := Nat.pow_le_pow_right R₀.Lpos g4

end CoreLean.WilsonLoop

end
