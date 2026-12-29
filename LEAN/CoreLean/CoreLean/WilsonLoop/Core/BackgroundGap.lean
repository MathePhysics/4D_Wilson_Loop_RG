module

public import CoreLean.StepActBackground
public import CoreLean.WilsonLoop.Core.GammaLower
public import CoreLean.WilsonLoop.Core.WeightLowerHolds

/-!
# The numbers of the lower bound of the weights

The lower bound of the weights of the components (`CoreTerm.WeightLowerHolds`) asks for the lower
bound of the form of the unit lattice at the background quadruple of a step, and for the smallness
of the cut walks and of the moves with respect to `γ₀`.  Here are the first, and the number by which
the second is multiplied, which depends on the scale factor and on the numbers of the walks only.

## Main definitions

* `CoreLean.WalkFamilies.ActNums.gapFactor`: the factor of the smallness condition.

## Main statements

* `CoreLean.WalkFamilies.IsGammaGap.background_lower`: the lower bound at the background quadruple.
* `CoreLean.WalkFamilies.ActNums.gapCondition`: the smallness condition from a condition on the numbers.

## References

* Core, `thm:unit-lattice`(i), `lem:component-weight`(i).
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The form of the unit lattice is at least `γ₀` at the background quadruple of a step**, at the
constants of `gammaS_background` and `step_bg`. -/
theorem IsGammaGap.background_lower {R₀ : SeqDom} {rM γ₀ : ℝ} {Mc : ℕ} {M₁ a₉ : ℝ}
    (H : IsGammaGap hG R₀ rM γ₀ Mc M₁ a₉) {F : ActNums} {S : SeqDom} {n : ℕ} (hSL : S.L = R₀.L)
    {hj : n + 1 ≤ S.k} (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hM : M₁ ≤ (S.L : ℝ) ^ S.mM) {mw : ℕ}
    (hMc : Mc ≤ S.L ^ mw) {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
    {ΩD : Set (Tor (ellT S.L S.mT))} [hWd : Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
    {W : Set (Site (SequenceAverages.N0 S))} (hWs : IsWalkSupport S n mw F.RW ΩD W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 < α) (hU : RegularOn S hG W U α)
    (hUW : ∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) (hMα : (S.L : ℝ) ^ S.mM * α ≤ a₉) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) (hrM : rM ≤ r / (16 * Lr (hS S)))
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : σ.Vref = averaged S U n)
    (hcs : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hbs : ∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
    {μ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ}
    (hμ : μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n))) :
    γ₀ * ∑ c, hs2 (μ c) ≤
      formB (GB hG ΩD (pt hG U (bgW hG (T := walkSeq S n mw hmw hC) U)) σ (bStarO S n) μ) μ := by
  have hpt := pt_bgW (T := walkSeq S n mw hmw hC) hG hU.1
  have hΓ : GB hG ΩD (pt hG U (bgW hG (T := walkSeq S n mw hmw hC) U)) σ (bStarO S n) =
      GammaS hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ (bStarO S n) := by
    rw [hpt]
    exact congrArg (fun J => GammaS hG S n ΩD U J σ (bStarO S n)) (quad_J (T := walkSeq S n mw hmw hC) U _)
  rw [hΓ]
  exact H S n hSL hj hM hR hΩ ΩD hWd.out mw hmw hMc (cells_of_gridDirichlet (walkSeq S n mw hmw hC) A.hM A.hR A.hD) hWs U α hα hU
    hUW hMα hr hLog hrM σ hσ hcs hbs subset_rfl μ hμ

namespace ActNums

variable (F : ActNums)

theorem outerC_congr {T T' : SeqDom} (h : T.L = T'.L) (CD : ℝ) : F.outerC T CD = F.outerC T' CD := by
  have h1 : ∀ α δ : ℝ, T.toContSeq.c1 α δ = T'.toContSeq.c1 α δ := fun α δ => by
    show 2 ^ 21 * (T.L : ℝ) ^ 8 * _ * _ = 2 ^ 21 * (T'.L : ℝ) ^ 8 * _ * _
    rw [h]
  simp only [outerC, gammaTailC, meanC, h1, h]

variable (N) in
/-- **The factor of the smallness condition of the lower bound of the weights**, for the scale factor of `R₀`. -/
def gapFactor (R₀ : SeqDom) (CD : ℝ) : ℝ :=
  max 0 (N * (countND F.RW * F.outerC R₀ CD * (8 * R₀.toContSeq.c1 (1 / 2) (F.δI / 8))))

variable (N) in
theorem gapFactor_nonneg (R₀ : SeqDom) (CD : ℝ) : 0 ≤ F.gapFactor N R₀ CD := le_max_left _ _

/-- The exponent of the diameter of the cubes of the walks, for the block side `L^{mw}`. -/
def gapDiam (L mw : ℕ) : ℝ := Real.exp (F.δI / 4 * (8 * (F.RW + 10) * (L : ℝ) ^ (mw + 1)))

variable {F}

/-- **The smallness condition of the lower bound of the weights** follows from two conditions on the numbers: the
walks which are cut are long, and the moves are small. -/
theorem gapCondition {R₀ T : SeqDom} (hT : T.L = R₀.L) {mw q : ℕ} (hmw : T.mM = mw) {CD ε e₁ γ₀ : ℝ} (hε : 0 ≤ ε)
    (hq : Real.exp (-(F.δI / 16 * q)) ≤ e₁) (h1 : F.gapFactor N R₀ CD * (F.gapDiam R₀.L mw * e₁) ≤ 1 / 4 * γ₀)
    (h2 : F.gapFactor N R₀ CD * ε ≤ 1 / 4 * γ₀) :
    N * ((Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) + ε) * (countND F.RW * F.outerC T CD) *
      (8 * T.toContSeq.c1 (1 / 2) (F.δI / 8))) ≤ 1 / 2 * γ₀ := by
  have hI := F.δI_pos
  have e1 : T.toContSeq.c1 (1 / 2) (F.δI / 8) = R₀.toContSeq.c1 (1 / 2) (F.δI / 8) := by
    show 2 ^ 21 * (T.L : ℝ) ^ 8 * _ * _ = 2 ^ 21 * (R₀.L : ℝ) ^ 8 * _ * _
    rw [hT]
  have h3 : Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) ≤ F.gapDiam R₀.L mw * e₁ := by
    have h4 : Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) =
        F.gapDiam R₀.L mw * (Real.exp (-(F.δI / 16 * q)) * Real.exp (-(F.δI / 16 * q))) := by
      rw [gapDiam, ← Real.exp_add, ← Real.exp_add, diamC, hT, hmw]
      congr 1; ring
    rw [h4]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hq) (Real.exp_pos _).le
    exact Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith only [this, hI])
  rw [e1, F.outerC_congr hT CD]
  have h5 := mul_le_mul_of_nonneg_left h3 (F.gapFactor_nonneg N R₀ CD)
  have h6 : 0 ≤ Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) + ε := add_nonneg (Real.exp_pos _).le hε
  calc _ = N * (countND F.RW * F.outerC R₀ CD * (8 * R₀.toContSeq.c1 (1 / 2) (F.δI / 8))) *
          (Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) + ε) := by ring
    _ ≤ F.gapFactor N R₀ CD * (Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) + ε) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) h6
    _ = F.gapFactor N R₀ CD * Real.exp (-(F.δI / 8 * (q - 2 * diamC T F.RW))) + F.gapFactor N R₀ CD * ε := mul_add _ _ _
    _ ≤ 1 / 2 * γ₀ := by linarith only [h5, h1, h2]

end ActNums

end WalkFamilies

end CoreLean

end

end
