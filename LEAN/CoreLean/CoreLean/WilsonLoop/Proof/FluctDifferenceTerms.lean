module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.OrderZeroStep

/-!
# The fluctuation terms of the first family on a torus

## Main statements

* `newE_sub_zeroE` identifies the difference in [WL] `eq:beta-split` before taking moments.
  On a domain `Z` the fluctuation term `Et` is shared equally among the points of the
  scale `n + 1` lattice in `Z`.
* `exists_fluct_difference_terms` gives this difference as a family of local regular terms
  with bound `C₇ C₁₁ εᶠ` and rate `κ`, for use in [WL] `prop:coefficients`(i).

## Implementation notes

The two families use the same step and the same pair setting. Subtraction preserves the
local clauses of Core `def:regular-terms`, but adding the two bounds would lose the factor
`εᶠ`. After cancellation the estimate of Core `thm:fluctuation-integral`(iii) applies to
the remaining term on the pair space. The proof stops at the local clauses used by
Core `prop:polarisation`(i). It does not need covariance of the sum.

## References

* [WL] `eq:beta-split`, `lem:zero-coupling-family`, `prop:coefficients`(i).
* Core `thm:small-field-step`, `eq:step-family`, `thm:fluctuation-integral`.
-/

public section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Difference

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
  {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞)
  (V : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- The family in [WL] `eq:beta-split` before taking moments. The determinant and Jacobian
terms in Core `eq:step-family` cancel for the same step and any common `Br`. -/
theorem newE_sub_zeroE {Br : ℝ} (hBr : 1 ≤ Br) :
    X.newE V Br hBr - X.zeroE Br hBr = fun Z q _ ↦
      (((𝒢.S.TL (n + 1) ∩ Z).ncard : ℝ) : ℂ)⁻¹ * X.Et V Z q := by
  funext Z q z
  simp only [Pi.sub_apply, FluctStep.newE, FluctStep.stepSum, FluctStep.zeroE,
    add_assoc, ← mul_sub, add_sub_cancel_right]

/-- In the proof of [WL] `prop:coefficients`(i), a bound on `Ep` on the pair space of each
polymer in the fluctuation region also bounds the normalised difference at each lattice
point of a local domain in that region. -/
private theorem norm_newE_sub_zeroE_le {C : ℝ}
    (hEp : ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF),
      ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) (X.gs W) α₀ α₁,
        ‖X.Ep V hW q‖ ≤ C * Real.exp (-(κ * (scaleGrid 𝒢.S (n + 1)).d W ∅)))
    {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z) (hZΛ : Z ⊆ 𝒢.Λ)
    {z : 𝒢.Tr} (hz : z ∈ 𝒢.S.TL (n + 1) ∩ Z)
    {q : RetainedSmallField.PairOn (N := N) 𝒢.S Z} (hq : q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁) :
    ‖(X.newE V 𝒢.Q.Br 𝒢.Q.one_le_Br - X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br) Z q z‖ ≤
      C * Real.exp (-κ * linearSize 𝒢.S (n + 1) Z) := by
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  -- Write the domain as the union of its scale cubes, all in the fluctuation region.
  obtain ⟨W, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, Z = X.gs W :=
    ⟨scaleCubesIn 𝒢.S hj Z, (gset_cubesIn hj hZ.isCubeUnion).symm⟩
  have hW : W ⊆ X.ΛF := by
    apply (gset_subset_iff hj).mp
    rw [X.gset_ΛF]
    exact hZΛ
  -- The point indexing the term witnesses that the divisor is at least one.
  have hinv : ‖(((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    have hN : (1 : ℝ) ≤ ((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) := by
      exact_mod_cast (ncard_pos ((𝒢.S.finite_TL hj).inter_of_left _)).2 ⟨z, hz⟩
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hN)]
    exact inv_le_one_of_one_le₀ hN
  have hd : linearSize 𝒢.S (n + 1) (X.gs W) = (scaleGrid 𝒢.S (n + 1)).d W ∅ :=
    linearSize_gset hj W
  simp only [newE_sub_zeroE, X.Et_gs V hW, hd, neg_mul]
  calc
    _ ≤ ‖X.Ep V hW q‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hinv)
    _ ≤ _ := hEp hW q hq

/-- The fluctuation family in [WL] `eq:beta-split` has the local regularity and bound used
in `prop:coefficients`(i). We assume the torus step and its order-zero counterpart
(Core `thm:small-field-step` and [WL] `lem:zero-coupling-family`) for the same `X`.
The estimate of Core `thm:fluctuation-integral`(iii) applies on every domain since
the fluctuation region is the whole torus. -/
theorem exists_fluct_difference_terms (hΛ : 𝒢.Λ = univ) (hzero : X.ZeroOrderStep)
    (hs : StepTheorem X V) :
    ∃ T : LocalRegularTerms 𝒢.Q (n + 1) α₀ α₁ (PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf)) κ,
      T.E = X.newE V 𝒢.Q.Br 𝒢.Q.one_le_Br - X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br := by
  -- Subtract at the original radii, using the witness for the very same step.
  obtain ⟨T₀, hT₀⟩ := hzero.terms
  let T := hs.terms.toRegularTerms.toLocalRegularTerms.add T₀.neg
  have hT : T.E = X.newE V 𝒢.Q.Br 𝒢.Q.one_le_Br - X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br := by
    rw [← hT₀, sub_eq_add_neg]
    rfl
  -- Retain all the local clauses except the triangle inequality bound.
  refine ⟨{ T with bound := ?_ }, hT⟩
  intro Z hZ z hz q hq
  rw [hT]
  exact norm_newE_sub_zeroE_le X V (fun hW p _ ↦ X.Ep_le V hW p)
    hZ (hΛ ▸ subset_univ _) hz hq

end Difference

end CoreLean.WilsonLoop
