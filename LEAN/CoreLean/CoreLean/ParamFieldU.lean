module

public import CoreLean.ParamFieldT

@[expose] public section

/-!
# `prop:parameter-field`(vi): the remainder of the constraint is covariant on a ball

If the remainder at a row is holomorphic in the forms `A` with `a_c‖A(e)‖ ≤ r` on the support of the row, at `V` and at
`V^u` (`retainedTripleSet_row_joint`), then on the star-convex set `a_c‖A(e)‖ < r/16` both sides of the covariance are
holomorphic (`‖Ad_u‖ ≤ 16`), and the identity theorem with `tripleSetRemainder_gauge` gives the covariance there; for
`L u[A] < r/16` the forms lie in this set at every row (`constraintSize_le_on_support`): `tripleSetRemainder_gauge_small`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- **The remainder of the constraint is covariant on the forms with `L u[A] < r/16`.** -/
theorem tripleSetRemainder_gauge_small (Z : Set Torus) (V : Config N (SequenceAverages.N0 S))
    {u : Site (SequenceAverages.N0 S) → GLN} (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k V c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    {r : ℝ}
    (hJ : ∀ (W : Config N (SequenceAverages.N0 S)), (W = V ∨ W = V.gauge u) →
      ∀ (b : retainedTripleSetRows (S := S) Z) (A : Forms),
        (∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ ≤ r) →
        AnalyticAt ℂ (fun A => retainedTripleSetRemainder Z W A b) A)
    (A : Forms) (hA : (S.L : ℝ) * u[A] < r / 16) :
    retainedTripleSetRemainder Z (V.gauge u) (AdF1 u A) = rowAd Z u (retainedTripleSetRemainder Z V A) := by
  funext b
  let Ω : Set Forms := {A | ∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ < r / 16}
  have hac := b.val.ac_pos
  have hΩ : StarConvex ℝ 0 Ω := by
    intro y hy a c ha hc hac1 e he
    have h1 : ‖(a • (0 : Forms) + c • y) e.2 e.1‖ ≤ ‖y e.2 e.1‖ := by
      simp only [smul_zero, zero_add, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      have hc1 : c ≤ 1 := by linarith only [ha, hac1]
      calc c * ‖y e.2 e.1‖ ≤ 1 * ‖y e.2 e.1‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ = ‖y e.2 e.1‖ := one_mul _
    exact (mul_le_mul_of_nonneg_left h1 hac.le).trans_lt (hy e he)
  have h0 : (0 : Forms) ∈ Ω := by
    intro e _
    have hr : 0 ≤ (S.L : ℝ) * u[A] :=
      mul_nonneg (Nat.cast_nonneg _) (landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-1) A)
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    linarith only [hr, hA]
  have hu0 : 0 ≤ (S.L : ℝ) * u[A] :=
    mul_nonneg (Nat.cast_nonneg _) (landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-1) A)
  have hr0 : 0 < r := by linarith only [hu0, hA]
  have hR : AnalyticOnNhd ℂ (fun A => retainedTripleSetRemainder Z V A b) Ω := by
    intro A' hA'
    exact hJ V (Or.inl rfl) b A' fun e he => (hA' e he).le.trans (by linarith only [hr0])
  have hR' : AnalyticOnNhd ℂ (fun A => retainedTripleSetRemainder Z (V.gauge u) (AdF1 u A) b) Ω := by
    intro A' hA'
    have h := hJ (V.gauge u) (Or.inr rfl) b (AdF1 u A') fun e he => by
      have h1 : ‖Ad (u e.1) (A' e.2 e.1)‖ ≤ 16 * ‖A' e.2 e.1‖ := h16 _ _
      have h2 := hA' e he
      show b.val.ac * ‖Ad (u e.1) (A' e.2 e.1)‖ ≤ r
      calc b.val.ac * ‖Ad (u e.1) (A' e.2 e.1)‖ ≤ b.val.ac * (16 * ‖A' e.2 e.1‖) :=
            mul_le_mul_of_nonneg_left h1 hac.le
        _ = 16 * (b.val.ac * ‖A' e.2 e.1‖) := by ring
        _ ≤ r := by linarith only [h2]
    exact h.comp_of_eq ((RelativeAverage.AdFL u).analyticAt A') rfl
  have hAΩ : A ∈ Ω := fun e he => (constraintSize_le_on_support hRM A b.val e he).trans_lt hA
  exact tripleSetRemainder_gauge Z V u hn b (hQ b).1 (hQ b).2 (StarConvex.isPathConnected hΩ h0).isConnected.isPreconnected h0 hR hR' A hAΩ

end WalkFamilies
end CoreLean
