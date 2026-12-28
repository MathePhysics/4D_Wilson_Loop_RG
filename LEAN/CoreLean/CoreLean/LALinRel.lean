module

public import CoreLean.OldFamily
public import CoreLean.CubeNear3
public import CoreLean.LAConstituents

@[expose] public section

/-! # The linearity of the constituents in the old terms

BALABAN_CORE.tex, proof of `thm:collected-step`: "`𝐕_p` and `𝐕_b` are linear in the family and in the coefficients". The
functions `𝖪_𝔠` of the constituents contain derivatives and integrals of the terms, so that a linear relation between
families passes to them only at the fields at which the terms are holomorphic. `LinRel` states this at one field: every
linear relation `Σ_i c_i(E_i, β_i) = 0` between finitely many families of terms with the constants of the class gives
`Σ_i c_iK(E_i, β_i) = 0`.

* `LinRel`, `LinRel.zero`, `KAction_linRel`.
* `boxInt_linRel`: a linear relation between functions which are holomorphic along the data of a box integral holds for
  the box integrals (`boxInt_intervalIntegrable`). -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **Every linear relation between families of old terms holds for `K`** (see the module documentation). -/
def LinRel {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {α₀ α₁ : ℝ} (𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁) (E₀ κ : ℝ)
    (K : (ℕ → TermFamily (N := N) S) → (ℕ → ℝ) → ℂ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (c : ι → ℂ) (Ef : ι → ℕ → TermFamily (N := N) S) (βf : ι → ℕ → ℝ)
    (Tf : ι → ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ i j, Ef i j = (Tf i j).E) → (∀ i j, (Tf i j).dom = 𝔡 j) →
    (∀ j X q z, ∑ i ∈ s, c i * Ef i j X q z = 0) → (∀ j, ∑ i ∈ s, c i * (βf i j : ℂ) = 0) →
      ∑ i ∈ s, c i * K (Ef i) (βf i) = 0

theorem LinRel.zero {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {α₀ α₁ : ℝ} {𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁} {E₀ κ : ℝ}
    {K : (ℕ → TermFamily (N := N) S) → (ℕ → ℝ) → ℂ} (h : ∀ E β, K E β = 0) : LinRel 𝔡 E₀ κ K :=
  fun ⦃_⦄ s c Ef βf _ _ _ _ _ => Finset.sum_eq_zero fun i _ => by rw [h, mul_zero]

/-- A linear relation passes to sums of the shape of the potentials. -/
theorem sum_linRel {ι κ κ' : Type*} (s : Finset ι) (c : ι → ℂ) (hc : ∑ x ∈ s, c x = 0) (a : ℂ) (I : Finset κ) (J : Finset κ')
    (m : κ' → Finset κ) (u : ι → κ → ℂ) (w : ι → κ' → κ → ℂ) (hu : ∀ i ∈ I, ∑ x ∈ s, c x * u x i = 0)
    (hw : ∀ y ∈ J, ∀ i ∈ m y, ∑ x ∈ s, c x * w x y i = 0) :
    ∑ x ∈ s, c x * (a + (∑ i ∈ I, u x i + ∑ y ∈ J, ∑ i ∈ m y, w x y i)) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, hc, zero_mul, zero_add, Finset.sum_comm, Finset.sum_eq_zero hu, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (hw y hy)

/-- **The constituents of the second kind are linear in the coefficients.** -/
theorem KAction_linRel {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {α₀ α₁ : ℝ} {𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁} {E₀ κ : ℝ}
    {n : ℕ} (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 S)) (i : GIdx S n)
    (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) :
    LinRel 𝔡 E₀ κ (fun _ β' => KAction (β' j) φ j z i U H) := fun ⦃_⦄ s c Ef βf _ _ _ _ hβ => by
  unfold KAction
  rw [Finset.sum_congr rfl fun i _ => (mul_assoc (c i) _ _).symm, ← Finset.sum_mul,
    Finset.sum_congr rfl fun i _ => mul_neg (c i) (βf i j : ℂ), Finset.sum_neg_distrib, hβ j, neg_zero, zero_mul]

/-- **A linear relation between box functions holds for the box integrals.** -/
theorem boxInt_linRel {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    (h₀ A₀ δA₀ : Form1 N (SequenceAverages.N0 S))
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      boxB Q Z j hj p.1 p.2) (h₀, (t : ℂ) • A₀))
    (hF : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (F i) (projL hG (boxB Q Z j hj h₀ ((t : ℂ) • A₀))))
    (hrel : ∀ B, ∑ i ∈ s, c i * F i B = 0) : ∑ i ∈ s, c i * boxInt Q Z hj (F i) h₀ A₀ δA₀ = 0 := by
  unfold boxInt
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i _ => (boxInt_intervalIntegrable Q Z hj (F i) h₀ A₀ δA₀ hΦ (hF i)).const_mul (c i)]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at ht
  -- the derivative of the zero function
  have hd := HasFDerivAt.fun_sum fun i (_ : i ∈ s) => (hF i t ht).differentiableAt.hasFDerivAt.const_mul (c i)
  have h0 := hd.unique ((hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq (Eventually.of_forall hrel))
  have h1 := congrArg (fun L => L (projL hG (fderiv ℂ (boxB Q Z j hj h₀) ((t : ℂ) • A₀) δA₀))) h0
  simpa only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] using h1

end RetainedSmallField
end CoreLean
