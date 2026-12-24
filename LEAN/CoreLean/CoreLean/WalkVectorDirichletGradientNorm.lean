module

public import CoreLean.WalkVectorDirichletGradientSeries

@[expose] public section

/-! Absolute convergence in a weighted norm for the first derivative. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 2700000 in
-- Cancel the exponential and the local spacing before taking the supremum.
/-- The forward differentiated series converges absolutely in the
weighted supremum norm with one power of the physical block spacing. -/
theorem vector_Dfw_weighted_series_norm (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR < 1)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (R : Op)
    (hRemainder : ∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (κ : Fin 4) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    let Dκ := vectorDfw (a : ℂ) U κ
    let w (x : Fine) := Real.exp (σ * S.dF (bc S.toDomSeq x) p.1) / (a * (S.L : ℝ) ^ S.toDomSeq.sc x)
    let term (n : ℕ) : Forms := fun i x => (w x : ℂ) • Dκ (G₀ ((R ^ n) J)) i x
    (∀ n : ℕ, ‖term n‖ ≤ 48 * vectorCutoffGradientConstant S N Bv Bg ρ C * c * m * (b * cR) ^ n) ∧
      Summable (fun n : ℕ => ‖term n‖) := by
  classical
  dsimp only
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let G₀ := WalkIdentities.G0 H F
  let Dκ := vectorDfw (a : ℂ) U κ
  let u (x : Fine) := (S.L : ℝ) ^ S.toDomSeq.sc x
  let t (x : Fine) := σ * S.dF (bc S.toDomSeq x) p.1
  let w (x : Fine) := Real.exp (t x) / (a * u x)
  let term (n : ℕ) : Forms := fun i x => (w x : ℂ) • Dκ (G₀ ((R ^ n) J)) i x
  let B := 48 * vectorCutoffGradientConstant S N Bv Bg ρ C
  let r := b * cR
  have hr : 0 ≤ r := mul_nonneg hb hcR
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum p)
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hU (x : Fine) : 0 < u x := pow_pos hL _
  have hB : 0 ≤ B := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    dsimp only [B, vectorCutoffGradientConstant]
    positivity
  have hpowers (n : ℕ) (j : Fin 4) (z : Fine) :
      ‖(R ^ n) J j z‖ ≤ (r ^ n * m) * Real.exp (-(t z)) := by
    induction n generalizing j z with
    | zero => simpa only [pow_zero, one_mul, one_apply_eq_self, t] using hJ j z
    | succ n ih =>
      have h := vector_operator_weighted_profile S R hb hτ hσ hστ hsumR hRemainder
        p ((R ^ n) J) (mul_nonneg (pow_nonneg hr _) hm) ih j z
      rw [pow_succ', mul_apply_eq_comp]
      exact h.trans_eq (by change r * (r ^ n * m) * Real.exp (-(t z)) = _; ring)
  have hterm (n : ℕ) : ‖term n‖ ≤ B * c * m * r ^ n := by
    have hbnd : 0 ≤ B * c * m * r ^ n := by positivity
    apply (pi_norm_le_iff_of_nonneg hbnd).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hbnd).2
    intro x
    have h := vector_dirichlet_first_approx_Dfw_weighted hG hM hR hme heM hD U hM3
      hBv hBg hρ hC hLip hKernel hσ hσρ hsum p ((R ^ n) J)
      (mul_nonneg (pow_nonneg hr _) hm) (hpowers n) i κ x
    have hw : 0 ≤ w x := div_nonneg (Real.exp_pos _).le (mul_pos ha (hU x)).le
    change ‖(w x : ℂ) • Dκ (G₀ ((R ^ n) J)) i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
    change w x * (B * a * u x * c * Real.exp (-(t x)) * (r ^ n * m)) = _
    dsimp only [w]
    have he : Real.exp (t x) * Real.exp (-(t x)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hz := ne_of_gt (mul_pos ha (hU x))
    calc
      _ = (Real.exp (t x) * Real.exp (-(t x))) * (B * c * m * r ^ n) := by
        field_simp [ha.ne', (hU x).ne'] <;> ring
      _ = _ := by rw [he, one_mul]
  exact ⟨hterm, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    ((summable_geometric_of_lt_one hr hsmall).mul_left (B * c * m))⟩

end WalkLocal
end CoreLean
