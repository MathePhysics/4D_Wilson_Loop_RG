module

public import CoreLean.WalkVectorDirichletBackwardSeries
public import CoreLean.WalkVectorDirichletGradientNorm

@[expose] public section

/-! Absolute convergence in the weighted backward-derivative norm. -/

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
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2400000 in
-- Compare weights at the two ends of the bond.
/-- Absolute convergence in the weighted backward first-difference
norm, with the loss from transporting the forward difference. -/
theorem vector_Dbw_weighted_series_norm (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlink : ∀ κ z (Z : Mat), ‖Ad (U κ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {Bv Bg ρ C τ σ c cR b : ℝ}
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
    let Dκ := vectorDbw (a : ℂ) U κ
    let w (x : Fine) := Real.exp (σ * S.dF (bc S.toDomSeq x) p.1) / (a * (S.L : ℝ) ^ S.toDomSeq.sc x)
    let term (n : ℕ) : Forms := fun i x => (w x : ℂ) • Dκ (G₀ ((R ^ n) J)) i x
    (∀ n : ℕ, ‖term n‖ ≤ 96 * (S.L : ℝ) * Real.exp (5 * σ) * vectorCutoffGradientConstant S N Bv Bg ρ C * c * m * (b * cR) ^ n) ∧
      Summable (fun n : ℕ => ‖term n‖) := by
  classical
  dsimp only
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let G₀ := WalkIdentities.G0 H F
  let u (x : Fine) := (S.L : ℝ) ^ S.toDomSeq.sc x
  let t (x : Fine) := σ * S.dF (bc S.toDomSeq x) p.1
  let w (x : Fine) := Real.exp (t x) / (a * u x)
  let df := vectorDfw (a : ℂ) U κ
  let db := vectorDbw (a : ℂ) U κ
  let Tf (n : ℕ) : Forms := fun i x => (w x : ℂ) • df (G₀ ((R ^ n) J)) i x
  let Tb (n : ℕ) : Forms := fun i x => (w x : ℂ) • db (G₀ ((R ^ n) J)) i x
  let B := 48 * vectorCutoffGradientConstant S N Bv Bg ρ C * c * m
  let K := 2 * (S.L : ℝ) * Real.exp (5 * σ)
  let r := b * cR
  obtain ⟨hf, hsumf⟩ := vector_Dfw_weighted_series_norm hG hM hR hme heM hD U hM3
    hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR R hRemainder p J hm hJ κ
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL₁
  have hu (x : Fine) : 0 < u x := pow_pos hL₀ _
  have hw (x : Fine) : 0 ≤ w x := div_nonneg (Real.exp_pos _).le (mul_pos ha (hu x)).le
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRM₁ : 1 ≤ S.R * S.L ^ S.mM :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one S.one_le_R))
      (pow_ne_zero _ S.Lpos.ne'))
  have hShift (x : Fine) : w x ≤ (S.L : ℝ) * Real.exp (5 * σ) * w (x - unit _ κ) := by
    let z := x - unit _ κ
    have hsc := (S.sc_sub_le hRM₁ z κ).1
    rw [show z + unit _ κ = x from sub_add_cancel _ _] at hsc
    have hScale : u z ≤ u x * S.L := by
      dsimp only [u]
      rw [← pow_succ]
      exact pow_le_pow_right₀ hL₁ hsc
    have hdist : S.dF (bc S.toDomSeq x) p.1 ≤ 5 + S.dF (bc S.toDomSeq z) p.1 := by
      have h₁ := dF_bc_le (S := S) x
      rw [S.dF_comm] at h₁
      have h₂ : S.dF x z ≤ 1 := (dF_nbr_le hRM x κ).2
      have h₃ := dF_bc_le (S := S) z
      have h₄ := S.dF_triangle (bc S.toDomSeq x) x p.1
      have h₅ := S.dF_triangle x z p.1
      have h₆ := S.dF_triangle z (bc S.toDomSeq z) p.1
      linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
    have hExp : Real.exp (t x) ≤ Real.exp (5 * σ) * Real.exp (t z) := by
      dsimp only [t]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hσ])
    have hden : (a * u x)⁻¹ ≤ S.L * (a * u z)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (mul_pos ha (hu x)) (mul_pos ha (hu z))).2
      simp only [one_mul]
      exact (mul_le_mul_of_nonneg_left hScale ha.le).trans_eq (by ring)
    change w x ≤ (S.L : ℝ) * Real.exp (5 * σ) * w z
    simp only [w, div_eq_mul_inv]
    exact (mul_le_mul hExp hden (by positivity) (by positivity)).trans_eq (by ring)
  have hNorm (n : ℕ) : ‖Tb n‖ ≤ K * ‖Tf n‖ := by
    have hn : 0 ≤ K * ‖Tf n‖ := mul_nonneg hK (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro x
    let z := x - unit _ κ
    let v := G₀ ((R ^ n) J)
    change ‖(w x : ℂ) • db v i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
    have hd : ‖db v i x‖ ≤ 2 * ‖df v i z‖ := by
      dsimp only [db, df]
      rw [vectorDbw_apply, vectorDfw_apply, Dbw_eq_Dfw_a S, norm_neg]
      exact hlink κ z _
    have hcoord : ‖Tf n i z‖ ≤ ‖Tf n‖ :=
      (norm_le_pi_norm (Tf n i) z).trans (norm_le_pi_norm (Tf n) i)
    refine (mul_le_mul (hShift x) hd (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = K * ‖Tf n i z‖ := by
        change _ = K * ‖(w z : ℂ) • df v i z‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw z)]
        dsimp only [K]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoord hK
  constructor
  · intro n
    exact ((hNorm n).trans (mul_le_mul_of_nonneg_left (hf n) hK)).trans_eq
      (by dsimp only [K, B, r]; ring)
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm (hsumf.mul_left K)

end WalkLocal
end CoreLean
