import CoreLean.WalkVectorDirichletSecondFactorL2
import CoreLean.WalkUnitsL2WDDr

/-! Uniform summation over the cubes meeting a two-bond output stencil. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds SmallFieldBlocks WalkBridge

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

set_option maxHeartbeats 1700000 in
/-- At most 48 walk cubes can contribute to the second output difference on a block. -/
theorem card_ptsB2_le (hM3 : 3 ≤ S.mM) (y : Bp S) :
    (Finset.univ.filter fun q => y ∈ ptsB2 hM hR q).card ≤ 48 := by
  classical
  let T := WalkBridge.toScales S hM hR
  let j := S.toDomSeq.sc y.1
  let I := (Finset.univ : Finset (Fin (T.k + 1))).filter fun (i : Fin (T.k + 1)) => (i : ℕ) ≤ j + 1 ∧ j ≤ (i : ℕ) + 1
  let F (i : Fin (T.k + 1)) := Fintype.piFinset fun μ =>
    Finset.univ.filter fun m : ZMod (T.P i) =>
      |rep T.hℓ (WalkBridge.lift S y.1 μ - corner (T.s i) m)| < T.s i
  have hsub : (Finset.univ.filter fun q => y ∈ ptsB2 hM hR q) ⊆ I.sigma F := by
    intro q hq
    have hyQ := (mem_ptsB2 hM hR).mp (Finset.mem_filter.mp hq).2
    have hIn := InD_of_ptsQ2 hM hR hyQ
    obtain ⟨hlo, hhi⟩ := ptsQ2_scale hM hR hIn hM3 hyQ
    obtain ⟨-, x, hx, x', hstep, hne⟩ := Finset.mem_filter.mp hyQ
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro μ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hφ : T.φ q (WalkBridge.lift S x') ≠ 0 := by
      intro hz
      apply hne
      show (WalkBridge.toDomains S hM hR).hpu q (WalkBridge.lift S x') = 0
      unfold Domains.hpu
      rw [ite_eq_left hIn]
      exact div_eq_zero_iff.mpr (Or.inl hz)
    have hClose := T.dT_lt_of_φ_ne hφ
    have hhalf : (Blocks.dinf x y.1 : ℝ) ≤ Blocks.half S.L j := by
      have hh := dinf_le_half S (mem_blk_bc S x)
      rw [hx] at hh
      change Blocks.dinf x y.1 ≤ Blocks.half S.L j at hh
      exact_mod_cast hh
    have hHalf : (2 * Blocks.half S.L j + 1 : ℝ) = (S.L : ℝ) ^ j := by
      exact_mod_cast Blocks.two_half_add_one S.L_odd j
    have hdx : (Blocks.dinf y.1 x' : ℝ) ≤ Blocks.half S.L j + 2 := by
      have ht := Blocks.dinf_triangle y.1 x x'
      rw [Blocks.dinf_comm y.1 x, Blocks.dinf_comm x x'] at ht
      have hCast : (Blocks.dinf y.1 x' : ℝ) ≤ Blocks.dinf x y.1 + Blocks.dinf x' x := by exact_mod_cast ht
      have hStep : (Blocks.dinf x' x : ℝ) ≤ 2 := by exact_mod_cast hstep
      linarith only [hCast, hStep, hhalf]
    let Q := (S.L : ℝ) ^ (q.1 : ℕ)
    let M := (S.L : ℝ) ^ S.mM
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
    have hLQ : 3 ≤ (S.L : ℝ) * Q := by nlinarith only [hL, hQ, mul_nonneg (show 0 ≤ (S.L : ℝ) by linarith) (show 0 ≤ Q - 1 by linarith)]
    have hPow : (S.L : ℝ) ^ j ≤ S.L * Q :=
      (pow_le_pow_right₀ (by linarith) hhi).trans_eq (by dsimp only [Q]; rw [pow_succ, mul_comm])
    have hM9 : 9 * (S.L : ℝ) ≤ M := by
      have h3 : (S.L : ℝ) ^ 3 ≤ M := pow_le_pow_right₀ (by linarith) hM3
      have h9 := mul_le_mul hL hL (by norm_num) (by linarith : (0 : ℝ) ≤ S.L)
      nlinarith only [h3, mul_le_mul_of_nonneg_left h9 (show 0 ≤ (S.L : ℝ) by linarith)]
    have hs : T.s q.1 = M * Q * eta S.L S.k := by
      show sM S q.1 = _
      dsimp only [sM, sp, M, Q]
      push_cast
      ring
    have hη := eta_pos (k := S.k) S.Lpos
    have hOne : dT T.hℓ (WalkBridge.lift S y.1) (WalkBridge.lift S x') < T.s q.1 / 3 := by
      rw [dT_lift, hs]
      have hA : (Blocks.dinf y.1 x' : ℝ) ≤ (S.L : ℝ) * Q := by
        linarith only [hdx, hHalf, hPow, hLQ]
      have hB := mul_le_mul_of_nonneg_right hM9 (show 0 ≤ Q by linarith)
      have hBound : (Blocks.dinf y.1 x' : ℝ) < M * Q / 3 := by
        nlinarith only [hA, hB, hLQ]
      exact (mul_lt_mul_of_pos_right hBound hη).trans_eq (by ring)
    have ht := dT_triangle T.hℓ (WalkBridge.lift S y.1) (WalkBridge.lift S x') (cen (T.s q.1) q.2)
    have hcoord := le_dT T.hℓ (WalkBridge.lift S y.1) (cen (T.s q.1) q.2) μ
    show |rep T.hℓ (WalkBridge.lift S y.1 μ - cen (T.s q.1) q.2 μ)| < T.s q.1
    linarith only [ht, hcoord, hOne, hClose]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  have hF (i : Fin (T.k + 1)) : (F i).card ≤ 16 := by
    dsimp only [F]
    rw [Fintype.card_piFinset]
    have : NeZero (T.P i) := ⟨by have := T.hP2 i; omega⟩
    calc
      _ ≤ ∏ _μ : Fin 4, 2 := Finset.prod_le_prod' fun μ _ =>
        card_near_le T.hℓ (T.hP' i) (T.s_pos i) _
      _ = 16 := by simp
  have hI : I.card ≤ 3 := by
    have hc : I.card ≤ (Finset.Icc (j - 1) (j + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    rw [Nat.card_Icc] at hc
    omega
  calc
    ∑ i ∈ I, (F i).card ≤ ∑ _i ∈ I, 16 := Finset.sum_le_sum fun i _ => hF i
    _ = I.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 48 := by omega

open VecUnits

variable {N : ℕ} [NeZero N]
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 2300000 in
/-- Two signed output differences of the first retained vector Green
approximation have an exponentially decaying order-zero block bound. -/
theorem vector_dirichlet_first_approx_signed_second_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) (b c : Bool) {C₁ C₂ ρ ρ₂ σ C B₂ γ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hσ : 0 ≤ σ) (hσ₂ : σ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P b ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorGradientL2Kernel T U P c ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorSignedSecondL2Kernel T U P b c ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorSignedDiff b (s : ℂ) U κ (vectorSignedDiff c (s : ℂ) U ν (WalkIdentities.G0 H F J)))) ≤
      48 * (K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J) := by
  classical
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let s := SequenceAverages.a0 S
  let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
  let W := K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let D := vectorSignedDiff b (s : ℂ) U κ * vectorSignedDiff c (s : ℂ) U ν
  let Y := (↑(block(y.1)) : Set Fine)
  have hW : 0 ≤ W := by have := n2_nonneg J; dsimp only [W, K, k, j]; positivity
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) :
      n2 (restr Y (D ((H q * F q * H q) J))) ≤ if y ∈ ptsB2 hM hR q then W else 0 :=
    vector_dirichlet_factor_signed_second_l2_original hM hR hme heM hD hG U hM3 q b c hC₁ hC₂ hLip hDiff
      hσ hσ₂ hC hB₂ hγ (hKernel q) y p κ ν J hJ
  have hSplit : restr Y (D (WalkIdentities.G0 H F J)) =
      ∑ q, restr Y (D ((H q * F q * H q) J)) := by
    rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr Y (D (WalkIdentities.G0 H F J))) ≤ 48 * W
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => hTerm q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB2 hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB2_le hM hR hM3 y
  exact mul_le_mul_of_nonneg_right hc hW

set_option maxHeartbeats 2300000 in
/-- The second forward output difference of the first retained vector Green
approximation has an exponentially decaying order-zero block bound. -/
theorem vector_dirichlet_first_approx_Dfw_Dfw_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {C₁ C₂ ρ ρ₂ σ C B₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hσ : 0 ≤ σ) (hσ₂ : σ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧ ClippedVectorSecondL2Kernel T U P ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * (k * S.L) + j * (S.L : ℝ) ^ 2)
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorDfw (s : ℂ) U κ (vectorDfw (s : ℂ) U ν (WalkIdentities.G0 H F J)))) ≤
      48 * (K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J) := by
  have hAll (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorSignedSecondL2Kernel T U P true true ρ₂ B₂ := by
    obtain ⟨hRate, hVal, hSecond⟩ := hKernel q hq
    have hRow := clipped_vector_forward_gradient_row _ _ hVal
    exact ⟨hRate, hVal, by simpa only [mul_one] using hRow, by simpa only [mul_one] using hRow, hSecond⟩
  simpa only [vectorSignedDiff, ite_true, mul_one] using
    (vector_dirichlet_first_approx_signed_second_l2 hM hR hme heM hD hG U hM3 true true (γ := 1)
      hC₁ hC₂ hLip hDiff hσ hσ₂ hC hB₂ zero_le_one hAll y p κ ν J hJ)

end WalkLocal
end CoreLean

