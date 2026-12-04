import CoreLean.RetainedLandauDivergenceBounds
import CoreLean.PairDirichletGaugeProjection

/-! Compression of general matrix-valued divergence sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete CompressedInverse SFBounds
  BlockFormDirichlet SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The full Lie projection commutes with each transported difference.
/-- The retained inverse absorbs the Lie projection on each component
of its tensor divergence source. -/
theorem retained_landau_cinv_divergence_compress {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site (SequenceAverages.N0 S))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified) (T : Module.End ℂ Forms) (b : Bool) (k : Tensor) :
    let F := cinv (piF1 hG D) T
    F (physicalVectorDivergence b (aC S) V (fun κ => piF1 hG Set.univ (k κ))) =
      F (physicalVectorDivergence b (aC S) V k) := by
  intro F
  let P : Module.End ℂ Forms := piF1 hG Set.univ
  let π : Mat →ₗ[ℂ] Mat := ⟨⟨piProj hG, proj_add hG⟩, proj_smul hG⟩
  have hAd (W : Matˣ) (hW : W ∈ G.complexified) (X : Mat) :
      π (Ad W X) = Ad W (π X) := proj_Ad hG hW X
  have hComm : P (physicalVectorDivergence b (aC S) V k) =
      physicalVectorDivergence b (aC S) V (fun κ => P (k κ)) := by
    funext i x
    change piF1 hG Set.univ (physicalVectorDivergence b (aC S) V k) i x = _
    rw [piF1_univ_apply S hG, physicalVectorDivergence_apply, physicalVectorDivergence_apply]
    change π (∑ κ, signedDiff b (aC S) V κ (k κ i) x) = ∑ κ, signedDiff b (aC S) V κ (P (k κ) i) x
    rw [map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hπ (z : Site (SequenceAverages.N0 S)) : P (k κ) i z = π (k κ i z) := piF1_univ_apply S hG _ _ _
    cases b
    · simp only [signedDiff, Bool.false_eq_true, ite_false, Dbw, Config.val, hπ,
        map_smul, map_sub, hAd _ (G.complexified.inv_mem (hV _ _))]
    · simp only [signedDiff, ite_true, Dfw, Config.val, hπ, map_smul, map_sub, hAd _ (hV _ _)]
  rw [← hComm]
  let f := physicalVectorDivergence b (aC S) V k
  change F (P f) = F f
  calc
    _ = F (piF1 hG D (P f)) := (cinv_P (T := T) (piF1_idem hG D) _).symm
    _ = F (piF1 hG D f) := congrArg F (piF1_D_univ hG D f)
    _ = _ := cinv_P (T := T) (piF1_idem hG D) f

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
-- Any determining block meeting the input support has at most one larger scale.
/-- The enlarged-block source contributes its input spacing to the given
integer power in the corresponding fine weight. -/
theorem retained_landau_enlarged_source_weight (p : Bp S) (k : Forms) (m : ℕ) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hRM : (S.L : ℝ) ≤ RM)
    (hK : ∀ i z, ‖k i z‖ ≤ M)
    (hSupp : ∀ i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → k i z = 0) :
    let C := (S.L : ℝ)^m * Real.exp (ρ * (4 * S.L + 2))
    ∀ y : Bp S, ∀ i z, z ∈ block[y] →
      Real.exp (ρ * dB S y p) * ‖k i z‖ ≤ (spacing[y]^m)⁻¹ * (C * spacing[p]^m * M) := by
  intro C y i z hz
  have hs (y : Bp S) : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hL₀ : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
  by_cases hNear : (Blocks.dinf z p.1 : ℝ) < aB S p
  · have hSc := (S.tilde_scale hRM (by exact hNear)).2
    have hDist := S.tilde_dist hRM (by exact hNear)
    have hEq : bc S.toDomSeq z = y.1 := bc_of_mem_blk S.toDomSeq y.2 hz
    have hzy : S.dF y.1 z ≤ 2 := by
      rw [← hEq, S.dF_comm]
      exact dF_bc_le S z
    have hDecay : dB S y p ≤ 4 * S.L + 2 := by
      change S.dF y.1 p.1 ≤ _
      rw [S.dF_comm p.1 z] at hDist
      linarith only [S.dF_triangle y.1 z p.1, hzy, hDist]
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hScale : spacing[y] ≤ (S.L : ℝ) * spacing[p] := by
      have hSc' : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 1 := by
        rw [← hEq, sc_bc]
        exact hSc
      calc
        _ ≤ a0 S * (S.L : ℝ)^(S.toDomSeq.sc p.1 + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hSc') (a0_pos S).le
        _ = _ := by rw [aB, pow_succ]; ring
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDecay hρ)
    apply (le_inv_mul_iff₀ (pow_pos (hs y) m)).2
    calc
      _ = (spacing[y]^m * Real.exp (ρ * dB S y p)) * ‖k i z‖ := by ring
      _ ≤ (((S.L : ℝ) * spacing[p])^m * Real.exp (ρ * (4 * S.L + 2))) * M :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hs y).le hScale m) hExp (Real.exp_pos _).le
          (pow_nonneg (mul_nonneg hL₀ (hs p).le) _)) (hK i z) (norm_nonneg _)
          (mul_nonneg (pow_nonneg (mul_nonneg hL₀ (hs p).le) _) (Real.exp_pos _).le)
      _ = _ := by dsimp only [C]; rw [mul_pow]; ring
  · rw [hSupp i z (le_of_not_gt hNear), norm_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hs y).le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL₀ _) (Real.exp_pos _).le) (pow_nonneg (hs p).le _)) hM)

/-- An enlarged-block tensor source has the weighted order-minus-two
bound needed by the rough correction. -/
theorem retained_landau_rough_tensor_source_weight (p : Bp S) (k : Tensor) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hRM : (S.L : ℝ) ≤ RM)
    (hK : ∀ ν i z, ‖k ν i z‖ ≤ M)
    (hSupp : ∀ ν i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → k ν i z = 0) :
    let C := (S.L : ℝ)^2 * Real.exp (ρ * (4 * S.L + 2))
    ∀ y : Bp S, ∀ ν i z, z ∈ block[y] →
      Real.exp (ρ * dB S y p) * ‖k ν i z‖ ≤ spacing[y]^(-2 : ℝ) * (C * spacing[p]^2 * M) := by
  intro C y ν i z hz
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  exact retained_landau_enlarged_source_weight p (k ν) 2 hρ hM hRM (hK ν) (hSupp ν) y i z hz

/-- The projection used for divergence inputs preserves support, and its
matrix norm costs at most the square root of the matrix size. -/
theorem retained_landau_project_tensor_bounds {G : GaugeGroup N} (hG : G.LieInput)
    (p : Bp S) (k : Tensor) {M : ℝ} (hK : ∀ ν i z, ‖k ν i z‖ ≤ M)
    (hSupp : ∀ ν i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → k ν i z = 0) :
    let k' := fun ν => piF1 hG Set.univ (k ν)
    (∀ ν i z, k' ν i z ∈ G.lieC) ∧
      (∀ ν i z, ‖k' ν i z‖ ≤ Real.sqrt N * M) ∧
      (∀ ν i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → k' ν i z = 0) := by
  intro k'
  refine ⟨fun ν => QLieC.piF1_mem hG _ (k ν), ?_, ?_⟩
  · intro ν i z
    change ‖piF1 hG Set.univ (k ν) i z‖ ≤ _
    rw [piF1_univ_apply]
    exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left (hK ν i z) (Real.sqrt_nonneg _))
  · intro ν i z hz
    change piF1 hG Set.univ (k ν) i z = 0
    rw [piF1_univ_apply, hSupp ν i z hz]
    let π : Mat →ₗ[ℂ] Mat := ⟨⟨piProj hG, proj_add hG⟩, proj_smul hG⟩
    exact map_zero π

end

end CoreLean.WalkLocal
