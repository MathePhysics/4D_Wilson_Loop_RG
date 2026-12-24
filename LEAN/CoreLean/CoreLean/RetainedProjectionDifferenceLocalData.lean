module

public import CoreLean.RetainedProjectionDifferenceLocal
public import CoreLean.WalkBlockDirichletMiddle

@[expose] public section

/-! Recover the local projection inputs from the small-field completion. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)

/-- The physical row bound on the block inverse is the middle
kernel bound with the right volume weight cancelled. -/
theorem retained_projection_local_inverse_kernel
    (U : Config N (SequenceAverages.N0 S)) (Ω : Set (Tor (ellT S.L S.mT)))
    {δ Bsf : ℝ} (hK : RetainedProjectionKernelClaims hG U Ω δ Bsf) :
    BB (fun y => spacing[y]) (dB S) (blockSiteInverse hG S (S.ef ⁻¹' Ω) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ Bsf (-4) δ := by
  classical
  let D := S.ef ⁻¹' Ω
  let C := blockSiteInverse hG S D U
  have hEntry (y p : Bp S) (_ : p ∈ Finset.univ) (Z : Mat) :
      ‖C (Pi.single p.1 Z) y.1‖ ≤
        (a^(-4 : ℤ) * Bsf) * aB S y^(-4 : ℤ) * (Real.exp (-(δ * dB S y p)) * ‖Z‖) := by
    have hp : 0 < spacing[p]^(-4 : ℤ) :=
      zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)) _
    have h := hK.1 y p Z
    rw [projectionMiddleKernel_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h
    refine (mul_le_mul_iff_right₀ hp).mp ?_
    refine h.trans_eq ?_
    rw [mul_zpow]
    ring
  have h := block_data_BBon_of_single hG D C (blockSiteInverse_corner hG S D U) Finset.univ hEntry
  intro f y
  have hf : ∀ z : Bp S, z ∉ Finset.univ → nrmD S f z = 0 := fun z hz => (hz (Finset.mem_univ z)).elim
  refine ⟨(h f hf y).1, fun hy => ((h f hf y).2 hy).trans_eq ?_⟩
  rw [mul_zpow]
  ring

/-- Agreement of the field and the scalar average transfers both
local factors and the block inverse to the actual retained operator. -/
theorem retained_projection_local_data_of_completion
    (U U₀ V : Config N (SequenceAverages.N0 S)) (Ω : Set (Tor (ellT S.L S.mT)))
    {δ β ε Bsf Bβ B'₀ B'β : ℝ} (hB : 0 ≤ Bsf)
    (hScalar : ScalarPhysicalPropagatorClaims hG Ω U₀ V δ β ε Bsf Bβ B'₀ B'β)
    (hMiddle : RetainedProjectionKernelClaims hG V Ω δ Bsf)
    (hUnit : RetainedPropagatorInvertible hG Ω V)
    (hAgree : ∀ μ z, z ∈ nearD S (S.ef ⁻¹' Ω) → U μ z = V μ z)
    (hQ : Qpseq S (fun _ => True) logM U = Qpseq S (fun _ => True) logM V) :
    let D := S.ef ⁻¹' Ω
    let F := Gp S hG (fun _ => True) logM U 1 D
    let C := blockSiteInverse hG S D U
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) logM U)
      (QpseqStar S (fun _ => True) logM U))) ∧
    RetainedProjectionScalarFactors G U F Bsf δ ∧
    BB (fun y => spacing[y]) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ Bsf (-4) δ := by
  intro D F C
  have h := Mop_local hG hAgree hQ 1
  refine ⟨?_, retained_projection_local_scalar_factors hG U U₀ V hB hScalar hAgree
    (Gp_local hG hAgree hQ 1), ?_⟩
  · change IsUnit (ckern (piB S hG D) (Mop (Gp S hG (fun _ => True) logM U 1 D)
      (Qpseq S (fun _ => True) logM U) (QpseqStar S (fun _ => True) logM U)))
    rw [h]
    exact hUnit.2.1
  · have hC : C = blockSiteInverse hG S D V := congrArg (blockOnSites S) (blockInvD_local hG hAgree hQ 1)
    rw [hC]
    exact retained_projection_local_inverse_kernel hG V Ω hMiddle

end

end CoreLean.WalkLocal
