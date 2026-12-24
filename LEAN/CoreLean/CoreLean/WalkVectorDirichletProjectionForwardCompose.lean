module

public import CoreLean.WalkVectorDirichletProjectionContribution

@[expose] public section

/-! Compose the directed vector projection kernel with the cutoff Green kernel. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
-- The estimate composes block orders minus two and two on the cutoff stencil.
/-- The directed projection estimate gives the order-zero bound for
the forward projection factor after composition with the cutoff Green kernel. -/
theorem vector_projection_forward_comp_of_BB
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let A : Op := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD) - (show Op from vectorDirichletDP hG T U Dl)
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    BB (aB S) (dB S) (A * HL (blkI S I) : Op) (nrmB1 S) (nrmB1 S) Finset.univ I
      ((SequenceAverages.a0 S ^ 2)⁻¹ * b) (-2) ρ →
    BB (aB S) (dB S) (A * H * F * H : Op) (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ
      (c * (S.L : ℝ) ^ 2 * (8 * Real.sqrt N * b * Bv)) 0 (ρ / 2) := by
  classical
  dsimp only
  intro hproj
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let I := ptsB hM hR q
  let h := hWDir S hM hR hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let A : Op := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD) -
    (show Op from vectorDirichletDP hG T U (scalarCubeDir (S := S) hM hR hme heM hD q))
  let a := SequenceAverages.a0 S
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hcut (v : Forms) : HL (blkI S I) (H v) = H v := by
    funext μ x
    by_cases hx : h x = 0
    · change (blkI S I x : ℂ) • ((h x : ℂ) • v μ x) = (h x : ℂ) • v μ x
      rw [hx, Complex.ofReal_zero, zero_smul, smul_zero]
    · have hm := dir_cutoff_block_mem hM hR hD hx
      have hh : blkI S I x = 1 := by unfold blkI; exact ite_eq_left hm
      change (blkI S I x : ℂ) • H v μ x = _
      rw [hh, Complex.ofReal_one, one_smul]
  have hv := vector_cutoff_green_BB hM hR hme heM hD hG U hM3 q hq hBv hρ hρv hkernel
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL) (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  have hn (v : Forms) (y : Bp S) : 0 ≤ nrmB1 S v y :=
    Finset.sum_nonneg fun μ _ => nrmB_nonneg (v μ) y
  have hρ' : (1 / 2 : ℝ) * ρ / 2 = ρ / 4 := by ring
  have hb' : 0 ≤ (a ^ 2)⁻¹ * b := by positivity
  have hcomp := BB_comp (aB_pos S) (dB_nonneg S) (fun y z w => S.dF_triangle y.1 z.1 w.1)
    hL hε₀ (aB_up S) (aB_dn S) hn hn hb'
    (by positivity : 0 ≤ 8 * Real.sqrt N * a ^ 2 * Bv) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hρ', show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat]) (by rwa [hρ']) hproj hv
  have hC : ((a ^ 2)⁻¹ * b) * (8 * Real.sqrt N * a ^ 2 * Bv) = 8 * Real.sqrt N * b * Bv := by
    field_simp [ha.ne']
  rw [show (-2 + 2 : ℤ) = 0 by norm_num, show (2 : ℤ).natAbs = 2 by norm_num,
    show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, hC] at hcomp
  refine BB_congr (fun v => ?_) hcomp
  have hh : HL (blkI S I) (((H * F * H : Op) v)) = (H * F * H : Op) v :=
    hcut ((F * H : Op) v)
  change A (HL (blkI S I) ((H * F * H : Op) v)) = A ((H * F * H : Op) v)
  rw [hh]

end WalkLocal
end CoreLean
