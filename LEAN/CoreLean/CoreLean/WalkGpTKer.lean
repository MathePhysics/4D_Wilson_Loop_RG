/-
The block bound of the local inverse `G'_□` at the walk configuration (BALABAN_CORE.tex, `lem:cube-small-field`(iii)
and `thm:propagators`(vii) for the local sequence, "read in the given blocks on `□`"; used for the kernel of `X_□` in
the commutator part of `R_C`): in the frame of the cube `𝐔 = V^u` near the Dirichlet domain with `u` unitary, so that
`G'_□(𝐔) = Ad_u G'_□(V) Ad_{u⁻¹}` (`cube_fine_ops_U`); at `V` the values of `G'_□` on the local blocks are bounded by
`values_frame`, and `Ad_u`, `Ad_{u⁻¹}` keep the norms. This is the hypothesis `hGk` of `Xq_kernel`.

* `GpT_ker`.
-/
module

public import CoreLean.WalkRCComm
public import CoreLean.WalkLocalValue

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
/-- **The block bound of `G'_□` at the walk configuration** on the blocks of the local sequence. -/
theorem GpT_ker [NeZero N] (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (μ : Site (SequenceAverages.N0 (cubeT hM hR hq hme heM)) → Mat) (y : Bp (cubeT hM hR hq hme heM)) :
    nrmB (cubeT hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) μ) y ≤
      Real.sqrt N * Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
        ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * ((cubeT hM hR hq hme heM).toDomSeq).sc y.1) *
        ∑ y' : Bp (cubeT hM hR hq hme heM),
          Real.exp (-(7 / 8 * δ * (cubeT hM hR hq hme heM).dF y.1 y'.1)) * nrmB (cubeT hM hR hq hme heM) μ y' := by
  set Λ : Site (SequenceAverages.N0 TT) → ℝ := fun z => if hz : z ∈ detB (TT).toDomSeq then nrmB TT μ ⟨z, hz⟩ else 0
    with hΛd
  have hΛ0 : ∀ z, 0 ≤ Λ z := fun z => by
    simp only [hΛd]; split_ifs
    · exact nrmB_nonneg _ _
    · exact le_rfl
  have hK0 : 0 ≤ ∑ y' : Bp TT, Real.exp (-(7 / 8 * δ * (TT).dF y.1 y'.1)) * nrmB TT μ y' :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hCv0 : 0 ≤ Real.sqrt N * Cv TT δ (Csc TT N) (4 * N * ((TT).L : ℝ) ^ 4) * ((TT).L : ℝ) ^ (2 * ((TT).toDomSeq).sc y.1) := by
    have := ScalarHyp.Cv_nonneg H
    positivity
  refine nrmB_le_of (mul_nonneg hCv0 hK0) fun x hx => ?_
  -- the frame
  have hval : Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) μ x =
      Ad (u x) (Gp' (TT).toDomSeq (cfgX (truncD TT (cubeD (S := S) hM hR hq hme heM) B))
        (Wf TT (cfgX (truncD TT (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM)
        (fun x' => Ad (u x')⁻¹ (μ x')) x) := by
    rw [hGp]; rfl
  rw [hval, SupportCont.opNorm_Ad_unitary (hu x)]
  -- `values_frame` at `V`, with the sources bounded block by block
  have hbd : ∀ z ∈ detB (TT).toDomSeq, ∀ x' ∈ Blk (TT).toDomSeq (((TT).toDomSeq).sc z) z,
      hs ((fun x' => Ad (u x')⁻¹ (μ x')) x') ≤ Λ z := fun z hz x' hx' => by
    show hs (Ad (u x')⁻¹ (μ x')) ≤ Λ z
    rw [SFBounds.hs_Ad_unitary (SupportCont.unitary_inv (hu x'))]
    simp only [hΛd, dif_pos hz]
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB μ ⟨z, hz⟩ hx')
  refine (values_frame H y.2 hx _ Λ hΛ0 hbd).trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort (detB (TT).toDomSeq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [hΛd, dif_pos z.2]
  ring

end WalkLocal
end CoreLean

end
