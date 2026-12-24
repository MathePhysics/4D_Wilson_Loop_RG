module

public import CoreLean.SBW27

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `𝒵'_□` and the kernel of the second `G'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9937). The second `G'_□` of
`𝒵'_□ = ZG_{a,□}G_{a,□}𝒬_□` acts on `w = G'_□𝒬_□ν`, whose values lie in `𝔤^c`: `E` projects onto `𝔤^c`
(`pi_corner`), and `Q'^*` and `G'_□` commute with the projection `π` at configurations and transports in `G^c`
(`Qsd_pi_comm`, `pi_facts`). On such inputs `G'_□ = a₀^{-2}G_{π,□}` with `G_{π,□} = πG_{a,□}`, whose block kernel in the
blocks of the local sequence is `clipped_block_scalar_green_kernel`.
* `Z2_apply`: `𝒵'_□ν = a₀²Z_□G'_□G'_□𝒬_□ν`;
* `Q1op_pi`, `w1_pi`: `π𝒬_□ν = 𝒬_□ν`, `πG'_□𝒬_□ν = G'_□𝒬_□ν`;
* `Gp'_kernel_pi`: `‖G'_□w‖_y ≤ √N max(0, C_val)L^{2j_T(y)}Σ_z e^{-(7/8)δd_T(y, z)}‖w‖_z` for `πw = w`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`𝒵'_□ν = a₀²Z_□G'_□G'_□𝒬_□ν`.** -/
lemma Z2_apply {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (ν : Fine → Mat) :
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op) ν =
      a2 • Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
            (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q U ν))) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  simp only [Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_inv_cancel₀ ha, mul_one]
  rfl

/-- **`𝒬_□ν` takes values in `𝔤^c`.** -/
lemma Q1op_pi (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (ν : Fine → Mat) :
    piF0 hG Set.univ (Q1op hG hM hR hme heM hD q U ν) = Q1op hG hM hR hme heM hD q U ν := by
  rw [Q1op_apply]
  have h1 := congrArg (fun T : Op => T (blockSiteCorner hG S DD (hCDir S hM hR hD q
      (blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD ν))))))
    (Qsd_pi_comm hG S U hWc)
  have h2 := congrArg (fun T : Op => T (hCDir S hM hR hD q
      (blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD ν)))))
    (pi_corner hG S DD)
  simp only [Module.End.mul_apply] at h1 h2
  rw [h1, h2]

/-- **`G'_□𝒬_□ν` takes values in `𝔤^c`.** -/
lemma w1_pi {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWTc : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y) y,
        Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (ν : Fine → Mat) :
    piF0 hG Set.univ (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q U ν)) =
      Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q U ν) := by
  obtain ⟨h1, -⟩ := pi_facts (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG U
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hUc hWTc hKT
  exact (h1 _).trans (congrArg _ (Q1op_pi hG hM hR hme heM hD q U hWc ν))

open scoped Classical in
/-- **The block kernel of `G'_□` on `𝔤^c`-valued inputs**, in the blocks of the local sequence. -/
theorem Gp'_kernel_pi {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWTc : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y) y,
        Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    {α : ℝ} (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hcommT : ∀ f, piF0 hG Set.univ (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) f) =
      DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (piF0 hG Set.univ f))
    (w : Fine → Mat) (hw : piF0 hG Set.univ w = w) (y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) :
    nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w) y ≤
      Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
        (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y.1) *
        ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
          Real.exp (-(7 / 8 * dsf0 S * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF y.1 z.1)) *
            nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w z := by
  have hCs := scalarCubeDir_univ hM hR hme heM hD hq
  have hKT : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))) := by
    rw [← hCs]; exact hK
  obtain ⟨-, h2⟩ := pi_facts (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG U
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hUc hWTc hKT
  obtain ⟨h1, -⟩ := pi_facts (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG U
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hUc hWTc hKT
  have hFT := clipped_block_scalar_green_kernel hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
    (scalarCubeDir (S := S) hM hR hme heM hD q) hframe.some hcommT hK w y
  dsimp only at hFT
  have ha0 := SequenceAverages.a0_pos S
  have hvT := CoreLean.WalkLocal.scalarValueCoeff_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM N (dsf0 S)
  set X := Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w with hX
  have e2 : Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (scalarCubeDir (S := S) hM hR hme heM hD q) w = a2 • X := by
    rw [hCs]
    exact (h2 w).trans (congrArg (fun v => a2 • v) ((h1 w).trans (congrArg _ hw)))
  have hFT2 : nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (a2 • X) y ≤
      SequenceAverages.a0 S ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
        (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y.1) *
        ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
          Real.exp (-(7 / 8 * dsf0 S * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF y.1 z.1)) *
            nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w z := by
    rw [← e2, ← hvT]
    exact hFT
  set R := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
    (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y.1) *
    ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      Real.exp (-(7 / 8 * dsf0 S * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF y.1 z.1)) *
        nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w z with hRd
  have hn : nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (a2 • X) y =
      SequenceAverages.a0 S ^ 2 * nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) X y := by
    refine le_antisymm ((nrmB_smul_le _ X y).trans (le_of_eq ?_)) ?_
    · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    · have hX : X = (a2)⁻¹ • (a2 • X) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 ha0.ne')), one_smul]
      calc SequenceAverages.a0 S ^ 2 * nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) X y
          ≤ SequenceAverages.a0 S ^ 2 * (‖(a2)⁻¹‖ *
              nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (a2 • X) y) := by
            conv_lhs => rw [hX]
            exact mul_le_mul_of_nonneg_left (nrmB_smul_le _ _ y) (by positivity)
        _ = nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (a2 • X) y := by
            rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
  have hFT' : SequenceAverages.a0 S ^ 2 * nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) X y ≤
      SequenceAverages.a0 S ^ 2 * R := by
    rw [← hn, hRd]
    refine hFT2.trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_left hFT' (by positivity)

end WalkFamilies
end CoreLean

end
