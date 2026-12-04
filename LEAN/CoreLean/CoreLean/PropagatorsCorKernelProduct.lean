import CoreLean.PropagatorsCorRightKernel
import CoreLean.WalkDirichletProjectionDiff

/-! Physical kernels for the three factors of the Dirichlet projection. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators
  BlockCalc CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)

/-- The block inverse kernel, with the input block measure divided out. -/
noncomputable def projectionMiddleKernel {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (p q : Bp S) : Mat →ₗ[ℂ] Mat :=
  let ev : Form →ₗ[ℂ] Mat := LinearMap.proj p.1
  ((spacing[q] ^ (-4 : ℤ) : ℝ) : ℂ) •
    (ev.comp ((blockSiteInverse hG S D U).comp (LinearMap.single ℂ (fun _ : Fine => Mat) q.1)))

theorem projectionMiddleKernel_apply {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (p q : Bp S) (Z : Mat) :
    projectionMiddleKernel hG U D p q Z =
      ((spacing[q] ^ (-4 : ℤ) : ℝ) : ℂ) • blockSiteInverse hG S D U (Pi.single q.1 Z) p.1 :=
  rfl

/-- The entry bound of the retained inverse in physical block measure. -/
theorem retained_projection_middle_kernel_bound
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {δ B_sf C_w : ℝ} (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ B_sf C_w)
    (p q : Bp S) (Z : Mat) :
    ‖projectionMiddleKernel hG U (S.ef ⁻¹' ΩD) p q Z‖ ≤
      (96 * B_sf) * spacing[p] ^ (-4 : ℤ) * spacing[q] ^ (-4 : ℤ) *
        Real.exp (-(δ / 32 * dB S p q)) * ‖Z‖ := by
  classical
  have h := (hseries.2.2.2.1 (Pi.single q.1 Z) p).2 (Finset.mem_univ p)
  have hs : (∑ v : Bp S, Real.exp (-(δ / 32 * dB S p v)) * nrmD S (Pi.single q.1 Z) v) =
      Real.exp (-(δ / 32 * dB S p q)) * ‖Z‖ := by
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (fun v _ hv => by
      have hv' : v.1 ≠ q.1 := fun he => hv (Subtype.ext he)
      simp [nrmD, Pi.single_eq_of_ne hv'])]
    simp [nrmD]
  rw [hs] at h
  have hq : 0 ≤ spacing[q] ^ (-4 : ℤ) :=
    zpow_nonneg (mul_pos (SequenceAverages.a0_pos S) (aB_pos S q)).le _
  rw [projectionMiddleKernel_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left h hq).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
-- Evaluate the corner identity on a single datum before projecting to the site.
/-- The middle kernel has values in the complexified Lie algebra. -/
theorem projectionMiddleKernel_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (p q : Bp S) (Z : Mat) :
    projectionMiddleKernel hG U D p q Z ∈ G.lieC := by
  rw [projectionMiddleKernel_apply]
  apply (GaugeGroup.lieCSubmodule hG).smul_mem
  let w := blockSiteInverse hG S D U (Pi.single q.1 Z)
  have hw : blockSiteCorner hG S D w = w :=
    congrArg (fun A : Op => A (Pi.single q.1 Z)) (blockSiteCorner_inverse hG S D U)
  change w p.1 ∈ G.lieC
  rw [← hw, blockSiteCorner_apply]
  split_ifs
  · exact proj_mem hG _
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- Expand the retained data inverse in single determining-site data. -/
theorem blockSiteInverse_sum_single {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (f : Form) :
    blockSiteInverse hG S D U f = ∑ q : Bp S, blockSiteInverse hG S D U (Pi.single q.1 (f q.1)) := by
  classical
  rw [← map_sum]
  let C := blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  change extBL S (C (RpL S f)) =
    extBL S (C (RpL S (∑ q : Bp S, Pi.single q.1 (f q.1))))
  apply congrArg (fun v => extBL S (C v))
  funext b
  obtain ⟨hb, _⟩ := ptOfBP_spec S b
  let q : Bp S := ⟨ptOfBP S b, hb⟩
  change f q.1 = (∑ z : Bp S, (Pi.single z.1 (f z.1) : Form)) q.1
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem q (Finset.mem_univ _), Pi.single_eq_same]
  intro z _ hne
  have hz : q.1 ≠ z.1 := fun h => hne (Subtype.ext h.symm)
  rw [Pi.single_eq_of_ne hz]

/-- The middle kernel reconstructs the data inverse in block measure. -/
theorem projectionMiddleKernel_sum {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (p : Bp S) (f : Form) :
    blockSiteInverse hG S D U f p.1 =
      ∑ q : Bp S, (spacing[q] : ℂ) ^ 4 • projectionMiddleKernel hG U D p q (f q.1) := by
  classical
  rw [blockSiteInverse_sum_single, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [projectionMiddleKernel_apply, smul_smul]
  have hq : 0 < spacing[q] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S q)
  have hreal : spacing[q] ^ (4 : ℕ) * spacing[q] ^ (-4 : ℤ) = 1 := by
    rw [zpow_neg]
    exact mul_inv_cancel₀ (pow_ne_zero 4 hq.ne')
  have hw : (spacing[q] : ℂ) ^ 4 * ((spacing[q] ^ (-4 : ℤ) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [hw, one_smul]

/-- The fine-volume-normalized kernel of the retained projection, with
the specified operations on its output and input. -/
noncomputable def projectionKernel {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L R : Op) (x x' : Fine) :
    Mat →ₗ[ℂ] Mat :=
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let ev : Form →ₗ[ℂ] Mat := LinearMap.proj x
  ((a ^ (-4 : ℤ) : ℝ) : ℂ) • (ev.comp ((L * P * R).comp
    (LinearMap.single ℂ (fun _ : Fine => Mat) x')))

set_option maxHeartbeats 2200000 in
-- The two intermediate sums use their own block measures.
/-- The kernel of the differentiated projection is the weighted sum of its
left, middle and right kernels. -/
theorem projectionKernel_three_factors {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine) (L R : Op) (x x' : Fine) (Z : Mat) :
    projectionKernel hG U D L R x x' Z =
      ∑ p : Bp S, ∑ q : Bp S, ((spacing[p] : ℂ) ^ 4 * (spacing[q] : ℂ) ^ 4) •
        projectionLeftKernel hG U D L x p
          (projectionMiddleKernel hG U D p q (projectionRightKernel hG U D R q x' Z)) := by
  classical
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let f : Form := Pi.single x' Z
  let u := ((a ^ (-4 : ℤ) : ℝ) : ℂ) • Qd S U (F (R f))
  have hstart : projectionKernel hG U D L R x x' Z =
      L (F (Qsd S U (blockSiteInverse hG S D U u))) x := by
    change ((a ^ (-4 : ℤ) : ℝ) : ℂ) •
      L (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (R f)) x = _
    rw [block_site_projection_formula hG S D U]
    dsimp only [u]
    simp only [mul_apply_eq_comp, map_smul, Pi.smul_apply, F]
  rw [hstart, projectionLeftKernel_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [projectionMiddleKernel_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_smul]
  simp only [Complex.ofReal_mul, projectionRightKernel_apply, u, Pi.smul_apply, F, f]

end CoreLean.WalkLocal
