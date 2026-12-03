import CoreLean.WalkVectorDirichletProjectionContribution

/-! Uniform smallness of the full forward projection difference. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 2800000 in
-- Spend the distance to the exterior blocks to recover the inverse block size.
open scoped Classical in
/-- An interior inverse-large-block projection comparison gives a
uniform order-zero bound for the forward factor on every output block. -/
theorem vector_projection_difference_uniform_forward
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {Bv Bg b bG bL σ c : ℝ}
    (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hσ : 0 < σ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ / 4 / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(σ / 4 / 4 * dB S y z)) ≤ c)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ σ / 4)
    (hσv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      σ / 4 ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Module.End ℂ (Fine → Mat) := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := vectorDirichletDP hG S U D
    let Al : Op := vectorDirichletDP hG T U Dl
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    let Z := inF hM hR (q := q)
    let L := (S.L : ℝ)
    let M := L ^ S.mM
    let B := b + bG * (8 * L ^ 3 / σ) + bL * L ^ 4 * Real.exp (3 * σ) * (16 * L ^ 3 / σ)
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Z) ((DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
        (hmul (blkI S I) f))) (nrmB S) (nrmB S) Z I (b / M) (-2) (σ / 4)) →
    (∀ κ ν : Fin 4, BB (aB S) (dB S) (DfwL S U κ * P * DbwL S U ν : Module.End ℂ (Fine → Mat))
      (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) σ) →
    (∀ κ ν : Fin 4, BB (aB T) (dB T) (DfwL S U κ * Pl * DbwL S U ν : Module.End ℂ (Fine → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) σ) →
    BB (aB S) (dB S) ((A - Al) * H * F * H : Op)
      (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ
      (c * L ^ 2 * (32 * Real.sqrt N * B * Bv) / M) 0 (σ / 4 / 2) := by
  dsimp only
  intro hIn hGlobal hLocal
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let gap := M / (4 * L ^ 3)
  let B := b + bG * (8 * L ^ 3 / σ) + bL * L ^ 4 * Real.exp (3 * σ) * (16 * L ^ 3 / σ)
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM' : 0 < M := pow_pos hL _
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have he (z : ℝ) (hz : 0 < z) :
      Real.exp (-(σ / z * gap)) ≤ (4 * z * L ^ 3 / σ) / M := by
    have hp : 0 < σ / z * gap := by positivity
    calc
      _ ≤ (σ / z * gap)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hp ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      _ = _ := by dsimp only [gap]; field_simp [hL.ne', hσ.ne', hM'.ne', hz.ne']
  have hB : b / M + bG * Real.exp (-(σ / 2 * gap)) +
      bL * L ^ 4 * Real.exp (3 * σ) * Real.exp (-(σ / 4 * gap)) ≤ B / M := by
    have h₂ : Real.exp (-(σ / 2 * gap)) ≤ (8 * L ^ 3 / σ) / M := by
      simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using he 2 (by norm_num)
    have h₄ : Real.exp (-(σ / 4 * gap)) ≤ (16 * L ^ 3 / σ) / M := by
      simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using he 4 (by norm_num)
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hbG))
      (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans_eq ?_
    dsimp only [B]
    ring
  have h := vector_projection_difference_all_outputs_bound hM hR hme heM hD hG U hM3 q hq
    hML hBv (div_nonneg hb hM'.le) hbG hbL hσ.le hε hsum hεT hσv hkernel hIn hGlobal hLocal
  have hcoeff := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 32 * Real.sqrt N)) hBv)
    (by positivity : 0 ≤ c * L ^ 2)
  have hcoeff' := hcoeff.trans_eq (show c * L ^ 2 * (32 * Real.sqrt N * (B / M) * Bv) =
    c * L ^ 2 * (32 * Real.sqrt N * B * Bv) / M by ring)
  exact BB_mono (fun f y => Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _) (aB_pos S) hcoeff' h

set_option maxHeartbeats 1800000 in
-- With both windows equal to the full block set, the lifts have no masks.
/-- A mixed scalar projection estimate in lattice units gives the
physical vector projection estimate on the same sequence. -/
theorem vector_dirichletDP_BB_of_scalar (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (D : Set (Site (SequenceAverages.N0 T))) {b ρ : ℝ} (hb : 0 ≤ b) :
    let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (∀ κ ν : Fin 4, BB (aB T) (dB T)
      (DfwL T U κ * P * DbwL T U ν : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ b (-2) ρ) →
    BB (aB T) (dB T) (vectorDirichletDP hG T U D) (nrmB1 T) (nrmB1 T)
      Finset.univ Finset.univ ((SequenceAverages.a0 T ^ 2)⁻¹ * (4 * b)) (-2) ρ := by
  classical
  dsimp only
  intro hP
  let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let a := SequenceAverages.a0 T
  have hmask (f : Site (SequenceAverages.N0 T) → Mat) : hmul (blkI T Finset.univ) f = f := by
    funext z
    simp [hmul, blkI]
  have h := BB_vector_of_mixed_scalar T U P (a : ℂ) Finset.univ Finset.univ hb (fun κ ν =>
    BB_congr (fun f => by rw [hmask, hmask]) (hP κ ν))
  have he : 4 * ‖(a : ℂ)⁻¹‖ ^ 2 * b = (a ^ 2)⁻¹ * (4 * b) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos T).le, ← inv_pow]
    ring
  rw [he] at h
  refine BB_congr (fun v => ?_) h
  have hu : (fun ν : Fin 4 => hmul (blkI T Finset.univ) (v ν)) = v := funext fun ν => hmask (v ν)
  funext κ
  rw [hmask, hu]
  rfl

end WalkLocal
end CoreLean
