import CoreLean.WalkBlockDirichlet
import CoreLean.WalkProjI

/-! Projection comparison with the retained block inverses. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The projection represented on sites uses the retained data inverse. -/
theorem block_site_projection_formula (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) :
    let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D =
      F * Qsd T U * blockSiteInverse hG T D U * Qd T U * F := by
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, PsD, Xop_apply, Qd, Qsd, blockSiteInverse, blockOnSites,
    LinearMap.comp_apply, RpL_extBL, blockInvD] <;> rfl

set_option maxHeartbeats 1600000 in
-- The product acts on the same fine sites on both sides of the averages.
/-- The retained projection, with differences on either side, has the
block bound obtained by composing the two scalar bounds with the
retained inverse bound. -/
theorem block_site_projection_chain_bound (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    (L R : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {bL bR bC ρ c : ℝ} {pL pR : ℤ}
    (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) (hbC : 0 ≤ bC) (hρ : 0 ≤ ρ)
    (hεR : (pR.natAbs : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεCR : ((-4 + pR).natAbs : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) :
    let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let C := blockSiteInverse hG T D U
    let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    BB (aB T) (dB T) (L * F : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bL pL ρ →
    BB (aB T) (dB T) (F * R : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bR pR ρ →
    BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ bC (-4) ρ →
    BB (aB T) (dB T) (L * P * R : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ
      (c * (T.L : ℝ) ^ (-4 + pR).natAbs *
        (bL * (c * (T.L : ℝ) ^ pR.natAbs * (2 * (bC * 2) * bR)))) (pL + (-4 + pR)) (ρ / 4) := by
  classical
  dsimp only
  let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let C := blockSiteInverse hG T D U
  let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  intro hL hR hC
  have hp : P = F * Qsd T U * C * Qd T U * F := block_site_projection_formula hG T D U
  have hcomp : L * P * R = (L * F) * Qsd T U * C * Qd T U * (F * R) := by
    rw [hp]
    noncomm_ring
  change BB (aB T) (dB T) (L * P * R : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    (nrmB T) (nrmB T) Finset.univ Finset.univ _ _ _
  rw [hcomp]
  have hBB := projection_chain_BB T U hW (L * F : Module.End ℂ _) (F * R : Module.End ℂ _) C
    hbL hbR hbC hρ hL hR hC hεR hεCR hsum
  intro f y
  exact hBB f y

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Op" => Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)

set_option maxHeartbeats 1500000 in
-- Each operator on the local sequence is identified on the common fine sites.
/-- The five contributions to the projection difference on a Dirichlet
domain. Both the local and the global factors use their retained data. -/
theorem projection_difference_dirichlet (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let D := S.ef ⁻¹' ΩD
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let Ql : Op := Qd T U
    let Qsl : Op := Qsd T U
    let χ : Op := hmulL (inC hM hR (q := q))
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D - Pl =
      (F - Fl) * Qsd S U * (χ * C * χ) * Qd S U * F +
      Fl * Qsd S U * (χ * (C - Cl) * χ) * Qd S U * F +
      Fl * Qsd S U * (χ * Cl * χ) * Qd S U * (F - Fl) +
      F * Qsd S U * ((1 - χ) * C + χ * C * (1 - χ)) * Qd S U * F -
      Fl * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * Fl := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let C := blockSiteInverse hG S D U
  let Cl : Op := blockSiteInverse hG T Dl U
  let Ql : Op := Qd T U
  let Qsl : Op := Qsd T U
  let χ : Op := hmulL (inC hM hR (q := q))
  let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  have hs : PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D =
      F * Qsd S U * C * Qd S U * F := block_site_projection_formula hG S D U
  have hl : Pl = Fl * Qsl * Cl * Ql * Fl := block_site_projection_formula hG T Dl U
  change PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D - Pl = _
  rw [hs, hl]
  exact five_terms F Fl (Qsd S U) Qsl C Cl (Qd S U) Ql χ
    (chi_Qd hM hR hqt hme heM U) (Qsd_chi hM hR hqt hme heM U)

end WalkLocal
end CoreLean
