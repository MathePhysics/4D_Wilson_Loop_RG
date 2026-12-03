import CoreLean.WalkBlockDirichletAssembly

/-! Transfer of the series on site functions to the actual block inverse. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SFBounds SequenceOperators CompressedInverse
  WalkIdentities
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Transfer

variable (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
variable (U : Config N (SequenceAverages.N0 T))
local notation "Sites" => Site (SequenceAverages.N0 T) → Mat
local notation "Data" => SequenceIndex.BPt T → Mat
local notation "M" => Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
  (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
  (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)

private theorem blockSiteOp_fixed :
    let E := blockSiteCorner hG T D
    let X := blockSiteOp hG T D U
    E * X = X ∧ X * E = X := by
  dsimp only
  let E := blockSiteCorner hG T D
  let X := blockSiteOp hG T D U
  let B := Qd T U * Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D *
    Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D * Qsd T U
  have hE : E * E = E := blockSiteCorner_idem hG T D
  have hX : X = E * B * E := by
    dsimp only [X, blockSiteOp, blockSiteKernel, E, B]
    noncomm_ring
  change E * X = X ∧ X * E = X
  constructor
  · calc E * X = (E * E) * B * E := by rw [hX]; noncomm_ring
      _ = X := by rw [hE, hX]
  · calc X * E = E * B * (E * E) := by rw [hX]; noncomm_ring
      _ = X := by rw [hE, hX]

theorem blockSiteInverse_op (hK : IsUnit (ckern (piB T hG D) M)) :
    blockSiteInverse hG T D U * blockSiteOp hG T D U = blockSiteCorner hG T D := by
  rw [blockSiteOp_transport, blockSiteInverse, ← blockOnSites_mul, blockSiteCorner]
  congr 1
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, blockInvD]
  rw [cinv_P (piB_idem T hG D)]
  exact cinv_T_P (piB_idem T hG D) hK f

set_option maxHeartbeats 3000000 in
-- Restriction to the data index type is a left inverse of extension to sites.
/-- Invertibility of the site corner implies invertibility of the actual
compressed data kernel. Their inverses agree after carrying the data
inverse to the sites. -/
theorem block_inverse_of_site_corner :
    let X := LinearMap.toContinuousLinearMap (blockSiteOp hG T D U)
    let E := LinearMap.toContinuousLinearMap (blockSiteCorner hG T D)
    let A := X * E + (1 - E)
    IsUnit A → IsUnit (ckern (piB T hG D) M) ∧
      E * Ring.inverse A * E = LinearMap.toContinuousLinearMap (blockSiteInverse hG T D U) := by
  dsimp only
  let X : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap (blockSiteOp hG T D U)
  let E : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap (blockSiteCorner hG T D)
  let A : Sites →L[ℂ] Sites := X * E + (1 - E)
  let K : Module.End ℂ Data := ckern (piB T hG D) M
  let C : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap (blockSiteInverse hG T D U)
  intro hA
  change IsUnit A at hA
  change IsUnit K ∧ E * Ring.inverse A * E = C
  have hE : E * E = E := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun (blockSiteCorner_idem hG T D) v
  have hEX : E * X = X := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun (blockSiteOp_fixed hG T D U).1 v
  have hXE : X * E = X := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun (blockSiteOp_fixed hG T D U).2 v
  have hAE (v : Data) : A (extBL T v) = extBL T (K v) := by
    have hE₀ : E (extBL T v) = extBL T (piB T hG D v) := by
      change extBL T (piB T hG D (RpL T (extBL T v))) = _
      rw [RpL_extBL]
    have hX₀ : X (extBL T v) = extBL T (piB T hG D (M (piB T hG D v))) := by
      change blockSiteOp hG T D U (extBL T v) = _
      rw [blockSiteOp_transport]
      change extBL T (piB T hG D (M (piB T hG D (RpL T (extBL T v))))) = _
      rw [RpL_extBL]
    change (X * E + (1 - E)) (extBL T v) = _
    rw [hXE]
    change X (extBL T v) + (extBL T v - E (extBL T v)) = _
    rw [hE₀, hX₀]
    change _ = extBL T (piB T hG D (M (piB T hG D v)) + (v - piB T hG D v))
    rw [map_add, map_sub]
  have hK : IsUnit K := by
    rw [Module.End.isUnit_iff]
    have hinj : Function.Injective K := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h₀ : A (extBL T v) = 0 := by rw [hAE, hv, map_zero]
      obtain ⟨u, hu⟩ := hA
      have h := congrArg (fun F : Sites →L[ℂ] Sites => F (extBL T v)) (Units.inv_mul u)
      change ((u⁻¹ : (Sites →L[ℂ] Sites)ˣ) : Sites →L[ℂ] Sites)
        ((u : Sites →L[ℂ] Sites) (extBL T v)) = extBL T v at h
      rw [hu, h₀, map_zero] at h
      have hv₀ := congrArg (RpL T) h.symm
      rwa [RpL_extBL, map_zero] at hv₀
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  refine ⟨hK, ?_⟩
  have hCX : C * X = E := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun (blockSiteInverse_op hG T D U hK) v
  have hCE : C * E = C := ContinuousLinearMap.ext fun v =>
    LinearMap.congr_fun (blockSiteInverse_corner hG T D U) v
  let W := E * Ring.inverse A * E
  have hEW : E * W = W := by dsimp only [W]; rw [← mul_assoc, ← mul_assoc, hE]
  have hXW : X * W = E := corner_inverse_spec X E hE hEX hA
  change W = C
  calc W = E * W := hEW.symm
    _ = (C * X) * W := by rw [hCX]
    _ = C * E := by rw [mul_assoc, hXW]
    _ = C := hCE

end Transfer

section Series

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Sites" => Site (SequenceAverages.N0 S) → Mat
local notation "Op" => Module.End ℂ Sites

set_option maxHeartbeats 2800000 in
-- The first identity is passed from endomorphisms to continuous endomorphisms.
/-- The Dirichlet block-inverse series. Strict contraction of the block
remainder gives invertibility on the retained data and the Neumann
expansion of the actual data inverse carried to the sites. -/
theorem block_inverse_dirichlet_series (U : Config N (SequenceAverages.N0 S))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E₀ : Op := blockSiteCorner hG S D
    let X₀ := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let C₀ := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
    let E := LinearMap.toContinuousLinearMap E₀
    let R := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
      (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
    ‖R * E‖ < 1 →
      IsUnit (ckern (piB S hG D)
        (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
          (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
      HasSum (fun n : ℕ => C₀ * E * (R * E) ^ n * E)
        (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E₀ : Op := blockSiteCorner hG S D
  let X₀ := blockSiteOp hG S D U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let E : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap E₀
  let X : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap X₀
  let C₀ : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
  let R : Sites →L[ℂ] Sites := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
    (blockDirichletMixed hM hR hme heM hD hG U q)
    (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
  intro hR₀
  change ‖R * E‖ < 1 at hR₀
  obtain ⟨hId, hC⟩ := first_remainder_block_dirichlet hM hR hme heM hD hG U hKl
  have hE : E * E = E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (blockSiteCorner_idem hG S D) f
  have hId' : X * C₀ * E = E - R * E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun hId f
  have hC' : E * C₀ = C₀ := ContinuousLinearMap.ext fun f => LinearMap.congr_fun hC f
  obtain ⟨hA, hseries⟩ := corner_series_compressed X C₀ R E hE (by rw [hC']) hId' hR₀
  obtain ⟨hK, hinv⟩ := block_inverse_of_site_corner hG S D U hA
  change E * Ring.inverse (X * E + (1 - E)) * E =
    LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U) at hinv
  rw [hinv] at hseries
  exact ⟨hK, hseries⟩

end Series

end WalkLocal
end CoreLean
