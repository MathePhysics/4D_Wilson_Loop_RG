module

public import CoreLean.WalkBlockDirichletSeries

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block inverse from an inverse of `I - R_C`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the series and the block inverse" (l. 9946): the family
of `Σ_{n≥1}R_C^n` comes with an inverse of `I - R_C` (`lem:walk-expansion-product`(ii)), and
`(Q'G'²Q'^*)^{-1} = C₀Σ_{n≥0}R_C^n` by `thm:walks`(ii). In the formalisation `R_C` is `RE` with the projection `E` onto
the `𝔤`-valued data at the points of `𝐁` (`first_remainder_block_dirichlet`: `XC₀E = E - RE`, `EC₀ = C₀`), and the
statement of `thm:walks`(ii) is `block_inverse_dirichlet_series` under `‖RE‖ < 1`. Here the same conclusion is drawn
from an inverse of `I - RE`: `A' = XE + 1 - E` and `C₀' = C₀E + 1 - E` satisfy `A'C₀' = I - RE` (`corner_identity`), so
`A'(C₀'Inv) = I`, `A'` is invertible (finite dimension), and the block inverse is `E A'^{-1} E = C₀E·Inv·E`.
* `corner_inverse_of_inv`, `block_inverse_of_inv`. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SFBounds SequenceOperators CompressedInverse WalkIdentities
open scoped Matrix.Norms.L2Operator

section Corner

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The corner inverse from an inverse of `I - RE`**: `A' = XE + 1 - E` is invertible and
`EA'^{-1}E = C₀E·Inv·E`. -/
theorem corner_inverse_of_inv (X C₀ Rm E Inv : V →L[ℂ] V) (hE : E * E = E) (hC : E * C₀ * E = C₀ * E)
    (hId : X * C₀ * E = E - Rm * E) (hInv : (1 - Rm * E) * Inv = 1) :
    IsUnit (X * E + (1 - E)) ∧ E * Ring.inverse (X * E + (1 - E)) * E = C₀ * E * Inv * E := by
  set A := X * E + (1 - E)
  set B := (C₀ * E + (1 - E)) * Inv
  have hAB : A * B = 1 := by
    change (X * E + (1 - E)) * ((C₀ * E + (1 - E)) * Inv) = 1
    rw [← mul_assoc, corner_identity X C₀ Rm E hE hC hId, hInv]
  have hAB' : A.toLinearMap * B.toLinearMap = 1 := by
    have h := congrArg (fun F : V →L[ℂ] V => F.toLinearMap) hAB
    simpa using h
  have hBA' : B.toLinearMap * A.toLinearMap = 1 := mul_eq_one_comm.1 hAB'
  have hBA : B * A = 1 := by
    ext v
    have h := LinearMap.congr_fun hBA' v
    simpa using h
  let u : (V →L[ℂ] V)ˣ := ⟨A, B, hAB, hBA⟩
  have hu : IsUnit A := ⟨u, rfl⟩
  have hinv : Ring.inverse A = B := by
    change Ring.inverse (u : V →L[ℂ] V) = B
    rw [Ring.inverse_unit]
    rfl
  refine ⟨hu, ?_⟩
  rw [hinv]
  have hz : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  calc E * ((C₀ * E + (1 - E)) * Inv) * E = (E * C₀ * E + E * (1 - E)) * Inv * E := by noncomm_ring
    _ = C₀ * E * Inv * E := by rw [hC, hz, add_zero]

end Corner

section Series

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Sites" => Site (SequenceAverages.N0 S) → Mat
local notation "Op" => Module.End ℂ Sites

/-- **`thm:walks`(ii) from an inverse of `I - RE`**: if the local block kernels are invertible and `Inv` is a right
inverse of `I - RE`, the block inverse is `C₀E·Inv·E`. -/
theorem block_inverse_of_inv (U : Config N (SequenceAverages.N0 S))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (Inv : Sites →L[ℂ] Sites) :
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
    (1 - R * E) * Inv = 1 →
      LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U) = C₀ * E * Inv * E := by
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
  intro hInv
  change (1 - R * E) * Inv = 1 at hInv
  change _ = C₀ * E * Inv * E
  obtain ⟨hId, hC⟩ := first_remainder_block_dirichlet hM hR hme heM hD hG U hKl
  have hE : E * E = E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (blockSiteCorner_idem hG S D) f
  have hId' : X * C₀ * E = E - R * E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun hId f
  have hC' : E * C₀ = C₀ := ContinuousLinearMap.ext fun f => LinearMap.congr_fun hC f
  obtain ⟨hA, hcorner⟩ := corner_inverse_of_inv X C₀ R E Inv hE (by rw [hC']) hId' hInv
  obtain ⟨_, hinv⟩ := block_inverse_of_site_corner hG S D U hA
  change E * Ring.inverse (X * E + (1 - E)) * E =
    LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U) at hinv
  rw [← hinv, hcorner]

end Series

end WalkLocal
end CoreLean
