module

public import CoreLean.SBW55

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block inverse as `C₀ + C₀Σ_{n≥1}R_C^n`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the series and the block inverse" (l. 9946):
`(Q'G'²Q'^*)^{-1} = C₀Σ_{n≥0}R_C^n`, the family being the union of the family `𝓘_□` (an expansion of `C₀`) and its product
with the family of `Σ_{n≥1}R_C^n`. In the formalisation (`block_inverse_of_inv`) the block inverse is `C₀E·Inv·E` with
`Inv` the inverse of `I - RE`; since `Inv - I = Inv·RE` ends with the projection `E`, `C₀E·Inv·E = C₀E + C₀E(Inv - I)`
(`inv_split`). `E` reads its argument at the points of `𝐁` only, so the block inverse is unchanged by the restriction
`P_𝐁` on the right (`corner_comp_PB`, `split_comp`, `Cinv_split`), which the conversion of the families of sources to
families of data (`IsWalkFamily.to_pt`) introduces. `C₀E = Σ_{□∈𝒟}𝓘_□` (`C0E_eq_sum`), since `h_□ = 0` for `□ ∉ 𝒟`
(`hC_off`).
* `corner_comp_PB`, `hC_off`, `C0E_eq_sum`, `inv_split`, `split_comp`, `Cinv_split`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`E` reads its argument at the points of `𝐁` only.** -/
lemma corner_comp_PB :
    (LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD)).comp (PB S N) =
      LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) := by
  ext1 f
  funext x
  show blockSiteCorner hG S DD (PB S N f) x = blockSiteCorner hG S DD f x
  rw [blockSiteCorner_apply, blockSiteCorner_apply]
  by_cases hB : x ∈ BD S DD
  · rw [if_pos hB, if_pos hB, PB_apply, if_pos (BD_sub S DD hB)]
  · rw [if_neg hB, if_neg hB]

/-- **`h_□ = 0` for the cubes outside `𝒟`.** -/
lemma hC_off {q : Cube S hM hR} (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) :
    hCDir S hM hR hD q = (0 : Op) :=
  LinearMap.ext fun g => funext fun x => by
    show ((hWDir S hM hR hD q x : ℝ) : ℂ) • g x = 0
    rw [hWDir_eq_zero hD hq x]
    simp

include hme heM in
/-- **`C₀E = Σ_{□∈𝒟}𝓘_□`**, with `𝓘_□ = h_□C_□h_□E` the terms of `IE_family`. -/
theorem C0E_eq_sum (Φ : Quad S N) :
    LinearMap.toContinuousLinearMap
        (WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG Φ.U)) *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) =
      ∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
        oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
          hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q Φ := by
  ext1 f
  rw [ContinuousLinearMap.sum_apply]
  change ((WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG Φ.U) *
    blockSiteCorner hG S DD : Op) f) = _
  unfold WalkIdentities.G0
  rw [Finset.sum_mul, LinearMap.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · rw [if_pos hq]
    unfold oneCubeT
    rw [dif_pos hq]
    rfl
  · rw [if_neg hq, hC_off hD hq]
    simp

omit [NeZero N] in
/-- **`C₀E·Inv·E = C₀E + C₀E(Inv - I)`** when `Inv(I - RE) = I` and `E² = E`: `Inv - I = Inv·RE` ends with `E`. -/
theorem inv_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (C E Rm Inv : V →L[ℂ] V)
    (hE : E * E = E) (hInv : Inv * (1 - Rm * E) = 1) :
    C * E * Inv * E = C * E + C * E * (Inv - 1) := by
  have h0 : Inv - Inv * (Rm * E) = 1 := by rw [← hInv, mul_sub, mul_one]
  have h1 : Inv - 1 = Inv * (Rm * E) := by
    calc Inv - 1 = Inv - (Inv - Inv * (Rm * E)) := by rw [h0]
      _ = Inv * (Rm * E) := by abel
  have h2 : (Inv - 1) * E = Inv - 1 := by
    rw [h1]
    simp only [mul_assoc, hE]
  calc C * E * Inv * E = C * E * ((Inv - 1) * E) + C * E * E := by noncomm_ring
    _ = C * E + C * E * (Inv - 1) := by rw [h2, mul_assoc C E E, hE]; abel

omit [NeZero N] in
/-- `C₀E·Inv·E = (C₀E + C₀E(Inv - I))P` if moreover `EP = E`. -/
theorem split_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (C E Rm Inv P : V →L[ℂ] V)
    (hE : E * E = E) (hInv : Inv * (1 - Rm * E) = 1) (hc : E.comp P = E) :
    C * E * Inv * E = (C * E + C * E * (Inv - 1)).comp P := by
  rw [← inv_split C E Rm Inv hE hInv]
  ext1 f
  have hEf : E (P f) = E f := congrArg (fun T : V →L[ℂ] V => T f) hc
  show (C * E * Inv) (E f) = (C * E * Inv) (E (P f))
  rw [hEf]

include hme heM in
/-- **The block inverse is `(C₀E + C₀E(Inv - I))P_𝐁`** for the inverse `Inv` of `I - RE`, if the local block kernels
are invertible. -/
theorem Cinv_split (U : Config N (SequenceAverages.N0 S))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (Inv : (Fine → Mat) →L[ℂ] (Fine → Mat))
    (hInv1 : (1 - LinearMap.toContinuousLinearMap
      ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD)) * Inv = 1)
    (hInv2 : Inv * (1 - LinearMap.toContinuousLinearMap
      ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD)) = 1) :
    LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD U) =
      (LinearMap.toContinuousLinearMap
          (WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG U)) *
          LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) +
        LinearMap.toContinuousLinearMap
          (WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG U)) *
          LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) * (Inv - 1)).comp (PB S N) := by
  have hRE : LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD) =
      LinearMap.toContinuousLinearMap (-∑ q, RCterm' (blockSiteOp hG S DD U)
        (blockDirichletMixed hM hR hme heM hD hG U q)
        (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (hCDir S hM hR hD q)
        (blockDirichletLocalInv hM hR hme heM hD hG U q)) *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) :=
    ContinuousLinearMap.ext fun f => rfl
  have hInv1' : (1 - LinearMap.toContinuousLinearMap (-∑ q, RCterm' (blockSiteOp hG S DD U)
        (blockDirichletMixed hM hR hme heM hD hG U q)
        (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (hCDir S hM hR hD q)
        (blockDirichletLocalInv hM hR hme heM hD hG U q)) *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD)) * Inv = 1 := by
    rw [← hRE]
    exact hInv1
  have h : LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD U) =
      LinearMap.toContinuousLinearMap
          (WalkIdentities.G0 (hCDir S hM hR hD) (blockDirichletLocalInv hM hR hme heM hD hG U)) *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) * Inv *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) :=
    block_inverse_of_inv hG hM hR hme heM hD U hKl Inv hInv1'
  have hE : LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) *
      LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) =
      LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (blockSiteCorner_idem hG S DD) f
  have hRE2 : LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD) =
      LinearMap.toContinuousLinearMap (-∑ q, rcSummand hG hme heM hD q U) *
        LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD) :=
    ContinuousLinearMap.ext fun f => rfl
  have hInv2' : Inv * (1 - LinearMap.toContinuousLinearMap (-∑ q, rcSummand hG hme heM hD q U) *
      LinearMap.toContinuousLinearMap (blockSiteCorner hG S DD)) = 1 := by
    rw [← hRE2]
    exact hInv2
  rw [h]
  exact split_comp _ _ (LinearMap.toContinuousLinearMap (-∑ q, rcSummand hG hme heM hD q U)) Inv _ hE hInv2'
    (corner_comp_PB hG)

end WalkFamilies
end CoreLean

end
