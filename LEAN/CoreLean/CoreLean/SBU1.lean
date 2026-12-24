module

public import CoreLean.SBW65

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the global block kernel is invertible at the good quadruples

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks` (l. 9946). The inverse `Inv` of `I - R_C` which the series
of `lem:walk-expansion-product`(ii) gives at an admissible quadruple makes `A' = XE + 1 - E` invertible
(`corner_inverse_of_inv`), and with it the compressed block kernel `P_𝐁 Q'G'Q'^* P_𝐁 + 1 - P_𝐁` of the sequence
(`block_inverse_of_site_corner`). The proof of `lem:g-walks` uses this invertibility (the identity of
`lem:projection-difference`(iii) at the sequence).
* `block_unit_of_inv`, `sbi_unit`. -/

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
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **The global block kernel is invertible** if the local block kernels are and `I - R_CE` has a right inverse. -/
theorem block_unit_of_inv (U : Config N (SequenceAverages.N0 S))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (Inv : CL)
    (hInv1 : (1 - LinearMap.toContinuousLinearMap
      ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD)) * Inv = 1) :
    IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) := by
  let E₀ : Op := blockSiteCorner hG S DD
  let X₀ := blockSiteOp hG S DD U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let E : CL := LinearMap.toContinuousLinearMap E₀
  let X : CL := LinearMap.toContinuousLinearMap X₀
  let C₀ : CL := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
  let R : CL := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
    (blockDirichletMixed hM hR hme heM hD hG U q)
    (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
  have hRE : LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q U) * blockSiteCorner hG S DD) =
      R * E := ContinuousLinearMap.ext fun f => rfl
  have hInv : (1 - R * E) * Inv = 1 := by
    rw [← hRE]
    exact hInv1
  obtain ⟨hId, hC⟩ := first_remainder_block_dirichlet hM hR hme heM hD hG U hKl
  have hE : E * E = E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (blockSiteCorner_idem hG S DD) f
  have hId' : X * C₀ * E = E - R * E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun hId f
  have hC' : E * C₀ = C₀ := ContinuousLinearMap.ext fun f => LinearMap.congr_fun hC f
  obtain ⟨hA, -⟩ := corner_inverse_of_inv X C₀ R E Inv hE (by rw [hC']) hId' hInv
  exact (block_inverse_of_site_corner hG S DD U hA).1

/-- **The global block kernel is invertible at the admissible quadruples** at which the families of `sbi_family`
expand and the facts of one cube hold, under `c₁(½, δ/8)N''θ_C ≤ ½`. -/
theorem sbi_unit (RW : ℕ) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {cw δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 4 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {IA IG : Type} {ωA : IA → RWalk hD RW} {bA : IA → ℝ} {KA : IA → Quad S N → CL} {BA : ℝ}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → CL} {BG : ℝ}
    {ωQ ωZ1 ωZ2 ωE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {BQ BZ1 BZ2 BE : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BA 2 δ ωA bA KA)
    (hGf : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BG 2 δ ωG bG KG)
    (hQ : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BQ (-4) δ ωQ (fun _ => BQ)
      (fun q => oneCubeT (hD := hD) (fun q _ U => Q1op hG hM hR hme heM hD q U) q.1))
    (hZ1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BZ1 (-4) δ ωZ1 (fun _ => BZ1)
      (fun q => oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op)) q.1))
    (hZ2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BZ2 (-2) δ ωZ2 (fun _ => BZ2)
      (fun q => oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Q1op hG hM hR hme heM hD q U : Op)) q.1))
    (hE : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BE 0 δ ωE (fun _ => BE)
      (fun q => oneCubeT (hD := hD) (fun q _ U => Ecomm hG hM hR hme heM hD q U) q.1))
    (hθ1 : (S.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BQ)) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BZ1) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW * (BA * BZ2) + BE) ≤ 1 / 2) :
    ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      IsWalkExpansion KA Φ (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop Φ.U)) →
      IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (Gaop Φ.U)) →
      (∀ μ x, Φ.U μ x ∈ G.complexified) →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) →
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
        ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T Φ.U y x ∈ G.complexified) →
      IsUnit (DeltaC S Φ.U) →
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
        IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
          (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq Φ.U
            (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) Φ.U)))) →
      (∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
        let C := scalarCubeDir (S := S) hM hR hme heM hD q
        IsUnit (ckern (piB T hG C)
          (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 C)
            (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
            (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))) →
      IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) := by
  obtain ⟨bR, hRfam, hRexp⟩ := rc_family G hD RW h28 hsep hδ hr1 hlog hA hGf hQ hZ1 hZ2 hE
  obtain ⟨-, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨ωS, -, -, hSexp⟩ := hwii (sourceKind (N := N) (S := S)) sourceKind_isBlockNorm
    (Qw (hM := hM) (hR := hR) (N := N) G cw) _ (δ / 4) _ bR _ hRfam (by positivity) hr2 hθ1
  intro Φ hadm hAx hGx hUc hWS hWT hΔ hKT hKl
  have hsum : (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      rcTerm hD q.1 (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop Φ.U))
        (LinearMap.toContinuousLinearMap (Gaop Φ.U))
        (oneCubeT (hD := hD) (fun q _ U => Q1op hG hM hR hme heM hD q U) q.1 Φ)
        (oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op)) q.1 Φ)
        (oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Q1op hG hM hR hme heM hD q U : Op)) q.1 Φ)
        (oneCubeT (hD := hD) (fun q _ U => Ecomm hG hM hR hme heM hD q U) q.1 Φ)) =
      LinearMap.toContinuousLinearMap ((-∑ q, rcSummand hG hme heM hD q Φ.U) * blockSiteCorner hG S DD) := by
    rw [RE_eq_sum hG hme heM hD Φ.U hUc hWS hWT hΔ hKT]
    exact Finset.sum_congr rfl fun q _ => rcTerm_oneCube hG hme heM hD q Φ
  have hRx := expansion_of_eq (hRexp Φ _ _ hadm hAx hGx) hsum
  obtain ⟨Inv, hInv1, -, -⟩ := hSexp Φ _ hadm hRx
  exact block_unit_of_inv hG hme heM hD Φ.U hKl Inv hInv1

end WalkFamilies
end CoreLean

end
