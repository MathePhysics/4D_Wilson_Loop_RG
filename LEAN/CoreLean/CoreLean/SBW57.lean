import CoreLean.SBW56

/-! # `lem:scalar-block-inverse-walks`: the series and the block inverse, for one sequence

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the series and the block inverse" (l. 9946). For one
sequence of domains and families of sources, at a common rate `δ`, of `𝒜 = Q'G'`, `𝒢 = G'` (exponent `2`), and of the
terms of one cube `𝒬_□`, `𝒵_□`, `𝒵'_□`, `ℰ_□`, `𝓘_□`: `rc_family` gives the family of `R_C` with `(θ_C, 0, δ/4)`;
`lem:walk-expansion-product`(ii), under `c₁(½, δ/8)N''θ_C ≤ ½`, the family of `Σ_{n≥1}R_C^n` with `(2θ_C, 0, δ/8)` and the
inverse of `I - R_C`; `lem:walk-expansion-product`(i) its product with the family `𝓘_□`, with
`(c₁(¼, δ/8)N''B_I·2θ_C, -4, δ/16)`; the union with the family `𝓘_□` has the constant
`B_I(1 + 2c₁(¼, δ/8)N''θ_C) ≤ 2B_I`. Composed with `P_𝐁` it is a family of data (`IsWalkFamily.to_pt`), and at the
admissible quadruples where `rc_term_eq` and `block_inverse_of_inv` apply it is an expansion of `(Q'G'²Q'^*)^{-1}`
(`RE_eq_sum`, `C0E_eq_sum`, `Cinv_split`).
* `expansion_of_eq`, `rcTerm_oneCube`, `sbi_family`. -/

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

omit [NeZero N] in
/-- An expansion of an operator is an expansion of an equal operator. -/
lemma expansion_of_eq {I : Type*} {K : I → Quad S N → CL} {Φ : Quad S N} {A B : CL}
    (h : IsWalkExpansion K Φ A) (e : A = B) : IsWalkExpansion K Φ B := e ▸ h

include hme heM in
/-- The term of `rc_family` formed with the one-cube families is `rcTermAt`. -/
lemma rcTerm_oneCube (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N) :
    rcTerm hD q.1 (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop Φ.U))
      (LinearMap.toContinuousLinearMap (Gaop Φ.U))
      (oneCubeT (hD := hD) (fun q _ U => Q1op hG hM hR hme heM hD q U) q.1 Φ)
      (oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op)) q.1 Φ)
      (oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Q1op hG hM hR hme heM hD q U : Op)) q.1 Φ)
      (oneCubeT (hD := hD) (fun q _ U => Ecomm hG hM hR hme heM hD q U) q.1 Φ) =
      rcTermAt hG hme heM hD q.2 Φ.U := by
  unfold oneCubeT rcTermAt
  simp only [dif_pos q.2]

include hme heM in
/-- **The family of the block inverse for one sequence**, from the input families on sources. -/
theorem sbi_family (RW : ℕ) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {cw δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 4 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {IA IG : Type} {ωA : IA → RWalk hD RW} {bA : IA → ℝ} {KA : IA → Quad S N → CL} {BA : ℝ}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → CL} {BG : ℝ}
    {ωQ ωZ1 ωZ2 ωE ωI : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {BQ BZ1 BZ2 BE BI : ℝ}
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
    (hI : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BI (-4) δ ωI (fun _ => BI)
      (fun q => oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1))
    (hIexp : ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
        oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
          hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1) Φ
        (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
          oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
            hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q Φ))
    (hBI : 0 ≤ BI)
    (hθ1 : (S.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BQ)) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BZ1) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW * (BA * BZ2) + BE) ≤ 1 / 2)
    (hθ2 : (S.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BQ)) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * BZ1) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW * (BA * BZ2) + BE) ≤ 1 / 2) :
    ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → CL),
      IsWalkFamily G (pointDataKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (2 * BI) (-4) (δ / 4 / 2 / 2) ω b K ∧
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
        IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD Φ.U)) := by
  obtain ⟨IR, ωR, bR, R, hRfam, hRexp⟩ := rc_family G hD RW h28 hsep hδ hr1 hlog hA hGf hQ hZ1 hZ2 hE
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨ωS, -, hSfam, hSexp⟩ := hwii (sourceKind (N := N) (S := S)) sourceKind_isBlockNorm
    (Qw (hM := hM) (hR := hR) (N := N) G cw) _ (δ / 4) ωR bR R hRfam (by positivity) hr2 hθ1
  have hI8 := hI.mono_rate (fun U f y => sourceKind_nonneg U f y) (show δ / 4 / 2 ≤ δ by linarith)
  have hI16 := hI.mono_rate (fun U f y => sourceKind_nonneg U f y) (show δ / 4 / 2 / 2 ≤ δ by linarith)
  obtain ⟨-, ωP, -, hPfam, hPexp⟩ := hwi (sourceKind (N := N) (S := S)) sourceKind sourceKind
    sourceKind_isBlockNorm sourceKind_isBlockNorm sourceKind_isBlockNorm
    (Qw (hM := hM) (hR := hR) (N := N) G cw) BI _ (-4) 0 (δ / 4 / 2) ωI (fun _ => BI) _ ωS _ _ hI8 hSfam
    (by positivity) hr3 (by
      have : (0 : ℝ) ≤ δ / 4 / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by positivity
      simpa using this)
  have hP' := hPfam.congr_params rfl (show (-4 : ℤ) + 0 = -4 by norm_num) rfl
  have hU := (hI16.sumElim hP').mono_const (B' := 2 * BI) (by
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.2 hθ2) hBI])
  refine ⟨_, _, _, _, hU.to_pt, fun Φ hadm hAx hGx hUc hWS hWT hΔ hKT hKl => ?_⟩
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
  obtain ⟨Inv, hInv1, hInv2, hInvx⟩ := hSexp Φ _ hadm hRx
  have hIx := expansion_of_eq (hIexp Φ hadm) (C0E_eq_sum hG hme heM hD Φ).symm
  have hPx := hPexp Φ _ _ hadm hIx hInvx
  have hfin := (IsWalkExpansion.sum hIx hPx).comp_PB
  rw [Cinv_split hG hme heM hD Φ.U hKl Inv hInv1 hInv2]
  exact hfin

end WalkFamilies
end CoreLean

end
