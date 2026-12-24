module

public import CoreLean.SBW1
public import CoreLean.WalkPiFacts

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the identity of `R_C`, the algebra

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942): with
`𝒬_□ = Q'^*h_□C_□h_□` and `lem:domain-difference`(ii) applied to `F = 𝒬_□ν` and to `G'_□F`,
`R_C = -Σ_□((1 - χ_□)Q'G'G'𝒬_□ - χ_□Q'G'G'𝒵_□ - χ_□Q'G'𝒵'_□ + ℰ_□)`.

In the formalisation the summand of `R_CE` is `RCterm' X Y_□ X_□ χ_□ h_□ C_□ · E` (`first_remainder_block_dirichlet`),
with `X = EQ'G'G'Q'^*E`, `Y_□ = EQ'G'_□G'_□Q'^*E`, and `G' = πG_a`, `G'_□ = πG_{a,□}` (`pi_facts`: the inverse of the
concrete layer is `a₀²π` after the fine inverse). `rc_split` is the identity of the core in a ring, from the
commutations of `π` (with `G_a`, `G_{a,□}`, `Q'^*`, and `EQ' = Q'π`, `πE = E`) and the two instances of
`lem:domain-difference`(ii) (`hd1`, `hd2`); the four terms are those of the core with `𝒜 = Q'G_a`, `𝒢 = G_a`.
`Qd_pi_comm`, `Qsd_pi_comm`, `corner_Qd`, `pi_corner` are the commutations at a configuration whose block transports
lie in `G^c`.
* `rc_split`, `Qd_pi_comm`, `Qsd_pi_comm`, `corner_Qd`, `pi_corner`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse WalkIdentities

section Ring

variable {R : Type*} [Ring R]

/-- `E X_K = Q'KK'Q'^*E` when `X_K = EQ'(πK)(πK')Q'^*E` and `π` commutes with `K`, `K'`, `Q'^*`, `EQ' = Q'π`,
`πE = E`. -/
theorem corner_pair (E Qd Qs P K K' : R) (hPP : P * P = P) (hEQ : E * Qd = Qd * P) (hPQs : P * Qs = Qs * P)
    (hPE : P * E = E) (hK : P * K = K * P) (hK' : P * K' = K' * P) :
    E * Qd * (P * K) * (P * K') * Qs * E = Qd * K * K' * Qs * E := by
  have hEQ' : ∀ X, E * (Qd * X) = Qd * (P * X) := fun X => by rw [← mul_assoc, hEQ, mul_assoc]
  have hPP' : ∀ X, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hPP]
  have hK1 : ∀ X, P * (K * X) = K * (P * X) := fun X => by rw [← mul_assoc, hK, mul_assoc]
  have hK2 : ∀ X, P * (K' * X) = K' * (P * X) := fun X => by rw [← mul_assoc, hK', mul_assoc]
  have hQ1 : ∀ X, P * (Qs * X) = Qs * (P * X) := fun X => by rw [← mul_assoc, hPQs, mul_assoc]
  simp only [mul_assoc]
  rw [hEQ', hPP', hK1, hPP', hK2, hQ1, hPE]

/-- **The identity of `R_C`, one cube** (core l. 9939–9942): with `Q₁ = Q'^*Eh C hE` (the core's `𝒬_□`),
`RCterm'(X, Y_□, X_□, χ, h, C)E = (1 - χ)(Q'G_a)G_aQ₁ - χ(Q'G_a)G_a(ZG_{a,□}Q₁) - χ(Q'G_a)(ZG_{a,□}G_{a,□}Q₁)
+ [χX_□, h]ChE`. -/
theorem rc_split (E Qd Qs P Ga Gqa Z h C χ Xq Q₁ : R) (hQ₁ : Q₁ = Qs * E * h * C * h * E)
    (hPP : P * P = P) (hEQ : E * Qd = Qd * P) (hPQs : P * Qs = Qs * P) (hPE : P * E = E)
    (hPG : P * Ga = Ga * P) (hPGq : P * Gqa = Gqa * P)
    (hd1 : (Ga - Gqa) * Q₁ = -(Ga * Z * Gqa * Q₁))
    (hd2 : (Ga - Gqa) * Gqa * Q₁ = -(Ga * Z * Gqa * Gqa * Q₁)) :
    RCterm' (E * Qd * (P * Ga) * (P * Ga) * Qs * E) (E * Qd * (P * Gqa) * (P * Gqa) * Qs * E) Xq χ h C * E =
      (1 - χ) * (Qd * Ga) * Ga * Q₁ - χ * (Qd * Ga) * Ga * (Z * Gqa * Q₁) - χ * (Qd * Ga) * (Z * Gqa * Gqa * Q₁) +
        (χ * Xq * h - h * (χ * Xq)) * C * h * E := by
  have e1 : E * Qd * (P * Ga) * (P * Ga) * Qs * E * h * C * h * E = Qd * Ga * Ga * Q₁ := by
    rw [corner_pair E Qd Qs P Ga Ga hPP hEQ hPQs hPE hPG hPG, hQ₁]
    simp only [mul_assoc]
  have e2 : E * Qd * (P * Gqa) * (P * Gqa) * Qs * E * h * C * h * E = Qd * Gqa * Gqa * Q₁ := by
    rw [corner_pair E Qd Qs P Gqa Gqa hPP hEQ hPQs hPE hPGq hPGq, hQ₁]
    simp only [mul_assoc]
  set X := E * Qd * (P * Ga) * (P * Ga) * Qs * E with hX
  set Y := E * Qd * (P * Gqa) * (P * Gqa) * Qs * E with hY
  calc RCterm' X Y Xq χ h C * E
      = (1 - χ) * (X * h * C * h * E) + χ * (X * h * C * h * E - Y * h * C * h * E) +
          (χ * Xq * h - h * (χ * Xq)) * C * h * E := by unfold RCterm'; noncomm_ring
    _ = (1 - χ) * (Qd * Ga * Ga * Q₁) + χ * (Qd * Ga * Ga * Q₁ - Qd * Gqa * Gqa * Q₁) +
          (χ * Xq * h - h * (χ * Xq)) * C * h * E := by rw [e1, e2]
    _ = (1 - χ) * (Qd * Ga * Ga * Q₁) + χ * (Qd * (Ga * ((Ga - Gqa) * Q₁) + (Ga - Gqa) * Gqa * Q₁)) +
          (χ * Xq * h - h * (χ * Xq)) * C * h * E := by noncomm_ring
    _ = (1 - χ) * (Qd * Ga * Ga * Q₁) + χ * (Qd * (Ga * (-(Ga * Z * Gqa * Q₁)) + -(Ga * Z * Gqa * Gqa * Q₁))) +
          (χ * Xq * h - h * (χ * Xq)) * C * h * E := by rw [hd1, hd2]
    _ = _ := by noncomm_ring

end Ring

section Concrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- **`Q'π = πQ'`** at a configuration whose block transports lie in `G^c`. -/
theorem Qd_pi_comm (U : Config N (SequenceAverages.N0 S))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) :
    Qd S U * piF0 hG Set.univ = piF0 hG Set.univ * Qd S U := by
  classical
  refine LinearMap.ext fun v => funext fun z => ?_
  change extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (piF0 hG Set.univ v)) z =
    piF0 hG Set.univ (extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v)) z
  have hp : ∀ g : Fine → Mat, piF0 hG Set.univ g z = piProj hG (g z) := fun g => by simp [piF0]
  rw [hp]
  by_cases hz : z ∈ detB S.toDomSeq
  · rw [show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (piF0 hG Set.univ v)) z =
        Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (piF0 hG Set.univ v) (toBP S z hz) from dif_pos hz,
      show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v) z =
        Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v (toBP S z hz) from dif_pos hz,
      Qpseq_eq, Qpseq_eq, ptOfBP_toBP S z hz]
    have hj : (S.toDomSeq).sc z ≤ S.k := (S.toDomSeq).sc_le z
    have hlat := (S.mem_detB_iff_inLat z).mp hz
    simp only [avgW]
    rw [proj_smul, proj_sum]
    congr 1
    refine Finset.sum_congr rfl fun o ho => ?_
    have hx := phi_mem (S := S.toDomSeq) ((S.toDomSeq).sc z) hj hlat ho
    have hp' : ∀ (g : Fine → Mat) w, piF0 hG Set.univ g w = piProj hG (g w) := fun g w => by simp [piF0]
    rw [hp', proj_Ad hG (hWc z hz _ hx)]
  · rw [show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (piF0 hG Set.univ v)) z = 0 from dif_neg hz,
      show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v) z = 0 from dif_neg hz]
    simpa using (proj_smul hG 0 (0 : Mat)).symm

/-- **`πQ'^* = Q'^*π`** at a configuration whose block transports lie in `G^c`. -/
theorem Qsd_pi_comm (U : Config N (SequenceAverages.N0 S))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) :
    piF0 hG Set.univ * Qsd S U = Qsd S U * piF0 hG Set.univ := by
  classical
  refine LinearMap.ext fun μ => funext fun x => ?_
  change piF0 hG Set.univ (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S μ)) x =
    QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S (piF0 hG Set.univ μ)) x
  have hp : ∀ g : Fine → Mat, piF0 hG Set.univ g x = piProj hG (g x) := fun g => by simp [piF0]
  rw [hp, QpseqStar_eq, QpseqStar_eq]
  let y := bc S.toDomSeq x
  have hy : y ∈ detB S.toDomSeq := bc_mem_detB S x
  have hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show (S.toDomSeq).sc y = (S.toDomSeq).sc x from sc_bc _ _]
    rfl
  change piProj hG (Ad (Wf S U y x)⁻¹ (extB S (RpL S μ) y)) = Ad (Wf S U y x)⁻¹ (extB S (RpL S (piF0 hG Set.univ μ)) y)
  have hp' : ∀ (g : Fine → Mat) w, piF0 hG Set.univ g w = piProj hG (g w) := fun g w => by simp [piF0]
  rw [proj_Ad hG (inv_mem (hWc y hy x hx)), extB_RpL, extB_RpL, if_pos hy, if_pos hy, hp']

/-- **`EQ' = πQ'`** for the corner of the whole torus: the values of `Q'` are at the points of `𝐁`. -/
theorem corner_Qd (U : Config N (SequenceAverages.N0 S)) :
    blockSiteCorner hG S (S.ef ⁻¹' Set.univ) * Qd S U = piF0 hG Set.univ * Qd S U := by
  classical
  refine LinearMap.ext fun v => funext fun z => ?_
  change blockSiteCorner hG S (S.ef ⁻¹' Set.univ) (Qd S U v) z = piF0 hG Set.univ (Qd S U v) z
  have hp : piF0 hG Set.univ (Qd S U v) z = piProj hG (Qd S U v z) := by simp [piF0]
  rw [blockSiteCorner_apply, hp]
  by_cases hz : z ∈ detB S.toDomSeq
  · have hBD : z ∈ BD S (S.ef ⁻¹' Set.univ) :=
      Finset.mem_filter.2 ⟨hz, fun x _ => Set.mem_preimage.2 (Set.mem_univ _)⟩
    rw [if_pos hBD]
  · have hBD : z ∉ BD S (S.ef ⁻¹' Set.univ) := fun h => hz (BD_sub S _ h)
    have h0 : Qd S U v z = 0 := dif_neg hz
    rw [if_neg hBD, h0]
    simpa using (proj_smul hG 0 (0 : Mat)).symm

/-- **`πE = E`.** -/
theorem pi_corner (D : Set Fine) : piF0 hG Set.univ * blockSiteCorner hG S D = blockSiteCorner hG S D := by
  classical
  refine LinearMap.ext fun v => funext fun z => ?_
  change piF0 hG Set.univ (blockSiteCorner hG S D v) z = blockSiteCorner hG S D v z
  have hp : piF0 hG Set.univ (blockSiteCorner hG S D v) z = piProj hG (blockSiteCorner hG S D v z) := by
    simp [piF0]
  rw [hp, blockSiteCorner_apply]
  split_ifs
  · exact piProj_idem hG _
  · simpa using (proj_smul hG 0 (0 : Mat))

end Concrete

end WalkLocal
end CoreLean

end
