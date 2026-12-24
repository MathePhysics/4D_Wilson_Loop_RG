module

public import CoreLean.VW4g1

@[expose] public section

/-! # `lem:vertex-walks`(i) on one sequence

BALABAN_CORE.tex, proof of `lem:vertex-walks`(i) (l. 10200–10202), on one sequence. With `Ω_D = 𝕋`, `R = π₀ - P`
(`RsD` is `Rop`, and `π₀ = piF0` on `D = 𝕋`), and `Σ_□h_□² = 1` (`partition_site`), `RD^*_𝐔 = πD^*_𝐔 - (Σ_□h²_□)PD^*_𝐔`;
with `G' = πG_a = G_aπ` (`Gp_S_eq`), `λ_A = G'RD^*_𝐔A = G_aπRD^*_𝐔A`. The families of `vw_i_products` are therefore
expansions of `RD^*_𝐔` and of `A ↦ λ_A` at the good quadruples.
* `vw_rds_eq`, `vw_lam_eq`, `vw_i_perS`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

variable {G : GaugeGroup N} (hG : G.LieInput) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- `Σ_□h_□²`. -/
def vwSum : F0 →L[ℂ] F0 :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))

omit [NeZero N] in
lemma vwSum_apply (g : F0) : vwSum (N := N) hD g = g := by
  rw [vwSum, ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact partition_site hD g (fun x hx => absurd (Set.mem_univ _) hx)

omit [NeZero N] in
/-- The finite family `(h²_□)_□` is an expansion of `Σ_□h²_□`. -/
lemma vwSum_exp (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
      LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))) Φ (vwSum (N := N) hD) := fun f => by
  rw [vwSum, ContinuousLinearMap.sum_apply]
  exact hasSum_fintype _

/-- **`RD^*_𝐔 = πD^*_𝐔 - (Σ_□h²_□)PD^*_𝐔`** on `Ω_D = 𝕋`. -/
lemma vw_rds_eq (U : Config N (SequenceAverages.N0 S)) :
    LinearMap.toContinuousLinearMap
        (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD ∘ₗ Ds1L (aC S) U) =
      (piL hG S).comp (LinearMap.toContinuousLinearMap (Ds1L (aC S) U)) +
        (-ContinuousLinearMap.id ℂ F0).comp ((vwSum (N := N) hD).comp
          ((LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)).comp
            (LinearMap.toContinuousLinearMap (Ds1L (aC S) U)))) := by
  refine ContinuousLinearMap.ext fun A => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, vwSum_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply]
  show (piF0 hG DD - PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD) (Ds1L (aC S) U A) =
    piF0 hG Set.univ (Ds1L (aC S) U A) + -(PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
      (Ds1L (aC S) U A))
  rw [Set.preimage_univ, LinearMap.sub_apply, sub_eq_add_neg]

/-- **`λ_A = G_aπRD^*_𝐔A`** at a configuration in `G^c` with transports in `G^c` and `Δ'` invertible. -/
lemma vw_lam_eq (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S Φ.U)) :
    LinearMap.toContinuousLinearMap (lamD hG DD Φ) =
      ((LinearMap.toContinuousLinearMap (Gaop Φ.U)).comp (piL hG S)).comp
        ((piL hG S).comp (LinearMap.toContinuousLinearMap (Ds1L (aC S) Φ.U)) +
          (-ContinuousLinearMap.id ℂ F0).comp ((vwSum (N := N) hD).comp
            ((LinearMap.toContinuousLinearMap
              (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)).comp
              (LinearMap.toContinuousLinearMap (Ds1L (aC S) Φ.U))))) := by
  rw [← vw_rds_eq hG hD Φ.U]
  obtain ⟨-, h2⟩ := Gp_S_eq hG Φ.U hUc hWS hΔ
  have h1 := (Gp_S_eq hG Φ.U hUc hWS hΔ).1
  refine ContinuousLinearMap.ext fun A => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  show Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (Ds1L (aC S) Φ.U A)) =
    Gaop Φ.U (piF0 hG Set.univ
      (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD (Ds1L (aC S) Φ.U A)))
  rw [h1, h2]
  rfl

/-- **`lem:vertex-walks`(i) on one sequence.** -/
theorem vw_i_perS {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 2 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {good : Quad S N → Prop} (hP : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hgood : ∀ Φ, good Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC S Φ.U))
    {BD BP BG : ℝ} {ID IP IG : Type}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F1 →L[ℂ] F0}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F0 →L[ℂ] F0}
    {ωS : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    (hωS : ∀ q, (ωS q).cubes = [(q.1, 0)])
    (hDf : IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 BD 0 δ ωD bD KD)
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 BP (-1) δ ωP bP KP)
    (hGf : IsWalkFamily G sourceKind (fieldLapKind β) 𝔔 BG 1 δ ωG bG KG)
    (eD : ∀ Φ, good Φ → IsWalkExpansion KD Φ (LinearMap.toContinuousLinearMap (Ds1L (aC S) Φ.U)))
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ
      (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)))
    (eG : ∀ Φ, good Φ → IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (Gaop Φ.U))) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CR := Real.sqrt N * BD + 1 * (c 1 * (S.L : ℝ) * 1 * (c 0 * BP * BD))
    let CL := c 2 * (Real.sqrt N * BG) * CR
    (∃ b : vwRI ωD ωP ωS → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 CR 0 (δ / 4) (vwRW ωD ωP ωS) b
        (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) KD KP
        (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
        LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1)))) ∧
      ∀ Φ, good Φ → IsWalkExpansion (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) KD KP
        (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
        LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1)))) Φ (LinearMap.toContinuousLinearMap
        (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD ∘ₗ Ds1L (aC S) Φ.U))) ∧
    ∃ b : vwLI ωD ωP ωS ωG → ℝ,
      IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 CL 1 (δ / 8) (vwLW ωD ωP ωS ωG) b
        (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) (ωG := ωG) KD KP
        (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
        LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))) KG) ∧
      ∀ Φ, good Φ → IsWalkExpansion (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) (ωG := ωG) KD KP
        (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
        LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))) KG) Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ)) := by
  intro c CR CL
  have hSf := Sfac_family hD RW (G := G) 𝔔 β hδ.le ωS hωS
  obtain ⟨⟨b₁, h₁, x₁⟩, b₂, h₂, x₂⟩ := vw_i_products hG β hsep hδ hr hDf hPf hSf hGf
  refine ⟨⟨b₁, h₁, fun Φ hΦ => ?_⟩, b₂, h₂, fun Φ hΦ => ?_⟩
  · rw [vw_rds_eq hG hD Φ.U]
    exact x₁ Φ (hP Φ hΦ) _ _ _ (eD Φ hΦ) (eP Φ hΦ) (vwSum_exp hD Φ)
  · obtain ⟨hUc, hWS, hΔ⟩ := hgood Φ hΦ
    rw [vw_lam_eq hG hD Φ hUc hWS hΔ]
    exact x₂ Φ (hP Φ hΦ) _ _ _ _ (eD Φ hΦ) (eP Φ hΦ) (vwSum_exp hD Φ) (eG Φ hΦ)

end WalkFamilies
end CoreLean

end
