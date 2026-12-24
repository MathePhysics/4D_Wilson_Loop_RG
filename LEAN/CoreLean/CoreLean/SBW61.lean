module

public import CoreLean.SBW60

@[expose] public section

/-! # `lem:scalar-block-inverse-walks` for one sequence of domains

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9922) and its proof (l. 9929–9946), for one sequence: from the
cube inputs and the block bounds of the five terms of one cube at the configurations small on `□̃⁹`
(`cube_src_families`), the families of `Q'G_a` and `G_a` with their expansions (`sup_src_families`), and the facts at the
configurations of `thm:walks` (`good_config`), the family of `(Q'G'²Q'^*)^{-1}` of `sbi_family` is an expansion at
every admissible quadruple whose configuration is as in `thm:walks`. The local kernels at such a quadruple are invertible
because the quadruple is small on `□̃⁹` for every cube (`adm_qsmall`, `qsmall_le`) and the cube inputs hold there.
* `sbi_per_seq`. -/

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

include hme heM in
/-- **`lem:scalar-block-inverse-walks` for one sequence**, from the inputs of one cube, the families of `Q'G_a` and
`G_a`, and the facts at the configurations of `thm:walks`, under the conditions of `sbi_family` on `θ_C`. -/
theorem sbi_per_seq (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) (hRW : 2 ≤ RW)
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {cw c aw bI bQ bZ1 bZ2 bE θ δ : ℝ} (hcw : cw ≤ c) (hbI : 0 ≤ bI) (hbQ : 0 ≤ bQ) (hbZ1 : 0 ≤ bZ1)
    (hbZ2 : 0 ≤ bZ2) (hbE : 0 ≤ bE) (hθ : 0 < θ) (hδ : 0 < δ) (hδθ : δ ≤ θ / 2 / 2)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHI : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
        (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
          blockSiteCorner hG S DD : Op) (enl q 4) bI (-4) θ)
    (hHQ : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (Q1op hG hM hR hme heM hD q U) (enl q 4) bQ (-4) θ)
    (hHZ1 : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
        (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Q1op hG hM hR hme heM hD q U : Op) (enl q 6) bZ1 (-4) (θ / 2 / 2))
    (hHZ2 : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
        (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op) (enl q 6) bZ2 (-2)
        (θ / 2 / 2))
    (hHE : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (Ecomm hG hM hR hme heM hD q U) (enl q 4) bE 0
        (θ / 2))
    {IA IG : Type} {ωA : IA → RWalk hD RW} {bA : IA → ℝ} {KA : IA → Quad S N → CL} {BA : ℝ}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → CL} {BG : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BA 2 δ ωA bA KA)
    (hGf : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      BG 2 δ ωG bG KG)
    (hAx : ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → IsWalkExpansion KA Φ (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop Φ.U)))
    (hGx : ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (Gaop Φ.U)))
    (hgood : ∀ U : Config N (SequenceAverages.N0 S), WalkConfig G S Set.univ aw U →
      (∀ μ x, U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
        ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
      IsUnit (DeltaC S U))
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 4 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hθ1 : (S.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * bQ)) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * bZ1) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW * (BA * bZ2) + bE) ≤ 1 / 2)
    (hθ2 : (S.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * bQ)) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 * (BA * BG * bZ1) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW * (BA * bZ2) + bE) ≤ 1 / 2) :
    ∃ b : SbiIdx hD ωA ωG (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 2 hRW)
        (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _)) → ℝ,
      IsWalkFamily G (pointDataKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (2 * bI) (-4) (δ / 4 / 2 / 2) (sbiWalk hD (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _)))
        b (sbiOp hG hme heM hD KA KG) ∧
      ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ ∧
        WalkConfig G S Set.univ aw Φ.U →
        IsWalkExpansion (sbiOp hG hme heM hD (ωA := ωA) (ωG := ωG) (ωQ := cubeWalk hD RW 0 (Nat.zero_le _))
          (ωZ1 := cubeWalk hD RW 2 hRW) (ωZ2 := cubeWalk hD RW 2 hRW) (ωE := cubeWalk hD RW 0 (Nat.zero_le _))
          (ωI := cubeWalk hD RW 0 (Nat.zero_le _)) KA KG) Φ
          (LinearMap.toContinuousLinearMap (blockSiteInverse hG S DD Φ.U)) := by
  have hn := fun U f y => sourceKind_nonneg (N := N) (S := S) U f y
  obtain ⟨hQ, hZ1, hZ2, hE, hI, hIx⟩ :=
    cube_src_families hG hme heM hD he hm2 hnn RW hRW hcw hbI hbQ hbZ1 hbZ2 hbE hθ hIn hHI hHQ hHZ1 hHZ2 hHE
  obtain ⟨b, hfam, hexp⟩ := sbi_family hG hme heM hD RW h28 hsep hδ hr1 hlog hr2 hr3 hA hGf
    (hQ.mono_rate hn hδθ) (hZ1.mono_rate hn hδθ) (hZ2.mono_rate hn hδθ) (hE.mono_rate hn hδθ)
    (hI.mono_rate hn hδθ) hIx hbI hθ1 hθ2
  refine ⟨b, hfam, fun Φ hΦ => ?_⟩
  obtain ⟨hadm, hwc⟩ := hΦ
  obtain ⟨hUc, hWS, hWT, hΔ⟩ := hgood Φ.U hwc
  have hIn' : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q), CubeIn hme heM hD hG hq Φ.U :=
    fun q hq => by
      obtain ⟨α, α₁, h1, h2, h3, h4⟩ := qsmall_le hcw (adm_qsmall hq 0 (hadm.mono (Set.subset_univ _)))
      exact hIn q hq Φ.U α α₁ h1 h2 h3 h4
  exact hexp Φ hadm (hAx Φ hadm hwc) (hGx Φ hadm hwc) hUc hWS hWT hΔ (fun q hq => (hIn' q hq).2.2.2)
    (fun q hq => (hIn' q hq).2.2.1)

end WalkFamilies
end CoreLean

end
