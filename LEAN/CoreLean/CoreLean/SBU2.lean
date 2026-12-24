module

public import CoreLean.SBU1

@[expose] public section

/-! # `lem:scalar-block-inverse-walks` with the invertibility of the global block kernel

The thresholds of `scalar_block_inverse_walks_T` also give, at the good quadruples, the invertibility of the global
block kernel `P_𝐁 Q'G'Q'^* P_𝐁 + 1 - P_𝐁` (`sbi_unit`), which the identity of `lem:g-walks` uses.
* `sbi_per_seq_unit`, `scalar_block_inverse_walks_unit_T`. -/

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
/-- **The global block kernel is invertible at the good quadruples of one sequence**, from the inputs of one cube, the families of `Q'G_a` and
`G_a`, and the facts at the configurations of `thm:walks`, under the conditions of `sbi_family` on `θ_C`. -/
theorem sbi_per_seq_unit (he : 2 ≤ e) (hm2 : 2 ≤ m')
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
    ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ ∧
        WalkConfig G S Set.univ aw Φ.U →
      IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) := by
  have hn := fun U f y => sourceKind_nonneg (N := N) (S := S) U f y
  obtain ⟨hQ, hZ1, hZ2, hE, hI, hIx⟩ :=
    cube_src_families hG hme heM hD he hm2 hnn RW hRW hcw hbI hbQ hbZ1 hbZ2 hbE hθ hIn hHI hHQ hHZ1 hHZ2 hHE
  have hU := sbi_unit hG hme heM hD RW h28 hsep hδ hr1 hlog hr2 hA hGf
    (hQ.mono_rate hn hδθ) (hZ1.mono_rate hn hδθ) (hZ2.mono_rate hn hδθ) (hE.mono_rate hn hδθ) hθ1
  intro Φ hΦ
  obtain ⟨hadm, hwc⟩ := hΦ
  obtain ⟨hUc, hWS, hWT, hΔ⟩ := hgood Φ.U hwc
  have hIn' : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q), CubeIn hme heM hD hG hq Φ.U :=
    fun q hq => by
      obtain ⟨α, α₁, h1, h2, h3, h4⟩ := qsmall_le hcw (adm_qsmall hq 0 (hadm.mono (Set.subset_univ _)))
      exact hIn q hq Φ.U α α₁ h1 h2 h3 h4
  exact hU Φ hadm (hAx Φ hadm hwc) (hGx Φ hadm hwc) hUc hWS hWT hΔ (fun q hq => (hIn' q hq).2.2.2)
    (fun q hq => (hIn' q hq).2.2.1)

end WalkFamilies
end CoreLean

end

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- **`lem:scalar-block-inverse-walks`** (core l. 9922) at `Ω_D = 𝕋`, with the invertibility of the global block
kernel at the good quadruples, for the same thresholds. -/
theorem scalar_block_inverse_walks_unit_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
    ∃ (m₀ e₀ mw : ℕ) (aw cw Bsf δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bsf ∧ 0 < δsf ∧
    ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
    ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
    (∃ b : SbiIdx hD (supWalk hD RW) (supWalk hD RW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 2 hRW)
        (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _)) → ℝ,
      IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bsf) (-4)
        (δsf / 2 ^ 8) (sbiWalk hD (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _))) b
        (sbiOp hG hme heM hD (supKA hme heM hD) (supKG hme heM hD)) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ ∧
        WalkConfig G S Set.univ aw Φ.U → IsWalkExpansion (sbiOp hG hme heM hD (ωA := supWalk hD RW)
          (ωG := supWalk hD RW) (ωQ := cubeWalk hD RW 0 (Nat.zero_le _)) (ωZ1 := cubeWalk hD RW 2 hRW)
          (ωZ2 := cubeWalk hD RW 2 hRW) (ωE := cubeWalk hD RW 0 (Nat.zero_le _))
          (ωI := cubeWalk hD RW 0 (Nat.zero_le _)) (supKA hme heM hD) (supKG hme heM hD)) Φ
          (LinearMap.toContinuousLinearMap (blockSiteInverse hG S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
            Φ.U))) ∧
    ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ ∧
        WalkConfig G S Set.univ aw Φ.U →
      IsUnit (ckern (piB S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
        (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1
            (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
          (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U)
          (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U))) := by
  intro R₀ h28 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  obtain ⟨m₀s, e₀s, mws, aws, cws, Cn, Bss, Cw, δs, haws, hcws, hCn, hBss, hCw, hδs, hsupS⟩ :=
    sup_src_families G (sup_walks_T G hGc hG hconn) R₀ h28
  obtain ⟨m0g, mwg, awg, hawg, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L (by omega)
  obtain ⟨m₀c, hm₀c, c, C₁, hc, hC₁0, hcube⟩ := cube_facts_uniform G hGc hG hconn (hS R₀) hh₀
  have hθ₀ := thetaC_pos R₀ N
  obtain ⟨δ, hδ1, hδθ0, hδ⟩ : ∃ δ : ℝ, δ ≤ δs / 2 ∧ δ ≤ thetaC R₀ N / 2 / 2 ∧ 0 < δ :=
    ⟨min (δs / 2) (thetaC R₀ N / 2 / 2), min_le_left _ _, min_le_right _ _,
      lt_min (by positivity) (by positivity)⟩
  have hBA : (0 : ℝ) ≤ 2 * (48 * Cn * Bss) := by positivity
  have hBG : (0 : ℝ) ≤ 48 * Cn * Bss := by positivity
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  obtain ⟨nT, hnT⟩ := pow_unbounded_of_one_lt
    (max (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw)
      (max ((R₀.toContSeq).r1 (1 / 4) δ) (max ((R₀.toContSeq).r1 (1 / 2) (δ / 4 / 2))
        (max ((R₀.toContSeq).r1 (1 / 4) (δ / 4 / 2)) (max (4 * 4 * Real.log R₀.L / δ)
          (max (2 * ((R₀.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 R₀.L RW) *
              Ktheta R₀ N RW δ (2 * (48 * Cn * Bss)) (48 * Cn * Bss) C₁)
            (2 * ((R₀.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 R₀.L RW) *
              Ktheta R₀ N RW δ (2 * (48 * Cn * Bss)) (48 * Cn * Bss) C₁))))))) hL1
  have hT1 := (le_max_left _ _).trans hnT.le
  have hT2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hnT.le
  have hT3 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT4 := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hnT.le
  have hT5 := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT6 := ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  have hT7 := ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnT.le
  obtain ⟨ne, hne⟩ := pow_unbounded_of_one_lt ((R₀.toContSeq).r1 1 (dirichletBlockRate R₀ N)) hL1
  have hxi : 0 < xiC N := by unfold xiC; positivity
  refine ⟨max (max m₀s m0g) m₀c, max e₀s ne, max (max 3 mws) (max mwg nT), min aws awg, min cws c,
    Real.sqrt N * (Real.sqrt N * (2 / xiC N)), 16 * δ, lt_min haws hawg, lt_min hcws hc, ?_, by positivity, ?_⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD
  have hhS : hS S = hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have hm2 : 2 ≤ m' := by omega
  have h21 : 21 * S.L ≤ S.L ^ (e - m') := by
    rw [show 21 * S.L = 21 * R₀.L by rw [hSL]]
    exact hRe
  have hmM3 : 3 ≤ S.mM := by omega
  have hX : (R₀.L : ℝ) ^ nT ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL1.le (by omega)
  have hr1e : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) := by
    rw [CoreLean.WalkLocal.dirichletBlockRate_congr hSL, r1_congrL hSL]
    refine hne.le.trans ?_
    push_cast
    rw [hSL]
    exact pow_le_pow_right₀ hL1.le (by omega)
  obtain ⟨hIn, hHI, hHQ, hHZ1, hHZ2, hHE⟩ :=
    hcube S hhS hmM3 hRM hnn hM hR hme heM he (by omega) h21 hr1e hD
  obtain ⟨bA, bG, hAf, hGf, hAGx⟩ := hsupS S hSL hM hR hme heM hT10 he (by omega)
    (by omega) (by omega) hRe hnn hRM (by rw [show (S.L : ℝ) = R₀.L by rw [hSL]] at hX ⊢; exact hT1.trans hX) RW hD
  obtain ⟨hr1, hlog, hr2, hr3, hθ1, hθ2⟩ := seq_thresholds S RW hδ hBA hBG hC₁0 (by omega)
    (by rw [r1_congrL hSL]; exact hT2.trans hX) (by rw [r1_congrL hSL]; exact hT3.trans hX)
    (by rw [r1_congrL hSL]; exact hT4.trans hX)
    (by rw [show (S.L : ℝ) = R₀.L by rw [hSL]] at hX ⊢; exact hT5.trans hX)
    (by rw [CoreLean.SFBounds.c1_congr hSL, Ktheta_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL]]
        exact hT6.trans hX)
    (by rw [CoreLean.SFBounds.c1_congr hSL, Ktheta_congr hSL, show countN2 S.L RW = countN2 R₀.L RW by rw [hSL]]
        exact hT7.trans hX)
  have hδθ : δ ≤ thetaC S N / 2 / 2 := by rw [thetaC_congrL hSL]; exact hδθ0
  have hK0 := KcC_nonneg S N
  have hbI : 0 ≤ Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4) := by positivity
  have hbE' : 0 ≤ Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) := by
    positivity
  have hbQ : 0 ≤ 2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))) := by
    positivity
  have hCl : 0 ≤ Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)
  have hbZ1 := zConst_nonneg S (thetaC S N) hCl hbE' (c1_nonneg (S := S) (1 / 2) (thetaC S N))
  have hbZ2 := z2Const_nonneg S (thetaC S N) hCl hbE' (c1_nonneg (S := S) (1 / 2) (thetaC S N))
    (c1_nonneg (S := S) 1 (dirichletBlockRate S N))
    (mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _) :
      (0 : ℝ) ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)))
  have hbE := ecommConst_nonneg S N C₁
  obtain ⟨b, hfam, hexp⟩ := sbi_per_seq hG hme heM hD he hm2 hnn RW hRW (by omega) hsep
    (min_le_right cws c) hbI hbQ hbZ1 hbZ2 hbE (thetaC_pos S N) hδ hδθ hIn hHI hHQ hHZ1 hHZ2 hHE
    (famG_src hAf (min_le_left cws c) hδ1) (famG_src hGf (min_le_left cws c) hδ1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).2)
    (fun U hwc => hgoodS S hSL hhS hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD U
      (walkConfig_mono (min_le_right aws awg) hwc))
    hr1 hlog hr2 hr3 hθ1 hθ2
  have hunit := sbi_per_seq_unit hG hme heM hD he hm2 hnn RW hRW (by omega) hsep
    (min_le_right cws c) hbI hbQ hbZ1 hbZ2 hbE (thetaC_pos S N) hδ hδθ hIn hHI hHQ hHZ1 hHZ2 hHE
    (famG_src hAf (min_le_left cws c) hδ1) (famG_src hGf (min_le_left cws c) hδ1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).1)
    (fun Φ hadm hwc => (hAGx Φ (admissible_Qw_mono (min_le_left cws c) hadm)
      (walkConfig_mono (min_le_left aws awg) hwc)).2)
    (fun U hwc => hgoodS S hSL hhS hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD U
      (walkConfig_mono (min_le_right aws awg) hwc))
    hr1 hlog hr2 hr3 hθ1 hθ2
  have hbIeq : Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4) =
      Real.sqrt N * (Real.sqrt N * (2 / xiC N)) := by
    rw [mul_assoc (Real.sqrt N) (KcC S N), KcC_a0]
  exact ⟨⟨b, hfam.congr_params (by rw [hbIeq]) rfl (by ring), fun Φ hΦ => hexp Φ hΦ⟩, hunit⟩

end WalkFamilies
end CoreLean

end
