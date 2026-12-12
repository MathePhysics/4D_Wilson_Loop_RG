import CoreLean.SBW58

/-! # `lem:scalar-block-inverse-walks`: the five terms of one cube as families of sources

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9934–9937) and "all families below
are taken at the rate `δ_b`" (l. 9929). The families `𝓘_□`, `𝒬_□`, `𝒵_□`, `𝒵'_□`, `ℰ_□` of `IE_family`, `Q1_family`,
`Z1_family`, `Z2_family`, `Ecomm_family` are families from data. The products of `rc_family` are formed on sources
(`pointDataKind` is not a block norm on all site functions, FINDINGS 8 Dec 2026), so the inputs are read as sources
(`IsWalkFamily.src_in`: the block norm of sources dominates that of data), and the outputs of `𝓘_□` and `ℰ_□`, which vanish
off `𝐁` (`IE_offB`, `Ecomm_offB`), as sources (`IsWalkFamily.src_out`); all five are taken at the common rate `θ/4`
(`IsWalkFamily.mono_rate`), `θ` the rate of the block bounds of `𝓘_□` and `𝒬_□`.
* `oneCubeT_offB`, `cube_src_families`. -/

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

omit [NeZero N] in
/-- A term `oneCubeT` vanishes off `𝐁` if the operators of the cubes of `𝒟` do. -/
lemma oneCubeT_offB (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
    Config N (SequenceAverages.N0 S) → Op)
    (hop : ∀ q hq U f x, x ∉ detB S.toDomSeq → op q hq U f x = 0) (q : Cube S hM hR) (Φ : Quad S N)
    (f : Fine → Mat) (x : Fine) (hx : x ∉ detB S.toDomSeq) : oneCubeT (hD := hD) op q Φ f x = 0 := by
  unfold oneCubeT
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · rw [dif_pos hq]
    exact hop q hq Φ.U f x hx
  · rw [dif_neg hq]
    rfl

include hme heM in
/-- **The five terms of one cube as families of sources at the rate `θ/4`**, from the cube inputs and the block
bounds at the configurations small on `□̃⁹` with `α + α₁ ≤ c`, for `c_w ≤ c`; with the expansion of the family `𝓘_□`. -/
theorem cube_src_families (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) (hRW : 2 ≤ RW)
    {cw c bI bQ bZ1 bZ2 bE θ : ℝ} (hcw : cw ≤ c) (hbI : 0 ≤ bI) (hbQ : 0 ≤ bQ) (hbZ1 : 0 ≤ bZ1)
    (hbZ2 : 0 ≤ bZ2) (hbE : 0 ≤ bE) (hθ : 0 < θ)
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
        (θ / 2)) :
    ∃ ωQ ωZ1 ωZ2 ωE ωI : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        bQ (-4) (θ / 2 / 2) ωQ (fun _ => bQ)
        (fun q => oneCubeT (hD := hD) (fun q _ U => Q1op hG hM hR hme heM hD q U) q.1) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        bZ1 (-4) (θ / 2 / 2) ωZ1 (fun _ => bZ1)
        (fun q => oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U : Op)) q.1) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        bZ2 (-2) (θ / 2 / 2) ωZ2 (fun _ => bZ2)
        (fun q => oneCubeT (hD := hD) (fun q hq U => (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Q1op hG hM hR hme heM hD q U : Op)) q.1) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        bE 0 (θ / 2 / 2) ωE (fun _ => bE)
        (fun q => oneCubeT (hD := hD) (fun q _ U => Ecomm hG hM hR hme heM hD q U) q.1) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        bI (-4) (θ / 2 / 2) ωI (fun _ => bI)
        (fun q => oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q *
          blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
            hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
              hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q Φ) := by
  have hn := fun U f y => sourceKind_nonneg (N := N) (S := S) U f y
  have h4 : θ / 2 / 2 ≤ θ := by linarith
  have h2 : θ / 2 / 2 ≤ θ / 2 := by linarith
  obtain ⟨ωQ, -, hQ, -⟩ := Q1_family hme heM hD G hG he hm2 hnn RW hcw hbQ hθ hIn hHQ
  obtain ⟨ωZ1, -, hZ1, -⟩ := Z1_family hme heM hD G hG he hm2 hnn RW hRW hcw hbZ1 (by positivity) hIn hHZ1
  obtain ⟨ωZ2, -, hZ2, -⟩ := Z2_family hme heM hD G hG he hm2 hnn RW hRW hcw hbZ2 (by positivity) hIn hHZ2
  obtain ⟨ωE, -, hE, -⟩ := Ecomm_family hme heM hD G hG he hm2 hnn RW hcw hbE (by positivity) hIn hHE
  obtain ⟨ωI, -, hI, hIx⟩ := IE_family hme heM hD G hG he hm2 hnn RW hcw hbI hθ hIn hHI
  refine ⟨ωQ, ωZ1, ωZ2, ωE, ωI, (hQ.src_in).mono_rate hn h4, hZ1.src_in, hZ2.src_in,
    ((hE.src_out ?_).src_in).mono_rate hn h2, ((hI.src_out ?_).src_in).mono_rate hn h4, hIx⟩
  · exact fun q Φ f x hx => oneCubeT_offB hD _ (fun q _ U f x hx => Ecomm_offB hG hme heM hD q U f hx) q.1 Φ f x hx
  · exact fun q Φ f x hx => oneCubeT_offB hD _ (fun q _ U f x hx => IE_offB hG hme heM hD q U f hx) q.1 Φ f x hx

end WalkFamilies
end CoreLean

end
