module

public import CoreLean.SBW59
public import CoreLean.SupWalksStatementT

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the families `𝒜 = Q'G_a` and `𝒢 = G_a` on sources

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the first sum is expanded
with "the families `Q'G'_ω`, `G'_ω` (Lemma `lem:sup-walks`)". `lem:sup-walks` (`SupWalksStatementT`) with `𝒟 = 1` gives
the family of `a₀²Q'G'_ω` from sources to data and that of `a₀²G'_ω` from sources to sources, with the exponent `2`, the
constants `2·48C_nB_sf` and `48C_nB_sf` and the rate `δ_sf/2`, expansions of `a₀²Q'G'` and `a₀²G'` at the configurations
of `thm:walks`. Since `Q'` has values in the functions vanishing off `𝐁`, the first is a family of sources as well
(`famA_src`). `G_a = a₀²G'` (`Gaop`).
* `SupIdx`, `supWalk`, `supG`, `supKA`, `supKG`, `sup_src_families`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The indices of the families of `lem:sup-walks`: the chains of adjacent cubes of `𝒟`. -/
abbrev SupIdx {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] : Type :=
  {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}

/-- **The walks of the chains**, `(□₀, 0), …, (□_n, 0)`. -/
abbrev supWalk {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (j : SupIdx hD) : RWalk hD RW :=
  scalarWalk hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2

/-- The term `G'_ω` of a chain. -/
abbrev supG {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (j : SupIdx hD)
    (Φ : Quad S N) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir S hM hR hD)
    (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q)) j.1.1 j.1.2

/-- **The terms `a₀²Q'G'_ω` of the family of `𝒜 = Q'G_a`.** -/
abbrev supKA {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (j : SupIdx hD)
    (Φ : Quad S N) : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • (Qd S Φ.U * supG hme heM hD j Φ))

/-- **The terms `a₀²G'_ω` of the family of `𝒢 = G_a`.** -/
abbrev supKG {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (j : SupIdx hD)
    (Φ : Quad S N) : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • supG hme heM hD j Φ)

/-- **The families of `Q'G_a` and `G_a` on sources**, from `lem:sup-walks`. -/
theorem sup_src_families (G : GaugeGroup N) (hsup : SupWalksStatementT G) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) :
    ∃ (m₀ e₀ mw : ℕ) (aw cw Cn Bsf Cw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Cn ∧ 0 < Bsf ∧ 0 < Cw ∧ 0 < δsf ∧
    ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
    ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∃ (bA bG : SupIdx hD → ℝ),
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (2 * (48 * Cn * Bsf)) 2 (δsf / 2) (supWalk hD RW) bA (supKA hme heM hD) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (48 * Cn * Bsf) 2 (δsf / 2) (supWalk hD RW) bG (supKG hme heM hD) ∧
      ∀ Φ : Quad S N, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        WalkConfig G S ΩD aw Φ.U →
        IsWalkExpansion (supKA hme heM hD) Φ (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop ΩD Φ.U)) ∧
        IsWalkExpansion (supKG hme heM hD) Φ (LinearMap.toContinuousLinearMap (Gaop ΩD Φ.U)) := by
  obtain ⟨m₀, e₀, mw, aw, cw, Cn, Bsf, Cw, δsf, haw, hcw, hCn, hBsf, hCw, hδ, h⟩ := hsup R₀ h28
  refine ⟨m₀, e₀, mw, aw, cw, Cn, Bsf, Cw, δsf, haw, hcw, hCn, hBsf, hCw, hδ, ?_⟩
  intro S hSL hM hR e m' hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW ΩD hD hWD
  obtain ⟨ωA, hcA, hAfam, hAexp⟩ := (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD none true false).1
  obtain ⟨ωG, hcG, hGfam, hGexp⟩ := (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD none false false).1
  -- the walks of the two families are the walks of the chains
  obtain rfl : ωA = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcA j)
  obtain rfl : ωG = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcG j)
  have hA1 : IsWalkFamily G (sourceKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (2 * (48 * Cn * Bsf)) 2 (δsf / 2) (supWalk hD RW)
      (fun j => 2 * (24 * Cn * Bsf) * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • (Qd S Φ.U *
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q))
          j.1.1 j.1.2))) := by
    convert hAfam using 1
    · rfl
    · rfl
    · norm_num
    · rfl
    · funext j
      norm_num
    · funext j Φ
      simp [diffSel]
  refine ⟨_, _, famA_src hA1 le_rfl le_rfl,
    (hGfam.congr_params (B' := 48 * Cn * Bsf) (p' := 2) (by norm_num) rfl rfl).recast rfl rfl (fun _ => rfl)
      (fun j Φ => by simp [diffSel]), fun Φ hadm hwc => ⟨?_, ?_⟩⟩
  · convert hAexp Φ ⟨hadm, hwc⟩ using 1
    · funext j Φ
      simp [diffSel]
    · congr 1
      simp [Gaop, Gp', diffSel]
  · convert hGexp Φ ⟨hadm, hwc⟩ using 1
    · funext j Φ
      simp [diffSel]
    · congr 1

end WalkFamilies
end CoreLean

end
