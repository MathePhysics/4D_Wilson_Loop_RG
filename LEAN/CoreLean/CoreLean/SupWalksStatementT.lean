module

public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # The statement of `lem:sup-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9912–9914. `SupWalksStatementT` is `SupWalksStatement` (`WalkLemmaStatements.lean`) with the
torus as the Dirichlet domain (decision (A) of the plan of §10, as for `ScalarWalkExpansionStatementT`): the hypothesis
`WideDom S (S.ef ⁻¹' Ω_D)` holds there and is dropped, and `G'` is the inverse compressed to all sites. The walks are
sequences of cubes of `𝒟` (core l. 9815): the first cube of an index lies in `𝒟`, the others do by the adjacency. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:sup-walks`** (core l. 9912) at `Ω_D = 𝕋`: `SupWalksStatement` for the Dirichlet domain `Set.univ`, with the
walks indexed by the sequences of adjacent cubes whose first cube lies in `𝒟`. -/
def SupWalksStatementT (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Cn Bsf Cw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Cn ∧ 0 < Bsf ∧ 0 < Cw ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Glat := fun U : Config N (SequenceAverages.N0 S) =>
    cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (Δ U)
  let J := {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  ∀ (𝒟 : Option (Bool × Fin 4)) (lQ rQ : Bool),
  let p : ℤ := if 𝒟 = none then 2 else 1
  let fac : ℂ := if 𝒟 = none then a0c ^ 2 else a0c
  let Lq := fun U : Config N (SequenceAverages.N0 S) => if lQ then Qd S U else 1
  let Rq := fun U : Config N (SequenceAverages.N0 S) => if rQ then Qsd S U else 1
  let κi := if rQ then pointDataKind (N := N) (S := S) else sourceKind
  let κo := if lQ then pointDataKind (N := N) (S := S) else sourceKind
  let m : ℝ := 2 ^ (lQ.toNat + rQ.toNat)
  -- `𝒟G'_ω`
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (fac • (Lq Φ.U * diffSel Φ.U 𝒟 *
        WalksG.walkTerm (Δ Φ.U) (hCDir (N := N) S hM hR hD) (Gloc Φ.U) j.1.1 j.1.2 * Rq Φ.U))
    IsWalkFamily G κi κo 𝔔 (m * (48 * Cn * Bsf)) p (δsf / 2) ω (fun j => m * (24 * Cn * Bsf) * (Cw / Mw) ^ j.1.2.length)
      K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      (LinearMap.toContinuousLinearMap (fac • (Lq Φ.U * diffSel Φ.U 𝒟 * Glat Φ.U * Rq Φ.U)))) ∧
  -- `G'^T_ω𝒟'`
  ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (fac • (Lq Φ.U * scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟 * Rq Φ.U))
    IsWalkFamily G κi κo 𝔔 (m * (48 * Cn * Bsf)) p (δsf / 2) ω (fun j => m * (24 * Cn * Bsf) * (Cw / Mw) ^ j.1.2.length)
      K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      (LinearMap.toContinuousLinearMap (fac • (Lq Φ.U * Glat Φ.U * diffSel Φ.U 𝒟 * Rq Φ.U)))

end WalkFamilies
end CoreLean
