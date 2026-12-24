module

public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # The statement of `lem:scalar-walk-expansion` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9815–9829. `ScalarWalkExpansionStatementT` is `ScalarWalkExpansionStatement`
(`WalkLemmaStatements.lean`) with the torus as the Dirichlet domain (decision (A) of the plan of §10, as for
`BlockInverseWalksStatementT`): the hypothesis `WideDom S (S.ef ⁻¹' Ω_D)` holds there and is dropped, and `G'` is the
inverse `a₀²(Δ'_𝖺)^{-1}` compressed to all sites. The walks are sequences of cubes of `𝒟` (core l. 9815): the first
cube of an index of `J` lies in `𝒟`, the others do by the adjacency. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:scalar-walk-expansion`** (core l. 9815) at `Ω_D = 𝕋`: `ScalarWalkExpansionStatement` for the Dirichlet
domain `Set.univ`. -/
def ScalarWalkExpansionStatementT (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bw Bw'' Cw δ0 : ℝ), 0 < aw ∧ 0 < cw ∧ 0 ≤ Bw ∧ 0 ≤ Bw'' ∧ 0 < Cw ∧ 0 < δ0 ∧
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
  let Gp := fun U : Config N (SequenceAverages.N0 S) =>
    a0c ^ 2 • cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (Δ U)
  let J := {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  -- (i) the walks of `G'`
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c ^ 2 • WalksG.walkTerm (Δ Φ.U) (hCDir (N := N) S hM hR hD) (Gloc Φ.U) j.1.1 j.1.2)
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 (2 * Bw) 1 (δ0 / 2) ω (fun j => Bw * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Gp Φ.U))) ∧
  -- (ii) the transposed walks
  ∀ μ : Fin 4, ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let T := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c • scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * DbwL S Φ.U μ)
    let K := fun (j : J) (Φ : Quad S N) =>
      (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((T j Φ).prod
          (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)))
    IsWalkFamily G sourceKind (divKind β) 𝔔 (2 * Bw'') 0 (δ0 / 2) ω (fun j => Bw'' * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      ((0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (a0c⁻¹ • Gp Φ.U * DbwL S Φ.U μ)).prod
          (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S))))

end WalkFamilies
end CoreLean
