module

public import CoreLean.WalkIsWide
public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkUnitsS

@[expose] public section

/-! # The statement of `lem:transposed-walks` on a wide Dirichlet domain `Ω_D`

BALABAN_CORE.tex, l. 10105–10121. `TransposedWalksStatementT` is `TransposedWalksStatement` (`WalkLemmaStatements.lean`)
in the setting of `ScalarWalkExpansionStatementT`: the Dirichlet domain is wide (`IsWide`),
and the conditions on the sequence are those of
`ScalarWalkExpansionStatementT`, with the condition `M_w ≥ 2N'_𝒟C_t` of the lemma (`N'_𝒟 ≤ 5⁴ + 3⁴ + (2L + 3)⁴`).
(i) the terms `a₀²G'_ω` form a family from sources to fields with their Laplacians, `(C_t, 1, δ₀/2)`, an expansion of
`a₀²G'`; (ii) `k ↦ (0, a₀²G'^T_ωk, 0)`, reversed walks, from sources to sources in divergence form, `(C_t, 1, δ₀/2)`,
an expansion of `k ↦ (0, a₀²G'k, 0)`; (iii) `eq:transposed-laplacian` at the quadruples of `𝔔_w(□, 0)`, and
`(K, f, ψ) ↦ (0, G'^T_ωΔ_𝐔f, 0)`, reversed walks, between sources in divergence form, `(C_t, 0, δ₀/2)`, whose sums at
the sources with only the `0`-form component are `(0, G'Δ_𝐔f, 0)`. Units: `G'_□` and the walk terms are at spacing
`1` (`a₀²G'` at the physical spacing), `Δ_𝐔 = LapM 𝐔` at spacing `1` in (iii), at spacing `a₀` in the identity. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:transposed-walks`** (core l. 10105) on a wide Dirichlet domain `Ω_D`. -/
def TransposedWalksStatementT (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Ct δ0 : ℝ), 0 < aw ∧ 0 < cw ∧ 1 ≤ Ct ∧ 0 < δ0 ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Ct ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Glat := fun U : Config N (SequenceAverages.N0 S) =>
    cinv (piD (S.ef ⁻¹' ΩD)) (Δ U)
  let H := hCDir (N := N) S hM hR hD
  let J := {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let F0 := Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let emb := fun T : F0 →L[ℂ] F0 =>
    (0 : F0 →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod (T.prod (0 : F0 →L[ℂ] Form1 N (SequenceAverages.N0 S)))
  let psi : E3 →L[ℂ] F0 := ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _
  let LapC := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (LapM U)
  -- (i)
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c ^ 2 • WalksG.walkTerm (Δ Φ.U) H (Gloc Φ.U) j.1.1 j.1.2)
    (∃ b : J → ℝ, IsWalkFamily G sourceKind (fieldLapKind β) 𝔔 Ct 1 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (a0c ^ 2 • Glat Φ.U))) ∧
  -- (ii)
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => emb (LinearMap.toContinuousLinearMap
      (a0c ^ 2 • scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2))
    (∃ b : J → ℝ, IsWalkFamily G sourceKind (divKind β) 𝔔 Ct 1 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (emb (LinearMap.toContinuousLinearMap (a0c ^ 2 • Glat Φ.U)))) ∧
  -- (iii)
  (∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ 𝔔 q 0 → ∀ f : F0, piD (S.ef ⁻¹' ΩD) f = f →
    (a0c ^ 2 • (H q * Gloc Φ.U q * H q)) (Lap (PairConcrete.aC S) Φ.U f) =
      H q (H q f) + (H q * Gloc Φ.U q * WalksG.Kp (Δ Φ.U) (H q)) f -
        (a0c ^ 2 • (H q * Gloc Φ.U q * H q))
          (SequenceOperators.constraintOp0 S (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 f)) ∧
  ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => (emb ((LinearMap.toContinuousLinearMap
      (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)).comp (LapC Φ.U))).comp psi
    (∃ b : J → ℝ, IsWalkFamily G (divKind β) (divKind β) 𝔔 Ct 0 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → ∀ s : E3, s.1 = 0 → s.2.2 = 0 →
      HasSum (fun j => K j Φ s) (emb ((LinearMap.toContinuousLinearMap (Glat Φ.U)).comp (LapC Φ.U)) s.2.1)

end WalkFamilies
end CoreLean
