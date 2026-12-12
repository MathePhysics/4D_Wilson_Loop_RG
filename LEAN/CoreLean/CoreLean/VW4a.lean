import CoreLean.VW3e7

/-! # `lem:vertex-walks` at `Ω_D = 𝕋`: the statement

BALABAN_CORE.tex, l. 10172–10183. `VertexWalksStatementT` states `lem:vertex-walks` with the torus as the Dirichlet
domain, in the setting of `DivergenceWalksStatementT`, with three repairs of `VertexWalksStatement`:
* the local domains are `QvT` (FINDINGS 9 Dec 02:21: `Qv` reads `K` and `p` on plaquettes and bonds leaving `□̃⁹`);
* the good quadruples carry a `2`-form `K` (`K_{νμ} = -K_{μν}`) and a `𝔤^c`-valued `ψ`, and the `𝐉`-only clause is
  stated for two quadruples with antisymmetric `K` (FINDINGS 9 Dec 02:46 for `K`; for `ψ`, the identity
  `f_{𝔰_A} = Δ'_π(𝐔, 𝐉)A` uses `π₀[ψ, λ_A] = [ψ, λ_A]`, which needs `ψ` in `𝔤^c`, `dirichletDeltaPi_divergence_vertex`);
* the block size `M_w = L^{m_M}` is quantified before `C_vx`, which contains `C_u` of `lem:local-units`(ii) through
  the family of `D^*_𝐔h_□²` (as in `DivergenceWalksStatementT`, FINDINGS 9 Dec 02:18 (c)).
The constants `(C_vx, 0, (½)⁶¼δ₀)`, `(C_vx, 1, (½)⁷¼δ₀)`, `(C_vxγ, -1, (½)^{13}¼δ₀)` are those of the core.
* `VertexWalksStatementT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds PairConcrete

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:vertex-walks`** (core l. 10172) at `Ω_D = 𝕋`. -/
def VertexWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ Cvx : ℝ, 0 ≤ Cvx ∧ ∀ γ : ℝ, 0 < γ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F0 := Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let RDs := fun Φ : Quad S N => LinearMap.toContinuousLinearMap
    (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 D ∘ₗ Ds1L (aC S) Φ.U)
  let lam := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (lamD hG D Φ)
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F0),
    IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Cvx 0 (δ₀ / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (RDs Φ)) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F0),
    IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Cvx 1 (δ₀ / 2 ^ 9) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (lam Φ)) ∧
  -- (ii)
  ∃ (ψs : Quad S N → F1 →L[ℂ] F0) (mt : Quad S N → F1 →L[ℂ] F1) (I : Type) (ω : I → RWalk hD RW)
    (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] E3),
    let sA := fun (Φ : Quad S N) (A : F1) =>
      ((fun μ ν x => Complex.I • (Φ.K μ ν x * lam Φ A x - lam Φ A x * Φ.K μ ν x) :
          Form2 N (SequenceAverages.N0 S)),
        (ψs Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • mt Φ A)
    IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ω b K ∧
    (∀ Φ, good Φ → ∀ A, HasSum (fun ι => K ι Φ A) (sA Φ A)) ∧
    (∀ Φ, good Φ → ∀ A, fSource Φ.U (sA Φ A) = deltaPiD hG D Φ A) ∧
    ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → (∀ μ x, Φ.U μ x ∈ G.complexified) →
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) →
      (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) → Admissible hD RW 𝔔 (ω ι).X Φ →
      Admissible hD RW 𝔔 (ω ι).X Φ' → ∀ A, fSource Φ.U (K ι Φ A) = fSource Φ.U (K ι Φ' A)

end WalkFamilies
end CoreLean

end
