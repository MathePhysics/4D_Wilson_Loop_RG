import CoreLean.WS1
import CoreLean.LocalUnitsFinal

/-! # The statement of `lem:projection-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 10062–10074. `ProjectionWalksStatementT` states `lem:projection-walks` for the operators themselves,
in the setting of `ScalarWalkExpansionStatementT`, `WalkStructureStatementT` and `LocalUnitsStatement` with the torus as
the Dirichlet domain (`R_W` quantified before the constants, as in `WalkStructureStatementT`):
* `P = G'Q'^*CQ'G'` is `PsD` (`= Xop(π_𝐁, G', Q', Q'^*)`, with the propagator `G'` of the `𝔤^c`-valued `0`-forms and
  `C = (Q'G'²Q'^*)^{-1}` on `π_𝐁`), `D_𝐔` and `D^*_𝐔` are `D0L 𝖺` and `Ds1L 𝖺`;
* `P = G'Q'^*CQ'G'` is a family from sources to fields (`0`-forms) with `(C_P, -1, (½)⁴δ₀/4)`, and `D_𝐔PD^*_𝐔` a family
  from fields to sources (`1`-forms) with `(C_P, -1, (½)⁶δ₀/4)`, on `𝔔_u = Qu c_u`; both are expansions at the admissible
  quadruples on `T^{(0)}` whose configuration is as in `thm:walks` (`WalkConfig`), and `C_P` depends on `L`, `G`, `β`
  (and `R_W`) only.
The core's families are the products of the families of the factors; the statement records the families and their
constants, which is what the later lemmata use. `ProjectionWalksStatement` (`WalkLemmaStatements.lean`) states the
products for abstract families; it has no separation hypothesis `27(20 + 2R_W)L ≤ R`, which the products of walks need
(`prod_family`), and its middle factors are families of data, whose block norm `‖μ(y)‖` does not dominate the norm of
a function on all sites (FINDINGS 8 Dec 2026, 23:55). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:projection-walks`** (core l. 10062) at `Ω_D = 𝕋`. -/
def ProjectionWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ), 2 ≤ RW →
  ∃ (m₀ e₀ mw : ℕ) (au cu CP δ₀ : ℝ), 0 < au ∧ 0 < cu ∧ 0 < δ₀ ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let a := PairConcrete.aC S
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ au Φ.U
  let Pop := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)),
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 CP (-1) (δ₀ / 2 ^ 6) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Pop Φ.U))) ∧
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CP (-1) (δ₀ / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      (LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ Pop Φ.U ∘ₗ Ds1L a Φ.U))

end WalkFamilies
end CoreLean

end
