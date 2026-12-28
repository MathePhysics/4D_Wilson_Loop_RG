module

public import CoreLean.PWDefs

@[expose] public section

/-! # The statement of `lem:projection-walks` on a wide Dirichlet domain `Ω_D`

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
/-- **`lem:projection-walks`** (core l. 10062) on a wide Dirichlet domain `Ω_D`, with the families of the proof: the products
`pwPW`, `pwPK` of the families of `G' = G_aπ` (`supWalk`, `supKG`), of `C` (`sbiWT`, `sbiKT`) and of one cube, and
`pwDW`, `pwDK`. -/
def ProjectionWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (au cu CP δ₀ : ℝ), 0 < au ∧ 0 < cu ∧ 0 < δ₀ ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' ΩD
  let a := PairConcrete.aC S
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD au Φ.U
  let Pop := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D
  (∃ b : ProdIdx (supWalk hD RW) (prodW (walkZ hD RW) (prodW (sbiWT hD RW hRW) (prodW (walkZ hD RW)
      (supWalk hD RW)))) → ℝ,
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 CP (-1) (δ₀ / 2 ^ 6) (pwPW (supWalk hD RW) (sbiWT hD RW hRW)) b
      (pwPK hG (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (pwPK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD)
      (sbiKT hG hme heM hD RW hRW)) Φ (LinearMap.toContinuousLinearMap (Pop Φ.U))) ∧
  ∃ b : ProdIdx (walkZ hD RW) (prodW (pwPW (supWalk hD RW) (sbiWT hD RW hRW)) (walkZ hD RW)) → ℝ,
    IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CP (-1) (δ₀ / 2 ^ 8) (pwDW (supWalk hD RW) (sbiWT hD RW hRW)) b
      (pwDK hG (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (pwDK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD)
      (sbiKT hG hme heM hD RW hRW)) Φ
      (LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ Pop Φ.U ∘ₗ Ds1L a Φ.U))

end WalkFamilies
end CoreLean

end
