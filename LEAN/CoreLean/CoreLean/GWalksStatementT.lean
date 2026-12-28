module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkEnds0
public import CoreLean.GWDefs

@[expose] public section

/-! # The statement of `lem:g-walks` on a wide Dirichlet domain `Ω_D`

BALABAN_CORE.tex, l. 9951–9954. `GWalksStatementT` is the second clause of `WalkStructureStatement`
(`WalkLemmaStatements.lean`) with a wide Dirichlet domain (`IsWide`), in the setting of `ScalarBlockInverseWalksStatementT`
("under the hypotheses of Lemma `lem:scalar-block-inverse-walks`"):
* `R_W` and the Hölder exponent `β` of the field norm are quantified before the constants: the condition
  `c₁(¼, 2^{-11}δ)N''θ_G ≤ ½` involves `N''`, which grows with `R_W` (in the core `R_W = 200L`, FINDINGS 8 Dec 2026,
  12:09), and the core's constants depend on `L`, `G` and `β`;
* the condition on `θ_G` ("`θ_G` tends to zero as `M_w → ∞`") is the threshold `m_w ≤ m_M` of `M_w = L^{m_M}`;
* `G` is the formalised `GsD` with `𝖺 = 1` on the `1`-forms, from sources (`sourceKind1`) to fields
  (`fieldKind1 β`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:g-walks`** (core l. 9951) on a wide Dirichlet domain `Ω_D`: there is a family of walk terms on `𝔔_w`, from sources to fields,
with the constants `(2B_w, 1, 2^{-12}δ_sf)`, whose walks begin with a cube of the radius `0` (the first factors are the
terms `h_□G_□h_□`, proof of `prop:parameter-field`(i)), which is an expansion of `G` at every admissible quadruple on `T^{(0)}` whose
configuration is as in `thm:walks`. -/
def GWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bw ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' ΩD
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  ∃ b : gwsIdx hD RW hRW → ℝ,
    (∀ ι, (gwsW hD RW hRW ι).first.2 = 0) ∧ LieValued G (gwsK hme heM hD G hG RW hRW) ∧
    (∀ i Φ f μ x, x ∉ enl (gwsW hD RW hRW i).first.1 0 → (gwsK hme heM hD G hG RW hRW) i Φ f μ x = 0) ∧
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 12) (gwsW hD RW hRW) b (gwsK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (gwsK hme heM hD G hG RW hRW) Φ (Gv Φ.U)

end WalkFamilies
end CoreLean

end
